import Mathlib
import Target
open Matrix
noncomputable instance : PartialOrder ℂ := Complex.partialOrder

noncomputable def spV (A : Matrix (Fin 4) (Fin 4) ℂ) (hA : A.IsHermitian) (m : Fin 4) : Fin 4 → ℂ :=
  ⇑(hA.eigenvectorBasis m)

lemma spV_on (A : Matrix (Fin 4) (Fin 4) ℂ) (hA : A.IsHermitian) (m m' : Fin 4) :
    star (spV A hA m) ⬝ᵥ spV A hA m' = if m = m' then 1 else 0 := by
  have h := (orthonormal_iff_ite.mp hA.eigenvectorBasis.orthonormal) m m'
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h
  simp only [spV]
  rw [dotProduct_comm]
  simpa using h

lemma spectral_expand (A : Matrix (Fin 4) (Fin 4) ℂ) (hA : A.IsHermitian) :
    A = ∑ m, ((hA.eigenvalues m : ℝ) : ℂ) • vecMulVec (spV A hA m) (star (spV A hA m)) := by
  ext j k
  conv_lhs => rw [hA.spectral_theorem]
  simp only [Unitary.conjStarAlgAut_apply, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply,
    Matrix.mul_apply, Matrix.diagonal_apply, Pi.star_apply, spV, smul_eq_mul,
    Matrix.star_apply, Function.comp_apply]
  apply Finset.sum_congr rfl
  intro m _
  simp only [Matrix.IsHermitian.eigenvectorUnitary_apply]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ac_rfl

lemma psd_eigenvalues_nonneg (A : Matrix (Fin 4) (Fin 4) ℂ) (hA : A.PosSemidef) (m : Fin 4) :
    0 ≤ hA.1.eigenvalues m := hA.eigenvalues_nonneg m

lemma herm_dotProduct_mulVec (A : Matrix (Fin 4) (Fin 4) ℂ) (hA : A.IsHermitian)
    (x y : Fin 4 → ℂ) : star x ⬝ᵥ (A *ᵥ y) = star (A *ᵥ x) ⬝ᵥ y := by
  have h := hA.star_dotProduct_mulVec_comm x y
  have h2 : star (star (A *ᵥ x) ⬝ᵥ y) = star y ⬝ᵥ A *ᵥ x := by
    rw [star_dotProduct, star_star, dotProduct_comm]
  have h3 := h.trans h2.symm
  have := congrArg star h3
  simpa using this

lemma cross_orthogonal (A B : Matrix (Fin 4) (Fin 4) ℂ) (hA : A.IsHermitian)
    (hB : B.IsHermitian) (hAB : A * B = 0) (m m' : Fin 4)
    (hm : hA.eigenvalues m ≠ 0) (hm' : hB.eigenvalues m' ≠ 0) :
    star (spV A hA m) ⬝ᵥ spV B hB m' = 0 := by
  set x := spV A hA m
  set y := spV B hB m'
  have hx : A *ᵥ x = ((hA.eigenvalues m : ℝ) : ℂ) • x := hA.mulVec_eigenvectorBasis m
  have hy : B *ᵥ y = ((hB.eigenvalues m' : ℝ) : ℂ) • y :=
    hB.mulVec_eigenvectorBasis m'
  have h0 : star x ⬝ᵥ ((A * B) *ᵥ y) = 0 := by rw [hAB]; simp
  rw [← mulVec_mulVec, hy, mulVec_smul] at h0
  rw [dotProduct_smul, herm_dotProduct_mulVec A hA, hx] at h0
  simp only [smul_eq_mul] at h0
  have h1 : ((hA.eigenvalues m : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hm
  have h2 : ((hB.eigenvalues m' : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hm'
  rw [star_smul, smul_dotProduct, smul_eq_mul] at h0
  have hc : (starRingEnd ℂ) ↑(hA.eigenvalues m) = ↑(hA.eigenvalues m) := Complex.conj_ofReal _
  rw [Complex.star_def, hc] at h0
  rcases mul_eq_zero.mp h0 with h | h
  · exact absurd h h2
  · rcases mul_eq_zero.mp h with h | h
    · exact absurd h h1
    · exact h

lemma trace_eq_sum_eig (A : Matrix (Fin 4) (Fin 4) ℂ) (hA : A.IsHermitian) :
    A.trace = ∑ m, ((hA.eigenvalues m : ℝ) : ℂ) := hA.trace_eq_sum_eigenvalues

lemma exists_pos_eigenvalue (A : Matrix (Fin 4) (Fin 4) ℂ) (hA : A.PosSemidef)
    (htr : A.trace = 1) : ∃ m, 0 < hA.1.eigenvalues m := by
  by_contra h
  push Not at h
  have hz : ∀ m, hA.1.eigenvalues m = 0 := fun m => le_antisymm (h m) (hA.eigenvalues_nonneg m)
  have := hA.1.trace_eq_sum_eigenvalues
  rw [htr] at this
  simp [hz] at this

abbrev Supp (A : Matrix (Fin 4) (Fin 4) ℂ) (hA : A.IsHermitian) : Type :=
  {m : Fin 4 // hA.eigenvalues m ≠ 0}

lemma supp_nonempty (A : Matrix (Fin 4) (Fin 4) ℂ) (hA : A.PosSemidef) (htr : A.trace = 1) :
    Nonempty (Supp A hA.1) := by
  obtain ⟨m, hm⟩ := exists_pos_eigenvalue A hA htr
  exact ⟨⟨m, ne_of_gt hm⟩⟩

lemma supp_card (ρ : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ)
    (hps : ∀ i, (ρ i).PosSemidef)
    (horth : ∀ i j, i ≠ j → ρ i * ρ j = 0) :
    ∑ i, Fintype.card (Supp (ρ i) (hps i).1) ≤ 4 := by
  classical
  let f : (Σ i : Fin 3, Supp (ρ i) (hps i).1) → EuclideanSpace ℂ (Fin 4) :=
    fun s => (hps s.1).1.eigenvectorBasis s.2.1
  have hon : Orthonormal ℂ f := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, m⟩ ⟨j, m'⟩
    simp only [f]
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    by_cases hij : i = j
    · subst hij
      have := spV_on (ρ i) (hps i).1 m.1 m'.1
      simp only [spV] at this
      rw [this]
      by_cases hmm : m = m'
      · subst hmm; simp
      · have : m.1 ≠ m'.1 := fun h => hmm (Subtype.ext h)
        simp [this, hmm]
    · have := cross_orthogonal (ρ i) (ρ j) (hps i).1 (hps j).1 (horth i j hij) m.1 m'.1 m.2 m'.2
      simp only [spV] at this
      rw [this]
      simp [hij]
  have hli := hon.linearIndependent
  have hc := hli.fintype_card_le_finrank
  rw [Fintype.card_sigma] at hc
  simpa using hc

lemma two_rank_one (ρ : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ)
    (hps : ∀ i, (ρ i).PosSemidef) (htr : ∀ i, (ρ i).trace = 1)
    (horth : ∀ i j, i ≠ j → ρ i * ρ j = 0) :
    ∃ a b c : Fin 3, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      Fintype.card (Supp (ρ a) (hps a).1) = 1 ∧
      Fintype.card (Supp (ρ b) (hps b).1) = 1 := by
  have hsum := supp_card ρ hps horth
  have hpos : ∀ i, 1 ≤ Fintype.card (Supp (ρ i) (hps i).1) := by
    intro i
    have := supp_nonempty (ρ i) (hps i) (htr i)
    exact Fintype.card_pos
  simp only [Fin.sum_univ_three] at hsum
  have h0 := hpos 0
  have h1 := hpos 1
  have h2 := hpos 2
  by_cases e0 : Fintype.card (Supp (ρ 0) (hps 0).1) = 1
  · by_cases e1 : Fintype.card (Supp (ρ 1) (hps 1).1) = 1
    · exact ⟨0, 1, 2, by decide, by decide, by decide, e0, e1⟩
    · by_cases e2 : Fintype.card (Supp (ρ 2) (hps 2).1) = 1
      · exact ⟨0, 2, 1, by decide, by decide, by decide, e0, e2⟩
      · omega
  · by_cases e1 : Fintype.card (Supp (ρ 1) (hps 1).1) = 1
    · by_cases e2 : Fintype.card (Supp (ρ 2) (hps 2).1) = 1
      · exact ⟨1, 2, 0, by decide, by decide, by decide, e1, e2⟩
      · omega
    · omega

lemma rank_one_form (A : Matrix (Fin 4) (Fin 4) ℂ) (hA : A.PosSemidef) (htr : A.trace = 1)
    (hc : Fintype.card (Supp A hA.1) = 1) :
    ∃ u : Fin 4 → ℂ, A = vecMulVec u (star u) ∧ star u ⬝ᵥ u = 1 := by
  classical
  obtain ⟨⟨m0, hm0⟩, huniq⟩ := Fintype.card_eq_one_iff.mp hc
  have hzero : ∀ m, m ≠ m0 → hA.1.eigenvalues m = 0 := by
    intro m hm
    by_contra hne
    have := huniq ⟨m, hne⟩
    exact hm (congrArg Subtype.val this)
  have hlam : hA.1.eigenvalues m0 = 1 := by
    have h := hA.1.trace_eq_sum_eigenvalues
    rw [htr] at h
    have hs : ∑ m, ((hA.1.eigenvalues m : ℝ) : ℂ) = ((hA.1.eigenvalues m0 : ℝ) : ℂ) := by
      apply Finset.sum_eq_single m0
      · intro m _ hm; simp [hzero m hm]
      · simp
    have h' : (1 : ℂ) = ((hA.1.eigenvalues m0 : ℝ) : ℂ) := h.trans hs
    exact_mod_cast h'.symm
  refine ⟨spV A hA.1 m0, ?_, ?_⟩
  · conv_lhs => rw [spectral_expand A hA.1]
    rw [Finset.sum_eq_single m0]
    · rw [hlam]; simp
    · intro m _ hm; simp [hzero m hm]
    · simp
  · have := spV_on A hA.1 m0 m0
    simpa using this

lemma diag_real_of_psd (A : Matrix (Fin 4) (Fin 4) ℂ) (hA : A.PosSemidef) (k : Fin 4) :
    (A k k).im = 0 := by
  have h := hA.diag_nonneg (i := k)
  exact (Complex.le_def.mp h).2.symm

lemma mul_vecMulVec_left (M : Matrix (Fin 4) (Fin 4) ℂ) (u v : Fin 4 → ℂ) :
    M * vecMulVec u v = vecMulVec (M *ᵥ u) v := by
  ext j k
  simp [Matrix.mul_apply, vecMulVec_apply, mulVec, dotProduct, Finset.sum_mul, mul_assoc]

lemma vecMulVec_eq_zero_left {u v : Fin 4 → ℂ} (hv : v ≠ 0) (h : vecMulVec u v = 0) : u = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, v k ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hv (funext hc)
  funext j
  have := congrFun (congrFun h j) k
  simp only [vecMulVec_apply, Matrix.zero_apply] at this
  exact (mul_eq_zero.mp this).resolve_right hk

lemma kills_of_mul_rank_one (M : Matrix (Fin 4) (Fin 4) ℂ) (u : Fin 4 → ℂ)
    (hu : star u ⬝ᵥ u = 1) (h : M * vecMulVec u (star u) = 0) : M *ᵥ u = 0 := by
  rw [mul_vecMulVec_left] at h
  apply vecMulVec_eq_zero_left _ h
  intro hs
  have : star u = 0 := hs
  rw [this] at hu
  simp at hu

lemma star_dot_self (u : Fin 4 → ℂ) : star u ⬝ᵥ u = ((∑ k, ‖u k‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def]
  push_cast
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  norm_cast

lemma norm_coord_of_rank_one (A : Matrix (Fin 4) (Fin 4) ℂ) (u : Fin 4 → ℂ)
    (hA : A = vecMulVec u (star u)) (p : Fin 4 → ℝ) (hd : ∀ k, (A k k).re = p k) (k : Fin 4) :
    ‖u k‖ ^ 2 = p k := by
  have := hd k
  rw [hA] at this
  simp only [vecMulVec_apply, Pi.star_apply, Complex.star_def] at this
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at this
  exact_mod_cast this

noncomputable def pp : Fin 4 → ℝ := korzekwaThreeDistinguishabilityProductVector (1/5) (1/5)

lemma pp_val : pp 0 = 8/25 ∧ pp 1 = 7/25 ∧ pp 2 = 7/25 ∧ pp 3 = 3/25 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp only [pp, korzekwaThreeDistinguishabilityProductVector, korzekwaThreeDistinguishabilityFaceCentre]
    norm_num [Fin.ext_iff]

lemma pp_pos (k : Fin 4) : 0 < pp k := by
  obtain ⟨h0, h1, h2, h3⟩ := pp_val
  fin_cases k <;> simp [h0, h1, h2, h3]

lemma star_ne_zero_of_dot {u : Fin 4 → ℂ} (hu : star u ⬝ᵥ u = 1) : star u ≠ 0 := by
  intro h; rw [h] at hu; simp at hu

lemma outer_orth {u v : Fin 4 → ℂ} (hu : star u ⬝ᵥ u = 1)
    (h : vecMulVec u (star u) * vecMulVec v (star v) = 0) : star u ⬝ᵥ v = 0 := by
  rw [Matrix.vecMulVec_mul_vecMulVec] at h
  have hne : u ≠ 0 := by
    intro h0; rw [h0] at hu; simp at hu
  have h1 : (star u ⬝ᵥ v) • star v = 0 := by
    obtain ⟨k, hk⟩ : ∃ k, u k ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hne (funext hc)
    funext j
    have := congrFun (congrFun h k) j
    simp only [vecMulVec_apply, Matrix.zero_apply] at this
    have := (mul_eq_zero.mp this).resolve_left hk
    simpa using this
  by_contra hc
  have hv : star v = 0 := (smul_eq_zero.mp h1).resolve_left hc
  have hv' : v = 0 := by
    have := congrArg star hv
    simpa using this
  exact hc (by rw [hv']; simp)

lemma three_distinct (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∀ i : Fin 3, i = a ∨ i = b ∨ i = c := by
  revert a b c; decide

lemma reduction (ρ : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ)
    (hps : ∀ i, (ρ i).PosSemidef ∧ Matrix.trace (ρ i) = 1)
    (horth : ∀ i j, i ≠ j → ρ i * ρ j = 0)
    (hdiag : ∀ i k, (Matrix.diag (ρ i) k).re = pp k) :
    ∃ u0 u1 : Fin 4 → ℂ, ∃ M : Matrix (Fin 4) (Fin 4) ℂ,
      M.PosSemidef ∧ M.trace = 1 ∧ (∀ k, M k k = ((pp k : ℝ) : ℂ)) ∧
      (∀ k, ‖u0 k‖ ^ 2 = pp k) ∧ (∀ k, ‖u1 k‖ ^ 2 = pp k) ∧
      star u0 ⬝ᵥ u0 = 1 ∧ star u1 ⬝ᵥ u1 = 1 ∧ star u0 ⬝ᵥ u1 = 0 ∧
      M *ᵥ u0 = 0 ∧ M *ᵥ u1 = 0 := by
  obtain ⟨a, b, c, hab, hac, hbc, hca, hcb⟩ :=
    two_rank_one ρ (fun i => (hps i).1) (fun i => (hps i).2) horth
  obtain ⟨u0, hu0, hn0⟩ := rank_one_form (ρ a) (hps a).1 (hps a).2 hca
  obtain ⟨u1, hu1, hn1⟩ := rank_one_form (ρ b) (hps b).1 (hps b).2 hcb
  have hM := hps c
  have hMd : ∀ k, ρ c k k = ((pp k : ℝ) : ℂ) := by
    intro k
    apply Complex.ext
    · simpa [Matrix.diag] using hdiag c k
    · simpa using diag_real_of_psd (ρ c) (hps c).1 k
  refine ⟨u0, u1, ρ c, hM.1, hM.2, hMd, ?_, ?_, hn0, hn1, ?_, ?_, ?_⟩
  · exact norm_coord_of_rank_one (ρ a) u0 hu0 pp (fun k => hdiag a k)
  · exact norm_coord_of_rank_one (ρ b) u1 hu1 pp (fun k => hdiag b k)
  · apply outer_orth hn0
    rw [← hu0, ← hu1]
    exact horth a b hab
  · apply kills_of_mul_rank_one (ρ c) u0 hn0
    rw [← hu0]
    first
    | exact horth c a (Ne.symm hac)
  · apply kills_of_mul_rank_one (ρ c) u1 hn1
    rw [← hu1]
    first
    | exact horth c b (Ne.symm hbc)

noncomputable def rt (k : Fin 4) : ℝ := Real.sqrt (pp k)

lemma sq_pos (k : Fin 4) : 0 < rt k := Real.sqrt_pos.mpr (pp_pos k)

lemma sq_mul_self (k : Fin 4) : rt k * rt k = pp k := Real.mul_self_sqrt (pp_pos k).le

lemma norm_eq_sq {u : Fin 4 → ℂ} (hu : ∀ k, ‖u k‖ ^ 2 = pp k) (k : Fin 4) : ‖u k‖ = rt k := by
  have h := hu k
  have h2 : ‖u k‖ ^ 2 = rt k ^ 2 := by rw [h, rt, Real.sq_sqrt (pp_pos k).le]
  have := congrArg Real.sqrt h2
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (sq_pos k).le] at this

lemma conj_mul_self_norm (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma phase_normalization (u0 u1 : Fin 4 → ℂ)
    (hn0 : ∀ k, ‖u0 k‖ ^ 2 = pp k) (hn1 : ∀ k, ‖u1 k‖ ^ 2 = pp k)
    (h01 : star u0 ⬝ᵥ u1 = 0)
    (M : Matrix (Fin 4) (Fin 4) ℂ) (hM : M.PosSemidef) (htr : M.trace = 1)
    (hMd : ∀ k, M k k = ((pp k : ℝ) : ℂ)) (hk0 : M *ᵥ u0 = 0) (hk1 : M *ᵥ u1 = 0) :
    ∃ z : Fin 4 → ℂ, ∃ M' : Matrix (Fin 4) (Fin 4) ℂ,
      (∀ k, star (z k) * z k = 1) ∧ z 0 = 1 ∧ (∑ k, ((pp k : ℝ) : ℂ) * z k = 0) ∧
      M'.PosSemidef ∧ M'.trace = 1 ∧ (∀ k, M' k k = ((pp k : ℝ) : ℂ)) ∧
      M' *ᵥ (fun k => (rt k : ℂ)) = 0 ∧ M' *ᵥ (fun k => z k * (rt k : ℂ)) = 0 := by
  classical
  have hu0ne : ∀ k, u0 k ≠ 0 := by
    intro k h
    have := norm_eq_sq hn0 k
    rw [h] at this
    simp at this
    exact (sq_pos k).ne' this.symm
  let e : Fin 4 → ℂ := fun k => u0 k / (rt k : ℂ)
  have he : ∀ k, star (e k) * e k = 1 := by
    intro k
    simp only [e]
    rw [conj_mul_self_norm, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sq_pos k),
      norm_eq_sq hn0 k, div_self (sq_pos k).ne']
    norm_num
  have hsqne : ∀ k, (rt k : ℂ) ≠ 0 := fun k => by exact_mod_cast (sq_pos k).ne'
  have heu0 : ∀ k, e k * (rt k : ℂ) = u0 k := by
    intro k; simp only [e]; field_simp
    exact mul_div_cancel_right₀ _ (hsqne k)
  let r : Fin 4 → ℂ := fun k => star (e k) * u1 k / (rt k : ℂ)
  have hr : ∀ k, star (r k) * r k = 1 := by
    intro k
    simp only [r]
    rw [conj_mul_self_norm, norm_div, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (sq_pos k), norm_eq_sq hn1 k]
    have hek : ‖e k‖ = 1 := by
      have := he k
      rw [conj_mul_self_norm] at this
      have : ‖e k‖ ^ 2 = 1 := by exact_mod_cast this
      nlinarith [norm_nonneg (e k)]
    rw [hek, one_mul, div_self (sq_pos k).ne']
    norm_num
  have hrne : ∀ k, r k ≠ 0 := by
    intro k h
    have := hr k
    rw [h] at this
    simp at this
  let z : Fin 4 → ℂ := fun k => r k / r 0
  have hz : ∀ k, star (z k) * z k = 1 := by
    intro k
    simp only [z]
    rw [conj_mul_self_norm, norm_div]
    have h1 : ‖r k‖ = 1 := by
      have := hr k; rw [conj_mul_self_norm] at this
      have : ‖r k‖ ^ 2 = 1 := by exact_mod_cast this
      nlinarith [norm_nonneg (r k)]
    have h0 : ‖r 0‖ = 1 := by
      have := hr 0; rw [conj_mul_self_norm] at this
      have : ‖r 0‖ ^ 2 = 1 := by exact_mod_cast this
      nlinarith [norm_nonneg (r 0)]
    rw [h1, h0, div_one]
    norm_num
  have hz0 : z 0 = 1 := div_self (hrne 0)
  -- relation between u1 and z
  have hu1 : ∀ k, u1 k = e k * r k * (rt k : ℂ) := by
    intro k
    simp only [r, e]
    simp only [star_div₀, Complex.star_def, Complex.conj_ofReal]
    have hc : (starRingEnd ℂ) (u0 k) * u0 k = ((rt k : ℝ) : ℂ) * ((rt k : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_eq_sq hn0 k]
      push_cast; ring
    have hs := hsqne k
    field_simp
    linear_combination (-u1 k) * hc
  -- orthogonality
  have hsum : ∑ k, ((pp k : ℝ) : ℂ) * z k = 0 := by
    have h := h01
    simp only [dotProduct, Pi.star_apply] at h
    -- star u0 k = star (e k) * rt k
    have hs : ∀ k, star (u0 k) * u1 k = ((pp k : ℝ) : ℂ) * r k := by
      intro k
      conv_lhs => rw [hu1 k, ← heu0 k]
      have hstar : star (e k * (rt k : ℂ)) = star (e k) * (rt k : ℂ) := by
        rw [star_mul, Complex.star_def, Complex.conj_ofReal]
        ring
      rw [hstar]
      have := he k
      have hsq : ((pp k : ℝ) : ℂ) = (rt k : ℂ) * (rt k : ℂ) := by
        rw [← sq_mul_self]; push_cast; ring
      rw [hsq]
      linear_combination ((rt k : ℂ) * (rt k : ℂ) * r k) * this
    simp_rw [hs] at h
    have : ∑ k, ((pp k : ℝ) : ℂ) * z k = (∑ k, ((pp k : ℝ) : ℂ) * r k) / r 0 := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro k _
      simp only [z]
      ring
    rw [this, h, zero_div]
  -- conjugated matrix
  let D : Matrix (Fin 4) (Fin 4) ℂ := diagonal (fun k => star (e k))
  let M' : Matrix (Fin 4) (Fin 4) ℂ := D * M * star D
  have hDstar : star D = diagonal e := by
    ext j k
    simp only [D, Matrix.star_apply, diagonal_apply]
    by_cases h : j = k
    · subst h; simp
    · simp [h, Ne.symm h]
  have hDD : star D * D = 1 := by
    rw [hDstar]
    simp only [D, diagonal_mul_diagonal]
    rw [← diagonal_one]
    congr 1
    funext k
    rw [mul_comm]; exact he k
  have hM'psd : M'.PosSemidef := by
    have := hM.mul_mul_conjTranspose_same D
    simpa [M', Matrix.star_eq_conjTranspose] using this
  have hM'tr : M'.trace = 1 := by
    simp only [M']
    rw [Matrix.trace_mul_cycle, hDD, one_mul, htr]
  have hM'd : ∀ k, M' k k = ((pp k : ℝ) : ℂ) := by
    intro k
    simp only [M', hDstar, D, Matrix.mul_diagonal, Matrix.diagonal_mul, hMd]
    linear_combination (((pp k : ℝ)) : ℂ) * he k
  have hDstarU : ∀ w : Fin 4 → ℂ, (star D *ᵥ w) = fun k => e k * w k := by
    intro w
    rw [hDstar]
    funext k
    simp [mulVec_diagonal]
  have hker : ∀ w : Fin 4 → ℂ, M *ᵥ (star D *ᵥ w) = 0 → M' *ᵥ w = 0 := by
    intro w hw
    simp only [M', ← mulVec_mulVec]
    rw [hw, mulVec_zero]
  have hk0' : M' *ᵥ (fun k => (rt k : ℂ)) = 0 := by
    apply hker
    rw [hDstarU]
    have : (fun k => e k * (rt k : ℂ)) = u0 := funext heu0
    rw [this, hk0]
  have hk1' : M' *ᵥ (fun k => z k * (rt k : ℂ)) = 0 := by
    apply hker
    rw [hDstarU]
    -- e k * z k * rt k = u1 k / r 0
    have : (fun k => e k * (z k * (rt k : ℂ))) = fun k => (r 0)⁻¹ * u1 k := by
      funext k
      rw [hu1 k]
      simp only [z]
      field_simp
    rw [this]
    have : (fun k => (r 0)⁻¹ * u1 k) = (r 0)⁻¹ • u1 := rfl
    rw [this, mulVec_smul, hk1, smul_zero]
  exact ⟨z, M', hz, hz0, hsum, hM'psd, hM'tr, hM'd, hk0', hk1'⟩

lemma master_identity (z w : Fin 4 → ℂ) (hz : ∀ k, star (z k) * z k = 1)
    (h1 : ∑ k, w k = 0) (h2 : ∑ k, star (z k) * w k = 0) :
    ∑ k : Fin 4, star (z k) * (∏ j ∈ Finset.univ.erase k, (z k - z j)) * (w k * star (w k)) = 0 := by
  have hzne : ∀ k, z k ≠ 0 := by
    intro k h; have := hz k; rw [h] at this; simp at this
  have h1' : w 0 + w 1 + w 2 + w 3 = 0 := by
    simpa [Fin.sum_univ_four] using h1
  have h2' : star (z 0) * w 0 + star (z 1) * w 1 + star (z 2) * w 2 + star (z 3) * w 3 = 0 := by
    simpa [Fin.sum_univ_four] using h2
  have hc1 : star (w 0) + star (w 1) + star (w 2) + star (w 3) = 0 := by
    have := congrArg star h1'
    simpa only [star_add, star_zero] using this
  have hc2 : z 0 * star (w 0) + z 1 * star (w 1) + z 2 * star (w 2) + z 3 * star (w 3) = 0 := by
    have := congrArg star h2'
    simp only [star_add, star_mul, star_star, star_zero] at this
    linear_combination this
  have e0 : w 0 = -(w 1 + w 2 + w 3) := by linear_combination h1'
  have f0 : star (w 0) = -(star (w 1) + star (w 2) + star (w 3)) := by linear_combination hc1
  have e1 : star (z 0) * w 0 = -(star (z 1) * w 1 + star (z 2) * w 2 + star (z 3) * w 3) := by
    linear_combination h2'
  have f1 : z 0 * star (w 0) = -(z 1 * star (w 1) + z 2 * star (w 2) + z 3 * star (w 3)) := by
    linear_combination hc2
  have hprod : ∀ k : Fin 4, (∏ j ∈ Finset.univ.erase k, (z k - z j)) =
      ∏ j : Fin 4, (if j = k then 1 else z k - z j) := by
    intro k
    rw [← Finset.mul_prod_erase Finset.univ (fun j => if j = k then 1 else z k - z j) (Finset.mem_univ k)]
    simp only [ite_true, one_mul]
    apply Finset.prod_congr rfl
    intro j hj
    have : j ≠ k := Finset.ne_of_mem_erase hj
    simp [this]
  simp_rw [hprod]
  simp only [Fin.sum_univ_four, Fin.prod_univ_four]
  norm_num [Fin.ext_iff]
  simp only [Complex.star_def] at *
  linear_combination
    ((z 0 - z 2) * (z 1 - z 2) * (starRingEnd ℂ) (w 2) + (z 0 - z 3) * (z 1 - z 3) * (starRingEnd ℂ) (w 3)) * h1'
      - (z 3 * (z 0 - z 2) * (z 1 - z 2) * (starRingEnd ℂ) (w 2) + z 2 * (z 0 - z 3) * (z 1 - z 3) * (starRingEnd ℂ) (w 3)) * h2'
      - ((starRingEnd ℂ) (z 0) * z 1 * (z 0 - z 2) * (z 0 - z 3) * w 0 + (starRingEnd ℂ) (z 1) * z 0 * (z 1 - z 2) * (z 1 - z 3) * w 1) * hc1
      + ((starRingEnd ℂ) (z 0) * (z 0 - z 2) * (z 0 - z 3) * w 0 + (starRingEnd ℂ) (z 1) * (z 1 - z 2) * (z 1 - z 3) * w 1) * hc2
    + (w 0 * ((z 0 - z 2) * (z 1 - z 2) * (starRingEnd ℂ) (w 2) + (z 0 - z 3) * (z 1 - z 3) * (starRingEnd ℂ) (w 3))) * hz 0
    + (w 1 * ((z 0 - z 2) * (z 1 - z 2) * (starRingEnd ℂ) (w 2) + (z 0 - z 3) * (z 1 - z 3) * (starRingEnd ℂ) (w 3))) * hz 1
    + (w 2 * ((z 0 - z 2) * (z 1 - z 2) * (starRingEnd ℂ) (w 2) + (z 0 - z 3) * (z 1 - z 3) * (starRingEnd ℂ) (w 3))) * hz 2
    + (w 3 * ((z 0 - z 2) * (z 1 - z 2) * (starRingEnd ℂ) (w 2) + (z 0 - z 3) * (z 1 - z 3) * (starRingEnd ℂ) (w 3))) * hz 3

lemma eigen_orth_kernel (A : Matrix (Fin 4) (Fin 4) ℂ) (hA : A.IsHermitian) (m : Fin 4)
    (u : Fin 4 → ℂ) (hu : A *ᵥ u = 0) (hm : hA.eigenvalues m ≠ 0) :
    ∑ k, spV A hA m k * star (u k) = 0 := by
  set x := spV A hA m
  have hx : A *ᵥ x = ((hA.eigenvalues m : ℝ) : ℂ) • x := hA.mulVec_eigenvectorBasis m
  have h0 : star x ⬝ᵥ (A *ᵥ u) = 0 := by rw [hu]; simp
  rw [herm_dotProduct_mulVec A hA, hx] at h0
  simp only [star_smul, smul_dotProduct, smul_eq_mul] at h0
  have hc : (starRingEnd ℂ) ↑(hA.eigenvalues m) = ↑(hA.eigenvalues m) := Complex.conj_ofReal _
  rw [Complex.star_def, hc] at h0
  have h1 : ((hA.eigenvalues m : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hm
  have h2 : star x ⬝ᵥ u = 0 := (mul_eq_zero.mp h0).resolve_left h1
  have h3 := congrArg star h2
  rw [star_dotProduct, star_star, star_zero] at h3
  simp only [dotProduct, Pi.star_apply] at h3
  rw [← h3]
  apply Finset.sum_congr rfl
  intro k _
  ring

lemma psd_minor2 (A : Matrix (Fin 4) (Fin 4) ℂ) (hA : A.PosSemidef) (i j : Fin 4) (_hij : i ≠ j) :
    Complex.normSq (A i j) ≤ (A i i).re * (A j j).re := by
  have hsub : (A.submatrix ![i, j] ![i, j]).PosSemidef := hA.submatrix _
  have hdet := hsub.det_nonneg
  rw [Matrix.det_fin_two] at hdet
  simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hdet
  have hherm : A j i = star (A i j) := by
    have := congrFun (congrFun hA.1.eq j) i
    rw [Matrix.conjTranspose_apply] at this
    exact this.symm
  rw [hherm] at hdet
  have hre := (Complex.le_def.mp hdet).1
  have hi := diag_real_of_psd A hA i
  have hj := diag_real_of_psd A hA j
  simp only [Complex.sub_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.zero_re] at hre
  rw [Complex.normSq_apply]
  nlinarith [hre]

lemma sum_identity (z : Fin 4 → ℂ) (hz : ∀ k, star (z k) * z k = 1)
    (M' : Matrix (Fin 4) (Fin 4) ℂ) (hM' : M'.PosSemidef)
    (hMd : ∀ k, M' k k = ((pp k : ℝ) : ℂ))
    (hk0 : M' *ᵥ (fun k => (rt k : ℂ)) = 0)
    (hk1 : M' *ᵥ (fun k => z k * (rt k : ℂ)) = 0) :
    ∑ k : Fin 4, ((pp k : ℝ) : ℂ) ^ 2 * star (z k) *
      (∏ j ∈ Finset.univ.erase k, (z k - z j)) = 0 := by
  set H := hM'.1 with hH
  have hrt : ∀ k, star ((rt k : ℂ)) = (rt k : ℂ) := fun k => by
    rw [Complex.star_def, Complex.conj_ofReal]
  -- diagonal expansion
  have hdiag : ∀ k, M' k k = ∑ m, ((H.eigenvalues m : ℝ) : ℂ) * (spV M' H m k * star (spV M' H m k)) := by
    intro k
    conv_lhs => rw [spectral_expand M' H]
    simp only [Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, smul_eq_mul]
  -- per eigenvector identity
  have hterm : ∀ m, ((H.eigenvalues m : ℝ) : ℂ) *
      (∑ k : Fin 4, star (z k) * (∏ j ∈ Finset.univ.erase k, (z k - z j)) *
        (((rt k : ℂ) * spV M' H m k) * star ((rt k : ℂ) * spV M' H m k))) = 0 := by
    intro m
    by_cases hm : H.eigenvalues m = 0
    · simp [hm]
    · rw [master_identity z (fun k => (rt k : ℂ) * spV M' H m k) hz]
      · ring
      · have h := eigen_orth_kernel M' H m (fun k => (rt k : ℂ)) hk0 hm
        rw [← h]
        apply Finset.sum_congr rfl
        intro k _
        rw [hrt]
        ring
      · have h := eigen_orth_kernel M' H m (fun k => z k * (rt k : ℂ)) hk1 hm
        rw [← h]
        apply Finset.sum_congr rfl
        intro k _
        rw [star_mul, hrt]
        ring
  have hsum : ∑ m, ((H.eigenvalues m : ℝ) : ℂ) *
      (∑ k : Fin 4, star (z k) * (∏ j ∈ Finset.univ.erase k, (z k - z j)) *
        (((rt k : ℂ) * spV M' H m k) * star ((rt k : ℂ) * spV M' H m k))) = 0 := by
    exact Finset.sum_eq_zero (fun m _ => hterm m)
  rw [← hsum]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  have hpp : ((pp k : ℝ) : ℂ) = (rt k : ℂ) * (rt k : ℂ) := by
    rw [← sq_mul_self]; push_cast; ring
  have hd := hdiag k
  rw [hMd k] at hd
  have key : ∑ m, ((H.eigenvalues m : ℝ) : ℂ) *
      (star (z k) * (∏ j ∈ Finset.univ.erase k, (z k - z j)) *
        (((rt k : ℂ) * spV M' H m k) * star ((rt k : ℂ) * spV M' H m k))) =
      (star (z k) * (∏ j ∈ Finset.univ.erase k, (z k - z j)) * ((rt k : ℂ) * star (rt k : ℂ))) *
        ∑ m, ((H.eigenvalues m : ℝ) : ℂ) * (spV M' H m k * star (spV M' H m k)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    rw [star_mul, hrt]
    ring
  rw [key, ← hd]
  rw [hrt, hpp]
  ring

lemma z3_eq_one (z : Fin 4 → ℂ) (hz : ∀ k, star (z k) * z k = 1) (hz0 : z 0 = 1)
    (hsum : ∑ k, ((pp k : ℝ) : ℂ) * z k = 0)
    (hS : ∑ k : Fin 4, ((pp k : ℝ) : ℂ) ^ 2 * star (z k) *
      (∏ j ∈ Finset.univ.erase k, (z k - z j)) = 0) : z 3 = 1 := by
  obtain ⟨hp0, hp1, hp2, hp3⟩ := pp_val
  have hprod : ∀ k : Fin 4, (∏ j ∈ Finset.univ.erase k, (z k - z j)) =
      ∏ j : Fin 4, (if j = k then 1 else z k - z j) := by
    intro k
    rw [← Finset.mul_prod_erase Finset.univ (fun j => if j = k then 1 else z k - z j) (Finset.mem_univ k)]
    simp only [ite_true, one_mul]
    apply Finset.prod_congr rfl
    intro j hj
    have : j ≠ k := Finset.ne_of_mem_erase hj
    simp [this]
  simp_rw [hprod] at hS
  simp only [Fin.sum_univ_four, Fin.prod_univ_four] at hS hsum
  norm_num [Fin.ext_iff] at hS hsum
  rw [hz0] at hS hsum
  simp only [hp0, hp1, hp2, hp3] at hS hsum
  push_cast at hS hsum
  have hsum25 : (8 : ℂ) + 7 * z 1 + 7 * z 2 + 3 * z 3 = 0 := by linear_combination (25 : ℂ) * hsum
  have hconj : (8 : ℂ) + 7 * star (z 1) + 7 * star (z 2) + 3 * star (z 3) = 0 := by
    have := congrArg star hsum25
    simp only [star_add, star_mul, star_zero] at this
    simp only [Complex.star_def, map_ofNat] at this ⊢
    linear_combination this
  have hS625 : (64 : ℂ) * ((1 - z 1) * (1 - z 2) * (1 - z 3)) +
      49 * star (z 1) * ((z 1 - 1) * (z 1 - z 2) * (z 1 - z 3)) +
      49 * star (z 2) * ((z 2 - 1) * (z 2 - z 1) * (z 2 - z 3)) +
      9 * star (z 3) * ((z 3 - 1) * (z 3 - z 1) * (z 3 - z 2)) = 0 := by
    norm_num at hS
    have hmul := congrArg (fun x => (625 : ℂ) * x) hS
    simp only [mul_zero] at hmul
    ring_nf at hmul
    simp only [Complex.star_def] at hmul ⊢
    linear_combination hmul
  have hT : (z 3 - 1) * (2 * z 3 + 3) * (3 * z 3 + 2) = 0 := by
    linear_combination
      (-7 * z 3 * (3 * star (z 3) + 8) / 500) * hS625 / 1
      + (z 3 * (147 * star (z 1) * star (z 3) * z 1 ^ 2 - 294 * star (z 1) * star (z 3) * z 1 * z 2 - 210 * star (z 1) * star (z 3) * z 1 * z 3 - 315 * star (z 1) * star (z 3) * z 1 + 63 * star (z 1) * star (z 3) * z 2 * z 3 - 63 * star (z 1) * star (z 3) * z 2 - 147 * star (z 1) * star (z 3) * z 3 + 392 * star (z 1) * z 1 ^ 2 - 784 * star (z 1) * z 1 * z 2 - 560 * star (z 1) * z 1 * z 3 - 840 * star (z 1) * z 1 - 448 * star (z 1) * z 2 * z 3 - 924 * star (z 1) * z 2 - 392 * star (z 1) * z 3 - 147 * star (z 2) * star (z 3) * z 2 ^ 2 + 147 * star (z 2) * star (z 3) * z 2 * z 3 + 147 * star (z 2) * star (z 3) * z 2 - 147 * star (z 2) * star (z 3) * z 3 - 392 * star (z 2) * z 2 ^ 2 + 392 * star (z 2) * z 2 * z 3 + 392 * star (z 2) * z 2 - 392 * star (z 2) * z 3 + 27 * star (z 3) ^ 2 * z 2 * z 3 - 27 * star (z 3) ^ 2 * z 2 - 27 * star (z 3) ^ 2 * z 3 ^ 2 + 27 * star (z 3) ^ 2 * z 3 - 120 * star (z 3) * z 2 * z 3 + 120 * star (z 3) * z 2 - 72 * star (z 3) * z 3 ^ 2 + 264 * star (z 3) * z 3 - 192 * star (z 3) - 512 * z 2 * z 3 + 512 * z 2 + 512 * z 3 - 512) / 500) * hsum25
      + (-z 3 * (63 * star (z 3) * z 2 ^ 2 * z 3 - 63 * star (z 3) * z 2 ^ 2 + 27 * star (z 3) * z 2 * z 3 ^ 2 + 45 * star (z 3) * z 2 * z 3 - 72 * star (z 3) * z 2 - 63 * star (z 3) * z 3 ^ 2 - 168 * star (z 3) * z 3 - 448 * z 2 ^ 2 * z 3 - 924 * z 2 ^ 2 - 192 * z 2 * z 3 ^ 2 - 908 * z 2 * z 3 - 1056 * z 2 - 168 * z 3 ^ 2 - 448 * z 3) / 500) * hconj
      + (7 * z 3 * (294 * star (z 3) * z 2 ^ 2 + 420 * star (z 3) * z 2 * z 3 + 861 * star (z 3) * z 2 + 90 * star (z 3) * z 3 ^ 2 + 669 * star (z 3) * z 3 + 360 * star (z 3) + 784 * z 2 ^ 2 + 1736 * z 2 * z 3 + 3052 * z 2 + 240 * z 3 ^ 2 + 1784 * z 3 + 960) / 500) * hz 1
      + (7 * z 3 * (294 * star (z 3) * z 2 ^ 2 - 168 * star (z 3) * z 2 * z 3 - 189 * star (z 3) * z 2 - 36 * star (z 3) * z 3 ^ 2 + 108 * star (z 3) * z 3 - 240 * star (z 3) + 784 * z 2 ^ 2 - 1064 * z 2 * z 3 - 1260 * z 2 - 360 * z 3 ^ 2 - 740 * z 3 - 1504) / 500) * hz 2
      + (3 * (90 * star (z 3) * z 3 ^ 3 - 81 * star (z 3) * z 3 ^ 2 - 240 * star (z 3) * z 3 + 240 * z 3 ^ 3 - 360 * z 3 ^ 2 - 124 * z 3 + 1000) / 500) * hz 3
  rcases mul_eq_zero.mp hT with h | h
  · rcases mul_eq_zero.mp h with h | h
    · exact sub_eq_zero.mp h
    · exfalso
      have h2 : (2 : ℂ) * z 3 = -3 := by linear_combination h
      have hn := congrArg norm h2
      rw [norm_mul, norm_neg] at hn
      have hz1 : ‖z 3‖ = 1 := by
        have := hz 3
        rw [conj_mul_self_norm] at this
        have : ‖z 3‖ ^ 2 = 1 := by exact_mod_cast this
        nlinarith [norm_nonneg (z 3)]
      rw [hz1] at hn
      norm_num at hn
  · exfalso
    have h2 : (3 : ℂ) * z 3 = -2 := by linear_combination h
    have hn := congrArg norm h2
    rw [norm_mul, norm_neg] at hn
    have hz1 : ‖z 3‖ = 1 := by
      have := hz 3
      rw [conj_mul_self_norm] at this
      have : ‖z 3‖ ^ 2 = 1 := by exact_mod_cast this
      nlinarith [norm_nonneg (z 3)]
    rw [hz1] at hn
    norm_num at hn

lemma row_eq (M : Matrix (Fin 4) (Fin 4) ℂ) (v : Fin 4 → ℂ) (h : M *ᵥ v = 0) (i : Fin 4) :
    M i 0 * v 0 + M i 1 * v 1 + M i 2 * v 2 + M i 3 * v 3 = 0 := by
  have := congrFun h i
  simpa [mulVec, dotProduct, Fin.sum_univ_four] using this

lemma final_contradiction (z : Fin 4 → ℂ) (hz : ∀ k, star (z k) * z k = 1) (hz0 : z 0 = 1)
    (hz3 : z 3 = 1) (hsum : ∑ k, ((pp k : ℝ) : ℂ) * z k = 0)
    (M' : Matrix (Fin 4) (Fin 4) ℂ) (hM' : M'.PosSemidef)
    (hMd : ∀ k, M' k k = ((pp k : ℝ) : ℂ))
    (hk0 : M' *ᵥ (fun k => (rt k : ℂ)) = 0)
    (hk1 : M' *ᵥ (fun k => z k * (rt k : ℂ)) = 0) : False := by
  obtain ⟨hp0, hp1, hp2, hp3⟩ := pp_val
  have hrt : ∀ k, ((rt k : ℝ) : ℂ) ≠ 0 := fun k => by exact_mod_cast (sq_pos k).ne'
  have hrt12 : rt 1 = rt 2 := by
    simp only [rt, hp1, hp2]
  have hsq : ∀ k, ((rt k : ℝ) : ℂ) * ((rt k : ℝ) : ℂ) = ((pp k : ℝ) : ℂ) := by
    intro k; rw [← sq_mul_self]; push_cast; ring
  -- sum relation
  have hsum25 : (8 : ℂ) + 7 * z 1 + 7 * z 2 + 3 * z 3 = 0 := by
    simp only [Fin.sum_univ_four, hp0, hp1, hp2, hp3, hz0] at hsum
    push_cast at hsum
    linear_combination (25 : ℂ) * hsum
  rw [hz3] at hsum25
  have hsig : z 1 + z 2 = -11 / 7 := by linear_combination hsum25 / 7
  -- z2 = star z1
  have hz2 : z 2 = star (z 1) := by
    have hc := congrArg star hsig
    simp only [star_add, star_div₀, star_neg] at hc
    norm_num at hc
    -- hc : star z1 + star z2 = -11/7
    have hs1 : star (z 1) * z 1 = 1 := hz 1
    have hs2 : star (z 2) * z 2 = 1 := hz 2
    have hz1ne : z 1 ≠ 0 := by intro h; rw [h] at hs1; simp at hs1
    have hz2ne : z 2 ≠ 0 := by intro h; rw [h] at hs2; simp at hs2
    -- star z1 + star z2 = (z1 + z2) * star z1 * star z2
    have key : (z 1 + z 2) * (star (z 1) * star (z 2)) = star (z 1) + star (z 2) := by
      simp only [Complex.star_def] at hs1 hs2 ⊢
      linear_combination (starRingEnd ℂ (z 2)) * hs1 + (starRingEnd ℂ (z 1)) * hs2
    rw [hsig] at key
    have hc' : star (z 1) + star (z 2) = -11 / 7 := by
      simp only [Complex.star_def] at hc ⊢
      linear_combination hc
    rw [hc'] at key
    have hprod : star (z 1) * star (z 2) = 1 := by
      have h11 : (-11 / 7 : ℂ) ≠ 0 := by norm_num
      have : (-11 / 7 : ℂ) * (star (z 1) * star (z 2) - 1) = 0 := by linear_combination key
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h h11
      · linear_combination h
    have : star (z 2) = z 1 := by
      simp only [Complex.star_def] at hs1 hprod ⊢
      linear_combination (- starRingEnd ℂ (z 2)) * hs1 + z 1 * hprod
    have := congrArg star this
    simpa using this
  -- nonzero denominators
  have hnorm : ∀ k, ‖z k‖ = 1 := by
    intro k
    have := hz k
    rw [conj_mul_self_norm] at this
    have : ‖z k‖ ^ 2 = 1 := by exact_mod_cast this
    nlinarith [norm_nonneg (z k)]
  have hz2ne1 : z 2 ≠ 1 := by
    intro h
    have h1 : z 1 = -18 / 7 := by rw [h] at hsig; linear_combination hsig
    have := hnorm 1
    rw [h1] at this
    norm_num [Complex.norm_div] at this
  have hz1ne1 : z 1 ≠ 1 := by
    intro h
    have h1 : z 2 = -18 / 7 := by rw [h] at hsig; linear_combination hsig
    have := hnorm 2
    rw [h1] at this
    norm_num [Complex.norm_div] at this
  have hd2 : (1 - z 2) ≠ 0 := sub_ne_zero.mpr (Ne.symm hz2ne1)
  have hd1 : (1 - z 1) ≠ 0 := sub_ne_zero.mpr (Ne.symm hz1ne1)
  have hrel : ∀ i, M' i 2 = -((1 - z 1) / (1 - z 2)) * M' i 1 := by
    intro i
    have e0 := row_eq M' (fun k => (rt k : ℂ)) hk0 i
    have e1 := row_eq M' (fun k => z k * (rt k : ℂ)) hk1 i
    simp only [hz0, hz3, one_mul] at e1
    have hq : ((rt 1 : ℝ) : ℂ) = ((rt 2 : ℝ) : ℂ) := by rw [hrt12]
    have hdiff : ((rt 1 : ℝ) : ℂ) * ((1 - z 1) * M' i 1 + (1 - z 2) * M' i 2) = 0 := by
      rw [← hq] at e0 e1
      linear_combination e0 - e1
    have hdiff2 : (1 - z 1) * M' i 1 + (1 - z 2) * M' i 2 = 0 :=
      (mul_eq_zero.mp hdiff).resolve_left (hrt 1)
    field_simp
    linear_combination hdiff2
  have hre1 : z 1 + star (z 1) = -11 / 7 := by rw [← hz2]; exact hsig
  have hnormsq : ∀ w : ℂ, ((‖w‖ : ℝ) : ℂ) ^ 2 = w * star w := by
    intro w
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; ring
  -- |1 - z1|^2 = 25/7
  have habs1 : ‖(1 : ℂ) - z 1‖ ^ 2 = 25 / 7 := by
    have h := hnormsq (1 - z 1)
    have hs1 := hz 1
    have key : ((‖(1 : ℂ) - z 1‖ ^ 2 : ℝ) : ℂ) = 25 / 7 := by
      rw [show ((‖(1 : ℂ) - z 1‖ ^ 2 : ℝ) : ℂ) = ((‖(1 : ℂ) - z 1‖ : ℝ) : ℂ) ^ 2 by push_cast; ring]
      rw [h]
      simp only [star_sub, star_one]
      linear_combination hs1 - hre1
    have key2 : ((‖(1 : ℂ) - z 1‖ ^ 2 : ℝ) : ℂ) = ((25 / 7 : ℝ) : ℂ) := by rw [key]; push_cast; ring
    exact_mod_cast key2
  have habsd : ‖z 1 - z 2‖ ^ 2 = 75 / 49 := by
    have h := hnormsq (z 1 - z 2)
    have hs1 := hz 1
    have hs2 := hz 2
    have key : ((‖z 1 - z 2‖ ^ 2 : ℝ) : ℂ) = 75 / 49 := by
      rw [show ((‖z 1 - z 2‖ ^ 2 : ℝ) : ℂ) = ((‖z 1 - z 2‖ : ℝ) : ℂ) ^ 2 by push_cast; ring]
      rw [h]
      simp only [star_sub]
      have hst2 : star (z 2) = z 1 := by rw [hz2, star_star]
      simp only [Complex.star_def] at hst2 hs1 hs2 ⊢
      have hz2' : (starRingEnd ℂ) (z 1) = z 2 := hz2.symm
      have hp : z 1 * z 2 = 1 := by rw [hz2]; simp only [Complex.star_def] at hs1 ⊢; linear_combination hs1
      linear_combination hs1 + hs2 - (z 1 + z 2 + (-11/7)) * hsig + 2 * hp - z 1 * hst2 - z 2 * hz2'
    have key2 : ((‖z 1 - z 2‖ ^ 2 : ℝ) : ℂ) = ((75 / 49 : ℝ) : ℂ) := by rw [key]; push_cast; ring
    exact_mod_cast key2
  -- sqrt values
  have hq0 : ((rt 0 : ℝ) : ℂ) = 2 * (Real.sqrt 2 : ℂ) / 5 := by
    have : rt 0 = 2 * Real.sqrt 2 / 5 := by
      rw [rt, hp0, show (8/25 : ℝ) = (2 * Real.sqrt 2 / 5) ^ 2 by rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num]
      rw [Real.sqrt_sq (by positivity)]
    rw [this]; push_cast; ring
  have hq1 : ((rt 1 : ℝ) : ℂ) = (Real.sqrt 7 : ℂ) / 5 := by
    have : rt 1 = Real.sqrt 7 / 5 := by
      rw [rt, hp1, show (7/25 : ℝ) = (Real.sqrt 7 / 5) ^ 2 by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num]
      rw [Real.sqrt_sq (by positivity)]
    rw [this]; push_cast; ring
  have hq3 : ((rt 3 : ℝ) : ℂ) = (Real.sqrt 3 : ℂ) / 5 := by
    have : rt 3 = Real.sqrt 3 / 5 := by
      rw [rt, hp3, show (3/25 : ℝ) = (Real.sqrt 3 / 5) ^ 2 by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num]
      rw [Real.sqrt_sq (by positivity)]
    rw [this]; push_cast; ring
  have hrow0 := row_eq M' (fun k => (rt k : ℂ)) hk0 0
  simp only [hrt12] at hrow0
  rw [hMd 0] at hrow0
  have hM02 := hrel 0
  rw [hM02, ← hrt12] at hrow0
  -- hrow0 : M00 q0 + M01 q1 + (-γ M01) q1 + M03 q3 = 0
  have hγ : (1 : ℂ) - (1 - z 1) / (1 - z 2) = (z 1 - z 2) / (1 - z 2) := by
    field_simp
    ring
  have hdelta : ((rt 0 : ℝ) : ℂ) * ((pp 0 : ℝ) : ℂ) / ((rt 3 : ℝ) : ℂ) = 16 * (Real.sqrt 6 : ℂ) / 75 := by
    rw [hq0, hq3, hp0]
    have h6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
      rw [← Real.sqrt_mul (by norm_num)]
      norm_num
    have h3 : (Real.sqrt 3 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 3)).ne'
    rw [h6]
    push_cast
    field_simp
    have s3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
      norm_cast
      exact Real.sq_sqrt (by norm_num)
    linear_combination (-400 : ℂ) * s3
  have hM03 : ((rt 3 : ℝ) : ℂ) * (M' 0 3 + 16 * (Real.sqrt 6 : ℂ) / 75) =
      - ((rt 1 : ℝ) : ℂ) * ((z 1 - z 2) / (1 - z 2)) * M' 0 1 := by
    rw [← hdelta]
    have hq3ne := hrt 3
    have hq3ne := hrt 3
    have e : ((rt 3 : ℝ) : ℂ) * (M' 0 3 + ((rt 0 : ℝ) : ℂ) * ((pp 0 : ℝ) : ℂ) / ((rt 3 : ℝ) : ℂ))
        = - ((rt 1 : ℝ) : ℂ) * (1 - (1 - z 1) / (1 - z 2)) * M' 0 1 := by
      rw [mul_add, mul_div_cancel₀ _ hq3ne]
      have hdiv : (1 - z 1) / (1 - z 2) * (1 - z 2) = 1 - z 1 := div_mul_cancel₀ _ hd2
      apply mul_right_cancel₀ hd2
      simp only [div_eq_mul_inv]
      linear_combination (1 - z 2) * hrow0
    rw [e, hγ]
  have hnormeq : ‖M' 0 1‖ = ‖M' 0 3 + 16 * (Real.sqrt 6 : ℂ) / 75‖ := by
    have hn := congrArg norm hM03
    rw [norm_mul, norm_mul, norm_mul, norm_neg] at hn
    -- ‖rt3‖ * ‖M03+δ‖ = ‖rt1‖ * ‖(z1-z2)/(1-z2)‖ * ‖M01‖
    have hratio : ‖(z 1 - z 2) / (1 - z 2)‖ ^ 2 = 3 / 7 := by
      rw [norm_div, div_pow, habsd]
      have : ‖(1 : ℂ) - z 2‖ = ‖(1 : ℂ) - z 1‖ := by
        rw [hz2]
        have : (1 : ℂ) - star (z 1) = star ((1 : ℂ) - z 1) := by simp
        rw [this, norm_star]
      rw [this, habs1]
      norm_num
    have hrtnorm : ∀ k, ‖((rt k : ℝ) : ℂ)‖ = rt k := by
      intro k; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sq_pos k)]
    rw [hrtnorm, hrtnorm] at hn
    have hr1 : rt 1 ^ 2 = 7 / 25 := by rw [rt, Real.sq_sqrt (pp_pos 1).le, hp1]
    have hr3 : rt 3 ^ 2 = 3 / 25 := by rw [rt, Real.sq_sqrt (pp_pos 3).le, hp3]
    have hsqeq : (rt 3 * ‖M' 0 3 + 16 * (Real.sqrt 6 : ℂ) / 75‖) ^ 2 =
        (rt 1 * ‖(z 1 - z 2) / (1 - z 2)‖ * ‖M' 0 1‖) ^ 2 := by rw [hn]
    have hratio' : ‖(z 1 - z 2) / (1 - z 2)‖ ^ 2 = 3 / 7 := hratio
    have : ‖M' 0 3 + 16 * (Real.sqrt 6 : ℂ) / 75‖ ^ 2 = ‖M' 0 1‖ ^ 2 := by
      have hpos : rt 3 ^ 2 ≠ 0 := pow_ne_zero _ (sq_pos 3).ne'
      apply mul_left_cancel₀ hpos
      calc rt 3 ^ 2 * ‖M' 0 3 + 16 * (Real.sqrt 6 : ℂ) / 75‖ ^ 2
          = (rt 3 * ‖M' 0 3 + 16 * (Real.sqrt 6 : ℂ) / 75‖) ^ 2 := by ring
        _ = (rt 1 * ‖(z 1 - z 2) / (1 - z 2)‖ * ‖M' 0 1‖) ^ 2 := hsqeq
        _ = rt 1 ^ 2 * ‖(z 1 - z 2) / (1 - z 2)‖ ^ 2 * ‖M' 0 1‖ ^ 2 := by ring
        _ = rt 3 ^ 2 * ‖M' 0 1‖ ^ 2 := by rw [hr1, hratio', hr3]; ring
    have := congrArg Real.sqrt this
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at this
    exact this.symm
  have hherm : ∀ i j, M' j i = star (M' i j) := by
    intro i j
    have := congrFun (congrFun hM'.1.eq j) i
    rw [Matrix.conjTranspose_apply] at this
    exact this.symm
  have er0 := row_eq M' (fun k => (rt k : ℂ)) hk0 0
  have er1 := row_eq M' (fun k => (rt k : ℂ)) hk0 1
  have er2 := row_eq M' (fun k => (rt k : ℂ)) hk0 2
  have er3 := row_eq M' (fun k => (rt k : ℂ)) hk0 3
  have fr0 := row_eq M' (fun k => z k * (rt k : ℂ)) hk1 0
  have fr1 := row_eq M' (fun k => z k * (rt k : ℂ)) hk1 1
  have fr2 := row_eq M' (fun k => z k * (rt k : ℂ)) hk1 2
  have fr3 := row_eq M' (fun k => z k * (rt k : ℂ)) hk1 3
  have cer1 := congrArg star er1
  simp only [star_add, star_mul, star_zero] at cer1
  simp only [hz0, hz3, ← hrt12, hq0, hq1, hq3] at er0 er1 er2 er3 fr0 fr1 fr2 fr3 cer1
  simp only [Complex.star_def, Complex.conj_ofReal, map_div₀, map_mul, map_ofNat, Complex.conj_ofReal] at cer1
  simp only [hMd] at er0 er1 er2 er3 fr0 fr1 fr2 fr3 cer1
  simp only [hp0, hp1, hp2, hp3] at er0 er1 er2 er3 fr0 fr1 fr2 fr3 cer1
  have hh : ∀ i j, (starRingEnd ℂ) (M' i j) = M' j i := by
    intro i j; rw [← Complex.star_def]; exact (hherm i j).symm
  simp only [hh, Complex.conj_ofReal] at cer1
  have s2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by norm_cast; exact Real.sq_sqrt (by norm_num)
  have s3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by norm_cast; exact Real.sq_sqrt (by norm_num)
  have s7 : (Real.sqrt 7 : ℂ) ^ 2 = 7 := by norm_cast; exact Real.sq_sqrt (by norm_num)
  have p14 : (Real.sqrt 14 : ℂ) = (Real.sqrt 2 : ℂ) * (Real.sqrt 7 : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by norm_num)]; norm_num
  have p6 : (Real.sqrt 6 : ℂ) = (Real.sqrt 2 : ℂ) * (Real.sqrt 3 : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by norm_num)]; norm_num
  have p42 : (Real.sqrt 42 : ℂ) = (Real.sqrt 6 : ℂ) * (Real.sqrt 7 : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by norm_num)]; norm_num
  push_cast at er0 er1 er2 er3 fr0 fr1 fr2 fr3 cer1
  have hsum03 : M' 0 3 + M' 3 0 = -13 * (Real.sqrt 6 : ℂ) / 75 := by
    have hsuff : M' 0 3 + M' 3 0 + 13 * (Real.sqrt 6 : ℂ) / 75 = 0 := by
      have hcomb : (5 * (Real.sqrt 3 : ℂ) / 6 + Complex.I / 2) *
          (↑(8 / 25) * (2 * ↑√2 / 5) + M' 0 1 * (↑√7 / 5) + M' 0 2 * (↑√7 / 5) + M' 0 3 * (↑√3 / 5))
        + (Complex.I * (Real.sqrt 14 : ℂ) / 4) *
          (M' 2 0 * (2 * ↑√2 / 5) + M' 2 1 * (↑√7 / 5) + ↑(7 / 25) * (↑√7 / 5) + M' 2 3 * (↑√3 / 5))
        + (5 * (Real.sqrt 2 : ℂ) / 8 + Complex.I * (Real.sqrt 6 : ℂ) / 8) *
          (M' 3 0 * (2 * ↑√2 / 5) + M' 3 1 * (↑√7 / 5) + M' 3 2 * (↑√7 / 5) + ↑(3 / 25) * (↑√3 / 5))
        + (5 * (Real.sqrt 3 : ℂ) / 6 - Complex.I / 2) *
          (↑(8 / 25) * (1 * (2 * ↑√2 / 5)) + M' 0 1 * (z 1 * (↑√7 / 5)) + M' 0 2 * (z 2 * (↑√7 / 5)) + M' 0 3 * (1 * (↑√3 / 5)))
        + (-Complex.I * (Real.sqrt 14 : ℂ) / 4) *
          (M' 2 0 * (1 * (2 * ↑√2 / 5)) + M' 2 1 * (z 1 * (↑√7 / 5)) + ↑(7 / 25) * (z 2 * (↑√7 / 5)) + M' 2 3 * (1 * (↑√3 / 5)))
        + (5 * (Real.sqrt 2 : ℂ) / 8 - Complex.I * (Real.sqrt 6 : ℂ) / 8) *
          (M' 3 0 * (1 * (2 * ↑√2 / 5)) + M' 3 1 * (z 1 * (↑√7 / 5)) + M' 3 2 * (z 2 * (↑√7 / 5)) + ↑(3 / 25) * (1 * (↑√3 / 5)))
        + (-5 * (Real.sqrt 42 : ℂ) / 56 - Complex.I * 25 * (Real.sqrt 14 : ℂ) / 56) *
          (2 * ↑√2 / 5 * M' 0 1 + ↑√7 / 5 * ↑(7 / 25) + ↑√7 / 5 * M' 2 1 + ↑√3 / 5 * M' 3 1) = 0 := by
        rw [er0, er2, er3, fr0, fr2, fr3, cer1]
        ring
      have hp : z 1 * z 2 = 1 := by rw [hz2]; have := hz 1; rw [mul_comm] at this; exact this
      have h21b : M' 2 1 = -((1 - z 2)/(1 - z 1)) * ((7/25 : ℝ) : ℂ) := by
        rw [hherm 1 2, hrel 1, hMd 1, hp1]
        have hd : star (((7/25 : ℝ) : ℂ)) = ((7/25 : ℝ) : ℂ) := by simp
        have hz2s : star (z 2) = z 1 := by rw [hz2, star_star]
        simp only [star_mul, star_neg, star_div₀, star_sub, star_one, ← hz2, hd, hz2s]
        ring
      have hprod : (1 - z 1) * (1 - z 2) = 25 / 7 := by linear_combination hp - hsig
      rw [hrel 0, hrel 3, h21b] at hcomb
      have hR : (2 * ↑√2 / 5 * M' 0 1 + ↑√7 / 5 * ↑(7 / 25) +
          ↑√7 / 5 * (-((1 - z 2)/(1 - z 1)) * ((7/25 : ℝ) : ℂ)) + ↑√3 / 5 * M' 3 1) * (1 - z 1) = 0 := by
        rw [← h21b, cer1]; ring
      have hQ : (2688000 * (z 1 - 1) * (z 2 - 1) : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hz1ne1)) (sub_ne_zero.mpr hz2ne1)
      have key : M' 0 3 + M' 3 0 + 13 * (Real.sqrt 6 : ℂ) / 75 = 0 := by
        have hE : ((5 * (Real.sqrt 3 : ℂ) / 6 + Complex.I / 2) *
              (8 / 25 * (2 * ↑√2 / 5) + M' 0 1 * (↑√7 / 5) + -((1 - z 1) / (1 - z 2)) * M' 0 1 * (↑√7 / 5) +
                M' 0 3 * (↑√3 / 5)) +
            Complex.I * ↑√14 / 4 *
              (M' 2 0 * (2 * ↑√2 / 5) + -((1 - z 2) / (1 - z 1)) * ((7/25 : ℝ) : ℂ) * (↑√7 / 5) + 7 / 25 * (↑√7 / 5) +
                M' 2 3 * (↑√3 / 5)) +
          (5 * ↑√2 / 8 + Complex.I * ↑√6 / 8) *
            (M' 3 0 * (2 * ↑√2 / 5) + M' 3 1 * (↑√7 / 5) + -((1 - z 1) / (1 - z 2)) * M' 3 1 * (↑√7 / 5) +
              3 / 25 * (↑√3 / 5)) +
        (5 * ↑√3 / 6 - Complex.I / 2) *
          (8 / 25 * (1 * (2 * ↑√2 / 5)) + M' 0 1 * (z 1 * (↑√7 / 5)) +
              -((1 - z 1) / (1 - z 2)) * M' 0 1 * (z 2 * (↑√7 / 5)) +
            M' 0 3 * (1 * (↑√3 / 5))) +
      -Complex.I * ↑√14 / 4 *
        (M' 2 0 * (1 * (2 * ↑√2 / 5)) + -((1 - z 2) / (1 - z 1)) * ((7/25 : ℝ) : ℂ) * (z 1 * (↑√7 / 5)) +
            7 / 25 * (z 2 * (↑√7 / 5)) +
          M' 2 3 * (1 * (↑√3 / 5))) +
    (5 * ↑√2 / 8 - Complex.I * ↑√6 / 8) *
      (M' 3 0 * (1 * (2 * ↑√2 / 5)) + M' 3 1 * (z 1 * (↑√7 / 5)) +
          -((1 - z 1) / (1 - z 2)) * M' 3 1 * (z 2 * (↑√7 / 5)) +
        3 / 25 * (1 * (↑√3 / 5))) +
  (-5 * ↑√42 / 56 - Complex.I * 25 * ↑√14 / 56) *
    (2 * ↑√2 / 5 * M' 0 1 + ↑√7 / 5 * (7 / 25) + ↑√7 / 5 * (-((1 - z 2) / (1 - z 1)) * ((7/25 : ℝ) : ℂ)) +
      ↑√3 / 5 * M' 3 1)) = 0 := hcomb
        have hid : ((1 - z 1) * (1 - z 2)) * (((5 * (Real.sqrt 3 : ℂ) / 6 + Complex.I / 2) *
              (8 / 25 * (2 * ↑√2 / 5) + M' 0 1 * (↑√7 / 5) + -((1 - z 1) / (1 - z 2)) * M' 0 1 * (↑√7 / 5) +
                M' 0 3 * (↑√3 / 5)) +
            Complex.I * ↑√14 / 4 *
              (M' 2 0 * (2 * ↑√2 / 5) + -((1 - z 2) / (1 - z 1)) * ((7/25 : ℝ) : ℂ) * (↑√7 / 5) + 7 / 25 * (↑√7 / 5) +
                M' 2 3 * (↑√3 / 5)) +
          (5 * ↑√2 / 8 + Complex.I * ↑√6 / 8) *
            (M' 3 0 * (2 * ↑√2 / 5) + M' 3 1 * (↑√7 / 5) + -((1 - z 1) / (1 - z 2)) * M' 3 1 * (↑√7 / 5) +
              3 / 25 * (↑√3 / 5)) +
        (5 * ↑√3 / 6 - Complex.I / 2) *
          (8 / 25 * (1 * (2 * ↑√2 / 5)) + M' 0 1 * (z 1 * (↑√7 / 5)) +
              -((1 - z 1) / (1 - z 2)) * M' 0 1 * (z 2 * (↑√7 / 5)) +
            M' 0 3 * (1 * (↑√3 / 5))) +
      -Complex.I * ↑√14 / 4 *
        (M' 2 0 * (1 * (2 * ↑√2 / 5)) + -((1 - z 2) / (1 - z 1)) * ((7/25 : ℝ) : ℂ) * (z 1 * (↑√7 / 5)) +
            7 / 25 * (z 2 * (↑√7 / 5)) +
          M' 2 3 * (1 * (↑√3 / 5))) +
    (5 * ↑√2 / 8 - Complex.I * ↑√6 / 8) *
      (M' 3 0 * (1 * (2 * ↑√2 / 5)) + M' 3 1 * (z 1 * (↑√7 / 5)) +
          -((1 - z 1) / (1 - z 2)) * M' 3 1 * (z 2 * (↑√7 / 5)) +
        3 / 25 * (1 * (↑√3 / 5))) +
  (-5 * ↑√42 / 56 - Complex.I * 25 * ↑√14 / 56) *
    (2 * ↑√2 / 5 * M' 0 1 + ↑√7 / 5 * (7 / 25) + ↑√7 / 5 * (-((1 - z 2) / (1 - z 1)) * ((7/25 : ℝ) : ℂ)) +
      ↑√3 / 5 * M' 3 1)))
            - ((5 / 168 : ℂ) * (14 * (Real.sqrt 42 : ℂ) * z 1 - 11 * (Real.sqrt 42 : ℂ) * z 2 - 3 * (Real.sqrt 42 : ℂ)
            + 15 * (Real.sqrt 14 : ℂ) * Complex.I * z 2 - 15 * (Real.sqrt 14 : ℂ) * Complex.I)) * ((2 * ↑√2 / 5 * M' 0 1 + ↑√7 / 5 * ↑(7 / 25) +
          ↑√7 / 5 * (-((1 - z 2)/(1 - z 1)) * ((7/25 : ℝ) : ℂ)) + ↑√3 / 5 * M' 3 1) * (1 - z 1))
            - ((7 / 300 : ℂ) * (Real.sqrt 6 : ℂ)) * ((7 * z 1 + 7 * z 2 - 14) * (z 1 + z 2 + 11 / 7) - 25 * (z 1 * z 2 - 1))
            = ((1 - z 1) * (1 - z 2)) * (M' 0 3 + M' 3 0 + 13 * (Real.sqrt 6 : ℂ) / 75) := by
          have hcast : ((7/25 : ℝ) : ℂ) = 7/25 := by norm_num
          simp only [hcast]
          field_simp
          ring_nf
          simp only [p6, p42, s2, s3]
          ring_nf
          ring_nf
          simp only [s2, s3, s7]
          ring_nf
        have hs : ((7 * z 1 + 7 * z 2 - 14) * (z 1 + z 2 + 11 / 7) - 25 * (z 1 * z 2 - 1)) = 0 := by
          linear_combination (7 * z 1 + 7 * z 2 - 14) * hsig - 25 * hp
        have hDT : ((1 - z 1) * (1 - z 2)) * (M' 0 3 + M' 3 0 + 13 * (Real.sqrt 6 : ℂ) / 75) = 0 := by
          have h := hid
          rw [hE, hR, hs] at h
          linear_combination -h
        have hDn : ((1 - z 1) * (1 - z 2)) ≠ 0 := mul_ne_zero hd1 hd2
        exact (mul_eq_zero.mp hDT).resolve_left hDn
      exact key
    have hs6 := hsuff
    rw [p6] at hs6
    rw [p6]
    linear_combination hs6
  have hre03 : (M' 0 3).re = -13 * Real.sqrt 6 / 150 := by
    have h := congrArg Complex.re hsum03
    rw [hherm 0 3] at h
    simp only [Complex.add_re, Complex.star_def, Complex.conj_re] at h
    have h2 : ((-13 * Real.sqrt 6 / 75 : ℝ) : ℂ) = -13 * (Real.sqrt 6 : ℂ) / 75 := by push_cast; ring
    rw [← h2] at h
    simp only [Complex.ofReal_re] at h
    linarith
  have hlow : (19 * Real.sqrt 6 / 150) ^ 2 ≤ ‖M' 0 1‖ ^ 2 := by
    rw [hnormeq]
    have hre : (M' 0 3 + 16 * (Real.sqrt 6 : ℂ) / 75).re = 19 * Real.sqrt 6 / 150 := by
      simp only [Complex.add_re]
      rw [hre03]
      have : ((16 * (Real.sqrt 6 : ℂ) / 75)).re = 16 * Real.sqrt 6 / 75 := by
        simp [Complex.mul_re, Complex.ofReal_re]
      rw [this]
      ring
    have hab := Complex.abs_re_le_norm (M' 0 3 + 16 * (Real.sqrt 6 : ℂ) / 75)
    rw [hre] at hab
    have hpos : 0 ≤ 19 * Real.sqrt 6 / 150 := by positivity
    have habs : 19 * Real.sqrt 6 / 150 ≤ ‖M' 0 3 + 16 * (Real.sqrt 6 : ℂ) / 75‖ := le_trans (le_abs_self _) hab
    exact pow_le_pow_left₀ hpos habs 2
  have hup := psd_minor2 M' hM' 0 1 (by decide)
  rw [hMd 0, hMd 1, hp0, hp1] at hup
  simp only [Complex.ofReal_re] at hup
  rw [Complex.normSq_eq_norm_sq] at hup
  have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  nlinarith [hlow, hup, h6]

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have hreg := h (1/5) (1/5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨_, ρ, hps, horth, hdiag⟩ := hreg
  have hdiag' : ∀ i k, (Matrix.diag (ρ i) k).re = pp k := hdiag
  obtain ⟨u0, u1, M, hM, htr, hMd, hn0, hn1, _, _, horth01, hk0, hk1⟩ :=
    reduction ρ hps horth hdiag'
  obtain ⟨z, M', hz, hz0, hsum, hM', _, hMd', hk0', hk1'⟩ :=
    phase_normalization u0 u1 hn0 hn1 horth01 M hM htr hMd hk0 hk1
  have hS := sum_identity z hz M' hM' hMd' hk0' hk1'
  have hz3 := z3_eq_one z hz hz0 hsum hS
  exact final_contradiction z hz hz0 hz3 hsum M' hM' hMd' hk0' hk1'
