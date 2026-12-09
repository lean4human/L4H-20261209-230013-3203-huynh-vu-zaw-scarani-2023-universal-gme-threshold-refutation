import Mathlib

open Matrix Complex
open scoped BigOperators Matrix ComplexOrder

/-- A site of physical spin `n / 2`, with its basis ordered from highest to lowest weight. -/
noncomputable def HVZSPrecession.Jplus (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  fun i r =>
    let j : ℝ := (n : ℝ) / 2
    let m : ℝ := j - r.val
    if i.val + 1 = r.val then (Real.sqrt (j * (j + 1) - m * (m + 1)) : ℂ) else 0

noncomputable def HVZSPrecession.Jx (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  (1 / 2 : ℂ) • (HVZSPrecession.Jplus n + (HVZSPrecession.Jplus n)ᴴ)

noncomputable def HVZSPrecession.Jy (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  (1 / (2 * I) : ℂ) • (HVZSPrecession.Jplus n - (HVZSPrecession.Jplus n)ᴴ)

noncomputable def HVZSPrecession.theta (K : ℕ) (k : Fin K) : ℝ :=
  2 * Real.pi * k.val / K

noncomputable def HVZSPrecession.positiveWeight (x : ℝ) : ℝ :=
  if 0 < x then 1 else if x = 0 then 1 / 2 else 0

noncomputable def HVZSPrecession.pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (h : H.IsHermitian) : Matrix ι ι ℂ :=
  h.cfc HVZSPrecession.positiveWeight

/-- A local observable tensored with the identity at every other site. -/
noncomputable def HVZSPrecession.siteOperator {N : ℕ} (j : Fin N → ℕ) (n : Fin N)
    (A : Matrix (Fin (j n + 1)) (Fin (j n + 1)) ℂ) :
    Matrix (∀ n, Fin (j n + 1)) (∀ n, Fin (j n + 1)) ℂ :=
  fun x y => A (x n) (y n) * ∏ r ∈ Finset.univ.erase n,
    if x r = y r then 1 else 0

private theorem HVZSPrecession.site_hermitian {N : ℕ} (j : Fin N → ℕ) (n : Fin N)
    (A : Matrix (Fin (j n + 1)) (Fin (j n + 1)) ℂ) (hA : A.IsHermitian) :
    (HVZSPrecession.siteOperator j n A).IsHermitian := by
  ext x y
  have he : star (A (y n) (x n)) = A (x n) (y n) :=
    congrArg (fun M : Matrix _ _ ℂ => M (x n) (y n)) hA.eq
  simp [conjTranspose_apply, HVZSPrecession.siteOperator, map_mul, map_prod, he, eq_comm]

private theorem HVZSPrecession.spin_hermitian (n : ℕ) :
    (HVZSPrecession.Jx n).IsHermitian ∧ (HVZSPrecession.Jy n).IsHermitian := by
  constructor
  · exact (isHermitian_add_transpose_self (HVZSPrecession.Jplus n)).smul (by simp)
  · change ((1 / (2 * I) : ℂ) • (HVZSPrecession.Jplus n - (HVZSPrecession.Jplus n)ᴴ))ᴴ = _
    rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose]
    have hc : star (1 / (2 * I) : ℂ) = -(1 / (2 * I) : ℂ) := by simp
    rw [hc, ← neg_sub (HVZSPrecession.Jplus n) (HVZSPrecession.Jplus n)ᴴ, neg_smul, smul_neg,
      neg_neg]
    rfl

/-- Total angular momentum along the `k`-th measurement direction. -/
noncomputable def HVZSPrecession.ensembleJ {N : ℕ} (j : Fin N → ℕ) (K : ℕ) (k : Fin K) :
    Matrix (∀ n, Fin (j n + 1)) (∀ n, Fin (j n + 1)) ℂ :=
  (Real.cos (HVZSPrecession.theta K k) : ℂ) •
      ∑ n, HVZSPrecession.siteOperator j n (HVZSPrecession.Jx (j n)) +
    (Real.sin (HVZSPrecession.theta K k) : ℂ) •
      ∑ n, HVZSPrecession.siteOperator j n (HVZSPrecession.Jy (j n))

private theorem HVZSPrecession.ensemble_hermitian {N : ℕ} (j : Fin N → ℕ) (K : ℕ)
    (k : Fin K) : (HVZSPrecession.ensembleJ j K k).IsHermitian := by
  apply Matrix.IsHermitian.add
  · apply Matrix.IsHermitian.smul
    · exact isSelfAdjoint_sum _ (fun n _ =>
        HVZSPrecession.site_hermitian j n _ (HVZSPrecession.spin_hermitian _).1)
    · simp only [isSelfAdjoint_iff, Complex.star_def, Complex.conj_ofReal]
  · apply Matrix.IsHermitian.smul
    · exact isSelfAdjoint_sum _ (fun n _ =>
        HVZSPrecession.site_hermitian j n _ (HVZSPrecession.spin_hermitian _).2)
    · simp only [isSelfAdjoint_iff, Complex.star_def, Complex.conj_ofReal]

/-- Equation (3), including weight one half on the zero eigenspace. -/
noncomputable def HVZSPrecession.ensembleQ {N : ℕ} (j : Fin N → ℕ) (K : ℕ) :
    Matrix (∀ n, Fin (j n + 1)) (∀ n, Fin (j n + 1)) ℂ :=
  (1 / K : ℂ) • ∑ k : Fin K, HVZSPrecession.pos (HVZSPrecession.ensemble_hermitian j K k)

noncomputable def HVZSPrecession.c (K : ℕ) : ℝ :=
  ((2 : ℝ) ^ (K - 1))⁻¹ * (Nat.choose (K - 1) ((K - 1) / 2) : ℝ)

/-- The piecewise threshold used in Conjecture 3. -/
noncomputable def HVZSPrecession.conjecturedThreshold (K : ℕ) : ℝ :=
  if K = 3 then 23 / 32 else if K = 5 then (69 + Real.sqrt 181) / 128
    else 1 / 2 * (1 + HVZSPrecession.c K * (K - 1 : ℕ) / (K + 1 : ℕ))

def HVZSPrecession.IsDensity {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ) : Prop :=
  ρ.PosSemidef ∧ trace ρ = 1

/-- A finite convex mixture of products of density matrices across a fixed cut. -/
def HVZSPrecession.SeparableAcross {N : ℕ} (j : Fin N → ℕ) (S : Finset (Fin N))
    (rho : Matrix (∀ n, Fin (j n + 1)) (∀ n, Fin (j n + 1)) ℂ) : Prop :=
  ∃ (m : ℕ) (p : Fin m → ℝ)
    (A : Fin m → Matrix (∀ n : S, Fin (j n + 1)) (∀ n : S, Fin (j n + 1)) ℂ)
    (B : Fin m → Matrix (∀ n : ↥Sᶜ, Fin (j n + 1)) (∀ n : ↥Sᶜ, Fin (j n + 1)) ℂ),
    (∀ r, 0 ≤ p r) ∧ (∑ r, p r) = 1 ∧
    (∀ r, HVZSPrecession.IsDensity (A r) ∧ HVZSPrecession.IsDensity (B r)) ∧
    ∀ x y, rho x y = ∑ r, (p r : ℂ) *
      A r (fun n => x n) (fun n => y n) * B r (fun n => x n) (fun n => y n)

/-- Genuine multipartite entanglement excludes convex mixtures over nontrivial cuts. -/
def HVZSPrecession.SpinGME {N : ℕ} (j : Fin N → ℕ)
    (rho : Matrix (∀ n, Fin (j n + 1)) (∀ n, Fin (j n + 1)) ℂ) : Prop :=
  ¬ ∃ (m : ℕ) (p : Fin m → ℝ) (S : Fin m → Finset (Fin N))
    (sigma : Fin m → Matrix (∀ n, Fin (j n + 1)) (∀ n, Fin (j n + 1)) ℂ),
    (∀ r, 0 ≤ p r) ∧ (∑ r, p r) = 1 ∧
    (∀ r, (S r).Nonempty ∧ ((S r)ᶜ).Nonempty ∧
      HVZSPrecession.IsDensity (sigma r) ∧ HVZSPrecession.SeparableAcross j (S r) (sigma r)) ∧
    rho = ∑ r, (p r : ℂ) • sigma r

/-- Conjecture 3 of arXiv:2311.00806v2, with `j n` encoding twice the physical spin. -/
def wishpool_target_prop : Prop :=
  ∀ (K : ℕ), Odd K → 3 ≤ K → ∀ (N : ℕ), 2 ≤ N →
    ∀ (j : Fin N → ℕ), (∀ n, 1 ≤ j n) →
    ∀ (rho : Matrix (∀ n, Fin (j n + 1)) (∀ n, Fin (j n + 1)) ℂ),
    HVZSPrecession.IsDensity rho →
    HVZSPrecession.conjecturedThreshold K < (trace (rho * HVZSPrecession.ensembleQ j K)).re →
    HVZSPrecession.SpinGME j rho
