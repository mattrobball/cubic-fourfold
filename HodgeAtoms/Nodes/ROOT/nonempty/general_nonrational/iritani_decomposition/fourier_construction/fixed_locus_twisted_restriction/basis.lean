module

public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value
import HodgeAtoms.Nodes.change.geometricBorelDescendantCorrelator
import HodgeAtoms.Nodes.change.geometricBorelDualPurity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.stage_transfer_pairing

public section

open AlgebraicGeometry CategoryTheory
open scoped MonObj

namespace HodgeAtoms

variable (Y : SmoothProjectiveComplexVariety)
    [ModObj (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))).X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]

local notation "H" => BorelCohomologyRing (ComplexPoint Y.over) ℂ
local notation "Λ" => Polynomial ℂ

/-- The geometric pairing against a right dual class extracts the coordinate of the first input. -/
theorem bigJFixed_basis_coeff {N : ℕ} :
    letI : Module Λ H := Module.compHom H
      (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
    ∀ (b : Module.Basis (Fin N) Λ H) (bd : Fin N → H)
    (_hbd : ∀ i j, IsGeometricBorelDescendantValue Y 3 0 ![b j, bd i, 1] (fun _ => 0)
      (if i = j then 1 else 0))
    (P : H ≃ₗ[Λ] Module.Dual Λ H)
    (_hP : ∀ x y : H, IsGeometricBorelDescendantValue Y 3 0 ![x, y, 1] (fun _ => 0) (P x y))
    (x : H) (i : Fin N),
    P x (bd i) = b.repr x i := by
  let : Module Λ H := Module.compHom H
    (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  intro b bd hbd P hP x i
  have h (j : Fin N) : P (b j) (bd i) = if i = j then 1 else 0 :=
    geometricBorelDescendantValue_unique Y borelLambda_aeval_punit_injective 3 0 _ _
      _ _ (hP _ _) (hbd i j)
  conv_lhs => rw [← b.sum_repr x]
  rw [map_sum, LinearMap.sum_apply]
  simp [map_smul, h]

/-- Testing the output sum in the first slot recovers the last-mark functional. -/
theorem bigJFixed_basis {N : ℕ} :
    letI : Module Λ H := Module.compHom H
      (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
    ∀ (b : Module.Basis (Fin N) Λ H) (bd : Fin N → H)
    (_hbd : ∀ i j, IsGeometricBorelDescendantValue Y 3 0 ![b j, bd i, 1] (fun _ => 0)
      (if i = j then 1 else 0))
    (P : H ≃ₗ[Λ] Module.Dual Λ H)
    (_hP : ∀ x y : H, IsGeometricBorelDescendantValue Y 3 0 ![x, y, 1] (fun _ => 0) (P x y))
    (L : Module.Dual Λ H) (x : H),
    P x (∑ j, L (b j) • bd j) = L x := by
  let : Module Λ H := Module.compHom H
    (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  intro b bd hbd P hP L x
  conv_rhs => rw [← b.sum_repr x]
  simp only [map_sum, map_smul, bigJFixed_basis_coeff Y b bd hbd P hP, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- The ambient lift of a test functional is the sum of its values on the right dual
times the original basis, without interchanging the arguments of the pairing. -/
theorem bigJFixed_basis_adjoint {N : ℕ} :
    letI : Module Λ H := Module.compHom H
      (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
    ∀ (b : Module.Basis (Fin N) Λ H) (bd : Fin N → H)
    (_hbd : ∀ i j, IsGeometricBorelDescendantValue Y 3 0 ![b j, bd i, 1] (fun _ => 0)
      (if i = j then 1 else 0))
    (P : H ≃ₗ[Λ] Module.Dual Λ H)
    (_hP : ∀ x y : H, IsGeometricBorelDescendantValue Y 3 0 ![x, y, 1] (fun _ => 0) (P x y))
    (L : Module.Dual Λ H),
    P (∑ j, L (bd j) • b j) = L := by
  let : Module Λ H := Module.compHom H
    (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  intro b bd hbd P hP L
  have h (j : Fin N) : L (bd j) = b.repr (P.symm L) j := by
    rw [← bigJFixed_basis_coeff Y b bd hbd P hP, P.apply_symm_apply]
  simp only [h, b.sum_repr, P.apply_symm_apply]

/-- In the right dual the class paired with a homogeneous basis vector has complementary
cohomological degree, even though equivariant coefficients are polynomials. -/
theorem bigJFixed_dual_degree {N : ℕ} :
    letI : Module Λ H := Module.compHom H
      (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
    ∀ (b : Module.Basis (Fin N) Λ H) (bd : Fin N → H)
    (_hbd : ∀ i j, IsGeometricBorelDescendantValue Y 3 0 ![b j, bd i, 1] (fun _ => 0)
      (if i = j then 1 else 0))
    (P : H ≃ₗ[Λ] Module.Dual Λ H)
    (_hP : ∀ x y : H, IsGeometricBorelDescendantValue Y 3 0 ![x, y, 1] (fun _ => 0) (P x y))
    (δ : Fin N → ℕ)
    (_hb : ∀ i k, k ≠ δ i → (b i) k = 0) (i : Fin N) (k : ℕ) (_hk : bd i k ≠ 0),
    (k : ℤ) + δ i = 2 * (TopologicalSpace.dim Y.over.left : ℤ) := by
  let : Module Λ H := Module.compHom H
    (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  intro b bd hbd P hP δ hb i k hk
  classical
  let z (l : ℕ) : H := DirectSum.of _ l (bd i l)
  have hz (l r : ℕ) (hr : z l r ≠ 0) : r = l := by
    by_contra h
    exact hr (DirectSum.of_eq_of_ne _ _ _ h)
  have hn : z k ≠ 0 := by
    intro h
    apply hk
    have he := DFunLike.congr_fun h k
    dsimp only [z] at he
    rw [DirectSum.of_eq_same] at he
    exact he
  obtain ⟨t, ht⟩ : ∃ t, b.repr (z k) t ≠ 0 := by
    by_contra! h
    exact hn (b.repr.injective (by rw [map_zero]; exact Finsupp.ext h))
  obtain ⟨j, hj⟩ : ∃ j, P (b j) (z k) ≠ 0 := by
    by_contra! h
    let y := P.symm (b.coord t)
    apply ht
    change b.coord t (z k) = 0
    rw [← P.apply_symm_apply (b.coord t)]
    change P y (z k) = 0
    rw [← b.sum_repr y, map_sum, LinearMap.sum_apply]
    simp [h]
  obtain ⟨r, hr⟩ : ∃ r, (P (b j) (z k)).coeff r ≠ 0 := by
    by_contra! h
    exact hj (Polynomial.ext fun l => by rw [h, Polynomial.coeff_zero])
  have deg (l : ℕ) (hl : (P (b j) (z l)).coeff r ≠ 0) :=
    borelDescendantPairing_pure_coeff_eq Y P hP (δ j) l (b j) (z l)
      (fun m hm => by by_contra h; exact hm (hb j m h)) (hz l) r hl
  have he := deg k hr
  have hne : (P (b j) (bd i)).coeff r ≠ 0 := by
    have hs : bd i = ∑ l ∈ (bd i).support, z l := (DirectSum.sum_support_of _).symm
    rw [hs, map_sum, ← Polynomial.lcoeff_apply, map_sum, Finset.sum_eq_single_of_mem k
      (DFinsupp.mem_support_iff.mpr hk)]
    · exact hr
    · intro l _ hl
      by_contra h
      have := deg l h
      omega
  rw [bigJFixed_basis_coeff Y b bd hbd P hP, b.repr_self, Finsupp.single_apply] at hne
  split at hne
  · subst j
    rw [Polynomial.coeff_one] at hne
    split at hne <;> first | contradiction | omega
  · simp at hne

end HodgeAtoms
