module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.stride_conjuncts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.jacobian.basis
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.initial_clause.coordinates

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped BigOperators Classical DirectSum TensorProduct MonObj AlgebraicGeometry

set_option linter.unusedSectionVars false

namespace HodgeAtoms

open BlowupCoefficientRings CurveEnergyAndConeFiltrations
open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
set_option quotPrecheck false
local notation "Center[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "HCat" => fun (U : TopCat) n =>
  U.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n
local notation "Hℂ[" Y "]" => ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint (Y).over)) n

section
attribute [local irreducible] quantumPoincareBasis blowupLaurent

variable (X Z : SmoothProjectiveComplexVariety)
  (I : X.scheme.IdealSheafData)
  (eZ : Z.over ≅ Over.mk (I.subschemeι ≫ X.over.hom))
  (r : ℕ)
    (LX : ℕ) (φX : Module.Basis (Fin (LX + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint X.over)) n)))
    (LXt : ℕ)
    (LZ : ℕ) (φZ : Module.Basis (Fin (LZ + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Z.over)) n)))
set_option cleanup.letToHave false in
/-- Express a Laurent first jet in the quantum bases using its coefficients
in the two homogeneous Betti bases, pulling back the center along its chart. -/
theorem iritaniJacobianBetti
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (HCat (TopCat.of (ComplexPoint X.over)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (HCat (TopCat.of (ComplexPoint Center[X.over,I])) q))
    :
  letI : CommRing (blowupLaurent ℂ (r : ℤ)).1 := (blowupLaurent ℂ (r : ℤ)).2.1
  letI : Algebra ℂ (blowupLaurent ℂ (r : ℤ)).1 := (blowupLaurent ℂ (r : ℤ)).2.2.1
  let coeff := (blowupLaurent ℂ (r : ℤ)).2.2.2.2.1.2.2
  let betti (T : TopCat) (n : ℕ) : HCat T n ≃ₗ[ℂ] Singular.Cohomology ℂ T n :=
    ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) n).mapIso
      (bettiHcCochainIso ℂ T)).toLinearEquiv
  let K := (Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)
  let targetX (i : Σ q, ιX q) : Hℂ[X] :=
    DirectSum.of _ i.1 (betti (TopCat.of (ComplexPoint X.over)) i.1 (bX i.1 i.2))
  let targetZ (i : Σ q, ιZ q) : Hℂ[Z] :=
    DirectSum.of _ i.1 ((Singular.cohomologyMap ℂ i.1
      (TopCat.ofHom (Point.continuousMap eZ.hom)))
      (betti (TopCat.of (ComplexPoint Center[X.over,I])) i.1 (bZ i.1 i.2)))
  ∀ [Fintype K] [LinearOrder K] [Fintype (Σ q, ιX q)] [Fintype (Σ q, ιZ q)]
    (M : Matrix K K (blowupLaurent ℂ (r : ℤ)).1), IsUnit M →
  ∀ (iXt : K ≃ Fin (LXt + 1)) (A : Fin (LX + 1) → Fin (LXt + 1) → (blowupLaurent ℂ (r : ℤ)).1)
    (C : Fin (r - 1) → Fin (LZ + 1) → Fin (LXt + 1) → (blowupLaurent ℂ (r : ℤ)).1),
  (∀ β m n, (∑ l, coeff m n (A l (iXt β)) • (quantumPoincareBasis X φX).1 l) =
    ∑ i, coeff m n (M (.inl i) β) • targetX i) →
  (∀ j β m n, (∑ l, coeff m n (C j l (iXt β)) • (quantumPoincareBasis Z φZ).1 l) =
    ∑ i : Σ q, ιZ q, coeff m n (M (.inr ⟨i.1,j,i.2⟩) β) • targetZ i) →
  Function.Bijective fun v : Fin (LXt + 1) → (blowupLaurent ℂ (r : ℤ)).1 =>
    ((fun l => ∑ α, A l α * v α), (fun j l => ∑ α, C j l α * v α)) := by
  intro coeff betti K targetX targetZ iFK iLK iFX iFZ M hM iXt A C hX hZ
  let p := (blowupLaurent ℂ (r : ℤ)).2.2.2.2
  obtain ⟨BX, hBX⟩ := betti_basis_exists (TopCat.of (ComplexPoint X.over)) bX
  obtain ⟨BZ, hBZ⟩ := betti_basis_exists_of_iso eZ bZ
  let AX' := (quantumPoincareBasis X φX).1
  let AZ' := (quantumPoincareBasis Z φZ).1
  let E : ((Σ q, ιX q) ⊕ (Fin (r - 1) × (Σ q, ιZ q))) ≃ K :=
    { toFun := Sum.elim Sum.inl (fun j => Sum.inr ⟨j.2.1, j.1, j.2.2⟩)
      invFun := Sum.elim Sum.inl (fun j => Sum.inr (j.2.1, ⟨j.1, j.2.2⟩))
      left_inv := by rintro (i | j) <;> rfl
      right_inv := by rintro (i | j) <;> rfl }
  refine iritaniJacobianBasis p M hM iXt E AX' BX AZ' BZ A C ?_ ?_
  · intro β m n
    simp only [hBX]
    exact hX β m n
  · intro j β m n
    simp only [hBZ, overIsoCohomologyEquiv_apply]
    exact hZ j β m n

end

end HodgeAtoms
