module

public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_frame
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target
import HodgeAtoms.Nodes.«def».iritani.borel_algebraic_basis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points.api
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.LinearMap

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T'" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- The morphism of rank-one tori that only renames the coordinate. -/
private noncomputable def renameTorus : T' ⟶ T :=
  TauCeti.SplitTorus.ofLinearMap ℂ (LinearMap.funLeft ℤ ℤ (ULift.down : ULift (Fin 1) → Fin 1))

/-- The isomorphism of rank-one tori that only renames the coordinate has the expected
effect on closed points. -/
private theorem pointsEquiv_symm_schemePoints_ulift (p : 𝟙_ (Over S) ⟶ (T').X) :
    ClosedPointAction.pointsEquiv.symm
        (TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := ULift (Fin 1))
          (ClosedPointAction.baseIso.hom ≫ p) ⟨0⟩) =
      p ≫ renameTorus.hom.hom := by
  rw [← cancel_epi (ClosedPointAction.baseIso (R := ℂ)).hom]
  apply (TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := Fin 1)).injective
  funext i
  obtain rfl : i = 0 := Subsingleton.elim _ _
  rw [ClosedPointAction.schemePointsMulEquiv_baseIso_pointsEquiv_symm, ← Category.assoc,
    renameTorus, TauCeti.SplitTorus.schemePointsMulEquiv_ofLinearMap]
  have h : (Finsupp.linearEquivFunOnFinite ℤ ℤ (ULift (Fin 1))).symm
      (LinearMap.funLeft ℤ ℤ (ULift.down : ULift (Fin 1) → Fin 1)
        (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1) (Finsupp.single 0 1))) =
      Finsupp.single ⟨0⟩ 1 := by
    refine Finsupp.ext fun j => ?_
    obtain rfl : j = ⟨0⟩ := Subsingleton.elim _ _
    simp [LinearMap.funLeft_apply]
  rw [h, Finsupp.prod_single_index (zpow_zero _), zpow_one]

/-- The equivariant cohomology of the master blowup has a finite homogeneous basis over the
polynomial ring that contains the unit. -/
theorem exists_masterEquivariantFrame_one
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    ∃ (N : ℕ) (frame : MasterEquivariantFrame X I g N) (one : Fin N), frame.basis one = 1 := by
  let Y := masterEquivariantTarget X I
  let : IsProjective (masterBlowup X.over I).hom := (masterBlowupStableMapTarget X I).2.2
  let act : ModObj (T).X Y.over := g.action
  let act' : ModObj (T').X Y.over := Mod.scalarRestriction
    renameTorus.hom.hom Y.over
  let pts : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let unitsAct : MulAction ℂˣ (ComplexPoint Y.over) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint Y.over) :=
    let := g.action
    complexPoint_continuousSMul (masterBlowup X.over I)
  obtain ⟨N, basis, degree, ⟨one, h1⟩, hh⟩ := borelHomogeneousBasis_of_algebraic_action Y (by
    intro p x
    change (ClosedPointAction.pointsEquiv (R := ℂ)).symm _ • x = _
    rw [pointsEquiv_symm_schemePoints_ulift]
    change lift _ x ≫ _ = lift p x ≫ _
    rw [Mod.scalarRestriction_smul]
    erw [lift_whiskerRight_assoc])
  exact ⟨N, ⟨basis, degree, hh⟩, one, h1⟩

end HodgeAtoms
