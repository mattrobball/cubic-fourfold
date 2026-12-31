module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_kirwan_classes
import HodgeAtoms.Nodes.«def».iritani.master_borel_fixed_detection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions.child1_xi_weight

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions

set_option quotPrecheck false

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "Ttor" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) Base)
local notation "DeformationCenter[" X "," I "]" => masterBlowupCentre X I
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I

/-- The degree-two class with restriction minus lambda at infinity and zero on
the other two fixed components exists and is unique. -/
theorem iritaniInfinityDirection
    (X : SmoothProjectiveComplexVariety)
    (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (gKir : degenerationGeometry X.over I
      ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (hKir : DegenerationHyperplaneClasses gKir) :
    let W := W[X.over,I]
    let Xt := Bl[X.over,I]
    let C := Z[X.over,I]
    letI : ModObj (Grp.X Ttor) W := gKir.action
    letI : MulAction (𝟙_ (Over Base) ⟶ Grp.X Ttor) (ComplexPoint W) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
    letI : MulAction ℂˣ (ComplexPoint W) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul W
    letI : MulAction ℂˣ (ComplexPoint X.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
    letI := trivialTorusAction_continuousSMul (ComplexPoint X.over)
    letI : MulAction ℂˣ (ComplexPoint C) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint C))
    letI := trivialTorusAction_continuousSMul (ComplexPoint C)
    letI : MulAction ℂˣ (ComplexPoint Xt) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Xt))
    letI := trivialTorusAction_continuousSMul (ComplexPoint Xt)
    let ρrest := masterBorelRestriction (R := ℂ) X.over I gKir

    ∃! ξ : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W) 2,
      let u := DirectSum.of (fun k =>
        (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W) k : Type)) 2 ξ
      (ρrest u).1 = -borelLambda (ComplexPoint X.over) ℂ ∧
        (ρrest u).2.1 = 0 ∧ (ρrest u).2.2 = 0 := by
  intro W Xt C ρrest
  obtain ⟨ξ, hx, hz, ht, _⟩ := divisorDirections_child1_xi_weight
    (X := X) (I := I) (r := r) (hr := hr) (hcodim := hcodim) (gKir := gKir) hKir
  refine ⟨ξ, ⟨hx, hz, ht⟩, ?_⟩
  intro ξY hξY
  letI : ModObj (Grp.X Ttor) W := gKir.action
  letI : MulAction (𝟙_ (Over Base) ⟶ Grp.X Ttor) (ComplexPoint W) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
  letI : MulAction ℂˣ (ComplexPoint W) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul W
  apply DirectSum.of_injective (β := fun k =>
    (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W) k : Type)) 2
  apply masterBorelFixedDetection X.over I r hr hcodim gKir
  exact Prod.ext (hξY.1.trans hx.symm)
    (Prod.ext (hξY.2.1.trans hz.symm) (hξY.2.2.trans ht.symm))

end HodgeAtoms
