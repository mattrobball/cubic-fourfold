module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.«def».iritani.master_borel_support_gysin
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction
public import HodgeAtoms.Nodes.«def».iritani.master_borel_exceptional_gysin_pullback
import HodgeAtoms.Nodes.Concepts.EquivariantComplexGysinPushforward.disjoint
import HodgeAtoms.Nodes.«def».iritani.master_borel_exceptional_gysin_pullback.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterFixedInclusion_equivariant
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelCohomology.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.base_kirwan_images.exceptional_basis_disjoint
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fixed_point_restrictions.exceptional_fixed_point_restriction
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "W[" X "," I "]" => masterBlowup X I
local notation "E[" X "," I "]" => (C[X,I]).exceptionalDivisor
local notation "D̂[" X "," I "]" => Over.mk ((E[X,I]).subschemeι ≫ (C[X,I]).blowUpπ ≫ (X ⊗ Pline).hom)

/-- The exceptional Gysin pullback restricts to zero on the infinity component -/
@[blueprint "master_borel_exceptional_gysin_infinity_restriction_zero"]
theorem masterBorelExceptionalGysinPullback_infinity_restriction
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g) :
    letI := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint (masterBlowup X.over I)) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint (masterBlowup X.over I)) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul (masterBlowup X.over I)
    letI : MulAction ℂˣ (ComplexPoint X.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
    letI := trivialTorusAction_continuousSMul (ComplexPoint X.over)
    letI : MulAction ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) :=
      Action.instMulAction
        (Action.trivial (V := Type) ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))))
    letI := trivialTorusAction_continuousSMul
      (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom)))
    letI : MulAction ℂˣ (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) :=
      Action.instMulAction
        (Action.trivial (V := Type) ℂˣ (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))))
    letI := trivialTorusAction_continuousSMul
      (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom)))
    let exc := masterBorelExceptionalGysinPullback X.over
      ⟨inferInstance, inferInstance⟩ I r hr hcodim g h
    let ρ := masterBorelRestriction (R := ℂ) X.over I g
    ∀ b : BorelCohomologyRing (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) ℂ, (ρ (exc b)).1 = 0 := by
  intro exc ρ b
  letI := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint (masterBlowup X.over I)) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint (masterBlowup X.over I)) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul (masterBlowup X.over I)
  letI : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  letI := trivialTorusAction_continuousSMul (ComplexPoint X.over)
  letI : MulAction ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) :=
    Action.instMulAction
      (Action.trivial (V := Type) ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))))
  letI := trivialTorusAction_continuousSMul
    (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom)))
  letI : MulAction ℂˣ (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) :=
    Action.instMulAction
      (Action.trivial (V := Type) ℂˣ (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))))
  letI := trivialTorusAction_continuousSMul
    (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom)))
  letI := g.exceptionalAction
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint D̂[X.over, I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint D̂[X.over, I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul D̂[X.over, I]
  obtain ⟨σ, π, -, hπleft, -, -, -, hπT, -⟩ :=
    exceptionalCenterSectionFactorization X.over ⟨inferInstance, inferInstance⟩ I r hr
      hcodim g h
  have hinf : ∀ (t : ℂˣ) (x : ComplexPoint X.over),
      Point.continuousMap g.infinityComponent (t • x) =
        t • Point.continuousMap g.infinityComponent x :=
    masterFixedInclusion_equivariant g (coprod.inl ≫ coprod.inl)
      (iF := g.infinityComponent) (by simp)
  have hρ : ∀ v, (ρ v).1 =
      borelCohomologyRingPullback (R := ℂ) (Point.continuousMap g.infinityComponent) hinf v :=
    fun v => congrArg Prod.fst (masterBorelRestriction_apply (R := ℂ) X.over I g v)
  rw [hρ]
  haveI : CompactSpace (ComplexPoint X.over) := IsProjective.complexPoint_compactSpace (X := X.over)
  induction b using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | of k β =>
    let stage := degenerationBorelStageGeometryData X.over ⟨inferInstance, inferInstance⟩ I r hr
      hcodim g h
    let data := stage.2.2.2 (k + 2)
    letI := data.1
    letI := data.2.1
    letI := data.2.2.1
    letI := data.2.2.2.1
    letI := data.2.2.2.2.1
    letI := data.2.2.2.2.2.1
    letI := data.2.2.2.2.2.2.1
    letI := data.2.2.2.2.2.2.2.1
    letI := complexChartRealCharts (stage.1 + (k + 2))
      (borelApproximation (ComplexPoint D̂[X.over, I]) (k + 2))
    letI := complexChartRealCharts (stage.1 + (k + 2) + 1)
      (borelApproximation (ComplexPoint W[X.over, I]) (k + 2))
    have hexc := masterBorelExceptionalGysinPullback_lof X.over
      ⟨inferInstance, inferInstance⟩ I r hr hcodim g h π hπleft hπT k β
    refine (congrArg (borelCohomologyRingPullback (R := ℂ)
      (Point.continuousMap g.infinityComponent) hinf) hexc).trans ?_
    rw [borelCohomologyRingPullback_apply_of]
    refine (congrArg (DirectSum.lof ℂ ℕ _ (k + 2)) ?_).trans (map_zero _)
    rw [borelRestriction_eq_singularCohomologyMap]
    exact equivariantComplexGysinPushforward_restriction_eq_zero_of_disjoint k _ _ _ _ _ _
      (Point.continuousMap g.infinityComponent) hinf (exceptionalBasisDisjoint X.over I g) _

end HodgeAtoms
