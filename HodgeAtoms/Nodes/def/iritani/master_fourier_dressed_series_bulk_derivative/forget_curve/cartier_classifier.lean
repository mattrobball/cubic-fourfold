module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
public import HodgeAtoms.Nodes.def.iritani.borel_marking_symmetry.value_perm.api
public import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.string.last.api

public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex

public import HodgeAtoms.Nodes.«def».iritani.master_fourier_dressed_series_bulk_derivative.forget_curve.canonical

public import HodgeAtoms.Nodes.«def».iritani.master_fourier_dressed_series_bulk_derivative.forget_curve.marked_line.api
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_dressed_series_bulk_derivative.forget_curve.section_operation

public import HodgeAtoms.Nodes.def.stack_layer.stack_action_quotient_atlas_map
public import HodgeAtoms.Nodes.def.iritani.master_fourier_dressed_series_bulk_derivative.forget_curve.cartier_tests
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization.api
public import HodgeAtoms.Nodes.def.iritani.master_fourier_dressed_series_bulk_derivative.forget_curve.cartier_chart
public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_representation.family_contraction
public import HodgeAtoms.Nodes.Concepts.stable_map_quotient_marked_line_public.IsStableMapQuotientMarkedLine.api
public import HodgeAtoms.Nodes.def.iritani.master_fourier_dressed_series_bulk_derivative.forget_curve.cartier_arrow
public noncomputable section
open HodgeAtoms.Stack.MarkedCurveSections
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open AlgebraicTopology.Singular HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
attribute [local irreducible] inducedEtaleRingedToposMorphism inducedEtaleGeometricMorphism
  structureSheafCommRing rationalSectionRepresentative.pullback

variable (Y : SmoothProjectiveComplexVariety) (T : Grp (Over (Spec (CommRingCat.of ℂ))))
    (hT : IsSplitTorusOver T) [ModObj T.X Y.over] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {r : ℕ} (ρ : TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r)) ⟶ T)

local notation "Htor" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))
local notation "Moduli" => stableMapEquivariantChowStack Y T hT n β ρ
set_option quotPrecheck false in
local notation "MapQuotient" => stackActionQuotient Htor (Moduli).stack (Moduli).action

/-- The classifying map on the quotient extends the descended labelled forgetful cocone. -/
def IsMixedCurveClassifier
    (b : (MapQuotient).X.toSchPseudofunctor ⟶ markedCurveStack n) : Prop :=
      let S := Spec (CommRingCat.of ℂ)
      letI := degreeStableMapProperty_isClosed Y n β
      let A := degreeStableMapCoherentAction Y T hT n β
      let B := prestableCurveStack n S
      let c := (stableMapLabelledCurveForgetting Y T hT n β).choose
      let P := stackActionQuotientSlicePresentation Htor (Moduli).stack (Moduli).action
      let abs := (Over.forget S).op.toPseudofunctor
      ∃ (hB : (∀ U : (Over S)ᵒᵖ, IsGroupoid (B.obj ⟨U⟩)) ∧ B.IsStack (Scheme.fppfTopology.over S))
        (d : P.1 ⟶ B) (j : P.1 ⟶ abs.comp (MapQuotient).X.toSchPseudofunctor),
        IsTorsorQuotientCoconeEvaluation ρ (Moduli).stack (⟨B, hB⟩ : FppfSliceStack S) A c d ∧
        IsSliceInclusion.{1, 0, 0, 1} P.1 j ∧ Nonempty (j ≫ abs.whiskerLeft b ≅ d)

/-- The quotient marked line comes from a representing module on the marked curve stack with its classifying map retained. -/
theorem mixedMarkedLine_presentation (i : Fin n)
    (J : StackFiniteLocallyFreeModule (MapQuotient).X)
    (h : IsStableMapQuotientMarkedLine Y T hT n β ρ i J) :
    ∃ (hG : IsGroupoidValued (markedCurveStack.{0} n))
      (hS : (markedCurveStack.{0} n).IsStack Scheme.fppfTopology)
      (a : (MapQuotient).X.toSchPseudofunctor ⟶ markedCurveStack n)
      (U : StackFiniteLocallyFreeModule (⟨markedCurveStack n,hG,hS⟩ : StackInGroupoids)),
      IsMixedCurveClassifier Y T hT n β ρ a ∧
      IsPrestableMarkedCotangentRepresentation i hG hS U ∧
      Nonempty (J.carrier ≅ (stackFiniteLocallyFree_pullback (Z := (MapQuotient).X)
        (Y := ⟨markedCurveStack n,hG,hS⟩) a U).carrier) := by
  obtain ⟨hG,hS,hB,d,j,a,U,hd,hj,he,hu,ec⟩ :=
    (isStableMapQuotientMarkedLine_iff Y T hT n β ρ i J).mp h
  exact ⟨hG,hS,a,U,⟨hB,d,j,hd,hj,he⟩,hu,ec⟩

end HodgeAtoms
