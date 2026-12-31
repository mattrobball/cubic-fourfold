module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.label_formula
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_character

import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.witness_label
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_action_quotient_labelled_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.cartesian_slice_comparison
public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
namespace HodgeAtoms
local notation "M" => Pseudofunctor.CoGrothendieck.map
set_option quotPrecheck false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin 1))
attribute [local irreducible] stackActionQuotientSlicePresentation

/-- The label action on the quotient twist computes the actual action on
the cotangent line of the underlying marked family. -/
theorem bigJFixed_marked_label (Y : SmoothProjectiveComplexVariety)
    (hT : IsSplitTorusOver T) [ModObj (T).X Y.over] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (i : Fin n) :
    let X := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
    ∀ (F : FppfSliceStack S),
    let A := trivialCoherentAction (yonedaGrp.obj T) F.val
    ∀ (α : A.action ⟶ X.action.action),
    let P := stackActionQuotient T F A
    let Q := stackActionQuotient T X.stack X.action
    let q := (stackActionQuotientMap T F X.stack A X.action α).left
    ∀ (L : StackFiniteLocallyFreeModule Q.X), IsStableMapQuotientMarkedLine Y T hT n β (𝟙 T) i L →
    letI := degreeStableMapProperty_isClosed Y n β
    let B := degreeStableMapCoherentAction Y T hT n β
    let c := (stableMapLabelledCurveForgetting Y T hT n β).choose
    let V := stackActionQuotientSlicePresentation T F A
    let π := (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj T))).toPseudofunctor
    ∀ (w : StackActionQuotientLabelledCellWitness T F T (Iso.refl T)
      (groupSchemeActionProjectionPseudofunctor (T).X (StackOver.ofSlice F.val F.property.1 F.property.2))
      (trivialDmStackGroupAction T F).smul rfl rfl)
      {j : V.1 ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension V.1)}
      (_hj : IsSliceInclusion.{1,0,0,1} V.1 j)
      (K : StackFiniteLocallyFreeModule P.X)
      (_eK : (stackFiniteLocallyFree_pullback (Z := P.X) (Y := Q.X) q L).carrier ≅ K.carrier),
    ∀ v : ∀ U : Over S, (U ⟶ (T).X) → Γ(U.left, ⊤),
    BigJFixedLabelWeight T F P.X (w.quotient ≫ π.whiskerLeft j) K v →
    ∃ (a : A.action ⟶ B.action) (hG : IsGroupoidValued (markedCurveStack.{0} n))
      (hS : (markedCurveStack.{0} n).IsStack Scheme.fppfTopology)
      (N : StackFiniteLocallyFreeModule (⟨markedCurveStack n,hG,hS⟩ : StackInGroupoids)),
      HEq a α ∧ IsPrestableMarkedCotangentRepresentation i hG hS N ∧
      BigJFixedLabelWeight T F ⟨markedCurveStack n,hG,hS⟩ (a ≫ c) N v := by
  intro X F A α P Q q L hL B c V π w j hj K eK v hv
  have hr := witness_evaluationId T F T (Iso.refl T) _ _ rfl rfl
    (stackActionQuotient_isStack T F A _ _ V.2.property) w
  obtain ⟨a,hG,hS,N,ha,hN,u,⟨i⟩,⟨e⟩⟩ := bigJFixed_marked_character Y hT n β i F α L hL
    w.quotient hr hj K eK
  exact ⟨a,hG,hS,N,ha,hN,bigJFixed_label_formula (Y := P.X)
    (Z := ⟨markedCurveStack n,hG,hS⟩) _ u (a ≫ c) e K N i v hv⟩
end HodgeAtoms
