module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_pointed_action_pullback_coherence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.equivariant_cone_chart_restriction_public.scalarComparisonSquareCommutes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_action_pullback_public.coGrothendieckOverMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_comparison_actions_public.RelativeConeEquivariantComparisonData
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.slice_modification_total_naturality

@[expose] public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "OverMap" r:arg => (Over.map r).op.toPseudofunctor

set_option quotPrecheck false in
local notation "Quotient" T:arg => LocallyDiscrete (Over T)ᵒᵖ ⥤ᵖ Cat.{1, 1}

local notation "Tot" => Pseudofunctor.CoGrothendieck.map

/-- The slice projection with endpoints written in terms of the action data. -/
def RelativeConePointedActionData.pullbackProjection
    {T W : Scheme.{0}} (r : W ⟶ T) {F : Quotient T}
    (A : RelativeConePointedActionData F) (h : A.PullbackCoherent r) :
    (targetStackOver (A.pullback r h)).X.toSchPseudofunctor ⟶
      (targetStackOver A).X.toSchPseudofunctor :=
  sliceOverMapShrink r F A.locallySmall

section ProjectedComparison

variable
    {T W : Scheme.{0}} (r : W ⟶ T) {F G : Quotient T}
    {A : RelativeConePointedActionData F} {B : RelativeConePointedActionData G}
    (hA : A.PullbackCoherent r) (hB : B.PullbackCoherent r)
    {f : F ⟶ G} (original : RelativeConeEquivariantComparisonData F G A B f)
  (data : RelativeConeEquivariantComparisonData _ _ (A.pullback r hA) (B.pullback r hB)
    ((OverMap r).whiskerLeft f))

variable
  (projection : data.equivariantMap.φ ≫ B.pullbackProjection r hB ≅
      A.pullbackProjection r hA ≫ original.equivariantMap.φ)

set_option backward.isDefEq.respectTransparency false in
/-- The vertex comparison is lifted through the slice projection. -/
@[no_expose] def relativeConePullbackVertex : Prop :=
  ∀ (V : Scheme.{0}) (w : (schemeStack W).toSchPseudofunctor.obj ⟨op V⟩),
    let z := (((A.pullback r hA).action.zeroSection.app ⟨op V⟩).toFunctor.obj w)
    let πB := ((B.pullbackProjection r hB).app ⟨op V⟩).toFunctor
    let n := original.equivariantMap
    let base := ((schemeStackMap r).app ⟨op V⟩).toFunctor.obj w
    πB.map ((data.equivariantMap.zeroMod.hom.as.app ⟨op V⟩).toNatTrans.app w) ≫
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (pullbackZeroSectionFac r B) ⟨op V⟩)).hom.app w =
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp projection ⟨op V⟩)).hom.app z ≫
        (n.φ.app ⟨op V⟩).toFunctor.map
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (pullbackZeroSectionFac r A) ⟨op V⟩)).hom.app w) ≫
          (n.zeroMod.hom.as.app ⟨op V⟩).toNatTrans.app base

set_option backward.isDefEq.respectTransparency false in
/-- The total identification is obtained by projection and pasting with the
fixed map comparison. -/
@[no_expose] def relativeConePullbackTotal : Prop :=
    letI : ∀ U, LocallySmall.{0} (G.obj U) := B.locallySmall
    let target := sliceExtensionTotalComparison (Pseudofunctor.shrinkHoms G) ⋙
      shrinkHomsTotalComparison G
    let πA := A.pullbackProjection r hA
    ∀ x, HEq
      ((coGrothendieckOverMap r G).map (data.totalIdentification.hom.app x))
      (original.totalIdentification.hom.app ((Tot πA).obj x) ≫
        target.map (totalModificationComponent projection x).inv)

end ProjectedComparison

set_option backward.isDefEq.respectTransparency false in
/-- A pullback of the fixed equivariant comparison, with its slice projections,
scalar and zero-section squares, and total-category component equation stated
explicitly. -/
structure RelativeConeEquivariantPullbackData
    {T W : Scheme.{0}} (r : W ⟶ T) {F G : Quotient T}
    {A : RelativeConePointedActionData F} {B : RelativeConePointedActionData G}
    (hA : A.PullbackCoherent r) (hB : B.PullbackCoherent r)
    {f : F ⟶ G} (original : RelativeConeEquivariantComparisonData F G A B f) where
  data : RelativeConeEquivariantComparisonData _ _ (A.pullback r hA) (B.pullback r hB)
    ((OverMap r).whiskerLeft f)
  projection :
    data.equivariantMap.φ ≫ B.pullbackProjection r hB ≅
      A.pullbackProjection r hA ≫ original.equivariantMap.φ
  /-- The scalar action square, using the comparison isomorphisms for the
  source and target pullback scalar actions. -/
  scalar : ∀ (V : Scheme.{0}) (s : Γ(V, ⊤)),
    scalarComparisonSquareCommutes (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp projection ⟨op V⟩))
      (data.equivariantMap.actMod V s) (original.equivariantMap.actMod V s)
      (pullbackScalarFac r A V s) (pullbackScalarFac r B V s)
  /-- The zero-section square, evaluated at each test scheme and each point of
  its scheme stack. -/
  vertex : relativeConePullbackVertex r hA hB original data projection
  /-- The total-category component equation after applying the target
  base-change functor. -/
  total : relativeConePullbackTotal r hA hB original data projection

end HodgeAtoms.Stack
