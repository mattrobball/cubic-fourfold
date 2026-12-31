module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.absolute_restricted_virtual_localization_term
public import HodgeAtoms.Nodes.Concepts.is_strict_coherent_action_comparison
public import HodgeAtoms.Nodes.Concepts.fixed_obstruction_descent_iso
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialCoherentAction
public import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_spec_iso
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.groupSchemeActionTriple_isDeligneMumford
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialDmStackGroupAction.api
import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism_cell
import HodgeAtoms.Nodes.«def».stack_layer.trivial_coherent_action_unit_cell
import HodgeAtoms.Nodes.«def».stack_layer.group_scheme_action_product_change_group
import HodgeAtoms.Nodes.«def».stack_layer.group_scheme_action_product_map
import HodgeAtoms.Nodes.«def».stack_layer.group_scheme_action_product_map_projections
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap.api

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "T(" k "," r ")" => TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))

/-- Fixed-component contribution predicate tied directly to the equivariant inclusion `α`
and its fixing cells: the action-product map is `splitTorusOverSpecIso × inc`, the projection
comparison cell is its canonical projection equality, and the action comparison cell is built
from `trivialCoherentActionUnitCell`, `coherentActionMorphismCell` for `α` and the canonical
comparison of `coherentActionUnderlyingMap`, and the unique strict-to-coherent action comparison
`θ` for `actStrict` and `act.smul`. The restricted descent datum must have descent isomorphism
equal to `fixedObstructionDescentIso` for those exact cells. -/
@[blueprint "coherent_fixed_component_contribution"]
def CoherentFixedComponentContribution {k : Type} [Field k] (r : ℕ)
    (F : FppfSliceStack (Spec (CommRingCat.of k))) (hF : IsSeparatedDMFiniteType (OnBase F))
    (X : FppfSliceStack (Spec (CommRingCat.of k)))
    {M : StackOver (Spec (CommRingCat.of k))} (hMX : M = OnBase X)
    (hX : IsDeligneMumford M.X)
    (hS : IsAlgebraicStack (schemeStack (Spec (CommRingCat.of k))))
    (A_coh : CoherentGroupPresheafAction (yonedaGrp.obj (T(k,r))) X.val)
    (actStrict : StrictSliceGroupAction (T(k,r)) X.val)
    (act : DmStackGroupAction (G := (T(k,r)).X) M.X M.toBase)
    (hTX : IsDeligneMumford (groupSchemeActionProduct (T(k,r)).X M).X)
    (α : (trivialCoherentAction (yonedaGrp.obj (T(k,r))) F.val).action ⟶ A_coh.action)
    (P : RelativeDmCotangentPresentation M.toBase)
    {K : DerivedCategory (DifferentialStackModules M.X)}
    (φ : K ⟶ P.cotangentObject hX hS)
    (δ : (dmStackDerivedPullback (groupSchemeActionProjectionPseudofunctor (T(k,r)).X M)
        hX hTX).obj K ≅
      (dmStackDerivedPullback act.smul hX hTX).obj K)
    (X' : AffineEquivariantDMStack k r) (x : LocalizedEquivariantChow X') : Prop := by
  subst hMX
  let pasteBefore {P₁ P₂ P₃ Q₁ Q₂ : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0, 1}}
      (c : P₁ ⟶ P₂) (j : P₂ ⟶ P₃) (i : Q₁ ⟶ Q₂)
      (pF : P₁ ⟶ Q₁) (pTZ : P₂ ⟶ Q₁) (pM : P₃ ⟶ Q₂)
      (hc : c ≫ pTZ = pF) (hj : j ≫ pM = pTZ ≫ i) :
      (pF ≫ i : P₁ ⟶ Q₂) ≅ (c ≫ j) ≫ pM :=
    eqToIso (congrArg (· ≫ i) hc.symm) ≪≫ (α_ c pTZ i) ≪≫
      Bicategory.whiskerLeftIso c (eqToIso hj.symm) ≪≫ (α_ c j pM).symm
  let pasteAfter {P₁ P₂ P₃ Q₁ Q₂ : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0, 1}}
      (c : P₁ ⟶ P₂) (j : P₂ ⟶ P₃) (i : Q₁ ⟶ Q₂)
      (aF pF : P₁ ⟶ Q₁) (pTZ : P₂ ⟶ Q₁) (aCoh aM : P₃ ⟶ Q₂)
      (haF : aF = pF) (hc : c ≫ pTZ = pF)
      (fixCoh : (pTZ ≫ i : P₂ ⟶ Q₂) ≅ j ≫ aCoh) (θ : aCoh ≅ aM) :
      (aF ≫ i : P₁ ⟶ Q₂) ≅ (c ≫ j) ≫ aM :=
    eqToIso (congrArg (· ≫ i) (haF.trans hc.symm)) ≪≫ (α_ c pTZ i) ≪≫
      Bicategory.whiskerLeftIso c fixCoh ≪≫ (α_ c j aCoh).symm ≪≫
      Bicategory.whiskerLeftIso (c ≫ j) θ
  let S := Spec (CommRingCat.of k)
  let Z := OnBase F
  let M' := OnBase X
  let T := T(k,r)
  let G := splitTorusOver S (ULift.{0} (Fin r))
  let B := trivialCoherentAction (yonedaGrp.obj T) F.val
  let inc := coherentActionUnderlyingMap T F B X A_coh α
  let e := coherentActionUnderlyingMapComparison T F B X A_coh α
  let vertical := coherentActionUnderlyingMapComparison_vertical T F B X A_coh α
  let c : (groupSchemeActionProduct G.X Z).X.toSchPseudofunctor ⟶
      (groupSchemeActionProduct T.X Z).X.toSchPseudofunctor :=
    groupSchemeActionProductChangeGroup (splitTorusOverSpecIso k (ULift.{0} (Fin r))).hom.hom.hom Z
  let j : (groupSchemeActionProduct T.X Z).X.toSchPseudofunctor ⟶
      (groupSchemeActionProduct T.X M').X.toSchPseudofunctor :=
    (groupSchemeActionProductMap T.X inc).left
  let h : StackInGroupoids.Hom (groupSchemeActionProduct G.X Z).X (groupSchemeActionProduct T.X M').X :=
    c ≫ j
  let proj : (groupSchemeActionProduct T.X M').X.toSchPseudofunctor ⟶ M'.X.toSchPseudofunctor :=
    groupSchemeActionProjectionPseudofunctor T.X M'
  let projTZ : (groupSchemeActionProduct T.X Z).X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor :=
    groupSchemeActionProjectionPseudofunctor T.X Z
  let projF : (groupSchemeActionProduct G.X Z).X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor :=
    groupSchemeActionProjectionPseudofunctor G.X Z
  let actF := trivialDmStackGroupAction G F
  let hGZ := groupSchemeActionProduct_isDeligneMumford G Z hF.1
  let hGGZ := groupSchemeActionTriple_isDeligneMumford G Z hF.1
  let hc : c ≫ projTZ = projF :=
    groupSchemeActionProductChangeGroup_snd
      (splitTorusOverSpecIso k (ULift.{0} (Fin r))).hom.hom.hom Z
  let hj : j ≫ proj = projTZ ≫ inc.left :=
    (groupSchemeActionProductMap_projections T.X inc).2
  let before := pasteBefore c j inc.left projF projTZ proj hc hj
  let uCell : projTZ ≅ (coherentActionMorphism B).left :=
    trivialCoherentActionUnitCell T F
  let mCell : ((coherentActionMorphism B).left ≫ inc.left :
      (groupSchemeActionProduct T.X Z).X.toSchPseudofunctor ⟶ M'.X.toSchPseudofunctor) ≅
      j ≫ (coherentActionMorphism A_coh).left :=
    coherentActionMorphismCell B A_coh α inc e vertical
  let fixCoh : (projTZ ≫ inc.left :
      (groupSchemeActionProduct T.X Z).X.toSchPseudofunctor ⟶ M'.X.toSchPseudofunctor) ≅
      j ≫ (coherentActionMorphism A_coh).left :=
    Bicategory.whiskerRightIso uCell inc.left ≪≫ mCell
  exact ∃ θ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (groupSchemeActionProduct T.X M').X.toSchPseudofunctor)
      (G := M'.X.toSchPseudofunctor))
    (coherentActionMorphism A_coh).left act.smul,
    IsStrictCoherentActionComparison A_coh actStrict act.smul θ ∧
    let after := pasteAfter c j inc.left actF.smul projF projTZ
      (coherentActionMorphism A_coh).left act.smul
      (trivialDmStackGroupAction_smul_eq_proj G F) hc fixCoh θ
    ∃ desc : EquivariantActionGroupoidDescent S G.X hF.1 actF
        ((dmStackDerivedPullback inc.left hX hF.1).obj K)
        hGZ (smallEtaleHasDerivedCategory _) hGGZ (smallEtaleHasDerivedCategory _),
      desc.descentIso =
        fixedObstructionDescentIso inc.left h proj act.smul projF actF.smul before after
          hX hF.1 hTX hGZ K δ ∧
      AbsoluteRestrictedVirtualLocalizationTerm r F hF hX hS inc P φ desc X' x

end HodgeAtoms
