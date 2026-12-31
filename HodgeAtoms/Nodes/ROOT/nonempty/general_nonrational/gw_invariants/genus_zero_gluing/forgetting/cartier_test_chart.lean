module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.affine_line_differentials
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.cartier_chart_bridge
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».etale_chart_slice

import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_scheme_map_etale
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition_public.mapNatTransHomOfStrongTransIso
public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

set_option quotPrecheck false
local notation "chart(" T ")" => (⟨⟨AlgSpace.ofScheme.obj T,
    Pseudofunctor.ofPresheafMap (CategoryStruct.id (AlgSpace.ofScheme.obj T)).hom,
    (isEtaleSpaceHom_iff (CategoryStruct.id (AlgSpace.ofScheme.obj T))).mp
      (iso_isEtaleSpaceHom (Iso.refl (AlgSpace.ofScheme.obj T)))⟩, T,
  Iso.refl _⟩ : SchemeChartEtaleObjectData (schemeStack T).toSchPseudofunctor)

set_option backward.isDefEq.respectTransparency false in
/-- The map of an arbitrary scheme chart to an identity chart factors through
the étale structure morphism of the source chart. -/
@[blueprint "HodgeAtoms.Stack.forgettingCartier_test_chart"]
theorem forgettingCartier_test_chart {T X : Scheme.{0}} (i : T ⟶ X)
    (V : SchemeChartEtaleObjectData (schemeStack T).toSchPseudofunctor) :
    let t := schemeStack_isDeligneMumford T
    let x := schemeStack_isDeligneMumford X
    let g := schemeStackMap i
    ∃ (z : V.U ⟶ T) (_ : Etale z)
      (a : ((sectionPairFunctor g x t).obj chart(X).object).obj.obj (op V.object)),
      relativeChartMap g t x V chart(X) a = z ≫ i := by
  intro t x g
  let e := Iso.refl (AlgSpace.ofScheme.obj T)
  let z := schemeChartToBase V (Pseudofunctor.ofPresheafMap e.hom.hom)
  have hz : Etale z := schemeChartToBase_etale e V
  let ψ : V.object.V ⟶ AlgSpace.ofScheme.obj X :=
    ObjectProperty.homMk (homOfStrongTrans (V.object.v.vcomp g))
  let c := mapNatTransHomOfStrongTransIso (V.object.v.vcomp g)
  refine ⟨z, hz, ⟨ψ, ?_⟩, ?_⟩
  · refine (Pseudofunctor.ofPresheafMapComp ψ.hom (𝟙 (yoneda.obj X))).symm ≪≫ ?_ ≪≫ c
    exact eqToIso rfl
  · apply yoneda.map_injective
    rw [relativeChartMap_yonedaMap, Functor.map_comp]
    unfold z schemeChartToBase
    rw [yoneda.map_preimage]
    ext S a
    rfl

end HodgeAtoms.Stack
