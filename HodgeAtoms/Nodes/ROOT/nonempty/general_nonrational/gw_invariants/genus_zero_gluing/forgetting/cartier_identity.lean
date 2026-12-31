module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.affine_line_differentials
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.cartier_chart_bridge
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».etale_chart_slice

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
/-- Both chart constructions recover the given map on identity charts. -/
@[blueprint "HodgeAtoms.Stack.forgettingCartier_identity"]
theorem forgettingCartier_identity {S T : Scheme.{0}} (f : S ⟶ T) :
    let hS := schemeStack_isDeligneMumford S
    let hT := schemeStack_isDeligneMumford T
    let g := schemeStackMap f
    schemeChartToBase chart(S) g = f ∧
    ∃ a : ((sectionPairFunctor g hT hS).obj chart(T).object).obj.obj (op chart(S).object),
      relativeChartMap g hS hT chart(S) chart(T) a = f := by
  intro hS hT g
  constructor
  · apply yoneda.map_injective
    unfold schemeChartToBase
    rw [yoneda.map_preimage]
    rfl
  · have hIso :
        Iso (C := (Pseudofunctor.ofPresheaf.{1} (AlgSpace.ofScheme.obj S).obj ⟶
          Pseudofunctor.ofPresheaf.{1} (AlgSpace.ofScheme.obj T).obj))
        (Pseudofunctor.StrongTrans.vcomp (ofPresheafHom (AlgSpace.ofScheme.map f).hom)
          (Pseudofunctor.ofPresheafMap (CategoryStruct.id (AlgSpace.ofScheme.obj T)).hom))
        (Pseudofunctor.StrongTrans.vcomp
          (Pseudofunctor.ofPresheafMap (CategoryStruct.id (AlgSpace.ofScheme.obj S)).hom) g) := by
      rw [AlgSpace.ofScheme_map_hom, idAlgSpace_hom, idAlgSpace_hom]
      exact Pseudofunctor.ofPresheafMapCompIsoOfEq (by
        show yoneda.map f ≫ 𝟙 (yoneda.obj T) = 𝟙 (yoneda.obj S) ≫ yoneda.map f
        rw [Category.comp_id, Category.id_comp])
    refine ⟨⟨AlgSpace.ofScheme.map f, hIso⟩, ?_⟩
    apply yoneda.map_injective
    rw [relativeChartMap_yonedaMap]
    rfl

end HodgeAtoms.Stack
