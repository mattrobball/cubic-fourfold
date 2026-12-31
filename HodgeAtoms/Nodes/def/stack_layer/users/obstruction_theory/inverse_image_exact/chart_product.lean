module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.chart_etale_object_data
public import Mathlib.CategoryTheory.MorphismProperty.Representable
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition_public.mapNatTransHomOfStrongTransIso
import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.isEtaleSpaceHom_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.iso_isEtaleSpaceHom
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_private.helpers_0
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.child1_2

/-!
# Chart product over an algebraic space (step 1 for `inverse_image_exact`)

For two stored charts `A`, `B` over an algebraic space `X`, a stored chart `P` over `X`
with site arrows to `A` and `B` whose underlying presheaf maps form a pullback over `X.obj`.
The scheme of `P` represents the fibre product of the chart schemes over `X`, via the
representable diagonal of `X`.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- The presheaf map from a stored chart scheme to `X`: the inverse chart isomorphism
followed by the underlying presheaf map of the chart's structure transformation. -/
private noncomputable def inverseImageChartProductToX {X : AlgSpace.{u}}
    (A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor) :
    yoneda.obj A.U ⟶ X.obj :=
  A.chart.inv.hom ≫ homOfStrongTrans A.object.v

private theorem inverseImageChartProductToX_relativelyRepresentable {X : AlgSpace.{u}}
    (A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor) :
    yoneda.relativelyRepresentable (inverseImageChartProductToX A) :=
  X.property.representableDiagonal.relativelyRepresentable _

/-- The scheme representing the fibre product, over `X`, of the chart schemes of two
stored charts `A` and `B` over `X`. -/
noncomputable def inverseImageChartProductScheme {X : AlgSpace.{u}}
    (A B : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor) : Scheme.{u} :=
  (inverseImageChartProductToX_relativelyRepresentable A).pullback
    (inverseImageChartProductToX B)

noncomputable def inverseImageChartProductFstScheme {X : AlgSpace.{u}}
    (A B : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor) :
    inverseImageChartProductScheme A B ⟶ A.U :=
  (inverseImageChartProductToX_relativelyRepresentable A).fst'
    (inverseImageChartProductToX B)

noncomputable def inverseImageChartProductSndScheme {X : AlgSpace.{u}}
    (A B : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor) :
    inverseImageChartProductScheme A B ⟶ B.U :=
  (inverseImageChartProductToX_relativelyRepresentable A).snd
    (inverseImageChartProductToX B)

private theorem inverseImageChartProductIso_hom_inv_hom {Y Z : AlgSpace.{u}} (i : Y ≅ Z) :
    i.hom.hom ≫ i.inv.hom = 𝟙 Y.obj :=
  congrArg (fun e : Y ⟶ Y => e.hom) i.hom_inv_id

private theorem inverseImageChartProductIso_inv_hom_hom {Y Z : AlgSpace.{u}} (i : Y ≅ Z) :
    i.inv.hom ≫ i.hom.hom = 𝟙 Z.obj :=
  congrArg (fun e : Z ⟶ Z => e.hom) i.inv_hom_id

instance inverseImageChartProductChartInvHom_isIso {X : AlgSpace.{u}}
    (A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor) :
    IsIso A.chart.inv.hom :=
  ⟨⟨A.chart.hom.hom, inverseImageChartProductIso_inv_hom_hom A.chart,
    inverseImageChartProductIso_hom_inv_hom A.chart⟩⟩

/-- The algebraic-space map from a stored chart scheme to `X`: the inverse chart
isomorphism followed by the structure map of the chart object. -/
private noncomputable def inverseImageChartProductToXSpace {X : AlgSpace.{u}}
    (A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor) :
    AlgSpace.ofScheme.obj A.U ⟶ X :=
  A.chart.inv ≫ ObjectProperty.homMk (homOfStrongTrans A.object.v)

private theorem inverseImageChartProductToXSpace_hom {X : AlgSpace.{u}}
    (A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor) :
    (inverseImageChartProductToXSpace A).hom = inverseImageChartProductToX A :=
  rfl

private theorem inverseImageChartProductObjectV_isEtale {X : AlgSpace.{u}}
    (A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor) :
    IsEtaleSpaceHom (ObjectProperty.homMk (homOfStrongTrans A.object.v)) := by
  have h1 : IsRepresentableWith (HoldsViaSome @Etale)
      (Pseudofunctor.ofPresheafMap (homOfStrongTrans A.object.v)) :=
    isRepresentableWith_of_iso (mapNatTransHomOfStrongTransIso A.object.v).symm
      A.object.isEtale
  exact (isEtaleSpaceHom_iff _).2 h1

private theorem inverseImageChartProductToXSpace_isEtale {X : AlgSpace.{u}}
    (A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor) :
    IsEtaleSpaceHom (inverseImageChartProductToXSpace A) :=
  isEtaleSpaceHom_comp _ _
    (iso_isEtaleSpaceHom A.chart.symm)
    (inverseImageChartProductObjectV_isEtale A)

private theorem inverseImageChartProduct_isPullback_presheaf {X : AlgSpace.{u}}
    (A B : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor) :
    IsPullback (yoneda.map (inverseImageChartProductFstScheme A B))
      (yoneda.map (inverseImageChartProductSndScheme A B))
      (inverseImageChartProductToX A) (inverseImageChartProductToX B) :=
  (inverseImageChartProductToX_relativelyRepresentable A).isPullback'
    (inverseImageChartProductToX B)

private theorem inverseImageChartProductFstSchemeMap_isEtale {X : AlgSpace.{u}}
    (A B : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor) :
    IsEtaleSpaceHom
      (AlgSpace.ofScheme.map (inverseImageChartProductFstScheme A B)) := by
  refine isEtaleSpaceHom_of_isPullback_fst _
    (AlgSpace.ofScheme.map (inverseImageChartProductSndScheme A B))
    (inverseImageChartProductToXSpace A) (inverseImageChartProductToXSpace B) ?_
    (inverseImageChartProductToXSpace_isEtale B)
  rw [inverseImageChartProductToXSpace_hom, inverseImageChartProductToXSpace_hom,
    AlgSpace.ofScheme_map_hom, AlgSpace.ofScheme_map_hom]
  exact inverseImageChartProduct_isPullback_presheaf A B

private theorem inverseImageChartProductSndSchemeMap_isEtale {X : AlgSpace.{u}}
    (A B : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor) :
    IsEtaleSpaceHom
      (AlgSpace.ofScheme.map (inverseImageChartProductSndScheme A B)) := by
  refine isEtaleSpaceHom_of_isPullback_fst _
    (AlgSpace.ofScheme.map (inverseImageChartProductFstScheme A B))
    (inverseImageChartProductToXSpace B) (inverseImageChartProductToXSpace A) ?_
    (inverseImageChartProductToXSpace_isEtale A)
  rw [inverseImageChartProductToXSpace_hom, inverseImageChartProductToXSpace_hom,
    AlgSpace.ofScheme_map_hom, AlgSpace.ofScheme_map_hom]
  exact (inverseImageChartProduct_isPullback_presheaf A B).flip

/-- The algebraic-space map from the chart product to `A.object.V`: the first scheme
projection followed by the inverse chart isomorphism of `A`. -/
noncomputable def inverseImageChartProductFstSpace {X : AlgSpace.{u}}
    (A B : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor) :
    AlgSpace.ofScheme.obj (inverseImageChartProductScheme A B) ⟶ A.object.V :=
  AlgSpace.ofScheme.map (inverseImageChartProductFstScheme A B) ≫ A.chart.inv

/-- The algebraic-space map from the chart product to `B.object.V`: the second scheme
projection followed by the inverse chart isomorphism of `B`. -/
noncomputable def inverseImageChartProductSndSpace {X : AlgSpace.{u}}
    (A B : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor) :
    AlgSpace.ofScheme.obj (inverseImageChartProductScheme A B) ⟶ B.object.V :=
  AlgSpace.ofScheme.map (inverseImageChartProductSndScheme A B) ≫ B.chart.inv

private theorem inverseImageChartProductFstSpace_isEtale {X : AlgSpace.{u}}
    (A B : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor) :
    IsEtaleSpaceHom (inverseImageChartProductFstSpace A B) :=
  isEtaleSpaceHom_comp _ _ (inverseImageChartProductFstSchemeMap_isEtale A B)
    (iso_isEtaleSpaceHom A.chart.symm)

private theorem inverseImageChartProductSndSpace_isEtale {X : AlgSpace.{u}}
    (A B : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor) :
    IsEtaleSpaceHom (inverseImageChartProductSndSpace A B) :=
  isEtaleSpaceHom_comp _ _ (inverseImageChartProductSndSchemeMap_isEtale A B)
    (iso_isEtaleSpaceHom B.chart.symm)

private theorem inverseImageChartProduct_presheaf_w {X : AlgSpace.{u}}
    (A B : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor) :
    (inverseImageChartProductFstSpace A B).hom ≫ homOfStrongTrans A.object.v =
      (inverseImageChartProductSndSpace A B).hom ≫ homOfStrongTrans B.object.v := by
  have h1 : (inverseImageChartProductFstSpace A B).hom ≫ homOfStrongTrans A.object.v =
      yoneda.map (inverseImageChartProductFstScheme A B) ≫
        inverseImageChartProductToX A := rfl
  have h2 : (inverseImageChartProductSndSpace A B).hom ≫ homOfStrongTrans B.object.v =
      yoneda.map (inverseImageChartProductSndScheme A B) ≫
        inverseImageChartProductToX B := rfl
  rw [h1, h2]
  exact (inverseImageChartProduct_isPullback_presheaf A B).w

/-- The object of the small étale site of `X` given by the chart product of `A` and `B`:
the algebraic space of the product scheme, with structure map the composite of the first
projection to `A` (an étale map of algebraic spaces) with the structure map of `A`. -/
noncomputable def inverseImageChartProductObject {X : AlgSpace.{u}}
    (A B : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor) :
    AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor :=
  ⟨AlgSpace.ofScheme.obj (inverseImageChartProductScheme A B),
    (Pseudofunctor.ofPresheafMap (inverseImageChartProductFstSpace A B).hom ≫
      (A.object.v :
        (ofAlgSpace A.object.V).toSchPseudofunctor ⟶
          (ofAlgSpace X).toSchPseudofunctor) :
      (ofAlgSpace (AlgSpace.ofScheme.obj
        (inverseImageChartProductScheme A B))).toSchPseudofunctor ⟶
        (ofAlgSpace X).toSchPseudofunctor),
    compositionRepresentableEtale _ _
      ((isEtaleSpaceHom_iff _).1 (inverseImageChartProductFstSpace_isEtale A B))
      A.object.isEtale⟩

/-- The stored chart given by the chart product of `A` and `B` over `X`, with chart scheme
the product scheme and chart isomorphism the identity. -/
noncomputable def inverseImageChartProductData {X : AlgSpace.{u}}
    (A B : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor) :
    SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor :=
  ⟨inverseImageChartProductObject A B, inverseImageChartProductScheme A B, Iso.refl _⟩

/-- The first site arrow from the chart product to `A`, with underlying algebraic-space
map the first projection. -/
noncomputable def inverseImageChartProductFst {X : AlgSpace.{u}}
    (A B : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor) :
    EtaleSiteHom (inverseImageChartProductObject A B) A.object :=
  ⟨inverseImageChartProductFstSpace A B, Iso.refl _⟩

private noncomputable def inverseImageChartProductSndIsoStep1 {X : AlgSpace.{u}}
    (A B : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor) :
    @Iso ((ofAlgSpace (AlgSpace.ofScheme.obj
        (inverseImageChartProductScheme A B))).toSchPseudofunctor ⟶
      (ofAlgSpace X).toSchPseudofunctor) _
      (Pseudofunctor.ofPresheafMap.{u + 1}
        (inverseImageChartProductFstSpace A B).hom ≫ A.object.v)
      (Pseudofunctor.ofPresheafMap.{u + 1}
        (inverseImageChartProductFstSpace A B).hom ≫
        Pseudofunctor.ofPresheafMap.{u + 1} (homOfStrongTrans A.object.v)) :=
  @Bicategory.whiskerLeftIso SchPseudofunctor.{u} _
    (ofAlgSpace (AlgSpace.ofScheme.obj
      (inverseImageChartProductScheme A B))).toSchPseudofunctor
    (ofAlgSpace A.object.V).toSchPseudofunctor
    (ofAlgSpace X).toSchPseudofunctor
    (Pseudofunctor.ofPresheafMap.{u + 1} (inverseImageChartProductFstSpace A B).hom)
    A.object.v
    (Pseudofunctor.ofPresheafMap.{u + 1} (homOfStrongTrans A.object.v))
    (mapNatTransHomOfStrongTransIso A.object.v).symm

private noncomputable def inverseImageChartProductSndIsoStep2 {X : AlgSpace.{u}}
    (A B : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor) :
    @Iso ((ofAlgSpace (AlgSpace.ofScheme.obj
        (inverseImageChartProductScheme A B))).toSchPseudofunctor ⟶
      (ofAlgSpace X).toSchPseudofunctor) _
      (Pseudofunctor.ofPresheafMap.{u + 1}
        (inverseImageChartProductFstSpace A B).hom ≫
        Pseudofunctor.ofPresheafMap.{u + 1} (homOfStrongTrans A.object.v))
      (Pseudofunctor.ofPresheafMap.{u + 1}
        ((inverseImageChartProductFstSpace A B).hom ≫
          homOfStrongTrans A.object.v)) :=
  (Pseudofunctor.ofPresheafMapComp.{u + 1}
    (inverseImageChartProductFstSpace A B).hom
    (homOfStrongTrans A.object.v)).symm

private noncomputable def inverseImageChartProductSndIsoStep3 {X : AlgSpace.{u}}
    (A B : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor) :
    @Iso ((ofAlgSpace (AlgSpace.ofScheme.obj
        (inverseImageChartProductScheme A B))).toSchPseudofunctor ⟶
      (ofAlgSpace X).toSchPseudofunctor) _
      (Pseudofunctor.ofPresheafMap.{u + 1}
        ((inverseImageChartProductFstSpace A B).hom ≫
          homOfStrongTrans A.object.v))
      (Pseudofunctor.ofPresheafMap.{u + 1}
        ((inverseImageChartProductSndSpace A B).hom ≫
          homOfStrongTrans B.object.v)) :=
  eqToIso (congrArg
    (fun α : (AlgSpace.ofScheme.obj
        (inverseImageChartProductScheme A B)).obj ⟶ X.obj =>
      (Pseudofunctor.ofPresheafMap.{u + 1} α :
        (ofAlgSpace (AlgSpace.ofScheme.obj
          (inverseImageChartProductScheme A B))).toSchPseudofunctor ⟶
          (ofAlgSpace X).toSchPseudofunctor))
    (inverseImageChartProduct_presheaf_w A B))

private noncomputable def inverseImageChartProductSndIsoStep4 {X : AlgSpace.{u}}
    (A B : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor) :
    @Iso ((ofAlgSpace (AlgSpace.ofScheme.obj
        (inverseImageChartProductScheme A B))).toSchPseudofunctor ⟶
      (ofAlgSpace X).toSchPseudofunctor) _
      (Pseudofunctor.ofPresheafMap.{u + 1}
        ((inverseImageChartProductSndSpace A B).hom ≫
          homOfStrongTrans B.object.v))
      (Pseudofunctor.ofPresheafMap.{u + 1}
        (inverseImageChartProductSndSpace A B).hom ≫
        Pseudofunctor.ofPresheafMap.{u + 1} (homOfStrongTrans B.object.v)) :=
  Pseudofunctor.ofPresheafMapComp.{u + 1}
    (inverseImageChartProductSndSpace A B).hom
    (homOfStrongTrans B.object.v)

private noncomputable def inverseImageChartProductSndIsoStep5 {X : AlgSpace.{u}}
    (A B : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor) :
    @Iso ((ofAlgSpace (AlgSpace.ofScheme.obj
        (inverseImageChartProductScheme A B))).toSchPseudofunctor ⟶
      (ofAlgSpace X).toSchPseudofunctor) _
      (Pseudofunctor.ofPresheafMap.{u + 1}
        (inverseImageChartProductSndSpace A B).hom ≫
        Pseudofunctor.ofPresheafMap.{u + 1} (homOfStrongTrans B.object.v))
      (Pseudofunctor.ofPresheafMap.{u + 1}
        (inverseImageChartProductSndSpace A B).hom ≫ B.object.v) :=
  @Bicategory.whiskerLeftIso SchPseudofunctor.{u} _
    (ofAlgSpace (AlgSpace.ofScheme.obj
      (inverseImageChartProductScheme A B))).toSchPseudofunctor
    (ofAlgSpace B.object.V).toSchPseudofunctor
    (ofAlgSpace X).toSchPseudofunctor
    (Pseudofunctor.ofPresheafMap.{u + 1} (inverseImageChartProductSndSpace A B).hom)
    (Pseudofunctor.ofPresheafMap.{u + 1} (homOfStrongTrans B.object.v))
    B.object.v
    (mapNatTransHomOfStrongTransIso B.object.v)

/-- The second site arrow from the chart product to `B`, with underlying algebraic-space
map the second projection and invertible modification obtained by transporting the first
projection's modification along the presheaf pullback equation over `X`. -/
noncomputable def inverseImageChartProductSnd {X : AlgSpace.{u}}
    (A B : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor) :
    EtaleSiteHom (inverseImageChartProductObject A B) B.object :=
  ⟨inverseImageChartProductSndSpace A B,
    inverseImageChartProductSndIsoStep1 A B ≪≫
      inverseImageChartProductSndIsoStep2 A B ≪≫
      inverseImageChartProductSndIsoStep3 A B ≪≫
      inverseImageChartProductSndIsoStep4 A B ≪≫
      inverseImageChartProductSndIsoStep5 A B⟩

/-- The underlying algebraic-space map of the first site arrow from the chart product
is the first projection. -/
private theorem inverseImageChartProductFst_φ {X : AlgSpace.{u}}
    (A B : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor) :
    (inverseImageChartProductFst A B).φ = inverseImageChartProductFstSpace A B :=
  rfl

/-- The underlying algebraic-space map of the second site arrow from the chart product
is the second projection. -/
private theorem inverseImageChartProductSnd_φ {X : AlgSpace.{u}}
    (A B : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor) :
    (inverseImageChartProductSnd A B).φ = inverseImageChartProductSndSpace A B :=
  rfl

/-- The chart scheme of the chart product data is the chart product scheme. -/
private theorem inverseImageChartProductData_U {X : AlgSpace.{u}}
    (A B : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor) :
    (inverseImageChartProductData A B).U = inverseImageChartProductScheme A B :=
  rfl

/-- The chart object of the chart product data is the chart product object. -/
private theorem inverseImageChartProductData_object {X : AlgSpace.{u}}
    (A B : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor) :
    (inverseImageChartProductData A B).object =
      inverseImageChartProductObject A B :=
  rfl

/-- The underlying presheaf map of the first projection is the first scheme projection
followed by the inverse chart isomorphism of `A`. -/
private theorem inverseImageChartProductFstSpace_hom {X : AlgSpace.{u}}
    (A B : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor) :
    (inverseImageChartProductFstSpace A B).hom =
      yoneda.map (inverseImageChartProductFstScheme A B) ≫ A.chart.inv.hom :=
  rfl

/-- The underlying presheaf map of the second projection is the second scheme projection
followed by the inverse chart isomorphism of `B`. -/
private theorem inverseImageChartProductSndSpace_hom {X : AlgSpace.{u}}
    (A B : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor) :
    (inverseImageChartProductSndSpace A B).hom =
      yoneda.map (inverseImageChartProductSndScheme A B) ≫ B.chart.inv.hom :=
  rfl

/-- The underlying presheaf map of the first site arrow from the chart product is the
first scheme projection followed by the inverse chart isomorphism of `A`. -/
private theorem inverseImageChartProductFst_φ_hom {X : AlgSpace.{u}}
    (A B : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor) :
    (inverseImageChartProductFst A B).φ.hom =
      yoneda.map (inverseImageChartProductFstScheme A B) ≫ A.chart.inv.hom :=
  rfl

/-- The underlying presheaf map of the second site arrow from the chart product is the
second scheme projection followed by the inverse chart isomorphism of `B`. -/
private theorem inverseImageChartProductSnd_φ_hom {X : AlgSpace.{u}}
    (A B : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor) :
    (inverseImageChartProductSnd A B).φ.hom =
      yoneda.map (inverseImageChartProductSndScheme A B) ≫ B.chart.inv.hom :=
  rfl

end HodgeAtoms.Stack
