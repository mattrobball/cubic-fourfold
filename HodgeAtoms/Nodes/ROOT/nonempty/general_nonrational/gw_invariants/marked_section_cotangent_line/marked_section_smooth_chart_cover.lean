module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import TauCeti.AlgebraicGeometry.Morphisms.RelativeDimension
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.RelativeDifferentialChart
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.schemeMap
public import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_object_site
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map

import StacksFrontier.AlgebraicGeometry.Scheme.Immersion.Monomorphism
import Mathlib.AlgebraicGeometry.ResidueField
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import TauCeti.CategoryTheory.Sites.Descent.Discrete
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence.bicategoricalEquivalence_hom_app_obj
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points.api
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition_public.mapNatTransHomOfStrongTransIso
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.two_fibre_product_fst_is_representable_with
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_section_cancellation_public.isRepresentableEtale_of_presheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.scheme_stack_map_open_immersion_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.iso_isEtaleSpaceHom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api

public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack

universe u

namespace HodgeAtoms

/-- Vertical composition `f.vcomp g` of strong transformations agrees with bicategorical
composition `f ≫ g`. Proved on abstract variables to avoid unfolding concrete composites. -/
private theorem vcomp_eq_comp {F G H : SchPseudofunctor.{u}} (f : F ⟶ G) (g : G ⟶ H) :
    f.vcomp g = f ≫ g :=
  rfl

/-- Fibrewise comparison for a section of a space representation lifted through its
bicategorical equivalence: evaluating `R.equiv` on the induced presheaf morphism agrees up to
isomorphism with evaluating the lift `L` into the 2-fibre product. -/
private noncomputable def spaceRep_equiv_section_iso
    {F G : SchPseudofunctor.{u}} {f : F ⟶ G} {T : Scheme.{u}}
    {t : (schemeStack T).toSchPseudofunctor ⟶ G}
    (R : SpaceRep f t)
    (L : (schemeStack T).toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} f t)
    (s_space : yoneda.obj T ⟶ R.space)
    (e_s : HodgeAtoms.Stack.ofPresheafHom s_space ≅ L ≫ R.bicategoricalEquivalence.inv)
    (b : Scheme.{u}ᵒᵖ) (φ : b.unop ⟶ T) :
    (R.equiv b).obj (ULift.up (Discrete.mk (s_space.app b φ))) ≅
      (L.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk φ)) := by
  have h1 :
      (R.equiv b).obj (ULift.up (Discrete.mk (s_space.app b φ))) =
        (R.bicategoricalEquivalence.hom.app ⟨b⟩).toFunctor.obj
          (((HodgeAtoms.Stack.ofPresheafHom s_space).app ⟨b⟩).toFunctor.obj
            (ULift.up (Discrete.mk φ))) :=
    (SpaceRep.bicategoricalEquivalence_hom_app_obj R b
      (ULift.up (Discrete.mk (s_space.app b φ)))).symm
  let e1 :
      (((HodgeAtoms.Stack.ofPresheafHom s_space).app ⟨b⟩).toFunctor.obj
        (ULift.up (Discrete.mk φ))) ≅
      (R.bicategoricalEquivalence.inv.app ⟨b⟩).toFunctor.obj
        ((L.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk φ))) :=
    (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e_s ⟨b⟩)).app
      (ULift.up (Discrete.mk φ))
  let e2 :
      (R.bicategoricalEquivalence.hom.app ⟨b⟩).toFunctor.obj
        ((R.bicategoricalEquivalence.inv.app ⟨b⟩).toFunctor.obj
          ((L.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk φ)))) ≅
      (L.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk φ)) :=
    (Cat.Hom.toNatIso
      (Pseudofunctor.StrongTrans.isoApp R.bicategoricalEquivalence.counit ⟨b⟩)).app
      ((L.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk φ)))
  exact eqToIso h1 ≪≫
    (R.bicategoricalEquivalence.hom.app ⟨b⟩).toFunctor.mapIso e1 ≪≫ e2

/-- Purely bicategorical assembly of the 2-commutativity isomorphism for the relative
differential chart square. -/
private noncomputable def bicat_chartSquare_iso {B : Type*} [Bicategory B]
    {W₀ W₁ W₂ W₃ W₄ W₅ W₆ W₇ : B}
    (iU : W₀ ⟶ W₁) (aa : W₁ ⟶ W₂) (ehom : W₂ ⟶ W₃)
    (pfst : W₃ ⟶ W₄) (psnd : W₃ ⟶ W₅) (π' : W₄ ⟶ W₆) (t' : W₅ ⟶ W₆)
    (rBase : W₂ ⟶ W₅) (chInv : W₅ ⟶ W₇) (vObj : W₇ ⟶ W₆)
    (uwq : W₀ ⟶ W₅) (φHom : W₀ ⟶ W₇)
    (lhs rhs : W₀ ⟶ W₆)
    (e_two : pfst ≫ π' ≅ psnd ≫ t')
    (e_base : ehom ≫ psnd ≅ rBase)
    (e_top : iU ≫ (aa ≫ rBase) ≅ uwq)
    (ht : t' = chInv ≫ vObj)
    (e_phi : uwq ≫ chInv ≅ φHom)
    (hL : φHom ≫ vObj = lhs)
    (hR : (iU ≫ (aa ≫ (ehom ≫ pfst))) ≫ π' = rhs) :
    lhs ≅ rhs := by
  subst hL
  subst hR
  subst ht
  have e : (iU ≫ (aa ≫ (ehom ≫ pfst))) ≫ π' ≅ φHom ≫ vObj :=
    (α_ iU (aa ≫ (ehom ≫ pfst)) π') ≪≫
    Bicategory.whiskerLeftIso iU (α_ aa (ehom ≫ pfst) π') ≪≫
    Bicategory.whiskerLeftIso iU (Bicategory.whiskerLeftIso aa (α_ ehom pfst π')) ≪≫
    Bicategory.whiskerLeftIso iU (Bicategory.whiskerLeftIso aa (Bicategory.whiskerLeftIso ehom e_two)) ≪≫
    Bicategory.whiskerLeftIso iU (Bicategory.whiskerLeftIso aa
      ((α_ ehom psnd (chInv ≫ vObj)).symm ≪≫ Bicategory.whiskerRightIso e_base (chInv ≫ vObj))) ≪≫
    Bicategory.whiskerLeftIso iU (α_ aa rBase (chInv ≫ vObj)).symm ≪≫
    (α_ iU (aa ≫ rBase) (chInv ≫ vObj)).symm ≪≫
    (α_ (iU ≫ (aa ≫ rBase)) chInv vObj).symm ≪≫
    Bicategory.whiskerRightIso (Bicategory.whiskerRightIso e_top chInv ≪≫ e_phi) vObj
  exact e.symm

/-- Purely bicategorical assembly of the 2-commutativity isomorphism between the lifted
section map into the smooth open chart and the pulled-back marked section. -/
private noncomputable def bicat_sectionLift_iso {B : Type*} [Bicategory B]
    {W₀ W₁ W₂ W₃ W₄ W₅ W₆ W₇ : B}
    (hMap : W₀ ⟶ W₁) (iU : W₁ ⟶ W₂) (aa : W₂ ⟶ W₃)
    (ehom : W₃ ⟶ W₄) (einv : W₄ ⟶ W₃) (pfst : W₄ ⟶ W₅)
    (gMap : W₀ ⟶ W₆) (sMap : W₆ ⟶ W₃) (L : W₆ ⟶ W₄)
    (t' : W₆ ⟶ W₇) (σ' : W₇ ⟶ W₅)
    (gt : W₀ ⟶ W₇)
    (e_sq : (hMap ≫ iU) ≫ aa ≅ gMap ≫ sMap)
    (e_s : sMap ≅ L ≫ einv)
    (e_counit : einv ≫ ehom ≅ 𝟙 W₄)
    (e_fst : L ≫ pfst ≅ t' ≫ σ')
    (hg_eq : gMap ≫ t' = gt) :
    hMap ≫ (iU ≫ (aa ≫ (ehom ≫ pfst))) ≅ gt ≫ σ' := by
  subst hg_eq
  exact
    (α_ hMap iU (aa ≫ (ehom ≫ pfst))).symm ≪≫
    (α_ (hMap ≫ iU) aa (ehom ≫ pfst)).symm ≪≫
    Bicategory.whiskerRightIso e_sq (ehom ≫ pfst) ≪≫
    (α_ gMap sMap (ehom ≫ pfst)) ≪≫
    Bicategory.whiskerLeftIso gMap (Bicategory.whiskerRightIso e_s (ehom ≫ pfst)) ≪≫
    Bicategory.whiskerLeftIso gMap (α_ L einv (ehom ≫ pfst)) ≪≫
    Bicategory.whiskerLeftIso gMap (Bicategory.whiskerLeftIso L (α_ einv ehom pfst).symm) ≪≫
    Bicategory.whiskerLeftIso gMap
      (Bicategory.whiskerLeftIso L (Bicategory.whiskerRightIso e_counit pfst ≪≫ λ_ pfst)) ≪≫
    Bicategory.whiskerLeftIso gMap e_fst ≪≫
    (α_ gMap t' σ').symm

/-- The scheme-stack morphism `schemeStackMap f` is isomorphic (in fact equal) to
`ofPresheafHom (yoneda.map f)` as a 1-morphism between scheme stacks. -/
private noncomputable def schemeStackMap_iso_ofPresheafHom {U V : Scheme.{u}} (f : U ⟶ V) :
    (show (schemeStack U).toSchPseudofunctor ⟶ (schemeStack V).toSchPseudofunctor
        from HodgeAtoms.schemeStackMap f) ≅
      HodgeAtoms.Stack.ofPresheafHom (yoneda.map f) :=
  eqToIso (HodgeAtoms.schemeStackMap_def f)

/-- Given a space representation `R` of `C ×_S c.U`, an étale presentation `a` of `R.space`,
and an open `Uw` of `a.U` on which `Uw.ι ≫ q` is smooth of relative dimension one, the
composite `Uw ⟶ a.U ⟶ R.space ⟶ C` is representable étale and fits into a relative
differential chart over `c` whose scheme map is smooth of relative dimension one. -/
private theorem markedSection_relChart_exists
    {S C : StackInGroupoids.{u}}
    (hS : IsDeligneMumford S) (hC : IsDeligneMumford C)
    (π : StackInGroupoids.Hom C S)
    (c : SchemeChartEtaleObjectData S.toSchPseudofunctor)
    (R : SpaceRep π c.toX) (a : EtalePresentation R.space)
    (Uw : a.U.Opens)
    (hUw_smooth : SmoothOfRelativeDimension 1 (Uw.ι ≫ yoneda.preimage (a.a ≫ R.toBase))) :
    let π' : C.toSchPseudofunctor ⟶ S.toSchPseudofunctor := π
    let t' : (schemeStack c.U).toSchPseudofunctor ⟶ S.toSchPseudofunctor := c.toX
    let X_sp : AlgSpace.{u} := ⟨R.space, R.isAlgebraicSpace⟩
    let iU : (schemeStack Uw.toScheme).toSchPseudofunctor ⟶ (schemeStack a.U).toSchPseudofunctor :=
      HodgeAtoms.schemeStackMap Uw.ι
    let aa : (schemeStack a.U).toSchPseudofunctor ⟶ (ofAlgSpace X_sp).toSchPseudofunctor :=
      HodgeAtoms.Stack.ofPresheafHom a.a
    let ehom : (ofAlgSpace X_sp).toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} π' t' :=
      R.bicategoricalEquivalence.hom
    let pfst : TauCeti.Stack.twoFiberProduct.{u + 1, u} π' t' ⟶ C.toSchPseudofunctor :=
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} π' t'
    let u : (schemeStack Uw.toScheme).toSchPseudofunctor ⟶ C.toSchPseudofunctor :=
      iU ≫ (aa ≫ (ehom ≫ pfst))
    ∃ (hu : IsRepresentableWith (HoldsViaSome @Etale) u)
      (relChart : RelativeDifferentialChart (f := π) (hX := hC) (hY := hS)),
      relChart.source =
        { object := { V := AlgSpace.ofScheme.obj Uw.toScheme, v := u, isEtale := hu }
          U := Uw.toScheme
          chart := Iso.refl _ } ∧
      SmoothOfRelativeDimension 1 relChart.schemeMap := by
  intro π' t' X_sp iU aa ehom pfst u
  let q : a.U ⟶ c.U := yoneda.preimage (a.a ≫ R.toBase)
  have hq : yoneda.map q = a.a ≫ R.toBase := yoneda.map_preimage _
  have ht_et : IsRepresentableWith (HoldsViaSome @Etale) c.toX := by
    have hch : IsEtaleSpaceHom c.chart.inv := HodgeAtoms.Stack.iso_isEtaleSpaceHom c.chart.symm
    have hch_rep : IsRepresentableWith (HoldsViaSome @Etale)
        (show (schemeStack c.U).toSchPseudofunctor.StrongTrans (ofAlgSpace c.object.V).toSchPseudofunctor
          from HodgeAtoms.Stack.ofPresheafHom c.chart.inv.hom) :=
      (HodgeAtoms.Stack.isEtaleSpaceHom_iff c.chart.inv).1 hch
    exact HodgeAtoms.Stack.compositionRepresentableEtale _ _ hch_rep c.object.isEtale
  have hp₁_et : IsRepresentableWith (HoldsViaSome @Etale) (ehom ≫ pfst) := by
    have hfst : IsRepresentableWith (HoldsViaSome @Etale) pfst :=
      HodgeAtoms.Stack.twoFiberProductFst_isRepresentableWith_gen π' t'
        C.isGroupoid (schemeStack c.U).isGroupoid ht_et
    have h := HodgeAtoms.Stack.IsRepresentableWith.comp_equivalence R.bicategoricalEquivalence hfst
    rw [vcomp_eq_comp] at h
    exact h
  have ha_et : IsRepresentableWith (HoldsViaSome @Etale) aa :=
    HodgeAtoms.Stack.isRepresentableEtale_of_presheaf (W := X_sp) a.a a.isEtaleAtlas.etale
  have hUw_et : IsRepresentableWith (HoldsViaSome @Etale) iU :=
    HodgeAtoms.Stack.schemeStackMap_openImmersion_representableEtale Uw.ι
  have hu : IsRepresentableWith (HoldsViaSome @Etale) u := by
    have h1 := HodgeAtoms.Stack.compositionRepresentableEtale _ _ ha_et hp₁_et
    rw [vcomp_eq_comp] at h1
    have h2 := HodgeAtoms.Stack.compositionRepresentableEtale _ _ hUw_et h1
    rw [vcomp_eq_comp] at h2
    exact h2
  let uObj : AlgebraicSpaceEtaleObject C.toSchPseudofunctor :=
    { V := AlgSpace.ofScheme.obj Uw.toScheme, v := u, isEtale := hu }
  let uChart : SchemeChartEtaleObjectData C.toSchPseudofunctor :=
    { object := uObj, U := Uw.toScheme, chart := Iso.refl _ }
  let φ_sp : AlgSpace.ofScheme.obj Uw.toScheme ⟶ c.object.V :=
    AlgSpace.ofScheme.map (Uw.ι ≫ q) ≫ c.chart.inv
  let e_top :
      iU ≫ (aa ≫ (HodgeAtoms.Stack.ofPresheafHom R.toBase :
        (ofAlgSpace X_sp).toSchPseudofunctor ⟶ (schemeStack c.U).toSchPseudofunctor)) ≅
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (Uw.ι ≫ q)) :
        (schemeStack Uw.toScheme).toSchPseudofunctor ⟶ (schemeStack c.U).toSchPseudofunctor) :=
    Bicategory.whiskerRightIso (schemeStackMap_iso_ofPresheafHom Uw.ι) _ ≪≫
    Bicategory.whiskerLeftIso (HodgeAtoms.Stack.ofPresheafHom (yoneda.map Uw.ι))
      ((Pseudofunctor.ofPresheafMapComp.{u + 1} a.a R.toBase).symm ≪≫
        eqToIso (congrArg HodgeAtoms.Stack.ofPresheafHom hq.symm)) ≪≫
    (Pseudofunctor.ofPresheafMapComp.{u + 1} (yoneda.map Uw.ι) (yoneda.map q)).symm ≪≫
    eqToIso (congrArg HodgeAtoms.Stack.ofPresheafHom (yoneda.map_comp Uw.ι q).symm)
  have h_phi_eq : yoneda.map (Uw.ι ≫ q) ≫ c.chart.inv.hom = φ_sp.hom := by
    dsimp only [φ_sp]
    rw [← AlgSpace.ofScheme_map_hom]
    rfl
  let e_phi :
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (Uw.ι ≫ q)) :
        (schemeStack Uw.toScheme).toSchPseudofunctor ⟶ (schemeStack c.U).toSchPseudofunctor) ≫
        (HodgeAtoms.Stack.ofPresheafHom c.chart.inv.hom :
          (schemeStack c.U).toSchPseudofunctor ⟶ (ofAlgSpace c.object.V).toSchPseudofunctor) ≅
      (HodgeAtoms.Stack.ofPresheafHom φ_sp.hom :
        (schemeStack Uw.toScheme).toSchPseudofunctor ⟶ (ofAlgSpace c.object.V).toSchPseudofunctor) :=
    (Pseudofunctor.ofPresheafMapComp.{u + 1} (yoneda.map (Uw.ι ≫ q)) c.chart.inv.hom).symm ≪≫
    eqToIso (congrArg HodgeAtoms.Stack.ofPresheafHom h_phi_eq)
  have ht_eq : t' = (HodgeAtoms.Stack.ofPresheafHom c.chart.inv.hom :
      (schemeStack c.U).toSchPseudofunctor ⟶ (ofAlgSpace c.object.V).toSchPseudofunctor) ≫ c.object.v :=
    vcomp_eq_comp (HodgeAtoms.Stack.ofPresheafHom c.chart.inv.hom) c.object.v
  let sq_iso :
      @Iso ((ofAlgSpace uObj.V).toSchPseudofunctor ⟶ S.toSchPseudofunctor)
        (Pseudofunctor.StrongTrans.homCategory)
        (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom φ_sp.hom) c.object.v)
        (Pseudofunctor.StrongTrans.vcomp uObj.v π) :=
    bicat_chartSquare_iso
      (iU := iU) (aa := aa) (ehom := ehom) (pfst := pfst)
      (psnd := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π' t')
      (π' := π') (t' := t')
      (rBase := HodgeAtoms.Stack.ofPresheafHom R.toBase)
      (chInv := HodgeAtoms.Stack.ofPresheafHom c.chart.inv.hom)
      (vObj := c.object.v)
      (uwq := HodgeAtoms.Stack.ofPresheafHom (yoneda.map (Uw.ι ≫ q)))
      (φHom := HodgeAtoms.Stack.ofPresheafHom φ_sp.hom)
      (lhs := Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom φ_sp.hom) c.object.v)
      (rhs := Pseudofunctor.StrongTrans.vcomp u π)
      (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} π' t')
      (SpaceRep.bicategoricalEquivalenceToBase R)
      e_top ht_eq e_phi
      (vcomp_eq_comp (HodgeAtoms.Stack.ofPresheafHom φ_sp.hom) c.object.v).symm
      (vcomp_eq_comp u π').symm
  let sq : ((sectionPairFunctor π hS hC).obj c.object).obj.obj (op uObj) := ⟨φ_sp, sq_iso⟩
  let relChart : RelativeDifferentialChart (f := π) (hX := hC) (hY := hS) :=
    { source := uChart, target := c, square := sq }
  have hschemeMap : relChart.schemeMap = Uw.ι ≫ q := by
    apply yoneda.map_injective
    have hy := HodgeAtoms.Stack.relativeChartMap_yonedaMap π hC hS uChart c sq
    change yoneda.map (relativeChartMap π hC hS uChart c sq) = _
    rw [hy]
    have hch : c.chart.inv.hom ≫ c.chart.hom.hom = 𝟙 _ :=
      congrArg (fun k => k.hom) c.chart.inv_hom_id
    dsimp only [uChart, sq, φ_sp]
    change 𝟙 _ ≫ ((AlgSpace.ofScheme.map (Uw.ι ≫ q)).hom ≫ c.chart.inv.hom) ≫ c.chart.hom.hom = _
    rw [Category.id_comp, Category.assoc, hch, Category.comp_id, AlgSpace.ofScheme_map_hom]
  have hsmoothMap : SmoothOfRelativeDimension 1 relChart.schemeMap := by
    rw [hschemeMap]
    exact hUw_smooth
  exact ⟨hu, relChart, rfl, hsmoothMap⟩

/-- Given a section `σ` of `π` up to 2-isomorphism, a space representation `R` of `C ×_S T`,
an étale presentation `a` of `R.space`, and an open `Uw` of `a.U` containing all residue-field
points lying over `σ`, base-changing the induced section `h_T ⟶ R.space` along `a` produces an
étale surjective cover `g : Z ⟶ T` and a lift `h' : Z ⟶ Uw` fitting into a 2-commutative
square with `σ`. -/
private theorem markedSection_etaleCover_lift_exists
    {S C : StackInGroupoids.{u}}
    (π : StackInGroupoids.Hom C S) (σ : StackInGroupoids.Hom S C)
    (hsec :
      let σ' : S.toSchPseudofunctor ⟶ C.toSchPseudofunctor := σ
      let π' : C.toSchPseudofunctor ⟶ S.toSchPseudofunctor := π
      Nonempty (σ' ≫ π' ≅ 𝟙 S.toSchPseudofunctor))
    {T : Scheme.{u}}
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans S.toSchPseudofunctor)
    (R : SpaceRep π t) (a : EtalePresentation R.space)
    (Uw : a.U.Opens)
    (hUw_mem : ∀ x : a.U,
      let W := Spec (a.U.residueField x)
      let z := (R.equiv (Opposite.op W)).obj
        ⟨⟨a.a.app (Opposite.op W) (a.U.fromSpecResidueField x)⟩⟩
      Nonempty (z.fst ≅ (σ.app ⟨Opposite.op W⟩).toFunctor.obj
        ((t.app ⟨Opposite.op W⟩).toFunctor.obj z.snd)) →
      x ∈ Uw) :
    let π' : C.toSchPseudofunctor ⟶ S.toSchPseudofunctor := π
    let t' : (schemeStack T).toSchPseudofunctor ⟶ S.toSchPseudofunctor := t
    let X_sp : AlgSpace.{u} := ⟨R.space, R.isAlgebraicSpace⟩
    let iU : (schemeStack Uw.toScheme).toSchPseudofunctor ⟶ (schemeStack a.U).toSchPseudofunctor :=
      HodgeAtoms.schemeStackMap Uw.ι
    let aa : (schemeStack a.U).toSchPseudofunctor ⟶ (ofAlgSpace X_sp).toSchPseudofunctor :=
      HodgeAtoms.Stack.ofPresheafHom a.a
    let ehom : (ofAlgSpace X_sp).toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} π' t' :=
      R.bicategoricalEquivalence.hom
    let pfst : TauCeti.Stack.twoFiberProduct.{u + 1, u} π' t' ⟶ C.toSchPseudofunctor :=
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} π' t'
    let u : (schemeStack Uw.toScheme).toSchPseudofunctor ⟶ C.toSchPseudofunctor :=
      iU ≫ (aa ≫ (ehom ≫ pfst))
    ∃ (Z : Scheme.{u}) (g : Z ⟶ T) (_ : Etale g) (_ : Surjective g) (h' : Z ⟶ Uw.toScheme),
      Nonempty
        ((show (schemeStack Z).toSchPseudofunctor ⟶ (schemeStack Uw.toScheme).toSchPseudofunctor
            from HodgeAtoms.schemeStackMap h') ≫
          u ≅
        (show (schemeStack Z).toSchPseudofunctor ⟶ S.toSchPseudofunctor
            from (HodgeAtoms.schemeStackMap g).vcomp t) ≫
          (show S.toSchPseudofunctor ⟶ C.toSchPseudofunctor from σ)) := by
  intro π' t' X_sp iU aa ehom pfst u
  let σ' : S.toSchPseudofunctor ⟶ C.toSchPseudofunctor := σ
  obtain ⟨e_sec⟩ := hsec
  let α_sec : (t' ≫ σ') ≫ π' ≅ 𝟙 (schemeStack T).toSchPseudofunctor ≫ t' :=
    (α_ t' σ' π') ≪≫ Bicategory.whiskerLeftIso t' e_sec ≪≫ (ρ_ t') ≪≫ (λ_ t').symm
  let L : (schemeStack T).toSchPseudofunctor ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} π' t' :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} π' t' (t' ≫ σ') (𝟙 _) α_sec
  let s_strong : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T) ⟶
      Pseudofunctor.ofPresheaf.{u + 1} R.space :=
    L ≫ R.bicategoricalEquivalence.inv
  let s_space : yoneda.obj T ⟶ R.space := HodgeAtoms.Stack.homOfStrongTrans s_strong
  let e_s : HodgeAtoms.Stack.ofPresheafHom s_space ≅ L ≫ R.bicategoricalEquivalence.inv :=
    HodgeAtoms.Stack.mapNatTransHomOfStrongTransIso s_strong
  have hs_ret : s_space ≫ R.toBase = 𝟙 (yoneda.obj T) := by
    ext b φ
    change R.toBase.app b (s_space.app b φ) = φ
    rw [SpaceRep.toBase_app R b (s_space.app b φ), SpaceRep.objOf_eq R (s_space.app b φ)]
    let e := spaceRep_equiv_section_iso R L s_space e_s b φ
    have hsnd :
        Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b
          ((R.equiv b).obj (ULift.up (Discrete.mk (s_space.app b φ)))).snd =
        Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b
          ((L.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk φ))).snd :=
      Pseudofunctor.ofPresheaf.eq_of_hom e.hom.snd
    rw [hsnd]
    rw [TauCeti.Stack.twoFiberProduct.lift_app_toFunctor.{u + 1, u}]
    rfl
  have : Mono s_space := (SplitMono.mk R.toBase hs_ret).mono
  let hr := a.isEtaleAtlas.relativelyRepresentable
  let Z : Scheme.{u} := hr.pullback s_space
  let g : Z ⟶ T := hr.snd s_space
  let h : Z ⟶ a.U := hr.fst' s_space
  have hg_et : Etale g := a.isEtaleAtlas.etale_snd s_space
  have hg_surj : Surjective g := a.isEtaleAtlas.surjective_snd s_space
  have hsq : IsPullback (yoneda.map h) (yoneda.map g) a.a s_space := hr.isPullback' s_space
  have hcomm : yoneda.map h ≫ a.a = yoneda.map g ≫ s_space := hsq.w
  have : Mono (yoneda.map h) := hsq.mono_fst_of_mono
  have : Mono h := Functor.mono_of_mono_map yoneda (inferInstance : Mono (yoneda.map h))
  have hland : ∀ z : Z, h.base z ∈ (Uw : Set a.U) := by
    intro z
    let x : a.U := h.base z
    let W_x : Scheme.{u} := Spec (a.U.residueField x)
    let P_x : Scheme.{u} := Limits.pullback h (a.U.fromSpecResidueField x)
    have hmono : Mono (Limits.pullback.snd h (a.U.fromSpecResidueField x)) :=
      (IsPullback.of_hasPullback h (a.U.fromSpecResidueField x)).mono_snd_of_mono
    have hne : Nonempty P_x := by
      let lift_z : Spec (Z.residueField z) ⟶ P_x :=
        Limits.pullback.lift (Z.fromSpecResidueField z) (Spec.map (h.residueFieldMap z))
          (AlgebraicGeometry.Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField h z).symm
      have : Nonempty (Spec (Z.residueField z)) := inferInstance
      exact ⟨lift_z.base (Classical.arbitrary _)⟩
    have : IsIso (Limits.pullback.snd h (a.U.fromSpecResidueField x)) :=
      @Stacks.AlgebraicGeometry.isIso_of_mono_to_spec_field (a.U.residueField x) _ P_x
        (Limits.pullback.snd h (a.U.fromSpecResidueField x)) hmono hne
    let φ : W_x ⟶ Z :=
      inv (Limits.pullback.snd h (a.U.fromSpecResidueField x)) ≫
        Limits.pullback.fst h (a.U.fromSpecResidueField x)
    have hφ : φ ≫ h = a.U.fromSpecResidueField x := by
      dsimp [φ]
      rw [Category.assoc, Limits.pullback.condition, IsIso.inv_hom_id_assoc]
    have hpt : a.a.app (op W_x) (a.U.fromSpecResidueField x) = s_space.app (op W_x) (φ ≫ g) := by
      have hcomm_app := congrArg (fun η : yoneda.obj Z ⟶ R.space => η.app (op W_x) φ) hcomm
      simpa [hφ] using hcomm_app
    let z_pt := (R.equiv (op W_x)).obj (ULift.up (Discrete.mk (a.a.app (op W_x) (a.U.fromSpecResidueField x))))
    have hz_eq : z_pt = (R.equiv (op W_x)).obj (ULift.up (Discrete.mk (s_space.app (op W_x) (φ ≫ g)))) := by
      dsimp [z_pt]
      rw [hpt]
    let e_z : z_pt ≅ (L.app ⟨op W_x⟩).toFunctor.obj (ULift.up (Discrete.mk (φ ≫ g))) :=
      eqToIso hz_eq ≪≫ spaceRep_equiv_section_iso R L s_space e_s (op W_x) (φ ≫ g)
    have hL_obj :
        (L.app ⟨op W_x⟩).toFunctor.obj (ULift.up (Discrete.mk (φ ≫ g))) =
          (TauCeti.Stack.twoFiberProduct.liftApp.{u + 1, u} π' t' (t' ≫ σ') (𝟙 _) α_sec ⟨op W_x⟩).obj
            (ULift.up (Discrete.mk (φ ≫ g))) := by
      rw [TauCeti.Stack.twoFiberProduct.lift_app_toFunctor.{u + 1, u}]
    have hsnd_eq : z_pt.snd = ULift.up (Discrete.mk (φ ≫ g)) := by
      have h1 :
          Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) (op W_x) z_pt.snd =
          Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) (op W_x)
            ((L.app ⟨op W_x⟩).toFunctor.obj (ULift.up (Discrete.mk (φ ≫ g)))).snd :=
        Pseudofunctor.ofPresheaf.eq_of_hom e_z.hom.snd
      rw [hL_obj] at h1
      exact (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) (op W_x)).injective h1
    have hfst_iso :
        z_pt.fst ≅
          (σ.app ⟨op W_x⟩).toFunctor.obj ((t.app ⟨op W_x⟩).toFunctor.obj z_pt.snd) := by
      let e_fst : z_pt.fst ≅ ((L.app ⟨op W_x⟩).toFunctor.obj (ULift.up (Discrete.mk (φ ≫ g)))).fst :=
        { hom := e_z.hom.fst
          inv := e_z.inv.fst
          hom_inv_id := congrArg (fun k => k.fst) e_z.hom_inv_id
          inv_hom_id := congrArg (fun k => k.fst) e_z.inv_hom_id }
      have hfst_rhs :
          ((L.app ⟨op W_x⟩).toFunctor.obj (ULift.up (Discrete.mk (φ ≫ g)))).fst =
            (σ.app ⟨op W_x⟩).toFunctor.obj ((t.app ⟨op W_x⟩).toFunctor.obj z_pt.snd) := by
        rw [hL_obj, hsnd_eq]
        rfl
      exact e_fst ≪≫ eqToIso hfst_rhs
    exact hUw_mem x ⟨hfst_iso⟩
  have hrange : Set.range h.base ⊆ (Uw : Set a.U) := by
    rintro _ ⟨z, rfl⟩
    exact hland z
  let h' : Z ⟶ Uw.toScheme :=
    AlgebraicGeometry.IsOpenImmersion.lift Uw.ι h (by simpa using hrange)
  have hh' : h' ≫ Uw.ι = h :=
    AlgebraicGeometry.IsOpenImmersion.lift_fac Uw.ι h (by simpa using hrange)
  have h_comp_eq : (yoneda.map h' ≫ yoneda.map Uw.ι) ≫ a.a = yoneda.map g ≫ s_space := by
    rw [← yoneda.map_comp, hh', hcomm]
  let hMap : (schemeStack Z).toSchPseudofunctor ⟶ (schemeStack Uw.toScheme).toSchPseudofunctor :=
    HodgeAtoms.schemeStackMap h'
  let gMap : (schemeStack Z).toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor :=
    HodgeAtoms.schemeStackMap g
  let sMap : (schemeStack T).toSchPseudofunctor ⟶ (ofAlgSpace X_sp).toSchPseudofunctor :=
    HodgeAtoms.Stack.ofPresheafHom s_space
  let e_sq : (hMap ≫ iU) ≫ aa ≅ gMap ≫ sMap :=
    Bicategory.whiskerRightIso
      (Bicategory.whiskerRightIso (schemeStackMap_iso_ofPresheafHom h') _ ≪≫
        Bicategory.whiskerLeftIso _ (schemeStackMap_iso_ofPresheafHom Uw.ι) ≪≫
        (Pseudofunctor.ofPresheafMapComp.{u + 1} (yoneda.map h') (yoneda.map Uw.ι)).symm)
      aa ≪≫
    (Pseudofunctor.ofPresheafMapComp.{u + 1} (yoneda.map h' ≫ yoneda.map Uw.ι) a.a).symm ≪≫
    eqToIso (congrArg HodgeAtoms.Stack.ofPresheafHom h_comp_eq) ≪≫
    Pseudofunctor.ofPresheafMapComp.{u + 1} (yoneda.map g) s_space ≪≫
    Bicategory.whiskerRightIso (schemeStackMap_iso_ofPresheafHom g).symm sMap
  let α :=
    bicat_sectionLift_iso
      (hMap := hMap) (iU := iU) (aa := aa) (ehom := ehom)
      (einv := R.bicategoricalEquivalence.inv) (pfst := pfst)
      (gMap := gMap) (sMap := sMap) (L := L) (t' := t') (σ' := σ')
      (gt := (HodgeAtoms.schemeStackMap g).vcomp t)
      e_sq e_s R.bicategoricalEquivalence.counit
      (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} π' t' (t' ≫ σ') (𝟙 _) α_sec)
      (vcomp_eq_comp gMap t').symm
  exact ⟨Z, g, hg_et, hg_surj, h', ⟨α⟩⟩

/-- Given a representable morphism `π : C ⟶ S` of Deligne–Mumford stacks with a section `σ`
up to 2-isomorphism such that every étale presentation of a base change to a scheme over `S`
is smooth of relative dimension one on an open neighbourhood of the section points, every
scheme chart `c` of `S` admits a smooth relative-dimension-one relative differential chart
over `c`, an étale surjective cover `g : Z ⟶ c.U`, and a lift `h' : Z ⟶ Uw` fitting into a
2-commutative square with `σ`. -/
@[blueprint "marked_section_smooth_chart_cover"]
theorem exists_markedSection_smoothChart_and_cover
    {S C : StackInGroupoids.{u}}
    (hS : IsDeligneMumford S) (hC : IsDeligneMumford C)
    (π : StackInGroupoids.Hom C S) (σ : StackInGroupoids.Hom S C)
    (hsec :
      let σ' : S.toSchPseudofunctor ⟶ C.toSchPseudofunctor := σ
      let π' : C.toSchPseudofunctor ⟶ S.toSchPseudofunctor := π
      Nonempty (σ' ≫ π' ≅ 𝟙 S.toSchPseudofunctor))
    (hfam : IsRepresentableWith (fun _ _ _ => True) π)
    (hsmooth : ∀ (T : Scheme.{u})
      (t : (schemeStack T).toSchPseudofunctor.StrongTrans S.toSchPseudofunctor)
      (R : SpaceRep π t) (a : EtalePresentation R.space),
      let q : a.U ⟶ T := yoneda.preimage (a.a ≫ R.toBase)
      ∃ U : a.U.Opens,
        (∀ x : a.U,
          let W := Spec (a.U.residueField x)
          let z := (R.equiv (Opposite.op W)).obj
            ⟨⟨a.a.app (Opposite.op W) (a.U.fromSpecResidueField x)⟩⟩
          Nonempty (z.fst ≅ (σ.app ⟨Opposite.op W⟩).toFunctor.obj
            ((t.app ⟨Opposite.op W⟩).toFunctor.obj z.snd)) →
          x ∈ U) ∧
        SmoothOfRelativeDimension 1 (U.ι ≫ q))
    (c : SchemeChartEtaleObjectData S.toSchPseudofunctor) :
    ∃ (Uw : Scheme.{u})
      (u : StackInGroupoids.Hom (schemeStack Uw) C)
      (hu : IsRepresentableWith (HoldsViaSome @Etale) u)
      (relChart : RelativeDifferentialChart (f := π) (hX := hC) (hY := hS))
      (_ : relChart.source =
        { object := { V := AlgSpace.ofScheme.obj Uw, v := u, isEtale := hu }
          U := Uw
          chart := Iso.refl _ })
      (_ : SmoothOfRelativeDimension 1 relChart.schemeMap)
      (Z : Scheme.{u}) (g : Z ⟶ c.U) (_ : Etale g) (_ : Surjective g)
      (h' : Z ⟶ Uw),
      Nonempty
        ((show (schemeStack Z).toSchPseudofunctor ⟶ (schemeStack Uw).toSchPseudofunctor
            from HodgeAtoms.schemeStackMap h') ≫
          (show (schemeStack Uw).toSchPseudofunctor ⟶ C.toSchPseudofunctor from u) ≅
        (show (schemeStack Z).toSchPseudofunctor ⟶ S.toSchPseudofunctor
            from (HodgeAtoms.schemeStackMap g).vcomp c.toX) ≫
          (show S.toSchPseudofunctor ⟶ C.toSchPseudofunctor from σ)) := by
  obtain ⟨R, -⟩ := hfam.2.2 c.U c.toX
  obtain ⟨A, aHom, haAtlas⟩ := R.isAlgebraicSpace.exists_etaleAtlas
  let a : EtalePresentation R.space := ⟨A, aHom, haAtlas⟩
  obtain ⟨Uw, hUw_mem, hUw_smooth⟩ := hsmooth c.U c.toX R a
  obtain ⟨hu, relChart, hsrc, hsmoothMap⟩ :=
    markedSection_relChart_exists hS hC π c R a Uw hUw_smooth
  obtain ⟨Z, g, hg_et, hg_surj, h', hα⟩ :=
    markedSection_etaleCover_lift_exists π σ hsec c.toX R a Uw hUw_mem
  exact ⟨Uw.toScheme, _, hu, relChart, hsrc, hsmoothMap, Z, g, hg_et, hg_surj, h', hα⟩

end HodgeAtoms
