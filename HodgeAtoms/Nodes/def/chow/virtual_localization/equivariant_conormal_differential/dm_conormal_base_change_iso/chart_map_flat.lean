module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProduct_universal
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.base_change_rep_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_surjective
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.representable_etale_cancellation
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.two_fibre_product_fst_is_representable_with
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_closed.scheme_stack_hom_representation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.two_fibre_product_deligne_mumford
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.relative_cotangent_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.uniqueness_aux.cover

public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».etale_chart_slice
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.chart_etale_object_data
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_functor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor.comparison_exists_unique.pullback_exists
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.stacks_08F4_dm_derived_pullback_qcoh_children.stacks_08F4_chart_scheme_stack_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms

/-- A morphism of schemes whose morphism of scheme stacks is representable with surjective
projections is surjective. -/
theorem surjective_of_isRepresentableWith_schemeStackMap {W T : Scheme.{u}} (φ : W ⟶ T)
    (h : IsRepresentableWith (HoldsViaSome @Surjective) (schemeStackMap φ)) :
    Surjective φ := by
  obtain ⟨R, hR⟩ := h.2.2 T (Pseudofunctor.StrongTrans.id _)
  obtain ⟨R', e, hto⟩ := diagonal_chart_cover_scheme_spaceRep φ
  have hR' : HoldsViaSome @Surjective R'.toBase := holdsViaSome_toBase_of_spaceRep_iso hR
  rw [hto] at hR'
  have hR'' : HoldsViaSome @Surjective (yoneda.map φ) :=
    (holdsViaSome_comp_iso_iff_aux (eqToIso e) (yoneda.map φ)).mp hR'
  obtain ⟨π, hπ⟩ := (holdsViaSome_iff_exists _).mp hR''
  have hcomp : π.a ≫ yoneda.map φ = yoneda.map (yoneda.preimage π.a ≫ φ) := by
    rw [Functor.map_comp, Functor.map_preimage]
  rw [hcomp, Functor.preimage_map] at hπ
  exact Surjective.of_comp (yoneda.preimage π.a) φ

/-- A flat morphism of Deligne–Mumford stacks is flat between étale scheme charts: if
`a : U' ⟶ X'` and `b : U ⟶ X` are étale and `φ : U' ⟶ U` lies over `f`, then `φ` is flat. -/
theorem flat_of_isFlatMorphismDMStacks_chart {X' X : StackInGroupoids.{u}}
    (hX' : IsDeligneMumford X') (hX : IsDeligneMumford X)
    (f : StackInGroupoids.Hom X' X) (hf : IsFlatMorphismDMStacks f)
    {U' U : Scheme.{u}} (a : StackInGroupoids.Hom (schemeStack U') X')
    (b : StackInGroupoids.Hom (schemeStack U) X)
    (ha : IsRepresentableWith (HoldsViaSome @Etale) a)
    (hb : IsRepresentableWith (HoldsViaSome @Etale) b) (φ : U' ⟶ U)
    (e : @Iso ((schemeStack U').toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (a.vcomp f) (Pseudofunctor.StrongTrans.vcomp (schemeStackMap φ) b)) :
    Flat φ := by
  have hbR : IsRepresentableWith (fun _ _ _ => True) b :=
    ⟨hb.1, hb.2.1, fun T t => ⟨(hb.2.2 T t).choose, trivial⟩⟩
  -- the fibre product of `f` with the chart of `X`, and an étale atlas of it
  have hFDM : IsDeligneMumford (twoFibreProductStack f b) :=
    twoFibreProductStack_isDeligneMumford f b hX' hX.isAlgebraicStack
      (schemeStack_isAlgebraicStack U) hbR
  obtain ⟨A, c, hcE, hcS⟩ := hFDM.exists_etale_atlas
  let fstF : StackInGroupoids.Hom (twoFibreProductStack f b) X' :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f b
  let sndF : StackInGroupoids.Hom (twoFibreProductStack f b) (schemeStack U) :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f b
  have hfstF : IsRepresentableWith (HoldsViaSome @Etale) fstF :=
    isRepresentableEtale_twoFiberProduct_fst hb X'.isGroupoid f
  -- the atlas is flat over the chart of `X`
  obtain ⟨σ, hσ, -⟩ := schemeStackHom_representation (c.vcomp sndF)
  have hσflat : Flat σ := by
    have h := hf.flat_of_test_atlas U b A c hcE hcS
    have h2 : homOfStrongTrans (X := yoneda.obj A) (Y := yoneda.obj U) (schemeStackMap σ) =
        yoneda.map σ := by
      ext d x
      rfl
    have h3 := (congrArg (fun t => yoneda.preimage
      (homOfStrongTrans (X := yoneda.obj A) (Y := yoneda.obj U) t)) hσ).trans
      (by rw [h2, Functor.preimage_map])
    exact h3 ▸ h
  -- the chart of `X'` maps to the fibre product
  obtain ⟨L, eA, eB, -⟩ := (twoFibreProduct_universal.{u, u + 1} f b
    (schemeStack U').toSchPseudofunctor).1 a (schemeStackMap φ) e
  let l : StackInGroupoids.Hom (schemeStack U') (twoFibreProductStack f b) := L
  -- the fibre product of the two charts over the fibre product, and an étale atlas of it
  have hcR : IsRepresentableWith (fun _ _ _ => True) c :=
    ⟨hcE.1, hcE.2.1, fun T t => ⟨(hcE.2.2 T t).choose, trivial⟩⟩
  have hPDM : IsDeligneMumford (twoFibreProductStack l c) :=
    twoFibreProductStack_isDeligneMumford l c (schemeStack_isDeligneMumford U')
      hFDM.isAlgebraicStack (schemeStack_isAlgebraicStack A) hcR
  obtain ⟨V, d, hdE, hdS⟩ := hPDM.exists_etale_atlas
  let fstP : StackInGroupoids.Hom (twoFibreProductStack l c) (schemeStack U') :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} l c
  let sndP : StackInGroupoids.Hom (twoFibreProductStack l c) (schemeStack A) :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} l c
  have hfstPE : IsRepresentableWith (HoldsViaSome @Etale) fstP :=
    isRepresentableEtale_twoFiberProduct_fst hcE (schemeStack U').isGroupoid l
  have hfstPS : IsRepresentableWith (HoldsViaSome @Surjective) fstP :=
    twoFiberProductFst_isRepresentableWith_gen l c (schemeStack U').isGroupoid
      (schemeStack A).isGroupoid hcS
  obtain ⟨v1, hv1, -⟩ := schemeStackHom_representation (d.vcomp fstP)
  obtain ⟨v2, hv2, -⟩ := schemeStackHom_representation (d.vcomp sndP)
  have hv1E : IsRepresentableWith (HoldsViaSome @Etale) (schemeStackMap v1) :=
    hv1 ▸ compositionRepresentableEtale d fstP hdE hfstPE
  have hv1S : IsRepresentableWith (HoldsViaSome @Surjective) (schemeStackMap v1) :=
    hv1 ▸ compositionRepresentableSurjective d fstP hdE hdS hfstPS
  have : Etale v1 := etale_of_isRepresentableWith_etale_schemeStackMap v1 hv1E
  have : Surjective v1 := surjective_of_isRepresentableWith_schemeStackMap v1 hv1S
  let d' : (schemeStack V).toSchPseudofunctor ⟶
    (twoFibreProductStack l c).toSchPseudofunctor := d
  let p1 : (twoFibreProductStack l c).toSchPseudofunctor ⟶
    (schemeStack U').toSchPseudofunctor := fstP
  let p2 : (twoFibreProductStack l c).toSchPseudofunctor ⟶
    (schemeStack A).toSchPseudofunctor := sndP
  let l' : (schemeStack U').toSchPseudofunctor ⟶
    (twoFibreProductStack f b).toSchPseudofunctor := l
  let c' : (schemeStack A).toSchPseudofunctor ⟶
    (twoFibreProductStack f b).toSchPseudofunctor := c
  have θ : p1 ≫ l' ≅ p2 ≫ c' := twoFibreProductComm.{u, u + 1} l' c'
  have ψ : (d' ≫ p1) ≫ l' ≅ (d' ≫ p2) ≫ c' :=
    α_ d' p1 l' ≪≫ Bicategory.whiskerLeftIso d' θ ≪≫ (α_ d' p2 c').symm
  -- the square of schemes commutes
  have hsq : v1 ≫ φ = v2 ≫ σ := by
    let s' : (twoFibreProductStack f b).toSchPseudofunctor ⟶
      (schemeStack U).toSchPseudofunctor := sndF
    have h : (d.vcomp fstP).vcomp (schemeStackMap φ) = (d.vcomp sndP).vcomp (c.vcomp sndF) := by
      refine HodgeAtoms.hom_schemeStack_eq_of_iso ?_
      exact Bicategory.whiskerLeftIso (d' ≫ p1) eB.symm ≪≫ (α_ (d' ≫ p1) l' s').symm ≪≫
        Bicategory.whiskerRightIso ψ s' ≪≫ α_ (d' ≫ p2) c' s'
    rw [hv1, hv2, hσ, ← schemeStackMap_comp_eq, ← schemeStackMap_comp_eq] at h
    obtain ⟨w, -, huniq⟩ := schemeStackHom_representation (schemeStackMap (v1 ≫ φ))
    exact (huniq _ rfl).trans (huniq _ h).symm
  -- the second projection is étale, since both maps to `X'` are
  have : Etale v2 := by
    let q : (twoFibreProductStack f b).toSchPseudofunctor ⟶ X'.toSchPseudofunctor := fstF
    let a' : (schemeStack U').toSchPseudofunctor ⟶ X'.toSchPseudofunctor := a
    have hcq : IsRepresentableWith (HoldsViaSome @Etale) (c' ≫ q) :=
      compositionRepresentableEtale c fstF hcE hfstF
    have hv1a : IsRepresentableWith (HoldsViaSome @Etale) (d.vcomp fstP ≫ a') := by
      exact compositionRepresentableEtale (d.vcomp fstP) a
        (compositionRepresentableEtale d fstP hdE hfstPE) ha
    have hiso : (d' ≫ p1) ≫ a' ≅ (d' ≫ p2) ≫ (c' ≫ q) :=
      Bicategory.whiskerLeftIso (d' ≫ p1) eA.symm ≪≫ (α_ (d' ≫ p1) l' q).symm ≪≫
        Bicategory.whiskerRightIso ψ q ≪≫ α_ (d' ≫ p2) c' q
    have h2 : IsRepresentableWith (HoldsViaSome @Etale) ((d' ≫ p2) ≫ (c' ≫ q)) :=
      isRepresentableWith_of_iso hiso hv1a
    have h3 := isRepresentableEtale_of_comp (d' ≫ p2) (c' ≫ q) hcq h2
    have h4 : IsRepresentableWith (HoldsViaSome @Etale) (schemeStackMap v2) := hv2 ▸ h3
    exact etale_of_isRepresentableWith_etale_schemeStackMap v2 h4
  have : Flat (v1 ≫ φ) := by
    rw [hsq]
    infer_instance
  exact Flat.of_comp_surjective v1 φ

/-- The map of chart schemes underlying a flat morphism of Deligne–Mumford stacks is flat. -/
theorem flat_relativeChartMap_of_isFlatMorphismDMStacks {X' X : StackInGroupoids.{u}}
    (hX' : IsDeligneMumford X') (hX : IsDeligneMumford X)
    (f : StackInGroupoids.Hom X' X) (hf : IsFlatMorphismDMStacks f)
    (V : SchemeChartEtaleObjectData X'.toSchPseudofunctor)
    (W : SchemeChartEtaleObjectData X.toSchPseudofunctor)
    (p : ((sectionPairFunctor f hX hX').obj W.object).obj.obj (op V.object)) :
    Flat (relativeChartMap f hX' hX V W p) := by
  let a : StackInGroupoids.Hom (schemeStack V.U) X' :=
    (ofPresheafHom V.chart.inv.hom).vcomp V.object.v
  let b : StackInGroupoids.Hom (schemeStack W.U) X :=
    (ofPresheafHom W.chart.inv.hom).vcomp W.object.v
  have ha : IsRepresentableWith (HoldsViaSome @Etale) a :=
    compositionRepresentableEtale _ _
      (isRepresentableWithEtale_ofPresheafMap_iso V.chart.symm) V.object.isEtale
  have hb : IsRepresentableWith (HoldsViaSome @Etale) b :=
    compositionRepresentableEtale _ _
      (isRepresentableWithEtale_ofPresheafMap_iso W.chart.symm) W.object.isEtale
  let φ := relativeChartMap f hX' hX V W p
  have h1 : (ofPresheafHom (yoneda.map φ)).vcomp (ofPresheafHom W.chart.inv.hom) =
      (ofPresheafHom V.chart.inv.hom).vcomp (ofPresheafHom p.1.hom) := by
    have h : yoneda.map φ ≫ W.chart.inv.hom = V.chart.inv.hom ≫ p.1.hom := by
      have e : W.chart.hom.hom ≫ W.chart.inv.hom = 𝟙 _ :=
        congrArg InducedCategory.Hom.hom W.chart.hom_inv_id
      change yoneda.map (relativeChartMap f hX' hX V W p) ≫ W.chart.inv.hom = _
      rw [relativeChartMap_yonedaMap]
      exact (Category.assoc _ _ _).trans (congrArg (V.chart.inv.hom ≫ ·)
        ((Category.assoc _ _ _).trans ((congrArg (p.1.hom ≫ ·) e).trans (Category.comp_id _))))
    exact (ofPresheafHom_comp_algSpace (A := AlgSpace.ofScheme.obj V.U)
      (B := AlgSpace.ofScheme.obj W.U) (C := W.object.V) (yoneda.map φ) W.chart.inv.hom).symm.trans
      ((congrArg ofPresheafHom h).trans (ofPresheafHom_comp_algSpace
        (A := AlgSpace.ofScheme.obj V.U) (B := V.object.V) (C := W.object.V)
        V.chart.inv.hom p.1.hom))
  have h2 : schemeStackMap φ = ofPresheafHom (yoneda.map φ) := schemeStackMap_def φ
  refine flat_of_isFlatMorphismDMStacks_chart hX' hX f hf a b ha hb φ ?_
  rw [h2]
  let cV : (schemeStack V.U).toSchPseudofunctor ⟶ (ofAlgSpace V.object.V).toSchPseudofunctor :=
    ofPresheafHom V.chart.inv.hom
  let cW : (schemeStack W.U).toSchPseudofunctor ⟶ (ofAlgSpace W.object.V).toSchPseudofunctor :=
    ofPresheafHom W.chart.inv.hom
  let q : (ofAlgSpace V.object.V).toSchPseudofunctor ⟶
    (ofAlgSpace W.object.V).toSchPseudofunctor := ofPresheafHom p.1.hom
  let φs : (schemeStack V.U).toSchPseudofunctor ⟶ (schemeStack W.U).toSchPseudofunctor :=
    ofPresheafHom (yoneda.map φ)
  let vV : (ofAlgSpace V.object.V).toSchPseudofunctor ⟶ X'.toSchPseudofunctor := V.object.v
  let vW : (ofAlgSpace W.object.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor := W.object.v
  let f' : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor := f
  have p2 : q ≫ vW ≅ vV ≫ f' := p.2
  have h3 : φs ≫ cW = cV ≫ q := h1
  exact α_ cV vV f' ≪≫ Bicategory.whiskerLeftIso cV p2.symm ≪≫ (α_ cV q vW).symm ≪≫
    eqToIso (congrArg (fun m => m ≫ vW) h3.symm) ≪≫ α_ φs cW vW

end HodgeAtoms
