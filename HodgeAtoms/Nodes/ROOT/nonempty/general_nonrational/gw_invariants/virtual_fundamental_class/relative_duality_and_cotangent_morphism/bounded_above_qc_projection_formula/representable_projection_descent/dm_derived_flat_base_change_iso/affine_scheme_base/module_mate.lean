module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.affine_scheme_base.affine_representable_base
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.etale_base_change.etale_square_mate_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.affine_scheme_base.module_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.affine_scheme_base.counit_evaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.affine_scheme_base.section_data_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.affine_scheme_base.affine_direct_image_qcoh
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.affine_scheme_base.representing_space_square
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_upper_bound.proper_stack_direct_image_preserves_sums_space_rep_chart_pair.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_hom_is_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.isEtaleSpaceHom_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.dense_open_dimension_helpers.etaleAtlas_points_surjective
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.points.map
import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_function_linear
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_geometric_unit_iso.relative_cech_chart_section_pullback.germ
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_sieve_mem_of_point_surj
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composite_section_pair_naturality.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import StacksFrontier.AlgebraicGeometry.Spaces.AffineChartwiseIsomorphismDetection

/-!
# Flat base change of modules over an affine scheme base
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] _root_.Child1
attribute [local instance] CategoryTheory.uliftCategory
attribute [local instance] CategoryTheory.Pseudofunctor.StrongTrans.instBicategory

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

local notation "O(" X ")" =>
  ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X))

local notation "Φ(" h ", " hX ", " hY ")" => inducedEtaleRingedToposMorphism h hX hY

/-- Two isomorphisms between morphisms into a scheme stack agree. -/
private theorem schemeStack_iso_eq {W : SchPseudofunctor.{u}} {S : Scheme.{u}}
    {m n : W.StrongTrans (schemeStack S).toSchPseudofunctor}
    (i j : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := W) (G := (schemeStack S).toSchPseudofunctor)) m n) : i = j := by
  apply Iso.ext
  apply Pseudofunctor.StrongTrans.homCategory.ext
  intro b
  ext x
  exact Discrete.hom_eq

/-- A morphism of scheme stacks whose map of presheaves is given by a map of schemes is the
morphism of that map. -/
private theorem schemeStackMap_eq_of_homOfStrongTrans {A S : Scheme.{u}}
    (m : StackInGroupoids.Hom (schemeStack A) (schemeStack S)) (k : A ⟶ S)
    (h : homOfStrongTrans (X := yoneda.obj A) (Y := yoneda.obj S) m = yoneda.map k) :
    HodgeAtoms.schemeStackMap k = m := by
  rw [HodgeAtoms.schemeStackMap_def, ← h]
  exact rcspbOfPresheafMapHomOfStrongTrans (A := AlgSpace.ofScheme.obj A)
    (B := AlgSpace.ofScheme.obj S) m

/-- The base change map of modules is bijective on sections over a chart of the base which maps
into an affine open of the affine base. -/
private theorem bijective_etaleSquareMate_app_of_chart
    {X : StackInGroupoids.{u}} {S Z : Scheme.{u}}
    (f : StackInGroupoids.Hom X (schemeStack S))
    (z : StackInGroupoids.Hom (schemeStack Z) (schemeStack S))
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford (schemeStack S))
    (hZ : IsDeligneMumford (schemeStack Z))
    (hP : IsDeligneMumford (twoFibreProductStack f z))
    (hf : IsRepresentableWith affineOverTest.{u} f)
    (p : StackInGroupoids.Hom (twoFibreProductStack f z) X)
    (q : StackInGroupoids.Hom (twoFibreProductStack f z) (schemeStack Z))
    (hp : p = TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f z)
    (hq : q = TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f z)
    (γ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (twoFibreProductStack f z).toSchPseudofunctor)
        (G := (schemeStack S).toSchPseudofunctor))
      (p.vcomp f) (q.vcomp z))
    (M : SheafOfModules.{u + 1} (O(X))) (hM : M.IsQuasicoherent)
    (A S1 : Scheme.{u}) [IsAffine A] [IsAffine S1] (ι : S1 ⟶ S) [IsOpenImmersion ι]
    (a : A ⟶ S1)
    (t : StackInGroupoids.Hom (schemeStack A) (schemeStack Z))
    (ht : IsRepresentableWith (HoldsViaSome @Etale) t)
    (heq : (HodgeAtoms.schemeStackMap a).vcomp (HodgeAtoms.schemeStackMap ι) = t.vcomp z) :
    Function.Bijective (((etaleSquareMate f z p q hX hS hZ hP γ).app M).val.app
      (op (⟨AlgSpace.ofScheme.obj A, t, ht⟩ :
        AlgebraicSpaceEtaleObject (schemeStack Z).toSchPseudofunctor))) := by
  subst hp hq
  let p : StackInGroupoids.Hom (twoFibreProductStack f z) X :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f z
  let q : StackInGroupoids.Hom (twoFibreProductStack f z) (schemeStack Z) :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f z
  let V' : AlgebraicSpaceEtaleObject (schemeStack S).toSchPseudofunctor :=
    ⟨AlgSpace.ofScheme.obj S1, HodgeAtoms.schemeStackMap ι,
      schemeStackMap_representableEtale ι⟩
  let V : AlgebraicSpaceEtaleObject (schemeStack Z).toSchPseudofunctor :=
    ⟨AlgSpace.ofScheme.obj A, t, ht⟩
  obtain ⟨R, UC, eC, hC⟩ := hf.2.2 S1 V'.v
  obtain ⟨hv, c, hcart⟩ :=
    stackProperDirectImageSpaceRepChartPair_projection hX hS f V'.v V'.isEtale R
  let U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor :=
    ⟨⟨R.space, R.isAlgebraicSpace⟩,
      R.bicategoricalEquivalence.hom.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f V'.v), hv⟩
  obtain ⟨R', UD, eD, hD⟩ := (affineRepresentable_snd f z hf).2.2 A t
  obtain ⟨hvq, cq, hcartq⟩ := stackProperDirectImageSpaceRepChartPair_projection hP hZ q t ht R'
  obtain ⟨g, hpb, ⟨θ⟩⟩ := exists_isPullback_spaceRep_snd f z V'.v t a (eqToIso heq) R R'
  let W : AlgebraicSpaceEtaleObject (twoFibreProductStack f z).toSchPseudofunctor :=
    ⟨⟨R'.space, R'.isAlgebraicSpace⟩,
      R'.bicategoricalEquivalence.hom.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q t), hvq⟩
  let sf : (sectionPairPresheaf f V' hS hX).obj (op U) := ⟨ObjectProperty.homMk R.toBase, c⟩
  let sq : (sectionPairPresheaf q V hZ hP).obj (op W) := ⟨ObjectProperty.homMk R'.toBase, cq⟩
  let sa : (sectionPairPresheaf z V' hS hZ).obj (op V) :=
    ⟨ObjectProperty.homMk (yoneda.map a), eqToIso heq⟩
  let tp : (sectionPairPresheaf p U hX hP).obj (op W) := ⟨ObjectProperty.homMk g, θ⟩
  have hk : etaleCompositeSectionPair f p hS hX hP V' U W sf tp =
      ⟨(etaleCompositeSectionPair z q hS hZ hP V' V W sa sq).1,
        (etaleCompositeSectionPair z q hS hZ hP V' V W sa sq).2 ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) W.v γ.symm⟩ := by
    have h1 : (etaleCompositeSectionPair f p hS hX hP V' U W sf tp).1 =
        (etaleCompositeSectionPair z q hS hZ hP V' V W sa sq).1 := by
      rw [etaleCompositeSectionPair_fst, etaleCompositeSectionPair_fst]
      apply ObjectProperty.hom_ext
      exact hpb.w
    refine Sigma.ext h1 ?_
    generalize etaleCompositeSectionPair f p hS hX hP V' U W sf tp = k₁ at h1 ⊢
    generalize etaleCompositeSectionPair z q hS hZ hP V' V W sa sq = k₂ at h1 ⊢
    obtain ⟨φ₁, i₁⟩ := k₁
    obtain ⟨φ₂, i₂⟩ := k₂
    dsimp only at h1 ⊢
    subst h1
    exact heq_of_eq (schemeStack_iso_eq _ _)
  -- the sections over the four charts
  obtain ⟨evf, hevf⟩ := exists_counit_evaluation f hS hX V' U sf hcart M
  obtain ⟨evq, hevq⟩ := exists_counit_evaluation q hZ hP V W sq hcartq
    ((modulePullback _ _ Φ(p, hX, hP)).obj M)
  let m := (etaleSquareMate f z p q hX hS hZ hP γ).app M
  have hmain : ∀ y, evq (m.val.app (op V) (etaleSectionPullbackPub z hS hZ
        ((moduleDirectImage Φ(f, hS, hX)).obj M) V' V sa y)) =
      etaleSectionPullbackPub p hX hP M U W tp (evf y) := fun y => by
    rw [hevq, hevf]
    exact moduleMate_counit_sectionPullback f z p q hX hS hZ hP γ M V V' U W sa sq sf tp hk y
  -- the rings of functions of the four affine charts
  have hUC : IsAffine UC := by
    have := hC
    exact isAffine_of_isAffineHom (yoneda.preimage (eC.hom ≫ R.toBase))
  have hUD : IsAffine UD := by
    have := hD
    exact isAffine_of_isAffineHom (yoneda.preimage (eD.hom ≫ R'.toBase))
  let a' : S1.presheaf.obj (op ⊤) ⟶ A.presheaf.obj (op ⊤) := a.appTop
  let c' : UC ⟶ S1 := yoneda.preimage (eC.hom ≫ R.toBase)
  let b' : UD ⟶ A := yoneda.preimage (eD.hom ≫ R'.toBase)
  let d' : UD ⟶ UC := yoneda.preimage (eD.hom ≫ g ≫ eC.inv)
  have hs : IsPullback d' b' c' a := by
    refine IsPullback.of_map yoneda (yoneda.map_injective ?_) ?_
    · simp only [d', b', c', yoneda.map_comp, yoneda.map_preimage, Category.assoc,
        Iso.inv_hom_id_assoc]
      rw [hpb.w]
    · refine hpb.of_iso eD.symm eC.symm (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_ <;>
        simp [d', b', c']
  have hpush := isPushout_appTop_of_isPullback hs
  let θchart (T : Scheme.{u}) (F : SchemePresheaf.{u}) (e : F ≅ yoneda.obj T) :
      Γ(T, ⊤) ≃+* globalFunctions F :=
    (representedGlobalSectionsEvaluation T).symm.trans
      (RingEquiv.ofRingHom (globalFunctionsMap e.hom) (globalFunctionsMap e.inv)
        (by rw [globalFunctionsMap_comp, e.hom_inv_id, globalFunctionsMap_id])
        (by rw [globalFunctionsMap_comp, e.inv_hom_id, globalFunctionsMap_id]))
  have hθ : ∀ {T T' : Scheme.{u}} {F F' : SchemePresheaf.{u}} (e : F ≅ yoneda.obj T)
      (e' : F' ≅ yoneda.obj T') (n : F' ⟶ F) (n' : T' ⟶ T),
      e'.hom ≫ yoneda.map n' = n ≫ e.hom → ∀ r : Γ(T, ⊤),
      globalFunctionsMap n (θchart T F e r) = θchart T' F' e' (n'.appTop r) :=
    fun e e' n n' h r => globalFunctionsMap_evaluation_symm_natural e e' n n' h r
  let θS := θchart S1 V'.V.obj (Iso.refl _)
  let θA := θchart A V.V.obj (Iso.refl _)
  let θC := θchart UC U.V.obj eC.symm
  let θD := θchart UD W.V.obj eD.symm
  have h1 : ∀ r, globalFunctionsMap sa.1.hom (θS r) = θA (a.appTop r) := fun r =>
    hθ (Iso.refl _) (Iso.refl _) (yoneda.map a) a (by simp) r
  have h2 : ∀ r, globalFunctionsMap sf.1.hom (θS r) = θC (c'.appTop r) := fun r =>
    hθ (Iso.refl _) eC.symm R.toBase c' (by simp [c']) r
  have h3 : ∀ r, globalFunctionsMap tp.1.hom (θC r) = θD (d'.appTop r) := fun r =>
    hθ eC.symm eD.symm g d' (by simp [d']) r
  have h4 : ∀ r, globalFunctionsMap sq.1.hom (θA r) = θD (b'.appTop r) := fun r =>
    hθ (Iso.refl _) eD.symm R'.toBase b' (by simp [b']) r
  have hV' : IsAffineEtaleObject V' := ⟨S1, inferInstance, ⟨Iso.refl _⟩⟩
  have hV : IsAffineEtaleObject V := ⟨A, inferInstance, ⟨Iso.refl _⟩⟩
  have hU : IsAffineEtaleObject U := ⟨UC, hUC, ⟨ObjectProperty.isoMk _ eC.symm⟩⟩
  have hW : IsAffineEtaleObject W := ⟨UD, hUD, ⟨ObjectProperty.isoMk _ eD.symm⟩⟩
  have hfM := affine_moduleDirectImage_isQuasicoherent f hS hX hf M hM
  exact bijective_app_of_sectionData f z p q hX hS hZ hP M hM hfM V' V U W hV' hV hU hW sf sa tp
    sq θS θA θC θD a.appTop.hom c'.appTop.hom b'.appTop.hom d'.appTop.hom hpush h1 h2 h3 h4 evf
    hevf evq hevq m hmain

/-- For a morphism to a scheme represented by affine schemes and a flat morphism of schemes, the
base change map of the 2-fibre square is invertible at every quasi-coherent module. -/
theorem isIso_etaleSquareMate_app_of_affine_flat
    {X : StackInGroupoids.{u}} {S Z : Scheme.{u}}
    (f : StackInGroupoids.Hom X (schemeStack S))
    (z : StackInGroupoids.Hom (schemeStack Z) (schemeStack S))
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford (schemeStack S))
    (hZ : IsDeligneMumford (schemeStack Z))
    (hP : IsDeligneMumford (twoFibreProductStack f z))
    (p : StackInGroupoids.Hom (twoFibreProductStack f z) X)
    (q : StackInGroupoids.Hom (twoFibreProductStack f z) (schemeStack Z))
    (hp : p = TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f z)
    (hq : q = TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f z)
    (hf : IsRepresentableWith affineOverTest.{u} f)
    (γ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (twoFibreProductStack f z).toSchPseudofunctor)
        (G := (schemeStack S).toSchPseudofunctor))
      (p.vcomp f) (q.vcomp z))
    (M : SheafOfModules.{u + 1} (O(X))) (hM : M.IsQuasicoherent) :
    IsIso ((etaleSquareMate f z p q hX hS hZ hP γ).app M) := by
  let m := (etaleSquareMate f z p q hX hS hZ hP γ).app M
  change IsIso m
  refine Stacks.SheafOfModules.isIso_of_hasEnoughObjects_bijective_val_app m
    (P := fun V => Function.Bijective (m.val.app (op V))) ?_ (fun _ hV => hV)
  intro U
  refine ⟨{i : Σ V : AlgebraicSpaceEtaleObject (schemeStack Z).toSchPseudofunctor, (V ⟶ U) //
      Function.Bijective (m.val.app (op i.1))},
    fun i => i.1.1, fun i => i.1.2, ?_, fun i => i.2⟩
  apply etaleTopology_sieve_mem_of_pointSurj
  · intro W g _
    exact etaleSiteHom_isEtale (schemeStack Z) hZ g
  · intro x
    obtain ⟨U0, aU, haU⟩ := U.V.property.exists_etaleAtlas
    obtain ⟨y, hy⟩ := etaleAtlas_points_surjective aU haU x
    let pU : StackInGroupoids.Hom (schemeStack U0) (schemeStack Z) :=
      (ofPresheafHom aU).vcomp U.v
    have hatlas : IsEtaleSpaceHom (⟨aU⟩ : AlgSpace.ofScheme.obj U0 ⟶ U.V) :=
      isEtaleSpaceHom_of_etaleAtlas _ haU
    have hpU : IsRepresentableWith (HoldsViaSome @Etale) pU :=
      compositionRepresentableEtale _ _ ((isEtaleSpaceHom_iff _).1 hatlas) U.isEtale
    let ζ0 : U0 ⟶ Z := yoneda.preimage (homOfStrongTrans (X := yoneda.obj U0)
      (Y := yoneda.obj Z) pU)
    let ζ : Z ⟶ S := yoneda.preimage (homOfStrongTrans (X := yoneda.obj Z)
      (Y := yoneda.obj S) z)
    obtain ⟨S1, hS1, hmem, -⟩ := exists_isAffineOpen_mem_and_subset
      (X := S) (x := ζ (ζ0 y)) (U := ⊤) trivial
    obtain ⟨W, hW, hyW, hle⟩ := exists_isAffineOpen_mem_and_subset
      (X := U0) (x := y) (U := (ζ0 ≫ ζ) ⁻¹ᵁ S1) hmem
    have : IsAffine W.toScheme := hW
    have : IsAffine S1.toScheme := hS1
    let a : W.toScheme ⟶ S1.toScheme := IsOpenImmersion.lift S1.ι (W.ι ≫ ζ0 ≫ ζ) (by
      rintro _ ⟨w, rfl⟩
      rw [Scheme.Opens.range_ι]
      exact hle w.2)
    have hι : IsEtaleSpaceHom (⟨yoneda.map W.ι⟩ :
        AlgSpace.ofScheme.obj W.toScheme ⟶ AlgSpace.ofScheme.obj U0) :=
      (isEtaleSpaceHom_iff _).2 (HodgeAtoms.schemeStackMap_def W.ι ▸
        schemeStackMap_representableEtale W.ι)
    let φ : AlgSpace.ofScheme.obj W.toScheme ⟶ U.V :=
      (⟨yoneda.map W.ι⟩ : AlgSpace.ofScheme.obj W.toScheme ⟶ AlgSpace.ofScheme.obj U0) ≫ ⟨aU⟩
    let t : StackInGroupoids.Hom (schemeStack W.toScheme) (schemeStack Z) :=
      (ofPresheafHom φ.hom).vcomp U.v
    have ht : IsRepresentableWith (HoldsViaSome @Etale) t :=
      compositionRepresentableEtale _ _
        ((isEtaleSpaceHom_iff φ).1 (isEtaleSpaceHom_comp _ _ hι hatlas)) U.isEtale
    have heq : (HodgeAtoms.schemeStackMap a).vcomp (HodgeAtoms.schemeStackMap S1.ι) =
        t.vcomp z := by
      have h₁ : HodgeAtoms.schemeStackMap (a ≫ S1.ι) =
          (HodgeAtoms.schemeStackMap a).vcomp (HodgeAtoms.schemeStackMap S1.ι) :=
        schemeStackMap_eq_of_homOfStrongTrans _ _ (by
          rw [yoneda.map_comp]
          rfl)
      have h₂ : HodgeAtoms.schemeStackMap (a ≫ S1.ι) = t.vcomp z :=
        schemeStackMap_eq_of_homOfStrongTrans _ _ (by
          have e₀ : yoneda.map ζ0 = homOfStrongTrans (X := yoneda.obj U0)
              (Y := yoneda.obj Z) pU := yoneda.map_preimage _
          have e₁ : yoneda.map ζ = homOfStrongTrans (X := yoneda.obj Z)
              (Y := yoneda.obj S) z := yoneda.map_preimage _
          rw [IsOpenImmersion.lift_fac, yoneda.map_comp, yoneda.map_comp, e₀, e₁]
          rfl)
      exact h₁.symm.trans h₂
    let V : AlgebraicSpaceEtaleObject (schemeStack Z).toSchPseudofunctor :=
      ⟨AlgSpace.ofScheme.obj W.toScheme, t, ht⟩
    let k : V ⟶ U := (⟨φ, Iso.refl _⟩ : EtaleSiteHom V U)
    refine ⟨V, k, Sieve.ofArrows_mk _ _ (⟨⟨V, k⟩,
      bijective_etaleSquareMate_app_of_chart f z hX hS hZ hP hf p q hp hq γ M hM W.toScheme
        S1.toScheme S1.ι a t ht heq⟩ : {i : Σ V : AlgebraicSpaceEtaleObject
          (schemeStack Z).toSchPseudofunctor, (V ⟶ U) // Function.Bijective
            (m.val.app (op i.1))}),
      schemePoint W.toScheme ⟨y, hyW⟩, ?_⟩
    change Points.map (yoneda.map W.ι ≫ aU) (schemePoint W.toScheme ⟨y, hyW⟩) = x
    rw [pointsMap_comp, schemePoint_map]
    exact hy

end HodgeAtoms.Stack
