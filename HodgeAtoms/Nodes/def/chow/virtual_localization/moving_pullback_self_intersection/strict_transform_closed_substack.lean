module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.BlowUp.Descent
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_self_intersection.strict_transform_ideal
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_self_intersection.atlas_ideal_descent
public import HodgeAtoms.Nodes.«def».chow.stack_deformation_space
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.uniqueness_aux.cover
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_to_source
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.stable_map_intrinsic_relative_normal_cone_from_pieces.dm_to_artin_relative_cone_embedding_charts.atlas_lifts
public import HodgeAtoms.Nodes.def.stack_layer.space_rep_comparison_mono
public import HodgeAtoms.Nodes.def.stack_layer.space_rep_swap
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_closed.scheme_stack_hom_representation
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.integral_closed_substack.ideal_eq_comap
public import HodgeAtoms.Nodes.Concepts.scheme_pullback_is_two_cartesian
public import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.two_yoneda_schemeStack
public import Hironaka.Scheme.BlowUp.ClosedImmersionLift
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.api

/-!
# Gluing the strict transform ideal on the Rees atlas

For a stack deformation space `D` of a closed immersion `w`, an étale scheme chart
`t : h_T ⟶ Z` and a Rees chart `a : h_A ⟶ D.total` of `D` over `t`, an ideal sheaf `q`
on `T.left` that is compatible with isomorphisms in `Z` cuts out a closed substack of
`D.total` whose ideal on the Rees chart is the strict transform ideal of `q`.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

local instance strictTransformStrongTransHomCategory {X Y : SchPseudofunctor.{u}} :
    Category (Pseudofunctor.StrongTrans X Y) :=
  Bicategory.homCategory X Y

/-- The morphism of scheme stacks induced by a scheme morphism sends the point of a map `s` to
the point of the composite `s ≫ f`. -/
theorem strictTransform_schemeStackMap_schemePt {A B : Scheme.{u}} (f : A ⟶ B)
    {S : Scheme.{u}} (s : S ⟶ A) :
    ((HodgeAtoms.schemeStackMap f).app ⟨op S⟩).toFunctor.obj (schemePt s) =
      schemePt (s ≫ f) := by
  rw [HodgeAtoms.schemeStackMap_def, schemePt_eq_mk, schemePt_eq_mk]
  apply ULift.ext
  apply Discrete.ext
  change (yoneda.map f).app (op S) s = s ≫ f
  rfl

/-- Two scheme morphisms whose induced morphisms of scheme stacks are equal are equal. -/
theorem strictTransform_schemeStackMap_injective {A B : Scheme.{u}} :
    Function.Injective (fun f : A ⟶ B => HodgeAtoms.schemeStackMap f) := by
  intro f g h
  obtain ⟨h₀, -, huniq⟩ :=
    HodgeAtoms.Stack.schemeStackHom_representation (HodgeAtoms.schemeStackMap f)
  have hf : f = h₀ := huniq f rfl
  have hg : g = h₀ := huniq g h
  exact hf.trans hg.symm

/-- The strict transform ideal attached to a Rees chart atlas descends to a closed substack of
the total space of the deformation space. -/
theorem exists_closedSubstack_strictTransform_atlas
    {B : Scheme.{u}} {W Z : StackOver B} {w : StackOver.Hom W Z}
    (D : StackDeformationSpace w)
    (T : Over B)
    (t : StackOver.Hom (schemeOverStack T) Z)
    (htE : IsRepresentableWith (HoldsViaSome @Etale) t.left)
    (htS : IsRepresentableWith (HoldsViaSome @Surjective) t.left)
    (U : Scheme.{u}) (i : U ⟶ T.left) [AlgebraicGeometry.IsClosedImmersion i]
    (j : StackInGroupoids.Hom (schemeStack U) W.X)
    (hcart : IsTwoCartesian j (schemeStackMap i) w.left t.left)
    (a : StackInGroupoids.Hom
      (schemeStack (Scheme.IdealSheafData.deformationSpace i.ker).left) D.total.X)
    (haE : IsRepresentableWith (HoldsViaSome @Etale) a)
    (haS : IsRepresentableWith (HoldsViaSome @Surjective) a)
    (hchart : IsTwoCartesian a
      (schemeStackMap ((Scheme.IdealSheafData.deformationSpace i.ker).hom ≫
        (𝔸(PUnit.{u + 1}; T.left) ↘ T.left)))
      D.projection.left t.left)
    (hpar : a.vcomp D.parameter = schemeStackMap
      ((Scheme.IdealSheafData.deformationSpace i.ker).hom ≫
        AffineSpace.map PUnit.{u + 1} T.hom))
    (q : T.left.IdealSheafData)
    (hqcompat : ∀ {S : Scheme.{u}} (f g : S ⟶ T.left),
      Nonempty (((t.left.app ⟨op S⟩).toFunctor.obj (schemePt f)) ≅
        ((t.left.app ⟨op S⟩).toFunctor.obj (schemePt g))) →
      q.comap f = q.comap g) :
    ∃ F : ClosedSubstack D.total.X,
      ∀ (S : Scheme.{u}) (x : D.total.X.toSchPseudofunctor.obj ⟨op S⟩)
        (V : Scheme.{u}) (p : V ⟶ S)
        (v : V ⟶ (Scheme.IdealSheafData.deformationSpace i.ker).left),
        Etale p → Surjective p →
        Nonempty (((a.app ⟨op V⟩).toFunctor.obj (schemePt v)) ≅
          (D.total.X.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj x) →
        (F.objects.prop ⟨op S⟩ x ↔
          (strictTransformIdeal i.ker q).comap v = ⊥) := by
  let d := Scheme.IdealSheafData.deformationSpace i.ker
  let πA : (Scheme.IdealSheafData.deformationSpace i.ker).left ⟶ T.left :=
    d.hom ≫ (𝔸(PUnit.{u + 1}; T.left) ↘ T.left)
  let J : (Scheme.IdealSheafData.deformationSpace i.ker).left.IdealSheafData :=
    strictTransformIdeal i.ker q
  have hcompat : ∀ {S : Scheme.{u}}
      (s₁ s₂ : S ⟶ (Scheme.IdealSheafData.deformationSpace i.ker).left),
      Nonempty (((a.app ⟨op S⟩).toFunctor.obj (schemePt s₁)) ≅
        ((a.app ⟨op S⟩).toFunctor.obj (schemePt s₂))) →
      J.comap s₁ = J.comap s₂ := by
    intro S s₁ s₂ e
    obtain ⟨R, -⟩ := haE.2.2 (Scheme.IdealSheafData.deformationSpace i.ker).left a
    obtain ⟨Uπ, aπ, haπ⟩ := R.isAlgebraicSpace.exists_etaleAtlas
    let π : EtalePresentation R.space := ⟨Uπ, aπ, haπ⟩
    let q₁ : Uπ ⟶ (Scheme.IdealSheafData.deformationSpace i.ker).left :=
      yoneda.preimage (π.a ≫ R.toSource)
    let q₂ : Uπ ⟶ (Scheme.IdealSheafData.deformationSpace i.ker).left :=
      yoneda.preimage (π.a ≫ R.toBase)
    have hq₁ : Etale q₁ := etale_of_atlas_toSource R haE π
    have hq₂ : Etale q₂ := etale_of_atlas_toBase R haE π
    haveI : Flat q₁ := inferInstance
    haveI : Flat q₂ := inferInstance
    have e' : (a.app ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk s₁)) ≅
        (a.app ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk s₂)) := by
      simpa only [schemePt_eq_mk] using e.some
    obtain ⟨s, hs1, hs2⟩ := SpaceRep.exists_map_of_iso R s₁ s₂ e'
    obtain ⟨W, w, v, hwE, hwS, hv⟩ := π.exists_etale_surjective_lift s
    have hvq₁ : v ≫ q₁ = w ≫ s₁ := by
      apply yoneda.map_injective
      calc
        yoneda.map (v ≫ q₁) = yoneda.map v ≫ yoneda.map q₁ := Functor.map_comp _ _ _
        _ = yoneda.map v ≫ π.a ≫ R.toSource := by
          rw [show yoneda.map q₁ = π.a ≫ R.toSource from yoneda.map_preimage _]
        _ = yoneda.map w ≫ s ≫ R.toSource := by
          rw [← Category.assoc, hv, Category.assoc]
        _ = yoneda.map w ≫ yoneda.map s₁ := by rw [hs1]
        _ = yoneda.map (w ≫ s₁) := (Functor.map_comp _ _ _).symm
    have hvq₂ : v ≫ q₂ = w ≫ s₂ := by
      apply yoneda.map_injective
      calc
        yoneda.map (v ≫ q₂) = yoneda.map v ≫ yoneda.map q₂ := Functor.map_comp _ _ _
        _ = yoneda.map v ≫ π.a ≫ R.toBase := by
          rw [show yoneda.map q₂ = π.a ≫ R.toBase from yoneda.map_preimage _]
        _ = yoneda.map w ≫ s ≫ R.toBase := by
          rw [← Category.assoc, hv, Category.assoc]
        _ = yoneda.map w ≫ yoneda.map s₂ := by rw [hs2]
        _ = yoneda.map (w ≫ s₂) := (Functor.map_comp _ _ _).symm
    let x0 : R.space.obj (op Uπ) := yonedaEquiv π.a
    have hx1 : R.toSource.app (op Uπ) x0 = q₁ := by
      calc
        R.toSource.app (op Uπ) x0 =
            yonedaEquiv (π.a ≫ R.toSource) :=
          (yonedaEquiv_comp π.a R.toSource).symm
        _ = yonedaEquiv (yoneda.map q₁) := by
          rw [show yoneda.map q₁ = π.a ≫ R.toSource from yoneda.map_preimage _]
        _ = q₁ := yonedaEquiv_yoneda_map q₁
    have hx2 : R.toBase.app (op Uπ) x0 = q₂ := by
      calc
        R.toBase.app (op Uπ) x0 =
            yonedaEquiv (π.a ≫ R.toBase) :=
          (yonedaEquiv_comp π.a R.toBase).symm
        _ = yonedaEquiv (yoneda.map q₂) := by
          rw [show yoneda.map q₂ = π.a ≫ R.toBase from yoneda.map_preimage _]
        _ = q₂ := yonedaEquiv_yoneda_map q₂
    have hfst_pt : ((R.equiv (op Uπ)).obj ⟨⟨x0⟩⟩).fst = schemePt q₁ := by
      apply (Pseudofunctor.ofPresheaf.objEquiv
        (P := yoneda.obj (Scheme.IdealSheafData.deformationSpace i.ker).left)
        (op Uπ)).injective
      rw [objEquiv_schemePt, ← SpaceRep.toSource_app R (op Uπ) x0]
      exact hx1
    have hsnd_pt : ((R.equiv (op Uπ)).obj ⟨⟨x0⟩⟩).snd = schemePt q₂ := by
      apply (Pseudofunctor.ofPresheaf.objEquiv
        (P := yoneda.obj (Scheme.IdealSheafData.deformationSpace i.ker).left)
        (op Uπ)).injective
      rw [objEquiv_schemePt]
      have hb := SpaceRep.toBase_app R (op Uπ) x0
      rw [SpaceRep.objOf_eq] at hb
      rw [← hb]
      exact hx2
    have hcell_eval : (a.app ⟨op Uπ⟩).toFunctor.obj (schemePt q₁) ≅
        (a.app ⟨op Uπ⟩).toFunctor.obj (schemePt q₂) := by
      have hiso := ((R.equiv (op Uπ)).obj ⟨⟨x0⟩⟩).iso
      simpa only [hfst_pt, hsnd_pt] using hiso
    have htwo : a.vcomp D.projection.left ≅
        (HodgeAtoms.schemeStackMap πA).vcomp t.left := (hchart.twoCell).some
    have heval_two (r : Uπ ⟶ (Scheme.IdealSheafData.deformationSpace i.ker).left) :
        (D.projection.left.app ⟨op Uπ⟩).toFunctor.obj
            ((a.app ⟨op Uπ⟩).toFunctor.obj (schemePt r)) ≅
          (t.left.app ⟨op Uπ⟩).toFunctor.obj (schemePt (r ≫ πA)) := by
      have h := (Cat.Hom.toNatIso
        (Pseudofunctor.StrongTrans.isoApp htwo ⟨op Uπ⟩)).app (schemePt r)
      refine eqToIso ?_ ≪≫ h ≪≫ eqToIso ?_
      · rfl
      · change (t.left.app ⟨op Uπ⟩).toFunctor.obj
            (((HodgeAtoms.schemeStackMap πA).app ⟨op Uπ⟩).toFunctor.obj
              (schemePt r)) = _
        rw [strictTransform_schemeStackMap_schemePt]
    have hbase : q.comap (q₁ ≫ πA) = q.comap (q₂ ≫ πA) := by
      have hproj_iso := (D.projection.left.app ⟨op Uπ⟩).toFunctor.mapIso hcell_eval
      have eZ := (heval_two q₁).symm ≪≫ hproj_iso ≪≫ heval_two q₂
      exact hqcompat (q₁ ≫ πA) (q₂ ≫ πA) ⟨eZ⟩
    have hparam : q₁.appTop (deformationSpaceParam i.ker) =
        q₂.appTop (deformationSpaceParam i.ker) := by
      let hfA : (Scheme.IdealSheafData.deformationSpace i.ker).left ⟶
          𝔸(PUnit.{u + 1}; B) :=
        d.hom ≫ AffineSpace.map PUnit.{u + 1} T.hom
      have h1 : ((D.parameter.app ⟨op Uπ⟩).toFunctor.obj
            ((a.app ⟨op Uπ⟩).toFunctor.obj (schemePt q₁))) =
          schemePt (q₁ ≫ hfA) := by
        have h := congrArg (fun η :
            (schemeStack (Scheme.IdealSheafData.deformationSpace i.ker).left).toSchPseudofunctor ⟶
              (schemeStack (𝔸(PUnit.{u + 1}; B))).toSchPseudofunctor =>
            (η.app ⟨op Uπ⟩).toFunctor.obj (schemePt q₁)) hpar
        have hvcomp : ((a.vcomp D.parameter).app ⟨op Uπ⟩).toFunctor.obj
              (schemePt q₁) =
            (D.parameter.app ⟨op Uπ⟩).toFunctor.obj
              ((a.app ⟨op Uπ⟩).toFunctor.obj (schemePt q₁)) := by
          rfl
        simpa only [hvcomp, strictTransform_schemeStackMap_schemePt] using h
      have h2 : ((D.parameter.app ⟨op Uπ⟩).toFunctor.obj
            ((a.app ⟨op Uπ⟩).toFunctor.obj (schemePt q₂))) =
          schemePt (q₂ ≫ hfA) := by
        have h := congrArg (fun η :
            (schemeStack (Scheme.IdealSheafData.deformationSpace i.ker).left).toSchPseudofunctor ⟶
              (schemeStack (𝔸(PUnit.{u + 1}; B))).toSchPseudofunctor =>
            (η.app ⟨op Uπ⟩).toFunctor.obj (schemePt q₂)) hpar
        have hvcomp : ((a.vcomp D.parameter).app ⟨op Uπ⟩).toFunctor.obj
              (schemePt q₂) =
            (D.parameter.app ⟨op Uπ⟩).toFunctor.obj
              ((a.app ⟨op Uπ⟩).toFunctor.obj (schemePt q₂)) := by
          rfl
        simpa only [hvcomp, strictTransform_schemeStackMap_schemePt] using h
      have hmap : q₁ ≫ hfA = q₂ ≫ hfA := by
        let eP := (D.parameter.app ⟨op Uπ⟩).toFunctor.mapIso hcell_eval
        have eP' : schemePt (q₁ ≫ hfA) ≅ schemePt (q₂ ≫ hfA) :=
          eqToIso h1.symm ≪≫ eP ≪≫ eqToIso h2
        exact eq_of_hom_schemePt eP'.hom
      have happ : ∀ r : Uπ ⟶ (Scheme.IdealSheafData.deformationSpace i.ker).left,
          r.appTop (deformationSpaceParam i.ker) =
            (r ≫ hfA).appTop (AffineSpace.coord B PUnit.unit) := by
        intro r
        dsimp only [hfA]
        rw [deformationSpaceParam_eq]
        rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop]
        simp only [CommRingCat.comp_apply, AffineSpace.map_appTop_coord]
        rfl
      rw [happ q₁, happ q₂, hmap]
    have hJq : J.comap q₁ = J.comap q₂ :=
      strictTransformIdeal_comap_eq_of_flat i.ker q q₁ q₂ hbase hparam
    have hJw : (J.comap s₁).comap w = (J.comap s₂).comap w := by
      calc
        (J.comap s₁).comap w = J.comap (w ≫ s₁) :=
          (Scheme.IdealSheafData.comap_comp J w s₁).symm
        _ = J.comap (v ≫ q₁) := by rw [← hvq₁]
        _ = (J.comap q₁).comap v := Scheme.IdealSheafData.comap_comp J v q₁
        _ = (J.comap q₂).comap v := by rw [hJq]
        _ = J.comap (v ≫ q₂) := (Scheme.IdealSheafData.comap_comp J v q₂).symm
        _ = J.comap (w ≫ s₂) := by rw [hvq₂]
        _ = (J.comap s₂).comap w := Scheme.IdealSheafData.comap_comp J w s₂
    haveI : Flat w := inferInstance
    have hrange : Set.range w = Set.univ := Set.range_eq_univ.mpr hwS.surj
    exact AlgebraicGeometry.Scheme.IdealSheafData.eq_of_comap_eq_of_flat
      (f := w) (J.comap s₁) (J.comap s₂)
      (by rw [hrange]; exact Set.subset_univ _)
      (by rw [hrange]; exact Set.subset_univ _) hJw
  obtain ⟨F, hF⟩ := closedSubstack_of_atlas_ideal a haE haS J hcompat
  exact ⟨F, hF⟩

/-- The pullback of a closed subscheme ideal along a scheme map still cuts out the closed
substack over the composite map. -/
theorem closedSubstack_comap_cuts
    {E : StackInGroupoids.{u}} (Dsub : ClosedSubstack E)
    {S A : Scheme.{u}} (t : StackInGroupoids.Hom (schemeStack A) E)
    (q : A.IdealSheafData)
    (hq : letI : Dsub.objects.IsClosedUnderMapObj := Dsub.isClosedUnderMapObj
      ∃ toD : StackInGroupoids.Hom (schemeStack q.subscheme) Dsub.toStack,
        IsTwoCartesian toD (schemeStackMap q.subschemeι) Dsub.objects.ι t)
    (f : S ⟶ A) :
    letI : Dsub.objects.IsClosedUnderMapObj := Dsub.isClosedUnderMapObj
    ∃ toD : StackInGroupoids.Hom (schemeStack (q.comap f).subscheme) Dsub.toStack,
      IsTwoCartesian toD (schemeStackMap (q.comap f).subschemeι) Dsub.objects.ι
        ((schemeStackMap f).vcomp t) := by
  letI : Dsub.objects.IsClosedUnderMapObj := Dsub.isClosedUnderMapObj
  obtain ⟨toD, hcart⟩ := hq
  let fm : (q.comap f).subscheme ⟶ q.subscheme :=
    Scheme.IdealSheafData.subschemeMap (q.comap f) q f (q.le_map_comap f)
  have hsq : IsTwoCartesian (schemeStackMap (q.comap f).subschemeι)
      (schemeStackMap fm) (schemeStackMap f) (schemeStackMap q.subschemeι) :=
    schemePullbackIsTwoCartesian (AlgebraicGeometry.isPullback_subschemeι_comap q f)
  have hapex : IsTwoCartesian (schemeStackMap fm)
      (schemeStackMap (q.comap f).subschemeι) (schemeStackMap q.subschemeι)
      (schemeStackMap f) :=
    isTwoCartesian_swap hsq
  refine ⟨(schemeStackMap fm).vcomp toD, ?_⟩
  exact isTwoCartesian_paste_left hcart hapex rfl rfl

/-- An ideal on a scheme cutting out the pullback of a closed substack is compatible with
isomorphisms of its images in the substack: two scheme maps whose images are isomorphic pull the
ideal back to the same ideal. -/
theorem closedSubstack_comap_eq_of_obj_iso
    {E : StackInGroupoids.{u}} (Dsub : ClosedSubstack E)
    {S A : Scheme.{u}} (t : StackInGroupoids.Hom (schemeStack A) E)
    (q : A.IdealSheafData)
    (hq : letI : Dsub.objects.IsClosedUnderMapObj := Dsub.isClosedUnderMapObj
      ∃ toD : StackInGroupoids.Hom (schemeStack q.subscheme) Dsub.toStack,
        IsTwoCartesian toD (schemeStackMap q.subschemeι) Dsub.objects.ι t)
    (f g : S ⟶ A)
    (e : Nonempty (((t.app ⟨op S⟩).toFunctor.obj (schemePt f)) ≅
      ((t.app ⟨op S⟩).toFunctor.obj (schemePt g)))) :
    q.comap f = q.comap g := by
  letI : Dsub.objects.IsClosedUnderMapObj := Dsub.isClosedUnderMapObj
  have hf_obj :
      (((schemeStackMap f).vcomp t).app ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩ =
        (t.app ⟨op S⟩).toFunctor.obj (schemePt f) := by
    change (t.app ⟨op S⟩).toFunctor.obj
      (((schemeStackMap f).app ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩) = _
    rw [← schemePt_eq_mk]
    rw [strictTransform_schemeStackMap_schemePt]
    simp
  have hg_obj :
      (((schemeStackMap g).vcomp t).app ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩ =
        (t.app ⟨op S⟩).toFunctor.obj (schemePt g) := by
    change (t.app ⟨op S⟩).toFunctor.obj
      (((schemeStackMap g).app ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩) = _
    rw [← schemePt_eq_mk]
    rw [strictTransform_schemeStackMap_schemePt]
    simp
  let π₁ : (schemeStack S).toSchPseudofunctor ⟶ E.toSchPseudofunctor :=
    (schemeStackMap f).vcomp t
  let π₂ : (schemeStack S).toSchPseudofunctor ⟶ E.toSchPseudofunctor :=
    (schemeStackMap g).vcomp t
  let sm0 : (schemeStack S).toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor :=
    schemeStackMap (𝟙 S)
  have eBot : sm0 ≫ π₂ ≅ π₁ := by
    refine HodgeAtoms.Stack.strongTrans_iso_of_schemeStack_id _ _ ?_
    have hleft : ((sm0 ≫ π₂).app ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩ =
        (t.app ⟨op S⟩).toFunctor.obj (schemePt g) := by
      change (t.app ⟨op S⟩).toFunctor.obj
        (((schemeStackMap g).app ⟨op S⟩).toFunctor.obj
          (((schemeStackMap (𝟙 S)).app ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩)) = _
      rw [← schemePt_eq_mk]
      simp only [strictTransform_schemeStackMap_schemePt]
      simp
    have hright : (π₁.app ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩ =
        (t.app ⟨op S⟩).toFunctor.obj (schemePt f) := hf_obj
    exact eqToIso hleft ≪≫ e.some.symm ≪≫ eqToIso hright.symm
  obtain ⟨to_f, hcart_f⟩ := closedSubstack_comap_cuts Dsub t q hq f
  obtain ⟨to_g, hcart_g⟩ := closedSubstack_comap_cuts Dsub t q hq g
  have hEq := ClosedSubstack.ideal_eq_comap Dsub π₁ π₂ (𝟙 S) eBot
    (q.comap f) (q.comap g) ⟨to_f, hcart_f⟩ ⟨to_g, hcart_g⟩
  rw [Scheme.IdealSheafData.comap_id] at hEq
  exact hEq

/-- For an ideal sheaf q cutting out the pullback of a closed substack along a scheme chart, the
strict transform ideal descends to a closed substack of the total space of a deformation space
whose ideal on the Rees chart is the strict transform ideal. -/
theorem exists_closedSubstack_strictTransform_of_closedSubstack
    {B : Scheme.{u}} {W Z : StackOver B} {w : StackOver.Hom W Z}
    (D : StackDeformationSpace w)
    (T : Over B)
    (t : StackOver.Hom (schemeOverStack T) Z)
    (htE : IsRepresentableWith (HoldsViaSome @Etale) t.left)
    (htS : IsRepresentableWith (HoldsViaSome @Surjective) t.left)
    (U : Scheme.{u}) (i : U ⟶ T.left) [AlgebraicGeometry.IsClosedImmersion i]
    (j : StackInGroupoids.Hom (schemeStack U) W.X)
    (hcart : IsTwoCartesian j (schemeStackMap i) w.left t.left)
    (a : StackInGroupoids.Hom
      (schemeStack (Scheme.IdealSheafData.deformationSpace i.ker).left) D.total.X)
    (haE : IsRepresentableWith (HoldsViaSome @Etale) a)
    (haS : IsRepresentableWith (HoldsViaSome @Surjective) a)
    (hchart : IsTwoCartesian a
      (schemeStackMap ((Scheme.IdealSheafData.deformationSpace i.ker).hom ≫
        (𝔸(PUnit.{u + 1}; T.left) ↘ T.left)))
      D.projection.left t.left)
    (hpar : a.vcomp D.parameter = schemeStackMap
      ((Scheme.IdealSheafData.deformationSpace i.ker).hom ≫
        AffineSpace.map PUnit.{u + 1} T.hom))
    (V : ClosedSubstack Z.X)
    (q : T.left.IdealSheafData)
    (hq : letI : V.objects.IsClosedUnderMapObj := V.isClosedUnderMapObj
      ∃ toD : StackInGroupoids.Hom (schemeStack q.subscheme) V.toStack,
        IsTwoCartesian toD (schemeStackMap q.subschemeι) V.objects.ι t.left) :
    ∃ F : ClosedSubstack D.total.X,
      ∀ (S : Scheme.{u}) (x : D.total.X.toSchPseudofunctor.obj ⟨op S⟩)
        (V' : Scheme.{u}) (p : V' ⟶ S)
        (v : V' ⟶ (Scheme.IdealSheafData.deformationSpace i.ker).left),
        Etale p → Surjective p →
        Nonempty (((a.app ⟨op V'⟩).toFunctor.obj (schemePt v)) ≅
          (D.total.X.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj x) →
        (F.objects.prop ⟨op S⟩ x ↔
          (strictTransformIdeal i.ker q).comap v = ⊥) := by
  exact exists_closedSubstack_strictTransform_atlas D T t htE htS U i j hcart a haE haS hchart hpar q
    (fun f g e => closedSubstack_comap_eq_of_obj_iso V t.left q hq f g e)


end HodgeAtoms.Stack
