module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».c.square_zero_thickening
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_topology
import HodgeAtoms.Nodes.«def».c.square_zero_thickening.api
import TauCeti.AlgebraicGeometry.Morphisms.Thickening
import TauCeti.AlgebraicGeometry.AlgebraicSpace.AtlasRelation
import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback
import HodgeAtoms.Nodes.def.stack_layer.users.dm_realization.qcqs_algebraic_space_agreement
import HodgeAtoms.Nodes.def.stack_layer.discrete_hom_composition
import HodgeAtoms.Nodes.def.stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.def.stack_layer.stack_over.hom_public.strongTrans_eq_of_modification_ofAlgSpace
import HodgeAtoms.Nodes.def.stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.def.stack_layer.discrete_hom_composition_public.mapNatTransHomOfStrongTransIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.algebraic_space_etale_nilpotent_thickening_lift
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.chart_descent.etale_equiv_rel_quotient.stacks_02WW_general
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.chart_descent.etale_equiv_rel_coequalizer
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_private.helpers_0
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.isEtaleSpaceHom_comp
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.isEtaleSpaceHom_of_comp
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.iso_isEtaleSpaceHom
import HodgeAtoms.Nodes.def.stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.inverse_image_exact.common_predecessor
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.inverse_image_exact.chart_product.api
import HodgeAtoms.Nodes.Concepts.EtaleNilpotentThickeningMapLift
import HodgeAtoms.Nodes.Concepts.EtaleNilpotentThickeningObjectLift
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.section_pair_local_cover_lifting.etale_comp_atlas
import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.finite_product_locally_finite_type
import HodgeAtoms.Nodes.def.stack_layer.points.map
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.etale_precoverage_stable_base_change.points_lift_of_presheaf_isPullback
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.api.etalePrecoverage_mem_iff
import Mathlib.AlgebraicGeometry.PullbackCarrier
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.thickening_etale_lift_object

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

/-- Base change along `j` on the full étale sites of algebraic spaces, as a functor,
with Cartesian comparison squares on objects and arrows (presheaf level). -/
private theorem existsThickeningBaseChangeFunctor {X X' : AlgSpace.{u}} (j : X ⟶ X') :
    ∃ (F : AlgebraicSpaceEtaleObject (ofAlgSpace X').toSchPseudofunctor ⥤
        AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (q : ∀ U : AlgebraicSpaceEtaleObject (ofAlgSpace X').toSchPseudofunctor,
        (F.obj U).V ⟶ U.V),
      (∀ U, IsPullback (q U).hom
        (homOfStrongTrans (X := (F.obj U).V.obj) (Y := X.obj) (F.obj U).v)
        (homOfStrongTrans (X := U.V.obj) (Y := X'.obj) U.v) j.hom) ∧
      (∀ {U W} (f : U ⟶ W), (F.map f).φ.hom ≫ (q W).hom = (q U).hom ≫ f.φ.hom) ∧
      (∀ {U W} (f : U ⟶ W), (F.map f).φ.hom ≫
        homOfStrongTrans (X := (F.obj W).V.obj) (Y := X.obj) (F.obj W).v =
        homOfStrongTrans (X := (F.obj U).V.obj) (Y := X.obj) (F.obj U).v) ∧
      (∀ {U W} (f : U ⟶ W), IsPullback (F.map f).φ.hom (q U).hom (q W).hom f.φ.hom) := by
  have hU : ∀ U : AlgebraicSpaceEtaleObject (ofAlgSpace X').toSchPseudofunctor,
      ∃ (FU : AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
        (cU : FU.V ⟶ U.V),
        IsPullback cU.hom (homOfStrongTrans (X := FU.V.obj) (Y := X.obj) FU.v)
          (homOfStrongTrans (X := U.V.obj) (Y := X'.obj) U.v) j.hom := by
    intro U
    let Palg : AlgSpace.{u} := ⟨pullback j.hom (homOfStrongTrans (X := U.V.obj) (Y := X'.obj) U.v),
      isAlgebraicSpace_pullback j.hom (homOfStrongTrans (X := U.V.obj) (Y := X'.obj) U.v)
        X.property U.V.property X'.property⟩
    have hP : IsPullback (pullback.fst j.hom (homOfStrongTrans (X := U.V.obj) (Y := X'.obj) U.v))
        (pullback.snd j.hom (homOfStrongTrans (X := U.V.obj) (Y := X'.obj) U.v)) j.hom (homOfStrongTrans (X := U.V.obj) (Y := X'.obj) U.v) :=
      IsPullback.of_hasPullback _ _
    have hhom : ∀ {A B : SchemePresheaf.{u}} (α : A ⟶ B),
        homOfStrongTrans (ofPresheafHom α) = α := by
      intro A B α
      ext c x
      rfl
    have hisEt : IsRepresentableWith (HoldsViaSome @Etale)
        (ofPresheafHom (pullback.fst j.hom (homOfStrongTrans (X := U.V.obj) (Y := X'.obj) U.v)) :
          (ofAlgSpace Palg).toSchPseudofunctor.StrongTrans
            (ofAlgSpace X).toSchPseudofunctor) := by
      let m : StackInGroupoids.Hom (ofAlgSpace Palg) (ofAlgSpace X) :=
        ofPresheafHom (pullback.fst j.hom (homOfStrongTrans (X := U.V.obj) (Y := X'.obj) U.v))
      show IsRepresentableWith (HoldsViaSome @Etale) m
      obtain ⟨_, _, hW⟩ := U.isEtale
      refine ⟨fun T => isGroupoid _ T, fun T => isGroupoid _ T, ?_⟩
      intro T t
      let k : yoneda.obj T ⟶ X.obj := homOfStrongTrans t
      let tY : (schemeStack T).toSchPseudofunctor.StrongTrans
          (ofAlgSpace X').toSchPseudofunctor :=
        ofPresheafHom (k ≫ j.hom)
      obtain ⟨R, hR⟩ := hW T tY
      obtain ⟨r, hr⟩ := R.exists_isPullback
      have hr' : IsPullback r R.toBase (homOfStrongTrans (X := U.V.obj) (Y := X'.obj) U.v) (k ≫ j.hom) := hr
      let l : R.space ⟶ Palg.obj := hP.lift (R.toBase ≫ k) r hr'.w.symm
      have hSnd : l ≫ pullback.snd j.hom (homOfStrongTrans (X := U.V.obj) (Y := X'.obj) U.v) = r := hP.lift_snd _ _ _
      have hLeft : IsPullback l R.toBase
          (pullback.fst j.hom (homOfStrongTrans (X := U.V.obj) (Y := X'.obj) U.v)) k := by
        apply IsPullback.of_right (h₁₂ := pullback.snd j.hom (homOfStrongTrans (X := U.V.obj) (Y := X'.obj) U.v))
          (v₁₃ := homOfStrongTrans (X := U.V.obj) (Y := X'.obj) U.v) (h₂₂ := j.hom)
        · rw [hSnd]
          exact hr'
        · exact hP.lift_fst _ _ _
        · exact hP.flip
      have hLeft' : IsPullback l R.toBase (homOfStrongTrans m) (homOfStrongTrans t) := hLeft
      obtain ⟨R', e, he⟩ := exists_spaceRep_toBase_eq (m := m) (t := t)
        R.isAlgebraicSpace hLeft'
      refine ⟨R', ?_⟩
      have transfer {Q₁ Q₂ : SchemePresheaf.{u}} (e : Q₁ = Q₂) (q : Q₂ ⟶ yoneda.obj T) :
          HoldsViaSome @Etale (eqToHom e ≫ q) ↔ HoldsViaSome @Etale q := by
        subst Q₂
        simp
      rw [he]
      exact (transfer e _).mpr hR
    refine ⟨⟨Palg, ofPresheafHom (pullback.fst j.hom (homOfStrongTrans (X := U.V.obj) (Y := X'.obj) U.v)), hisEt⟩,
      ObjectProperty.homMk (pullback.snd j.hom (homOfStrongTrans (X := U.V.obj) (Y := X'.obj) U.v)), ?_⟩
    exact hP.flip
  choose Fobj c hc using hU
  have hpull : ∀ U, IsPullback (c U).hom (homOfStrongTrans (X := (Fobj U).V.obj) (Y := X.obj) (Fobj U).v)
      (homOfStrongTrans (X := U.V.obj) (Y := X'.obj) U.v) j.hom := fun U => (hc U)
  let ψ : ∀ {U W : AlgebraicSpaceEtaleObject (ofAlgSpace X').toSchPseudofunctor}
      (f : U ⟶ W), (Fobj U).V.obj ⟶ (Fobj W).V.obj :=
    fun {U W} f => (hpull W).lift ((c U).hom ≫ f.φ.hom)
      (homOfStrongTrans (X := (Fobj U).V.obj) (Y := X.obj) (Fobj U).v) (by
        calc ((c U).hom ≫ f.φ.hom) ≫ homOfStrongTrans (X := W.V.obj) (Y := X'.obj) W.v
            = (c U).hom ≫ homOfStrongTrans (X := U.V.obj) (Y := X'.obj) U.v := by
              rw [Category.assoc, Stack.etaleSiteHom_φ_hom_comp f]
          _ = homOfStrongTrans (X := (Fobj U).V.obj) (Y := X.obj) (Fobj U).v ≫ j.hom := (hpull U).w)
  have hψfst : ∀ {U W} (f : U ⟶ W), ψ f ≫ (c W).hom = (c U).hom ≫ f.φ.hom :=
    fun f => (hpull _).lift_fst _ _ _
  have hψsnd : ∀ {U W} (f : U ⟶ W),
      ψ f ≫ homOfStrongTrans (X := (Fobj W).V.obj) (Y := X.obj) (Fobj W).v = homOfStrongTrans (X := (Fobj U).V.obj) (Y := X.obj) (Fobj U).v :=
    fun f => (hpull _).lift_snd _ _ _
  have hiso : ∀ {U W : AlgebraicSpaceEtaleObject (ofAlgSpace X').toSchPseudofunctor} (f : U ⟶ W),
      @Iso ((ofAlgSpace (Fobj U).V).toSchPseudofunctor ⟶
        (ofAlgSpace X).toSchPseudofunctor) _ (Fobj U).v
        (Pseudofunctor.ofPresheafMap (ψ f) ≫
          ((Fobj W).v :
            (ofAlgSpace (Fobj W).V).toSchPseudofunctor ⟶
              (ofAlgSpace X).toSchPseudofunctor)) := by
    intro U W f
    apply eqToIso
    apply strongTrans_eq_of_pt
    intro T x
    have hpt : (homOfStrongTrans (X := (Fobj U).V.obj) (Y := X.obj) (Fobj U).v).app (Opposite.op T)
        (Pseudofunctor.ofPresheaf.objEquiv (Opposite.op T) x) =
      (homOfStrongTrans (X := (Fobj W).V.obj) (Y := X.obj) (Fobj W).v).app (Opposite.op T)
        ((ψ f).app (Opposite.op T)
          (Pseudofunctor.ofPresheaf.objEquiv (Opposite.op T) x)) := by
      rw [← hψsnd f]
      rfl
    exact hpt
  let φP : ∀ {U W} (f : U ⟶ W), (Fobj U).V ⟶ (Fobj W).V :=
    fun {U W} f => ObjectProperty.homMk (ψ f)
  have hφPhom : ∀ {U W} (f : U ⟶ W), (φP f).hom = ψ f := fun f => rfl
  let F : AlgebraicSpaceEtaleObject (ofAlgSpace X').toSchPseudofunctor ⥤
      AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor :=
    { obj := Fobj
      map := fun {U W} f => ⟨φP f, hiso f⟩
      map_id := by
        intro U
        apply Stack.inverseImageChartProductSiteHom_eq_of_φ_eq
        show φP (𝟙 U) = 𝟙 (Fobj U).V
        apply ObjectProperty.hom_ext
        simp only [hφPhom, ObjectProperty.FullSubcategory.id_hom]
        apply (hpull U).hom_ext
        · have hidφ : (𝟙 U : U ⟶ U).φ.hom = 𝟙 U.V.obj := rfl
          rw [hψfst (𝟙 U), hidφ]
          simp
        · rw [hψsnd (𝟙 U)]
          simp
      map_comp := by
        intro U W W' f g
        apply Stack.inverseImageChartProductSiteHom_eq_of_φ_eq
        show φP (f ≫ g) = φP f ≫ φP g
        apply ObjectProperty.hom_ext
        simp only [hφPhom, ObjectProperty.FullSubcategory.comp_hom]
        have hcompφ : ((f ≫ g).φ).hom = f.φ.hom ≫ g.φ.hom := rfl
        apply (hpull W').hom_ext
        · calc ψ (f ≫ g) ≫ (c W').hom
              = (c U).hom ≫ f.φ.hom ≫ g.φ.hom := by
                rw [hψfst (f ≫ g), hcompφ]
            _ = ((c U).hom ≫ f.φ.hom) ≫ g.φ.hom :=
                (Category.assoc _ _ _).symm
            _ = (ψ f ≫ (c W).hom) ≫ g.φ.hom := by rw [hψfst f]
            _ = ψ f ≫ (c W).hom ≫ g.φ.hom := Category.assoc _ _ _
            _ = ψ f ≫ (ψ g ≫ (c W').hom) := by rw [hψfst g]
            _ = (ψ f ≫ ψ g) ≫ (c W').hom := (Category.assoc _ _ _).symm
        · calc ψ (f ≫ g) ≫ homOfStrongTrans (X := (Fobj W').V.obj) (Y := X.obj) (Fobj W').v
              = homOfStrongTrans (X := (Fobj U).V.obj) (Y := X.obj) (Fobj U).v := hψsnd _
            _ = ψ f ≫ homOfStrongTrans (X := (Fobj W).V.obj) (Y := X.obj) (Fobj W).v := (hψsnd f).symm
            _ = ψ f ≫ (ψ g ≫ homOfStrongTrans (X := (Fobj W').V.obj) (Y := X.obj) (Fobj W').v) := by
                rw [hψsnd g]
            _ = (ψ f ≫ ψ g) ≫ homOfStrongTrans (X := (Fobj W').V.obj) (Y := X.obj) (Fobj W').v :=
                (Category.assoc _ _ _).symm }
  have harr : ∀ {U W} (f : U ⟶ W),
      IsPullback (ψ f) ((c U).hom) ((c W).hom) f.φ.hom := by
    intro U W f
    have hcomp : IsPullback
        (ψ f ≫ homOfStrongTrans (X := (Fobj W).V.obj) (Y := X.obj) (Fobj W).v)
        ((c U).hom) j.hom
        (f.φ.hom ≫ homOfStrongTrans (X := W.V.obj) (Y := X'.obj) W.v) := by
      rw [hψsnd f, Stack.etaleSiteHom_φ_hom_comp f]
      exact (hpull U).flip
    exact (IsPullback.paste_horiz_iff (hpull W).flip (hψfst f)).mp hcomp
  refine ⟨F, c, hpull, fun f => ?_, fun f => ?_, fun f => ?_⟩
  · exact hψfst f
  · exact hψsnd f
  · exact harr f

/-- The closed-immersion presheaf property of a square-zero thickening. -/
private theorem thickeningEtaleClosedPresheaf {X X' : AlgSpace.{u}} (j : X ⟶ X')
    (hj : MorphismProperty.presheaf
      (@HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening) j.hom) :
    MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion j.hom := by
  have hle :
      (@HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening) ≤
        @AlgebraicGeometry.IsClosedImmersion := by
    intro A B i hi
    exact ((HodgeAtoms.Nodes.«def».c.square_zero_thickening.isSquareZeroThickening_iff
      i).1 hi).1
  exact MorphismProperty.relative_monotone hle j.hom hj

/-- Base change along a square-zero thickening is faithful on the full small étale sites. -/
private theorem thickeningEtaleBaseChangeFaithful {X X' : AlgSpace.{u}} (j : X ⟶ X')
    (hj : MorphismProperty.presheaf
      (@HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening) j.hom)
    (F : AlgebraicSpaceEtaleObject (ofAlgSpace X').toSchPseudofunctor ⥤
      AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
    (q : ∀ U : AlgebraicSpaceEtaleObject (ofAlgSpace X').toSchPseudofunctor,
      (F.obj U).V ⟶ U.V)
    (hq : ∀ U, IsPullback (q U).hom (homOfStrongTrans (X := (F.obj U).V.obj) (Y := X.obj) (F.obj U).v)
      (homOfStrongTrans (X := U.V.obj) (Y := X'.obj) U.v) j.hom)
    (hψfst : ∀ {U W} (f : U ⟶ W), (F.map f).φ.hom ≫ (q W).hom = (q U).hom ≫ f.φ.hom) :
    F.Faithful := by
  refine ⟨?_⟩
  intro U W f₁ f₂ h
  apply Stack.inverseImageChartProductSiteHom_eq_of_φ_eq
  apply ObjectProperty.hom_ext
  ext ⟨S⟩ u
  set umap : yoneda.obj S ⟶ U.V.obj := yonedaEquiv.symm u with humapdef
  set g_u : yoneda.obj S ⟶ X'.obj :=
    umap ≫ homOfStrongTrans (X := U.V.obj) (Y := X'.obj) U.v with hgdef
  set B : Scheme.{u} := hj.1.pullback g_u with hBdef
  set sndB : B ⟶ S := hj.1.snd g_u with hsndBdef
  set fstB : yoneda.obj B ⟶ X.obj := hj.1.fst g_u with hfstBdef
  have hB : IsPullback fstB (yoneda.map sndB) j.hom g_u := hj.1.isPullback g_u
  have hsndB : HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening sndB :=
    hj.property_snd g_u
  set Zpre : SchemePresheaf.{u} :=
    pullback g_u (homOfStrongTrans (X := W.V.obj) (Y := X'.obj) W.v) with hZpredef
  set ZAlg : AlgSpace.{u} := ⟨Zpre, isAlgebraicSpace_pullback g_u
    (homOfStrongTrans (X := W.V.obj) (Y := X'.obj) W.v)
    (IsAlgebraicSpace.yoneda_obj S) W.V.property X'.property⟩ with hZAlgdef
  set qZ : ZAlg ⟶ AlgSpace.ofScheme.obj S :=
    ObjectProperty.homMk (pullback.fst g_u
      (homOfStrongTrans (X := W.V.obj) (Y := X'.obj) W.v)) with hqZdef
  set sndZ : ZAlg ⟶ W.V :=
    ObjectProperty.homMk (pullback.snd g_u
      (homOfStrongTrans (X := W.V.obj) (Y := X'.obj) W.v)) with hsndZdef
  have hvW : IsEtaleSpaceHom (⟨homOfStrongTrans W.v⟩ : W.V ⟶ X') :=
    thickeningEtaleSpaceHom_v W
  have hqZEt : IsEtaleSpaceHom qZ := by
    apply isEtaleSpaceHom_of_isPullback_fst qZ sndZ (ObjectProperty.homMk g_u)
      ⟨homOfStrongTrans W.v⟩ _ hvW
    exact IsPullback.of_hasPullback _ _
  have hqZ : HoldsViaSome @Etale qZ.hom := by
    have hhomW : homOfStrongTrans (Pseudofunctor.ofPresheafMap qZ.hom) = qZ.hom := by
      ext c x
      rfl
    exact hhomW ▸ holdsViaSome_homOfStrongTrans _
      ((isEtaleSpaceHom_iff qZ).mp hqZEt)
  have hbij := thickeningEtaleSectionBijective sndB hsndB ZAlg qZ hqZ
  have hcompat : ∀ (f : U ⟶ W),
      (yonedaEquiv.symm ((f.φ.hom).app (op S) u)) ≫
        homOfStrongTrans (X := W.V.obj) (Y := X'.obj) W.v = g_u := by
    intro f
    apply yonedaEquiv.injective
    calc yonedaEquiv ((yonedaEquiv.symm ((f.φ.hom).app (op S) u)) ≫
          homOfStrongTrans (X := W.V.obj) (Y := X'.obj) W.v)
        = (homOfStrongTrans (X := W.V.obj) (Y := X'.obj) W.v).app (op S)
            ((f.φ.hom).app (op S) u) := by
          rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
      _ = (f.φ.hom ≫ homOfStrongTrans (X := W.V.obj) (Y := X'.obj) W.v).app (op S) u := rfl
      _ = (homOfStrongTrans (X := U.V.obj) (Y := X'.obj) U.v).app (op S) u := by
          rw [← Stack.etaleSiteHom_φ_hom_comp f]
      _ = yonedaEquiv g_u := by
          rw [hgdef, yonedaEquiv_comp, humapdef, Equiv.apply_symm_apply]
  set hpullZ : IsPullback (pullback.fst g_u (homOfStrongTrans (X := W.V.obj) (Y := X'.obj) W.v))
      (pullback.snd g_u (homOfStrongTrans (X := W.V.obj) (Y := X'.obj) W.v)) g_u
      (homOfStrongTrans (X := W.V.obj) (Y := X'.obj) W.v) :=
    IsPullback.of_hasPullback _ _
  set zmap : ∀ (f : U ⟶ W), yoneda.obj S ⟶ Zpre := fun f => hpullZ.lift (𝟙 (yoneda.obj S))
    (yonedaEquiv.symm ((f.φ.hom).app (op S) u)) (by
      rw [Category.id_comp]
      exact (hcompat f).symm)
  have hzmap_fst : ∀ f, zmap f ≫ pullback.fst g_u
      (homOfStrongTrans (X := W.V.obj) (Y := X'.obj) W.v) = 𝟙 (yoneda.obj S) :=
    fun f => hpullZ.lift_fst _ _ _
  have hzmap_snd : ∀ f, zmap f ≫ pullback.snd g_u
      (homOfStrongTrans (X := W.V.obj) (Y := X'.obj) W.v) =
        yonedaEquiv.symm ((f.φ.hom).app (op S) u) :=
    fun f => hpullZ.lift_snd _ _ _
  set sS : ∀ f : U ⟶ W, {s : ZAlg.obj.obj (op S) //
      qZ.hom.app (op S) s = (𝟙 S : (yoneda.obj S).obj (op S))} :=
    fun f => ⟨(zmap f).app (op S) (𝟙 S), by
      have h := congrArg (fun φ : yoneda.obj S ⟶ yoneda.obj S => φ.app (op S) (𝟙 S)) (hzmap_fst f)
      exact h⟩
  have hγ : ((F.map f₁).φ.hom).app (op B) (((hq U).lift (yoneda.map sndB ≫ umap) fstB (by
        rw [Category.assoc, ← hgdef, ← hB.w])).app (op B) (𝟙 B)) =
      ((F.map f₂).φ.hom).app (op B) (((hq U).lift (yoneda.map sndB ≫ umap) fstB (by
        rw [Category.assoc, ← hgdef, ← hB.w])).app (op B) (𝟙 B)) :=
    congrArg (fun φ : (F.obj U).V.obj ⟶ (F.obj W).V.obj => φ.app (op B)
      (((hq U).lift (yoneda.map sndB ≫ umap) fstB (by
        rw [Category.assoc, ← hgdef, ← hB.w])).app (op B) (𝟙 B)))
      (congrArg (fun φ => φ.hom) (congrArg EtaleSiteHom.φ h))
  have hBmaps : yoneda.map sndB ≫ zmap f₂ = yoneda.map sndB ≫ zmap f₁ := by
    apply hpullZ.hom_ext
    · rw [Category.assoc, hzmap_fst f₂, Category.assoc, hzmap_fst f₁, Category.comp_id]
    · have h2u : U.V.obj.map sndB.op (umap.app (op S) (𝟙 S)) =
          U.V.obj.map sndB.op u :=
        congrArg (fun x => U.V.obj.map sndB.op x)
          (Equiv.apply_symm_apply yonedaEquiv u)
      have hpt : (q U).hom.app (op B)
          (((hq U).lift (yoneda.map sndB ≫ umap) fstB (by
            rw [Category.assoc, ← hgdef, ← hB.w])).app (op B) (𝟙 B)) =
          U.V.obj.map sndB.op u := by
        calc (q U).hom.app (op B) (((hq U).lift (yoneda.map sndB ≫ umap) fstB (by
              rw [Category.assoc, ← hgdef, ← hB.w])).app (op B) (𝟙 B))
            = yonedaEquiv (((hq U).lift (yoneda.map sndB ≫ umap) fstB (by
                rw [Category.assoc, ← hgdef, ← hB.w])) ≫ (q U).hom) := by
              rw [yonedaEquiv_comp]
              rfl
          _ = yonedaEquiv (yoneda.map sndB ≫ umap) := by
              rw [(hq U).lift_fst]
          _ = umap.app (op B) sndB := by
              rw [yonedaEquiv_comp, yonedaEquiv_yoneda_map]
          _ = U.V.obj.map sndB.op u := by
              calc umap.app (op B) sndB = umap.app (op B) (sndB ≫ 𝟙 S) :=
                    congrArg (umap.app (op B)) (Category.comp_id sndB).symm
                _ = umap.app (op B) ((yoneda.obj S).map sndB.op (𝟙 S)) := rfl
                _ = U.V.obj.map sndB.op (umap.app (op S) (𝟙 S)) :=
                    NatTrans.naturality_apply umap sndB.op (𝟙 S)
                _ = U.V.obj.map sndB.op u := h2u
      have key : ∀ f : U ⟶ W, W.V.obj.map sndB.op ((f.φ.hom).app (op S) u) =
          (q W).hom.app (op B) (((F.map f).φ.hom).app (op B)
            (((hq U).lift (yoneda.map sndB ≫ umap) fstB (by
              rw [Category.assoc, ← hgdef, ← hB.w])).app (op B) (𝟙 B))) := by
        intro f
        calc W.V.obj.map sndB.op ((f.φ.hom).app (op S) u)
            = (f.φ.hom).app (op B) (U.V.obj.map sndB.op u) :=
              (NatTrans.naturality_apply f.φ.hom sndB.op u).symm
          _ = (f.φ.hom).app (op B) ((q U).hom.app (op B)
                (((hq U).lift (yoneda.map sndB ≫ umap) fstB (by
                  rw [Category.assoc, ← hgdef, ← hB.w])).app (op B) (𝟙 B))) := by
              rw [hpt]
          _ = ((q U).hom ≫ f.φ.hom).app (op B)
                (((hq U).lift (yoneda.map sndB ≫ umap) fstB (by
                  rw [Category.assoc, ← hgdef, ← hB.w])).app (op B) (𝟙 B)) := rfl
          _ = ((F.map f).φ.hom ≫ (q W).hom).app (op B)
                (((hq U).lift (yoneda.map sndB ≫ umap) fstB (by
                  rw [Category.assoc, ← hgdef, ← hB.w])).app (op B) (𝟙 B)) := by
              rw [hψfst f]
          _ = (q W).hom.app (op B) (((F.map f).φ.hom).app (op B)
                (((hq U).lift (yoneda.map sndB ≫ umap) fstB (by
                  rw [Category.assoc, ← hgdef, ← hB.w])).app (op B) (𝟙 B))) := rfl
      calc yoneda.map sndB ≫ zmap f₂ ≫ pullback.snd g_u
            (homOfStrongTrans (X := W.V.obj) (Y := X'.obj) W.v)
          = yoneda.map sndB ≫ yonedaEquiv.symm ((f₂.φ.hom).app (op S) u) := by
            rw [hzmap_snd f₂]
        _ = yoneda.map sndB ≫ yonedaEquiv.symm ((f₁.φ.hom).app (op S) u) := by
            apply yonedaEquiv.injective
            calc yonedaEquiv (yoneda.map sndB ≫ yonedaEquiv.symm ((f₂.φ.hom).app (op S) u))
                = (yonedaEquiv.symm ((f₂.φ.hom).app (op S) u)).app (op B) sndB := by
                  rw [yonedaEquiv_comp, yonedaEquiv_yoneda_map]
              _ = W.V.obj.map sndB.op ((f₂.φ.hom).app (op S) u) :=
                  yonedaEquiv_symm_app_apply _ _ _
              _ = (q W).hom.app (op B) (((F.map f₂).φ.hom).app (op B)
                    (((hq U).lift (yoneda.map sndB ≫ umap) fstB (by
                      rw [Category.assoc, ← hgdef, ← hB.w])).app (op B) (𝟙 B))) :=
                  key f₂
              _ = (q W).hom.app (op B) (((F.map f₁).φ.hom).app (op B)
                    (((hq U).lift (yoneda.map sndB ≫ umap) fstB (by
                      rw [Category.assoc, ← hgdef, ← hB.w])).app (op B) (𝟙 B))) :=
                  congrArg ((q W).hom.app (op B)) hγ.symm
              _ = W.V.obj.map sndB.op ((f₁.φ.hom).app (op S) u) := (key f₁).symm
              _ = (yonedaEquiv.symm ((f₁.φ.hom).app (op S) u)).app (op B) sndB :=
                  (yonedaEquiv_symm_app_apply _ _ _).symm
              _ = yonedaEquiv (yoneda.map sndB ≫
                    yonedaEquiv.symm ((f₁.φ.hom).app (op S) u)) := by
                  rw [yonedaEquiv_comp, yonedaEquiv_yoneda_map]
        _ = yoneda.map sndB ≫ zmap f₁ ≫ pullback.snd g_u
              (homOfStrongTrans (X := W.V.obj) (Y := X'.obj) W.v) := by
            rw [hzmap_snd f₁]
  have himg : ZAlg.obj.map sndB.op ((sS f₂).1) =
      ZAlg.obj.map sndB.op ((sS f₁).1) := by
    apply Equiv.injective yonedaEquiv.symm
    calc yonedaEquiv.symm (ZAlg.obj.map sndB.op ((zmap f₂).app (op S) (𝟙 S)))
        = yoneda.map sndB ≫ yonedaEquiv.symm ((zmap f₂).app (op S) (𝟙 S)) :=
          yonedaEquiv_symm_map sndB.op _
      _ = yoneda.map sndB ≫ zmap f₂ :=
          congrArg (fun φ => yoneda.map sndB ≫ φ)
            (Equiv.symm_apply_apply yonedaEquiv (zmap f₂))
      _ = yoneda.map sndB ≫ zmap f₁ := hBmaps
      _ = yoneda.map sndB ≫ yonedaEquiv.symm ((zmap f₁).app (op S) (𝟙 S)) :=
          (congrArg (fun φ => yoneda.map sndB ≫ φ)
            (Equiv.symm_apply_apply yonedaEquiv (zmap f₁))).symm
      _ = yonedaEquiv.symm (ZAlg.obj.map sndB.op ((zmap f₁).app (op S) (𝟙 S))) :=
          (yonedaEquiv_symm_map sndB.op _).symm
  have hsec : (sS f₁) = (sS f₂) :=
    hbij.injective (Subtype.ext himg.symm)
  have hval : (zmap f₁).app (op S) (𝟙 S) = (zmap f₂).app (op S) (𝟙 S) :=
    congrArg Subtype.val hsec
  calc (f₁.φ.hom).app (op S) u
      = (zmap f₁ ≫ pullback.snd g_u
          (homOfStrongTrans (X := W.V.obj) (Y := X'.obj) W.v)).app (op S) (𝟙 S) := by
        rw [hzmap_snd f₁, ← yonedaEquiv_apply, Equiv.apply_symm_apply]
    _ = (zmap f₂ ≫ pullback.snd g_u
          (homOfStrongTrans (X := W.V.obj) (Y := X'.obj) W.v)).app (op S) (𝟙 S) :=
        congrArg (fun φ : yoneda.obj S ⟶ Zpre =>
          (φ ≫ pullback.snd g_u
            (homOfStrongTrans (X := W.V.obj) (Y := X'.obj) W.v)).app (op S) (𝟙 S))
          (by
            apply yonedaEquiv.injective
            rw [yonedaEquiv_apply, yonedaEquiv_apply]
            exact hval)
    _ = (f₂.φ.hom).app (op S) u := by
        rw [hzmap_snd f₂, ← yonedaEquiv_apply, Equiv.apply_symm_apply]

/-- The unique lifted section over a test scheme used to build a preimage under base change
along a square-zero thickening. -/
private theorem thickeningEtaleFullSection {X X' : AlgSpace.{u}} (j : X ⟶ X')
    (hj : MorphismProperty.presheaf
      (@HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening) j.hom)
    (F : AlgebraicSpaceEtaleObject (ofAlgSpace X').toSchPseudofunctor ⥤
      AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
    (q : ∀ U : AlgebraicSpaceEtaleObject (ofAlgSpace X').toSchPseudofunctor,
      (F.obj U).V ⟶ U.V)
    (hq : ∀ U, IsPullback (q U).hom (homOfStrongTrans (X := (F.obj U).V.obj) (Y := X.obj) (F.obj U).v)
      (homOfStrongTrans (X := U.V.obj) (Y := X'.obj) U.v) j.hom)
    {U W : AlgebraicSpaceEtaleObject (ofAlgSpace X').toSchPseudofunctor}
    (g : F.obj U ⟶ F.obj W) (S : Scheme.{u}) (u : U.V.obj.obj (op S)) :
    ∃! w : W.V.obj.obj (op S),
      (homOfStrongTrans W.v).app (op S) w = (homOfStrongTrans U.v).app (op S) u ∧
      W.V.obj.map (hj.1.snd (yonedaEquiv.symm u ≫ homOfStrongTrans U.v)).op w =
        (q W).hom.app (op (hj.1.pullback (yonedaEquiv.symm u ≫ homOfStrongTrans U.v)))
          (g.φ.hom.app (op (hj.1.pullback (yonedaEquiv.symm u ≫ homOfStrongTrans U.v)))
            (((hq U).lift (yoneda.map (hj.1.snd (yonedaEquiv.symm u ≫
                homOfStrongTrans U.v)) ≫ yonedaEquiv.symm u)
              (hj.1.fst (yonedaEquiv.symm u ≫ homOfStrongTrans U.v))
              (by
                rw [Category.assoc]
                exact (hj.1.isPullback _).w.symm)).app
              (op (hj.1.pullback (yonedaEquiv.symm u ≫ homOfStrongTrans U.v)))
              (𝟙 (hj.1.pullback (yonedaEquiv.symm u ≫ homOfStrongTrans U.v))))) := by
  set umap : yoneda.obj S ⟶ U.V.obj := yonedaEquiv.symm u with humapdef
  set g_u : yoneda.obj S ⟶ X'.obj := umap ≫ homOfStrongTrans U.v with hgdef
  set B : Scheme.{u} := hj.1.pullback g_u with hBdef
  set sndB : B ⟶ S := hj.1.snd g_u with hsndBdef
  set fstB : yoneda.obj B ⟶ X.obj := hj.1.fst g_u with hfstBdef
  have hB : IsPullback fstB (yoneda.map sndB) j.hom g_u := hj.1.isPullback g_u
  have hsndB : HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening sndB :=
    hj.property_snd g_u
  have humap_sndB : umap.app (op B) sndB = U.V.obj.map sndB.op u := by
    calc umap.app (op B) sndB = umap.app (op B) (sndB ≫ 𝟙 S) := by
          rw [Category.comp_id]
      _ = U.V.obj.map sndB.op (umap.app (op S) (𝟙 S)) :=
          NatTrans.naturality_apply umap sndB.op (𝟙 S)
      _ = U.V.obj.map sndB.op u := by
          rw [humapdef]
          congr 1
          exact Equiv.apply_symm_apply yonedaEquiv u
  set pt₀map : yoneda.obj B ⟶ (F.obj U).V.obj :=
    (hq U).lift (yoneda.map sndB ≫ umap) fstB (by
      rw [Category.assoc, ← hgdef, ← hB.w]) with hpt₀mapdef
  set pt₀elem : (F.obj U).V.obj.obj (op B) := pt₀map.app (op B) (𝟙 B) with hpt₀elemdef
  set γpt : (F.obj W).V.obj.obj (op B) := g.φ.hom.app (op B) pt₀elem with hγptdef
  set w₀ : W.V.obj.obj (op B) := (q W).hom.app (op B) γpt with hw₀def
  set Zpre : SchemePresheaf.{u} :=
    pullback g_u (homOfStrongTrans W.v) with hZpredef
  set ZAlg : AlgSpace.{u} := ⟨Zpre, isAlgebraicSpace_pullback g_u
    (homOfStrongTrans W.v) (IsAlgebraicSpace.yoneda_obj S) W.V.property X'.property⟩
    with hZAlgdef
  set qZ : ZAlg ⟶ AlgSpace.ofScheme.obj S :=
    ObjectProperty.homMk (pullback.fst g_u (homOfStrongTrans W.v)) with hqZdef
  set sndZ : ZAlg ⟶ W.V :=
    ObjectProperty.homMk (pullback.snd g_u (homOfStrongTrans W.v)) with hsndZdef
  set hpullZ : IsPullback (pullback.fst g_u (homOfStrongTrans W.v))
      (pullback.snd g_u (homOfStrongTrans W.v)) g_u (homOfStrongTrans W.v) :=
    IsPullback.of_hasPullback _ _
  have hvW : IsEtaleSpaceHom (⟨homOfStrongTrans W.v⟩ : W.V ⟶ X') :=
    thickeningEtaleSpaceHom_v W
  have hqZEt : IsEtaleSpaceHom qZ := by
    apply isEtaleSpaceHom_of_isPullback_fst qZ sndZ (ObjectProperty.homMk g_u)
      ⟨homOfStrongTrans W.v⟩ _ hvW
    exact IsPullback.of_hasPullback _ _
  have hqZ : HoldsViaSome @Etale qZ.hom := by
    have hhomW : homOfStrongTrans (Pseudofunctor.ofPresheafMap qZ.hom) = qZ.hom := by
      ext c x
      rfl
    exact hhomW ▸ holdsViaSome_homOfStrongTrans _
      ((isEtaleSpaceHom_iff qZ).mp hqZEt)
  have hbij := thickeningEtaleSectionBijective sndB hsndB ZAlg qZ hqZ
  have hcompat₀ : yoneda.map sndB ≫ g_u = yonedaEquiv.symm w₀ ≫ homOfStrongTrans W.v := by
    apply yonedaEquiv.injective
    calc yonedaEquiv (yoneda.map sndB ≫ g_u)
        = (homOfStrongTrans U.v).app (op B) (U.V.obj.map sndB.op u) := by
          rw [hgdef, yonedaEquiv_comp, yonedaEquiv_yoneda_map]
          exact congrArg (fun x => (homOfStrongTrans U.v).app (op B) x) humap_sndB
      _ = (homOfStrongTrans W.v).app (op B) w₀ := by
          have h1 : (homOfStrongTrans U.v).app (op B) (U.V.obj.map sndB.op u) =
              (homOfStrongTrans U.v).app (op B) ((q U).hom.app (op B) pt₀elem) := by
            congr 1
            calc U.V.obj.map sndB.op u = umap.app (op B) sndB := humap_sndB.symm
              _ = yonedaEquiv (yoneda.map sndB ≫ umap) := by
                  rw [yonedaEquiv_comp, yonedaEquiv_yoneda_map]
              _ = yonedaEquiv (pt₀map ≫ (q U).hom) := by
                  rw [hpt₀mapdef, (hq U).lift_fst]
              _ = (q U).hom.app (op B) pt₀elem := by
                  rw [hpt₀elemdef, yonedaEquiv_comp, yonedaEquiv_apply]
          rw [h1]
          calc (homOfStrongTrans U.v).app (op B) ((q U).hom.app (op B) pt₀elem)
              = ((q U).hom ≫ homOfStrongTrans U.v).app (op B) pt₀elem := rfl
            _ = (homOfStrongTrans (F.obj U).v ≫ j.hom).app (op B) pt₀elem := by
                rw [(hq U).w]
            _ = j.hom.app (op B)
                  ((homOfStrongTrans (F.obj U).v).app (op B) pt₀elem) := rfl
            _ = j.hom.app (op B)
                  ((g.φ.hom ≫ homOfStrongTrans (F.obj W).v).app (op B) pt₀elem) := by
                rw [← Stack.etaleSiteHom_φ_hom_comp]
            _ = j.hom.app (op B)
                  ((homOfStrongTrans (F.obj W).v).app (op B) γpt) := rfl
            _ = (homOfStrongTrans (F.obj W).v ≫ j.hom).app (op B) γpt := rfl
            _ = ((q W).hom ≫ homOfStrongTrans W.v).app (op B) γpt := by
                rw [(hq W).w]
            _ = (homOfStrongTrans W.v).app (op B) ((q W).hom.app (op B) γpt) := rfl
      _ = yonedaEquiv (yonedaEquiv.symm w₀ ≫ homOfStrongTrans W.v) := by
          rw [hw₀def, yonedaEquiv_comp, Equiv.apply_symm_apply]
  set z₀map : yoneda.obj B ⟶ Zpre :=
    hpullZ.lift (yoneda.map sndB) (yonedaEquiv.symm w₀) hcompat₀ with hz₀mapdef
  set z₀elem : ZAlg.obj.obj (op B) := z₀map.app (op B) (𝟙 B) with hz₀elemdef
  have hsB : qZ.hom.app (op B) z₀elem = (sndB : (yoneda.obj S).obj (op B)) := by
    have h := congrArg (fun φ : yoneda.obj B ⟶ yoneda.obj S => φ.app (op B) (𝟙 B))
      (hpullZ.lift_fst (yoneda.map sndB) (yonedaEquiv.symm w₀) hcompat₀)
    exact h.trans (Category.id_comp sndB)
  obtain ⟨sT, hsT⟩ := hbij.surjective ⟨z₀elem, hsB⟩
  have hsTval : ZAlg.obj.map sndB.op sT.1 = z₀elem := congrArg Subtype.val hsT
  refine ⟨sndZ.hom.app (op S) sT.1, ⟨?_, ?_⟩, ?_⟩
  · calc (homOfStrongTrans W.v).app (op S) (sndZ.hom.app (op S) sT.1)
        = (pullback.snd g_u (homOfStrongTrans W.v) ≫ homOfStrongTrans W.v).app (op S)
            sT.1 := rfl
      _ = (pullback.fst g_u (homOfStrongTrans W.v) ≫ g_u).app (op S) sT.1 := by
          rw [hpullZ.w]
      _ = g_u.app (op S) (qZ.hom.app (op S) sT.1) := rfl
      _ = (homOfStrongTrans U.v).app (op S) u := by
          rw [sT.2]
          calc g_u.app (op S) (𝟙 S) = (homOfStrongTrans U.v).app (op S) (umap.app (op S) (𝟙 S)) := rfl
            _ = (homOfStrongTrans U.v).app (op S) u := by
                rw [humapdef]
                congr 1
                exact Equiv.apply_symm_apply yonedaEquiv u
  · calc W.V.obj.map sndB.op (sndZ.hom.app (op S) sT.1)
        = sndZ.hom.app (op B) (ZAlg.obj.map sndB.op sT.1) :=
          (NatTrans.naturality_apply sndZ.hom sndB.op sT.1).symm
      _ = sndZ.hom.app (op B) z₀elem := by rw [hsTval]
      _ = (z₀map ≫ pullback.snd g_u (homOfStrongTrans W.v)).app (op B) (𝟙 B) := rfl
      _ = (yonedaEquiv.symm w₀).app (op B) (𝟙 B) := by
          rw [hz₀mapdef, hpullZ.lift_snd]
      _ = w₀ := by
          rw [← yonedaEquiv_apply, Equiv.apply_symm_apply]
  · intro w' hw'
    set zmap' : yoneda.obj S ⟶ Zpre := hpullZ.lift (𝟙 (yoneda.obj S))
      (yonedaEquiv.symm w') ((Category.id_comp g_u).trans (by
        apply yonedaEquiv.injective
        calc yonedaEquiv g_u = (homOfStrongTrans U.v).app (op S) u := by
              rw [hgdef, yonedaEquiv_comp, humapdef, Equiv.apply_symm_apply]
          _ = (homOfStrongTrans W.v).app (op S) w' := hw'.1.symm
          _ = yonedaEquiv (yonedaEquiv.symm w' ≫ homOfStrongTrans W.v) := by
              rw [yonedaEquiv_comp, Equiv.apply_symm_apply]))
      with hzmap'def
    have hzmap'fst : zmap' ≫ pullback.fst g_u (homOfStrongTrans W.v) =
        𝟙 (yoneda.obj S) := hpullZ.lift_fst _ _ _
    have hzmap'snd : zmap' ≫ pullback.snd g_u (homOfStrongTrans W.v) =
        yonedaEquiv.symm w' := hpullZ.lift_snd _ _ _
    set sS' : {s : ZAlg.obj.obj (op S) //
        qZ.hom.app (op S) s = (𝟙 S : (yoneda.obj S).obj (op S))} :=
      ⟨(zmap').app (op S) (𝟙 S), by
        have h := congrArg (fun φ : yoneda.obj S ⟶ yoneda.obj S =>
          φ.app (op S) (𝟙 S)) hzmap'fst
        exact h⟩
    have hmap_eq : yoneda.map sndB ≫ zmap' = z₀map := by
      apply hpullZ.hom_ext
      · rw [Category.assoc, hzmap'fst, Category.comp_id, hz₀mapdef, hpullZ.lift_fst]
      · rw [Category.assoc, hzmap'snd, hz₀mapdef, hpullZ.lift_snd]
        apply yonedaEquiv.injective
        rw [yonedaEquiv_comp, yonedaEquiv_yoneda_map]
        calc (yonedaEquiv.symm w').app (op B) sndB = W.V.obj.map sndB.op w' :=
              yonedaEquiv_symm_app_apply w' (op B) sndB
          _ = w₀ := hw'.2
          _ = yonedaEquiv (yonedaEquiv.symm w₀) :=
              (Equiv.apply_symm_apply yonedaEquiv w₀).symm
    have himg' : ZAlg.obj.map sndB.op sS'.1 = z₀elem := by
      have h2 : (zmap').app (op B) sndB = z₀elem := by
        calc (zmap').app (op B) sndB = (zmap').app (op B) (𝟙 B ≫ sndB) := by
              rw [Category.id_comp]
          _ = (yoneda.map sndB ≫ zmap').app (op B) (𝟙 B) := rfl
          _ = z₀map.app (op B) (𝟙 B) := by rw [hmap_eq]
          _ = z₀elem := rfl
      calc ZAlg.obj.map sndB.op sS'.1
          = (zmap').app (op B) ((yoneda.obj S).map sndB.op (𝟙 S)) := by
            exact (NatTrans.naturality_apply (zmap') sndB.op (𝟙 S)).symm
        _ = (zmap').app (op B) sndB := by
            congr 1
        _ = z₀elem := h2
    have hsec' : sS' = sT := hbij.injective (Subtype.ext (himg'.trans hsTval.symm))
    have hval' : (zmap').app (op S) (𝟙 S) = sT.1 := congrArg Subtype.val hsec'
    calc w' = (yonedaEquiv.symm w').app (op S) (𝟙 S) := by
          rw [← yonedaEquiv_apply, Equiv.apply_symm_apply]
      _ = (zmap' ≫ pullback.snd g_u (homOfStrongTrans W.v)).app (op S) (𝟙 S) := by
          rw [hzmap'snd]
      _ = (pullback.snd g_u (homOfStrongTrans W.v)).app (op S)
            ((zmap').app (op S) (𝟙 S)) := rfl
      _ = (pullback.snd g_u (homOfStrongTrans W.v)).app (op S) sT.1 := by
          rw [hval']
      _ = sndZ.hom.app (op S) sT.1 := rfl

/-- Comparison map between the thickened test schemes over `u` and over its restriction. -/
private theorem thickeningEtaleFullNatSigma {X X' : AlgSpace.{u}} (j : X ⟶ X')
    (hj : MorphismProperty.presheaf
      (@HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening) j.hom)
    {U : AlgebraicSpaceEtaleObject (ofAlgSpace X').toSchPseudofunctor}
    {S S' : Scheme.{u}ᵒᵖ} (φ : S ⟶ S') (u : U.V.obj.obj S) :
    ∃ σ : hj.1.pullback (yonedaEquiv.symm (U.V.obj.map φ u) ≫
          homOfStrongTrans U.v) ⟶
        hj.1.pullback (yonedaEquiv.symm u ≫ homOfStrongTrans U.v),
        σ ≫ hj.1.snd (yonedaEquiv.symm u ≫ homOfStrongTrans U.v) =
          hj.1.snd (yonedaEquiv.symm (U.V.obj.map φ u) ≫ homOfStrongTrans U.v) ≫ φ.unop ∧
        yoneda.map σ ≫ hj.1.fst (yonedaEquiv.symm u ≫ homOfStrongTrans U.v) =
          hj.1.fst (yonedaEquiv.symm (U.V.obj.map φ u) ≫ homOfStrongTrans U.v) := by
  obtain ⟨σmap, hσsnd', hσfst'⟩ : ∃ σ : yoneda.obj (hj.1.pullback
        (yonedaEquiv.symm (U.V.obj.map φ u) ≫ homOfStrongTrans U.v)) ⟶
      yoneda.obj (hj.1.pullback (yonedaEquiv.symm u ≫ homOfStrongTrans U.v)),
      σ ≫ yoneda.map (hj.1.snd (yonedaEquiv.symm u ≫ homOfStrongTrans U.v)) =
        yoneda.map (hj.1.snd (yonedaEquiv.symm (U.V.obj.map φ u) ≫
          homOfStrongTrans U.v) ≫ φ.unop) ∧
      σ ≫ hj.1.fst (yonedaEquiv.symm u ≫ homOfStrongTrans U.v) =
        hj.1.fst (yonedaEquiv.symm (U.V.obj.map φ u) ≫ homOfStrongTrans U.v) :=
    ⟨(hj.1.isPullback (yonedaEquiv.symm u ≫ homOfStrongTrans U.v)).lift
        (hj.1.fst (yonedaEquiv.symm (U.V.obj.map φ u) ≫ homOfStrongTrans U.v))
        (yoneda.map (hj.1.snd (yonedaEquiv.symm (U.V.obj.map φ u) ≫
          homOfStrongTrans U.v) ≫ φ.unop)) (by
          calc (hj.1.fst (yonedaEquiv.symm (U.V.obj.map φ u) ≫
                  homOfStrongTrans U.v)) ≫ j.hom
              = yoneda.map (hj.1.snd (yonedaEquiv.symm (U.V.obj.map φ u) ≫
                  homOfStrongTrans U.v)) ≫
                  (yonedaEquiv.symm (U.V.obj.map φ u) ≫ homOfStrongTrans U.v) :=
                (hj.1.isPullback _).w
            _ = yoneda.map (hj.1.snd (yonedaEquiv.symm (U.V.obj.map φ u) ≫
                  homOfStrongTrans U.v)) ≫
                  (yoneda.map φ.unop ≫ (yonedaEquiv.symm u ≫
                    homOfStrongTrans U.v)) := by
                congr 1
                rw [← Category.assoc, yonedaEquiv_symm_map]
            _ = yoneda.map (hj.1.snd (yonedaEquiv.symm (U.V.obj.map φ u) ≫
                  homOfStrongTrans U.v) ≫ φ.unop) ≫
                  (yonedaEquiv.symm u ≫ homOfStrongTrans U.v) := by
                simp only [Functor.map_comp, Category.assoc]),
      (hj.1.isPullback _).lift_snd _ _ _, (hj.1.isPullback _).lift_fst _ _ _⟩
  have hmapσ : yoneda.map (yonedaEquiv σmap) = σmap := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_yoneda_map]
  refine ⟨yonedaEquiv σmap, ?_, ?_⟩
  · calc (yonedaEquiv σmap) ≫
          hj.1.snd (yonedaEquiv.symm u ≫ homOfStrongTrans U.v)
        = yonedaEquiv (yoneda.map ((yonedaEquiv σmap) ≫
            hj.1.snd (yonedaEquiv.symm u ≫ homOfStrongTrans U.v))) :=
          (yonedaEquiv_yoneda_map _).symm
      _ = yonedaEquiv (σmap ≫ yoneda.map
            (hj.1.snd (yonedaEquiv.symm u ≫ homOfStrongTrans U.v))) := by
          rw [yoneda.map_comp, hmapσ]
      _ = yonedaEquiv (yoneda.map (hj.1.snd (yonedaEquiv.symm
            (U.V.obj.map φ u) ≫ homOfStrongTrans U.v) ≫ φ.unop)) := by
          rw [hσsnd']
      _ = hj.1.snd (yonedaEquiv.symm (U.V.obj.map φ u) ≫
            homOfStrongTrans U.v) ≫ φ.unop := yonedaEquiv_yoneda_map _
  · rw [hmapσ]
    exact hσfst'

/-- The base point over the restricted section is the restriction of the base point. -/
private theorem thickeningEtaleFullNatPt {X X' : AlgSpace.{u}} (j : X ⟶ X')
    (hj : MorphismProperty.presheaf
      (@HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening) j.hom)
    (F : AlgebraicSpaceEtaleObject (ofAlgSpace X').toSchPseudofunctor ⥤
      AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
    (q : ∀ U : AlgebraicSpaceEtaleObject (ofAlgSpace X').toSchPseudofunctor,
      (F.obj U).V ⟶ U.V)
    (hq : ∀ U, IsPullback (q U).hom (homOfStrongTrans (X := (F.obj U).V.obj) (Y := X.obj) (F.obj U).v)
      (homOfStrongTrans (X := U.V.obj) (Y := X'.obj) U.v) j.hom)
    {U : AlgebraicSpaceEtaleObject (ofAlgSpace X').toSchPseudofunctor}
    {S S' : Scheme.{u}ᵒᵖ} (φ : S ⟶ S') (u : U.V.obj.obj S)
    (σ : hj.1.pullback (yonedaEquiv.symm (U.V.obj.map φ u) ≫ homOfStrongTrans U.v) ⟶
      hj.1.pullback (yonedaEquiv.symm u ≫ homOfStrongTrans U.v))
    (hσsnd : σ ≫ hj.1.snd (yonedaEquiv.symm u ≫ homOfStrongTrans U.v) =
      hj.1.snd (yonedaEquiv.symm (U.V.obj.map φ u) ≫ homOfStrongTrans U.v) ≫ φ.unop)
    (hσfst : yoneda.map σ ≫ hj.1.fst (yonedaEquiv.symm u ≫ homOfStrongTrans U.v) =
      hj.1.fst (yonedaEquiv.symm (U.V.obj.map φ u) ≫ homOfStrongTrans U.v)) :
    ((hq U).lift (yoneda.map (hj.1.snd (yonedaEquiv.symm (U.V.obj.map φ u) ≫
        homOfStrongTrans U.v)) ≫ yonedaEquiv.symm (U.V.obj.map φ u))
      (hj.1.fst (yonedaEquiv.symm (U.V.obj.map φ u) ≫ homOfStrongTrans U.v))
      (by rw [Category.assoc]; exact (hj.1.isPullback _).w.symm)).app
      (op (hj.1.pullback (yonedaEquiv.symm (U.V.obj.map φ u) ≫ homOfStrongTrans U.v)))
      (𝟙 (hj.1.pullback (yonedaEquiv.symm (U.V.obj.map φ u) ≫ homOfStrongTrans U.v))) =
    (F.obj U).V.obj.map σ.op
      (((hq U).lift (yoneda.map (hj.1.snd (yonedaEquiv.symm u ≫ homOfStrongTrans U.v)) ≫
        yonedaEquiv.symm u)
      (hj.1.fst (yonedaEquiv.symm u ≫ homOfStrongTrans U.v))
      (by rw [Category.assoc]; exact (hj.1.isPullback _).w.symm)).app
        (op (hj.1.pullback (yonedaEquiv.symm u ≫ homOfStrongTrans U.v)))
        (𝟙 (hj.1.pullback (yonedaEquiv.symm u ≫ homOfStrongTrans U.v)))) := by
  set liftU : yoneda.obj (hj.1.pullback (yonedaEquiv.symm u ≫ homOfStrongTrans U.v)) ⟶
      (F.obj U).V.obj :=
    (hq U).lift (yoneda.map (hj.1.snd (yonedaEquiv.symm u ≫ homOfStrongTrans U.v)) ≫
        yonedaEquiv.symm u)
      (hj.1.fst (yonedaEquiv.symm u ≫ homOfStrongTrans U.v))
      (by rw [Category.assoc]; exact (hj.1.isPullback _).w.symm) with hliftUdef
  set liftU' : yoneda.obj (hj.1.pullback (yonedaEquiv.symm (U.V.obj.map φ u) ≫
      homOfStrongTrans U.v)) ⟶ (F.obj U).V.obj :=
    (hq U).lift (yoneda.map (hj.1.snd (yonedaEquiv.symm (U.V.obj.map φ u) ≫
        homOfStrongTrans U.v)) ≫ yonedaEquiv.symm (U.V.obj.map φ u))
      (hj.1.fst (yonedaEquiv.symm (U.V.obj.map φ u) ≫ homOfStrongTrans U.v))
      (by rw [Category.assoc]; exact (hj.1.isPullback _).w.symm) with hliftU'def
  have hmorph : liftU' = yoneda.map σ ≫ liftU := by
    apply (hq U).hom_ext
    · calc liftU' ≫ (q U).hom
          = yoneda.map (hj.1.snd (yonedaEquiv.symm (U.V.obj.map φ u) ≫
              homOfStrongTrans U.v)) ≫ yonedaEquiv.symm (U.V.obj.map φ u) := by
            exact (hq U).lift_fst _ _ _
        _ = (yoneda.map σ ≫ liftU) ≫ (q U).hom := by
            rw [Category.assoc, hliftUdef, (hq U).lift_fst, ← Category.assoc,
              ← yoneda.map_comp, hσsnd, yoneda.map_comp, Category.assoc,
              yonedaEquiv_symm_map]
    · calc liftU' ≫ homOfStrongTrans (F.obj U).v
          = hj.1.fst (yonedaEquiv.symm (U.V.obj.map φ u) ≫ homOfStrongTrans U.v) := by
            exact (hq U).lift_snd _ _ _
        _ = (yoneda.map σ ≫ liftU) ≫ homOfStrongTrans (F.obj U).v := by
            rw [Category.assoc, hliftUdef, (hq U).lift_snd, hσfst]
  have happ := congrArg (fun α : yoneda.obj (hj.1.pullback (yonedaEquiv.symm
      (U.V.obj.map φ u) ≫ homOfStrongTrans U.v)) ⟶ (F.obj U).V.obj =>
    α.app (op (hj.1.pullback (yonedaEquiv.symm (U.V.obj.map φ u) ≫ homOfStrongTrans U.v)))
      (𝟙 (hj.1.pullback (yonedaEquiv.symm (U.V.obj.map φ u) ≫ homOfStrongTrans U.v))))
    hmorph
  calc liftU'.app (op (hj.1.pullback (yonedaEquiv.symm (U.V.obj.map φ u) ≫
          homOfStrongTrans U.v)))
        (𝟙 (hj.1.pullback (yonedaEquiv.symm (U.V.obj.map φ u) ≫
          homOfStrongTrans U.v)))
      = (yoneda.map σ ≫ liftU).app
          (op (hj.1.pullback (yonedaEquiv.symm (U.V.obj.map φ u) ≫
            homOfStrongTrans U.v)))
          (𝟙 (hj.1.pullback (yonedaEquiv.symm (U.V.obj.map φ u) ≫
            homOfStrongTrans U.v))) := happ
    _ = liftU.app (op (hj.1.pullback (yonedaEquiv.symm (U.V.obj.map φ u) ≫
          homOfStrongTrans U.v)))
          (𝟙 (hj.1.pullback (yonedaEquiv.symm (U.V.obj.map φ u) ≫
            homOfStrongTrans U.v)) ≫ σ) := rfl
    _ = (F.obj U).V.obj.map σ.op
          (liftU.app (op (hj.1.pullback (yonedaEquiv.symm u ≫
            homOfStrongTrans U.v)))
            (𝟙 (hj.1.pullback (yonedaEquiv.symm u ≫ homOfStrongTrans U.v)))) :=
        (by
          rw [← NatTrans.naturality_apply liftU σ.op
            (𝟙 (hj.1.pullback (yonedaEquiv.symm u ≫ homOfStrongTrans U.v)))]
          congr 1)

/-- The lifted sections are compatible with restriction. -/
private theorem thickeningEtaleFullNat {X X' : AlgSpace.{u}} (j : X ⟶ X')
    (hj : MorphismProperty.presheaf
      (@HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening) j.hom)
    (F : AlgebraicSpaceEtaleObject (ofAlgSpace X').toSchPseudofunctor ⥤
      AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
    (q : ∀ U : AlgebraicSpaceEtaleObject (ofAlgSpace X').toSchPseudofunctor,
      (F.obj U).V ⟶ U.V)
    (hq : ∀ U, IsPullback (q U).hom (homOfStrongTrans (X := (F.obj U).V.obj) (Y := X.obj) (F.obj U).v)
      (homOfStrongTrans (X := U.V.obj) (Y := X'.obj) U.v) j.hom)
    {U W : AlgebraicSpaceEtaleObject (ofAlgSpace X').toSchPseudofunctor}
    (g : F.obj U ⟶ F.obj W)
    (φapp : ∀ (S : Scheme.{u}), U.V.obj.obj (op S) → W.V.obj.obj (op S))
    (hφapp : ∀ (S : Scheme.{u}) (u : U.V.obj.obj (op S)),
      ((homOfStrongTrans W.v).app (op S) (φapp S u) = (homOfStrongTrans U.v).app (op S) u ∧
       W.V.obj.map (hj.1.snd (yonedaEquiv.symm u ≫ homOfStrongTrans U.v)).op (φapp S u) =
         (q W).hom.app (op (hj.1.pullback (yonedaEquiv.symm u ≫ homOfStrongTrans U.v)))
           (g.φ.hom.app (op (hj.1.pullback (yonedaEquiv.symm u ≫ homOfStrongTrans U.v)))
             (((hq U).lift (yoneda.map (hj.1.snd (yonedaEquiv.symm u ≫
                 homOfStrongTrans U.v)) ≫ yonedaEquiv.symm u)
               (hj.1.fst (yonedaEquiv.symm u ≫ homOfStrongTrans U.v))
               (by
                 rw [Category.assoc]
                 exact (hj.1.isPullback _).w.symm)).app
               (op (hj.1.pullback (yonedaEquiv.symm u ≫ homOfStrongTrans U.v)))
               (𝟙 (hj.1.pullback (yonedaEquiv.symm u ≫ homOfStrongTrans U.v)))))) ∧
      ∀ y : W.V.obj.obj (op S),
        ((homOfStrongTrans W.v).app (op S) y = (homOfStrongTrans U.v).app (op S) u ∧
         W.V.obj.map (hj.1.snd (yonedaEquiv.symm u ≫ homOfStrongTrans U.v)).op y =
           (q W).hom.app (op (hj.1.pullback (yonedaEquiv.symm u ≫ homOfStrongTrans U.v)))
             (g.φ.hom.app (op (hj.1.pullback (yonedaEquiv.symm u ≫ homOfStrongTrans U.v)))
               (((hq U).lift (yoneda.map (hj.1.snd (yonedaEquiv.symm u ≫
                   homOfStrongTrans U.v)) ≫ yonedaEquiv.symm u)
                 (hj.1.fst (yonedaEquiv.symm u ≫ homOfStrongTrans U.v))
                 (by
                   rw [Category.assoc]
                   exact (hj.1.isPullback _).w.symm)).app
                 (op (hj.1.pullback (yonedaEquiv.symm u ≫ homOfStrongTrans U.v)))
                 (𝟙 (hj.1.pullback (yonedaEquiv.symm u ≫ homOfStrongTrans U.v)))))) → y = φapp S u)
    {S S' : Scheme.{u}ᵒᵖ} (φ : S ⟶ S') (u : U.V.obj.obj S) :
    φapp S'.unop (U.V.obj.map φ u) = W.V.obj.map φ (φapp S.unop u) := by
  have hφapp1 : ∀ (S : Scheme.{u}) (u : U.V.obj.obj (op S)),
      (homOfStrongTrans W.v).app (op S) (φapp S u) =
        (homOfStrongTrans U.v).app (op S) u :=
    fun S u => (hφapp S u).1.1
  have hnat1 : (homOfStrongTrans W.v).app (op S'.unop)
      (W.V.obj.map φ (φapp S.unop u)) =
      (homOfStrongTrans U.v).app (op S'.unop) (U.V.obj.map φ u) := by
    have h1 := NatTrans.naturality_apply (homOfStrongTrans W.v) φ (φapp S.unop u)
    have h2 := hφapp1 S.unop u
    have h3 := NatTrans.naturality_apply (homOfStrongTrans U.v) φ u
    exact h1.trans ((congrArg (fun x => X'.obj.map φ x) h2).trans h3.symm)
  set liftU : yoneda.obj (hj.1.pullback (yonedaEquiv.symm u ≫ homOfStrongTrans U.v)) ⟶
      (F.obj U).V.obj :=
    (hq U).lift (yoneda.map (hj.1.snd (yonedaEquiv.symm u ≫ homOfStrongTrans U.v)) ≫
        yonedaEquiv.symm u)
      (hj.1.fst (yonedaEquiv.symm u ≫ homOfStrongTrans U.v))
      (by rw [Category.assoc]; exact (hj.1.isPullback _).w.symm) with hliftUdef
  set liftU' : yoneda.obj (hj.1.pullback (yonedaEquiv.symm (U.V.obj.map φ u) ≫
      homOfStrongTrans U.v)) ⟶ (F.obj U).V.obj :=
    (hq U).lift (yoneda.map (hj.1.snd (yonedaEquiv.symm (U.V.obj.map φ u) ≫
        homOfStrongTrans U.v)) ≫ yonedaEquiv.symm (U.V.obj.map φ u))
      (hj.1.fst (yonedaEquiv.symm (U.V.obj.map φ u) ≫ homOfStrongTrans U.v))
      (by rw [Category.assoc]; exact (hj.1.isPullback _).w.symm) with hliftU'def
  have hσ : ∃ σ : hj.1.pullback (yonedaEquiv.symm (U.V.obj.map φ u) ≫
        homOfStrongTrans U.v) ⟶
      hj.1.pullback (yonedaEquiv.symm u ≫ homOfStrongTrans U.v),
      σ ≫ hj.1.snd (yonedaEquiv.symm u ≫ homOfStrongTrans U.v) =
        hj.1.snd (yonedaEquiv.symm (U.V.obj.map φ u) ≫ homOfStrongTrans U.v) ≫ φ.unop ∧
      yoneda.map σ ≫ hj.1.fst (yonedaEquiv.symm u ≫ homOfStrongTrans U.v) =
        hj.1.fst (yonedaEquiv.symm (U.V.obj.map φ u) ≫ homOfStrongTrans U.v) :=
    thickeningEtaleFullNatSigma j hj φ u
  obtain ⟨σ, hσsnd, hσfst⟩ := hσ
  have hpt_eq : liftU'.app (op (hj.1.pullback (yonedaEquiv.symm (U.V.obj.map φ u) ≫
        homOfStrongTrans U.v)))
        (𝟙 (hj.1.pullback (yonedaEquiv.symm (U.V.obj.map φ u) ≫
          homOfStrongTrans U.v))) =
      (F.obj U).V.obj.map σ.op
        (liftU.app (op (hj.1.pullback (yonedaEquiv.symm u ≫ homOfStrongTrans U.v)))
          (𝟙 (hj.1.pullback (yonedaEquiv.symm u ≫ homOfStrongTrans U.v)))) :=
    thickeningEtaleFullNatPt j hj F q hq φ u σ hσsnd hσfst
  have step3 : (q W).hom.app (op (hj.1.pullback (yonedaEquiv.symm
        (U.V.obj.map φ u) ≫ homOfStrongTrans U.v)))
        (g.φ.hom.app (op (hj.1.pullback (yonedaEquiv.symm (U.V.obj.map φ u) ≫
          homOfStrongTrans U.v)))
          (liftU'.app (op (hj.1.pullback (yonedaEquiv.symm (U.V.obj.map φ u) ≫
            homOfStrongTrans U.v)))
            (𝟙 (hj.1.pullback (yonedaEquiv.symm (U.V.obj.map φ u) ≫
              homOfStrongTrans U.v))))) =
      W.V.obj.map σ.op ((q W).hom.app
        (op (hj.1.pullback (yonedaEquiv.symm u ≫ homOfStrongTrans U.v)))
        (g.φ.hom.app (op (hj.1.pullback (yonedaEquiv.symm u ≫ homOfStrongTrans U.v)))
          (liftU.app (op (hj.1.pullback (yonedaEquiv.symm u ≫ homOfStrongTrans U.v)))
            (𝟙 (hj.1.pullback (yonedaEquiv.symm u ≫ homOfStrongTrans U.v)))))) := by
    rw [hpt_eq]
    calc (q W).hom.app (op (hj.1.pullback (yonedaEquiv.symm
            (U.V.obj.map φ u) ≫ homOfStrongTrans U.v)))
          (g.φ.hom.app (op (hj.1.pullback (yonedaEquiv.symm (U.V.obj.map φ u) ≫
            homOfStrongTrans U.v)))
            ((F.obj U).V.obj.map σ.op
              (liftU.app (op (hj.1.pullback (yonedaEquiv.symm u ≫ homOfStrongTrans U.v)))
                (𝟙 (hj.1.pullback (yonedaEquiv.symm u ≫ homOfStrongTrans U.v))))))
        = (q W).hom.app (op (hj.1.pullback (yonedaEquiv.symm
              (U.V.obj.map φ u) ≫ homOfStrongTrans U.v)))
            ((F.obj W).V.obj.map σ.op (g.φ.hom.app
              (op (hj.1.pullback (yonedaEquiv.symm u ≫ homOfStrongTrans U.v)))
              (liftU.app (op (hj.1.pullback (yonedaEquiv.symm u ≫ homOfStrongTrans U.v)))
                (𝟙 (hj.1.pullback (yonedaEquiv.symm u ≫ homOfStrongTrans U.v)))))) :=
          congrArg _ (NatTrans.naturality_apply g.φ.hom σ.op _)
      _ = W.V.obj.map σ.op ((q W).hom.app
            (op (hj.1.pullback (yonedaEquiv.symm u ≫ homOfStrongTrans U.v)))
            (g.φ.hom.app (op (hj.1.pullback (yonedaEquiv.symm u ≫
              homOfStrongTrans U.v)))
              (liftU.app (op (hj.1.pullback (yonedaEquiv.symm u ≫ homOfStrongTrans U.v)))
                (𝟙 (hj.1.pullback (yonedaEquiv.symm u ≫ homOfStrongTrans U.v)))))) :=
          NatTrans.naturality_apply (q W).hom σ.op _
  have hnat2 : W.V.obj.map (hj.1.snd (yonedaEquiv.symm (U.V.obj.map φ u) ≫
        homOfStrongTrans U.v)).op (W.V.obj.map φ (φapp S.unop u)) =
      (q W).hom.app (op (hj.1.pullback (yonedaEquiv.symm
          (U.V.obj.map φ u) ≫ homOfStrongTrans U.v)))
        (g.φ.hom.app (op (hj.1.pullback (yonedaEquiv.symm (U.V.obj.map φ u) ≫
          homOfStrongTrans U.v)))
          (liftU'.app (op (hj.1.pullback (yonedaEquiv.symm (U.V.obj.map φ u) ≫
            homOfStrongTrans U.v)))
            (𝟙 (hj.1.pullback (yonedaEquiv.symm (U.V.obj.map φ u) ≫
              homOfStrongTrans U.v))))) := by
    calc W.V.obj.map (hj.1.snd (yonedaEquiv.symm (U.V.obj.map φ u) ≫
            homOfStrongTrans U.v)).op (W.V.obj.map φ (φapp S.unop u))
        = W.V.obj.map σ.op (W.V.obj.map
            (hj.1.snd (yonedaEquiv.symm u ≫ homOfStrongTrans U.v)).op
            (φapp S.unop u)) := by
          have hop : φ ≫ (hj.1.snd (yonedaEquiv.symm (U.V.obj.map φ u) ≫
              homOfStrongTrans U.v)).op =
              (hj.1.snd (yonedaEquiv.symm u ≫ homOfStrongTrans U.v)).op ≫ σ.op := by
            rw [← op_comp, hσsnd]
            rfl
          rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, hop]
      _ = W.V.obj.map σ.op ((q W).hom.app
            (op (hj.1.pullback (yonedaEquiv.symm u ≫ homOfStrongTrans U.v)))
            (g.φ.hom.app (op (hj.1.pullback (yonedaEquiv.symm u ≫
              homOfStrongTrans U.v)))
              (liftU.app (op (hj.1.pullback (yonedaEquiv.symm u ≫
                homOfStrongTrans U.v)))
                (𝟙 (hj.1.pullback (yonedaEquiv.symm u ≫ homOfStrongTrans U.v)))))) := by
          congr 1
          exact (hφapp S.unop u).1.2
      _ = (q W).hom.app (op (hj.1.pullback (yonedaEquiv.symm
            (U.V.obj.map φ u) ≫ homOfStrongTrans U.v)))
          (g.φ.hom.app (op (hj.1.pullback (yonedaEquiv.symm (U.V.obj.map φ u) ≫
            homOfStrongTrans U.v)))
            (liftU'.app (op (hj.1.pullback (yonedaEquiv.symm (U.V.obj.map φ u) ≫
              homOfStrongTrans U.v)))
              (𝟙 (hj.1.pullback (yonedaEquiv.symm (U.V.obj.map φ u) ≫
                homOfStrongTrans U.v))))) := step3.symm
  exact ((hφapp S'.unop (U.V.obj.map φ u)).2 _ ⟨hnat1, hnat2⟩).symm

/-- A test-scheme point of the thickened fibre product over a point of `U`. -/
private theorem thickeningEtaleFullKeySigma {X X' : AlgSpace.{u}} (j : X ⟶ X')
    (hj : MorphismProperty.presheaf
      (@HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening) j.hom)
    {U : AlgebraicSpaceEtaleObject (ofAlgSpace X').toSchPseudofunctor}
    {S : Scheme.{u}} (u : U.V.obj.obj (op S)) (x : X.obj.obj (op S))
    (hptcomp : (homOfStrongTrans U.v).app (op S) u = j.hom.app (op S) x) :
    ∃ σ : S ⟶ hj.1.pullback
          (yonedaEquiv.symm u ≫ homOfStrongTrans U.v),
        yoneda.map σ ≫ hj.1.fst (yonedaEquiv.symm u ≫ homOfStrongTrans U.v) =
          yonedaEquiv.symm x ∧
        σ ≫ hj.1.snd (yonedaEquiv.symm u ≫ homOfStrongTrans U.v) = 𝟙 S := by
  obtain ⟨σmap, hσfst', hσsnd'⟩ : ∃ σ : yoneda.obj S ⟶ yoneda.obj
      (hj.1.pullback (yonedaEquiv.symm u ≫ homOfStrongTrans U.v)),
      σ ≫ hj.1.fst (yonedaEquiv.symm u ≫ homOfStrongTrans U.v) =
        yonedaEquiv.symm x ∧
      σ ≫ yoneda.map (hj.1.snd (yonedaEquiv.symm u ≫ homOfStrongTrans U.v)) =
        𝟙 (yoneda.obj S) :=
    ⟨(hj.1.isPullback (yonedaEquiv.symm u ≫ homOfStrongTrans U.v)).lift
        (yonedaEquiv.symm x) (𝟙 (yoneda.obj S)) (by
          apply yonedaEquiv.injective
          calc yonedaEquiv (yonedaEquiv.symm x ≫ j.hom)
              = j.hom.app (op S) x := by
                rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
            _ = (homOfStrongTrans U.v).app (op S) u := hptcomp.symm
            _ = yonedaEquiv (𝟙 (yoneda.obj S) ≫
                  (yonedaEquiv.symm u ≫ homOfStrongTrans U.v)) := by
                rw [Category.id_comp, yonedaEquiv_comp, Equiv.apply_symm_apply]),
      (hj.1.isPullback _).lift_fst _ _ _, (hj.1.isPullback _).lift_snd _ _ _⟩
  have hmapσ : yoneda.map (yonedaEquiv σmap) = σmap := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_yoneda_map]
  refine ⟨yonedaEquiv σmap, ?_, ?_⟩
  · rw [hmapσ]
    exact hσfst'
  · calc (yonedaEquiv σmap) ≫
          hj.1.snd (yonedaEquiv.symm u ≫ homOfStrongTrans U.v)
        = yonedaEquiv (yoneda.map ((yonedaEquiv σmap) ≫
            hj.1.snd (yonedaEquiv.symm u ≫ homOfStrongTrans U.v))) :=
          (yonedaEquiv_yoneda_map _).symm
      _ = yonedaEquiv (σmap ≫ yoneda.map
            (hj.1.snd (yonedaEquiv.symm u ≫ homOfStrongTrans U.v))) := by
          rw [yoneda.map_comp, hmapσ]
      _ = yonedaEquiv (𝟙 (yoneda.obj S)) := by rw [hσsnd']
      _ = 𝟙 S := by
          rw [← yoneda.map_id]
          exact yonedaEquiv_yoneda_map (𝟙 S)

/-- A point of the base change is the restriction of the base point along `σ`. -/
private theorem thickeningEtaleFullKeyPt {X X' : AlgSpace.{u}} (j : X ⟶ X')
    (hj : MorphismProperty.presheaf
      (@HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening) j.hom)
    (F : AlgebraicSpaceEtaleObject (ofAlgSpace X').toSchPseudofunctor ⥤
      AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
    (q : ∀ U : AlgebraicSpaceEtaleObject (ofAlgSpace X').toSchPseudofunctor,
      (F.obj U).V ⟶ U.V)
    (hq : ∀ U, IsPullback (q U).hom (homOfStrongTrans (X := (F.obj U).V.obj) (Y := X.obj) (F.obj U).v)
      (homOfStrongTrans (X := U.V.obj) (Y := X'.obj) U.v) j.hom)
    {U : AlgebraicSpaceEtaleObject (ofAlgSpace X').toSchPseudofunctor}
    {S : Scheme.{u}} (pt : (F.obj U).V.obj.obj (op S))
    (u : U.V.obj.obj (op S)) (hudef : u = (q U).hom.app (op S) pt)
    (x : X.obj.obj (op S)) (hxdef : x = (homOfStrongTrans (F.obj U).v).app (op S) pt)
    (σ : S ⟶ hj.1.pullback (yonedaEquiv.symm u ≫ homOfStrongTrans U.v))
    (hσfst : yoneda.map σ ≫ hj.1.fst (yonedaEquiv.symm u ≫ homOfStrongTrans U.v) =
      yonedaEquiv.symm x)
    (hσsnd : σ ≫ hj.1.snd (yonedaEquiv.symm u ≫ homOfStrongTrans U.v) = 𝟙 S) :
    pt = (F.obj U).V.obj.map σ.op
        (((hq U).lift (yoneda.map (hj.1.snd (yonedaEquiv.symm u ≫
            homOfStrongTrans U.v)) ≫ yonedaEquiv.symm u)
          (hj.1.fst (yonedaEquiv.symm u ≫ homOfStrongTrans U.v))
          (by
            rw [Category.assoc]
            exact (hj.1.isPullback _).w.symm)).app
          (op (hj.1.pullback (yonedaEquiv.symm u ≫ homOfStrongTrans U.v)))
          (𝟙 (hj.1.pullback (yonedaEquiv.symm u ≫ homOfStrongTrans U.v)))) := by
  set liftU : yoneda.obj (hj.1.pullback (yonedaEquiv.symm u ≫ homOfStrongTrans U.v)) ⟶
      (F.obj U).V.obj :=
    (hq U).lift (yoneda.map (hj.1.snd (yonedaEquiv.symm u ≫ homOfStrongTrans U.v)) ≫
        yonedaEquiv.symm u)
      (hj.1.fst (yonedaEquiv.symm u ≫ homOfStrongTrans U.v))
      (by rw [Category.assoc]; exact (hj.1.isPullback _).w.symm) with hliftUdef
  have hmorph : yonedaEquiv.symm pt = yoneda.map σ ≫ liftU := by
    apply (hq U).hom_ext
    · have hu : yonedaEquiv.symm pt ≫ (q U).hom = yonedaEquiv.symm u := by
        apply yonedaEquiv.injective
        rw [yonedaEquiv_comp, hudef, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      rw [hu, Category.assoc, hliftUdef, (hq U).lift_fst, ← Category.assoc,
        ← yoneda.map_comp, hσsnd, yoneda.map_id, Category.id_comp]
    · have hx : yonedaEquiv.symm pt ≫ homOfStrongTrans (F.obj U).v =
          yonedaEquiv.symm x := by
        apply yonedaEquiv.injective
        rw [yonedaEquiv_comp, hxdef, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      rw [hx, Category.assoc, hliftUdef, (hq U).lift_snd, hσfst]
  calc pt = (yonedaEquiv.symm pt).app (op S) (𝟙 S) := by
        rw [← yonedaEquiv_apply, Equiv.apply_symm_apply]
    _ = (yoneda.map σ ≫ liftU).app (op S) (𝟙 S) := by rw [hmorph]
    _ = (F.obj U).V.obj.map σ.op
          (liftU.app (op (hj.1.pullback (yonedaEquiv.symm u ≫ homOfStrongTrans U.v)))
            (𝟙 (hj.1.pullback (yonedaEquiv.symm u ≫ homOfStrongTrans U.v)))) := by
        calc (yoneda.map σ ≫ liftU).app (op S) (𝟙 S)
            = liftU.app (op S) (𝟙 S ≫ σ) := rfl
          _ = liftU.app (op S)
                (σ ≫ 𝟙 (hj.1.pullback (yonedaEquiv.symm u ≫ homOfStrongTrans U.v))) := by
              rw [Category.id_comp, Category.comp_id]
          _ = (F.obj U).V.obj.map σ.op
                (liftU.app (op (hj.1.pullback (yonedaEquiv.symm u ≫
                  homOfStrongTrans U.v)))
                  (𝟙 (hj.1.pullback (yonedaEquiv.symm u ≫ homOfStrongTrans U.v)))) :=
              (by
                rw [← NatTrans.naturality_apply liftU σ.op
                  (𝟙 (hj.1.pullback (yonedaEquiv.symm u ≫ homOfStrongTrans U.v)))]
                congr 1 <;> rfl)

/-- The preimage map agrees with `g` after composing with the projection to `W`. -/
private theorem thickeningEtaleFullKey {X X' : AlgSpace.{u}} (j : X ⟶ X')
    (hj : MorphismProperty.presheaf
      (@HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening) j.hom)
    (F : AlgebraicSpaceEtaleObject (ofAlgSpace X').toSchPseudofunctor ⥤
      AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
    (q : ∀ U : AlgebraicSpaceEtaleObject (ofAlgSpace X').toSchPseudofunctor,
      (F.obj U).V ⟶ U.V)
    (hq : ∀ U, IsPullback (q U).hom (homOfStrongTrans (X := (F.obj U).V.obj) (Y := X.obj) (F.obj U).v)
      (homOfStrongTrans (X := U.V.obj) (Y := X'.obj) U.v) j.hom)
    {U W : AlgebraicSpaceEtaleObject (ofAlgSpace X').toSchPseudofunctor}
    (g : F.obj U ⟶ F.obj W)
    (φapp : ∀ (S : Scheme.{u}), U.V.obj.obj (op S) → W.V.obj.obj (op S))
    (h2 : ∀ (S : Scheme.{u}) (u : U.V.obj.obj (op S)),
      W.V.obj.map (hj.1.snd (yonedaEquiv.symm u ≫ homOfStrongTrans U.v)).op (φapp S u) =
        (q W).hom.app (op (hj.1.pullback (yonedaEquiv.symm u ≫ homOfStrongTrans U.v)))
          (g.φ.hom.app (op (hj.1.pullback (yonedaEquiv.symm u ≫ homOfStrongTrans U.v)))
            (((hq U).lift (yoneda.map (hj.1.snd (yonedaEquiv.symm u ≫
                homOfStrongTrans U.v)) ≫ yonedaEquiv.symm u)
              (hj.1.fst (yonedaEquiv.symm u ≫ homOfStrongTrans U.v))
              (by
                rw [Category.assoc]
                exact (hj.1.isPullback _).w.symm)).app
              (op (hj.1.pullback (yonedaEquiv.symm u ≫ homOfStrongTrans U.v)))
              (𝟙 (hj.1.pullback (yonedaEquiv.symm u ≫ homOfStrongTrans U.v))))))
    (S : Scheme.{u}) (pt : (F.obj U).V.obj.obj (op S)) :
    (q W).hom.app (op S) (g.φ.hom.app (op S) pt) = φapp S ((q U).hom.app (op S) pt) := by
  set u := (q U).hom.app (op S) pt with hudef
  set x := (homOfStrongTrans (F.obj U).v).app (op S) pt with hxdef
  have hptcomp : (homOfStrongTrans U.v).app (op S) u = j.hom.app (op S) x := by
    have h := congrFun (congrArg (fun α : (F.obj U).V.obj ⟶ X'.obj => ⇑(α.app (op S)))
      (hq U).w) pt
    exact h
  obtain ⟨σ, hσfst, hσsnd⟩ := thickeningEtaleFullKeySigma j hj u x hptcomp
  have hpt_eq : pt = (F.obj U).V.obj.map σ.op
      (((hq U).lift (yoneda.map (hj.1.snd (yonedaEquiv.symm u ≫
          homOfStrongTrans U.v)) ≫ yonedaEquiv.symm u)
        (hj.1.fst (yonedaEquiv.symm u ≫ homOfStrongTrans U.v))
        (by
          rw [Category.assoc]
          exact (hj.1.isPullback _).w.symm)).app
        (op (hj.1.pullback (yonedaEquiv.symm u ≫ homOfStrongTrans U.v)))
        (𝟙 (hj.1.pullback (yonedaEquiv.symm u ≫ homOfStrongTrans U.v)))) :=
    thickeningEtaleFullKeyPt j hj F q hq pt u hudef x hxdef σ hσfst hσsnd
  have key : (q W).hom.app (op S) (g.φ.hom.app (op S) pt) = φapp S u := by
    calc (q W).hom.app (op S) (g.φ.hom.app (op S) pt)
        = (q W).hom.app (op S) (g.φ.hom.app (op S)
            ((F.obj U).V.obj.map σ.op
              (((hq U).lift (yoneda.map (hj.1.snd (yonedaEquiv.symm u ≫
                  homOfStrongTrans U.v)) ≫ yonedaEquiv.symm u)
                (hj.1.fst (yonedaEquiv.symm u ≫ homOfStrongTrans U.v))
                (by
                  rw [Category.assoc]
                  exact (hj.1.isPullback _).w.symm)).app
                (op (hj.1.pullback (yonedaEquiv.symm u ≫ homOfStrongTrans U.v)))
                (𝟙 (hj.1.pullback (yonedaEquiv.symm u ≫ homOfStrongTrans U.v)))))) := by
          rw [hpt_eq]
      _ = (q W).hom.app (op S)
            ((F.obj W).V.obj.map σ.op (g.φ.hom.app
              (op (hj.1.pullback (yonedaEquiv.symm u ≫ homOfStrongTrans U.v)))
              (((hq U).lift (yoneda.map (hj.1.snd (yonedaEquiv.symm u ≫
                  homOfStrongTrans U.v)) ≫ yonedaEquiv.symm u)
                (hj.1.fst (yonedaEquiv.symm u ≫ homOfStrongTrans U.v))
                (by
                  rw [Category.assoc]
                  exact (hj.1.isPullback _).w.symm)).app
                (op (hj.1.pullback (yonedaEquiv.symm u ≫ homOfStrongTrans U.v)))
                (𝟙 (hj.1.pullback (yonedaEquiv.symm u ≫ homOfStrongTrans U.v)))))) :=
          congrArg ((q W).hom.app (op S))
            (NatTrans.naturality_apply g.φ.hom σ.op _)
      _ = W.V.obj.map σ.op ((q W).hom.app
            (op (hj.1.pullback (yonedaEquiv.symm u ≫ homOfStrongTrans U.v)))
            (g.φ.hom.app (op (hj.1.pullback (yonedaEquiv.symm u ≫
              homOfStrongTrans U.v)))
              (((hq U).lift (yoneda.map (hj.1.snd (yonedaEquiv.symm u ≫
                  homOfStrongTrans U.v)) ≫ yonedaEquiv.symm u)
                (hj.1.fst (yonedaEquiv.symm u ≫ homOfStrongTrans U.v))
                (by
                  rw [Category.assoc]
                  exact (hj.1.isPullback _).w.symm)).app
                (op (hj.1.pullback (yonedaEquiv.symm u ≫ homOfStrongTrans U.v)))
                (𝟙 (hj.1.pullback (yonedaEquiv.symm u ≫ homOfStrongTrans U.v)))))) :=
          NatTrans.naturality_apply (q W).hom σ.op _
      _ = W.V.obj.map σ.op (W.V.obj.map
            (hj.1.snd (yonedaEquiv.symm u ≫ homOfStrongTrans U.v)).op (φapp S u)) :=
          congrArg (fun x => W.V.obj.map σ.op x) (h2 S u).symm
      _ = φapp S u := by
          rw [← Functor.map_comp_apply, ← op_comp, hσsnd, op_id, CategoryTheory.Functor.map_id]
          rfl
  exact key

/-- Base change along a square-zero thickening is full on the full small étale sites. -/
private theorem thickeningEtaleBaseChangeFull {X X' : AlgSpace.{u}} (j : X ⟶ X')
    (hj : MorphismProperty.presheaf
      (@HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening) j.hom)
    (F : AlgebraicSpaceEtaleObject (ofAlgSpace X').toSchPseudofunctor ⥤
      AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
    (q : ∀ U : AlgebraicSpaceEtaleObject (ofAlgSpace X').toSchPseudofunctor,
      (F.obj U).V ⟶ U.V)
    (hq : ∀ U, IsPullback (q U).hom (homOfStrongTrans (X := (F.obj U).V.obj) (Y := X.obj) (F.obj U).v)
      (homOfStrongTrans (X := U.V.obj) (Y := X'.obj) U.v) j.hom)
    (hψfst : ∀ {U W} (f : U ⟶ W), (F.map f).φ.hom ≫ (q W).hom = (q U).hom ≫ f.φ.hom)
    (hψsnd : ∀ {U W} (f : U ⟶ W), (F.map f).φ.hom ≫ homOfStrongTrans (X := (F.obj W).V.obj) (Y := X.obj) (F.obj W).v =
      homOfStrongTrans (X := (F.obj U).V.obj) (Y := X.obj) (F.obj U).v) :
    F.Full := by
  refine ⟨?_⟩
  intro U W g
  have hex := thickeningEtaleFullSection j hj F q hq g
  choose φapp hφapp using hex
  have hφapp1 : ∀ (S : Scheme.{u}) (u : U.V.obj.obj (op S)),
      (homOfStrongTrans W.v).app (op S) (φapp S u) =
        (homOfStrongTrans U.v).app (op S) u :=
    fun S u => (hφapp S u).1.1
  set happ : ∀ (S : Schemeᵒᵖ) (u : U.V.obj.obj S), W.V.obj.obj S :=
    fun S u => φapp S.unop u with hhappdef
  set φhom : U.V.obj ⟶ W.V.obj :=
    { app := fun S => TypeCat.ofHom (happ S)
      naturality := by
        intro S S' φ
        ext u
        exact thickeningEtaleFullNat j hj F q hq g φapp hφapp φ u
    } with hφhomdef
  have hφhom_over : φhom ≫ homOfStrongTrans W.v = homOfStrongTrans U.v := by
    ext ⟨S⟩ u
    exact hφapp1 S u
  set fhom : U ⟶ W := ⟨ObjectProperty.homMk φhom, eqToIso (by
    apply strongTrans_eq_of_pt
    intro T x
    exact (congrFun (congrArg (fun α => α.app (op T)) hφhom_over) _).symm)⟩ with hfhomdef
  refine ⟨fhom, ?_⟩
  apply Stack.inverseImageChartProductSiteHom_eq_of_φ_eq
  apply ObjectProperty.hom_ext
  apply (hq W).hom_ext
  · calc (F.map fhom).φ.hom ≫ (q W).hom
        = (q U).hom ≫ φhom := hψfst _
      _ = g.φ.hom ≫ (q W).hom := by
          ext ⟨S⟩ pt
          exact (thickeningEtaleFullKey j hj F q hq g φapp
            (fun S u => (hφapp S u).1.2) S pt).symm
  · rw [hψsnd, ← Stack.etaleSiteHom_φ_hom_comp]

/-- Base change along a square-zero thickening is essentially surjective on the full sites. -/
private theorem thickeningEtaleBaseChangeEssSurj {X X' : AlgSpace.{u}} (j : X ⟶ X')
    (hj : MorphismProperty.presheaf
      (@HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening) j.hom)
    (F : AlgebraicSpaceEtaleObject (ofAlgSpace X').toSchPseudofunctor ⥤
      AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
    (q : ∀ U : AlgebraicSpaceEtaleObject (ofAlgSpace X').toSchPseudofunctor,
      (F.obj U).V ⟶ U.V)
    (hq : ∀ U, IsPullback (q U).hom (homOfStrongTrans (X := (F.obj U).V.obj) (Y := X.obj) (F.obj U).v)
      (homOfStrongTrans (X := U.V.obj) (Y := X'.obj) U.v) j.hom) :
    F.EssSurj := by
  refine ⟨fun V => ?_⟩
  obtain ⟨U, a, ha⟩ := thickeningEtaleLiftObject j hj V
  let ePre : (F.obj U).V.obj ≅ V.V.obj := (hq U).isoIsPullback _ _ ha
  have he1 : ePre.hom ≫ homOfStrongTrans (X := V.V.obj) (Y := X.obj) V.v =
      homOfStrongTrans (X := (F.obj U).V.obj) (Y := X.obj) (F.obj U).v :=
    (hq U).isoIsPullback_hom_snd _ _ ha
  have he2 : ePre.inv ≫ homOfStrongTrans (X := (F.obj U).V.obj) (Y := X.obj) (F.obj U).v =
      homOfStrongTrans (X := V.V.obj) (Y := X.obj) V.v := by
    rw [← he1, Iso.inv_hom_id_assoc]
  have hMk : ∀ {A B : AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor}
      (k : A.V.obj ⟶ B.V.obj), k ≫ homOfStrongTrans B.v = homOfStrongTrans A.v →
        ∃ f : A ⟶ B, f.φ.hom = k := by
    intro A B k hk
    refine ⟨⟨ObjectProperty.homMk k, eqToIso ?_⟩, rfl⟩
    apply strongTrans_eq_of_pt
    intro T x
    have hpt : (homOfStrongTrans A.v).app (Opposite.op T)
        (Pseudofunctor.ofPresheaf.objEquiv (Opposite.op T) x) =
        (k ≫ homOfStrongTrans B.v).app (Opposite.op T)
        (Pseudofunctor.ofPresheaf.objEquiv (Opposite.op T) x) := by rw [hk]
    exact hpt
  obtain ⟨fh, hfh⟩ := hMk ePre.hom he1
  obtain ⟨fi, hfi⟩ := hMk ePre.inv he2
  refine ⟨U, ⟨{ hom := fh, inv := fi, hom_inv_id := ?_, inv_hom_id := ?_ }⟩⟩
  · apply Stack.inverseImageChartProductSiteHom_eq_of_φ_eq
    apply ObjectProperty.hom_ext
    show fh.φ.hom ≫ fi.φ.hom = 𝟙 _
    rw [hfh, hfi, Iso.hom_inv_id]
  · apply Stack.inverseImageChartProductSiteHom_eq_of_φ_eq
    apply ObjectProperty.hom_ext
    show fi.φ.hom ≫ fh.φ.hom = 𝟙 _
    rw [hfh, hfi, Iso.inv_hom_id]

/-- A presheaf morphism whose scheme pullbacks are surjective is surjective on points. -/
private theorem thickeningEtalePointsSurjective {A B : SchemePresheaf.{u}} (j : A ⟶ B)
    (hj : MorphismProperty.presheaf @AlgebraicGeometry.Surjective j) :
    Function.Surjective (Points.map j) := by
  have lift : ∀ {Y Z K : Scheme.{u}} (f : Y ⟶ Z) [Surjective f] (z : K ⟶ Z), IsSpecOfField K →
      ∃ (L : Scheme.{u}) (_ : IsSpecOfField L) (i : L ⟶ K) (y : L ⟶ Y), y ≫ f = i ≫ z := by
    intro Y Z K f _ z hK
    obtain ⟨k, hk, ⟨eK⟩⟩ := hK
    let := hk.toField
    obtain ⟨s⟩ : Nonempty (Spec k) := inferInstance
    have hfst : Surjective (pullback.fst z f) := inferInstance
    obtain ⟨w, -⟩ := hfst.surj (eK.inv s)
    refine ⟨Spec ((pullback z f).residueField w),
      ⟨_, Field.toIsField _, ⟨Iso.refl _⟩⟩,
      (pullback z f).fromSpecResidueField w ≫ pullback.fst z f,
      (pullback z f).fromSpecResidueField w ≫ pullback.snd z f, ?_⟩
    simp [pullback.condition]
  refine Points.ind (motive := fun x => ∃ y, Points.map j y = x) (fun p => ?_)
  rcases p with ⟨K, hK, x0⟩
  let g : yoneda.obj K ⟶ B := yonedaEquiv.symm x0
  have : Surjective (hj.1.snd g) := hj.property_snd g
  obtain ⟨L, hL, i, w, hw⟩ := lift (hj.1.snd g) (𝟙 K) hK
  have hw' : w ≫ hj.1.snd g = i := by simpa using hw
  refine ⟨Points.mk ⟨L, hL, (hj.1.fst g).app (op L) w⟩, ?_⟩
  rw [Points.map_mk]
  refine Points.sound ⟨L, hL, 𝟙 _, i, ?_⟩
  have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app (hj.1.isPullback g).w (op L)) w
  change j.app (op L) ((hj.1.fst g).app (op L) w) = g.app (op L) (w ≫ hj.1.snd g) at h1
  change B.map (𝟙 L).op (j.app (op L) ((hj.1.fst g).app (op L) w)) = B.map i.op x0
  rw [h1, hw']
  simp [g]

/-- The surjectivity presheaf property of a square-zero thickening. -/
private theorem thickeningEtaleSurjectivePresheaf {X X' : AlgSpace.{u}} (j : X ⟶ X')
    (hj : MorphismProperty.presheaf
      (@HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening) j.hom) :
    MorphismProperty.presheaf @AlgebraicGeometry.Surjective j.hom := by
  have hle :
      (@HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening) ≤
        @AlgebraicGeometry.Surjective := by
    intro A B i hi
    have hi' :=
      (HodgeAtoms.Nodes.«def».c.square_zero_thickening.isSquareZeroThickening_iff i).1 hi
    haveI : IsClosedImmersion i := hi'.1
    haveI : TauCeti.AlgebraicGeometry.IsThickening i :=
      TauCeti.AlgebraicGeometry.isThickening_of_isNilpotent_ker i ⟨2, hi'.2⟩
    infer_instance
  exact MorphismProperty.relative_monotone hle j.hom hj

/-- Base change along a square-zero thickening preserves and reflects étale covering
families on the full sites. -/
private theorem thickeningEtaleBaseChangeCovering {X X' : AlgSpace.{u}} (j : X ⟶ X')
    (hj : MorphismProperty.presheaf
      (@HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening) j.hom)
    (F : AlgebraicSpaceEtaleObject (ofAlgSpace X').toSchPseudofunctor ⥤
      AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
    (q : ∀ U : AlgebraicSpaceEtaleObject (ofAlgSpace X').toSchPseudofunctor,
      (F.obj U).V ⟶ U.V)
    (hq : ∀ U, IsPullback (q U).hom (homOfStrongTrans (X := (F.obj U).V.obj) (Y := X.obj) (F.obj U).v)
      (homOfStrongTrans (X := U.V.obj) (Y := X'.obj) U.v) j.hom)
    (hψfst : ∀ {U W} (f : U ⟶ W), (F.map f).φ.hom ≫ (q W).hom = (q U).hom ≫ f.φ.hom)
    (harr : ∀ {U W} (f : U ⟶ W), IsPullback (F.map f).φ.hom (q U).hom (q W).hom f.φ.hom) :
    ∀ (U : AlgebraicSpaceEtaleObject (ofAlgSpace X').toSchPseudofunctor)
      (R : Presieve U),
      R ∈ etalePrecoverage (ofAlgSpace X').toSchPseudofunctor U ↔
        R.map F ∈ etalePrecoverage (ofAlgSpace X).toSchPseudofunctor (F.obj U) := by
  intro U R
  have hall : ∀ {Y : AlgSpace.{u}}
      {A B : AlgebraicSpaceEtaleObject (ofAlgSpace Y).toSchPseudofunctor} (f : A ⟶ B),
      IsEtaleSpaceHom (EtaleSiteHom.φ f) := by
    intro Y A B f
    apply isEtaleSpaceHom_of_comp f.φ (⟨homOfStrongTrans B.v⟩ : B.V ⟶ Y)
      (thickeningEtaleSpaceHom_v B)
    have h : f.φ ≫ (⟨homOfStrongTrans B.v⟩ : B.V ⟶ Y) = ⟨homOfStrongTrans A.v⟩ := by
      apply ObjectProperty.hom_ext
      exact Stack.etaleSiteHom_φ_hom_comp f
    rw [h]
    exact thickeningEtaleSpaceHom_v A
  have hjsurj : Function.Surjective (Points.map j.hom) :=
    thickeningEtalePointsSurjective j.hom (thickeningEtaleSurjectivePresheaf j hj)
  have hsurjU : Function.Surjective (Points.map (q U).hom) := by
    intro x
    obtain ⟨y₀, hy₀⟩ := hjsurj (Points.map (homOfStrongTrans (X := U.V.obj) (Y := X'.obj) U.v) x)
    exact points_lift_of_presheaf_isPullback (hq U) x y₀ hy₀.symm
  rw [etalePrecoverage_mem_iff, etalePrecoverage_mem_iff]
  constructor
  · rintro ⟨-, hcov⟩
    refine ⟨fun W g _ => hall g, fun x => ?_⟩
    obtain ⟨W, f, hf, y, hy⟩ := hcov (Points.map (q U).hom x)
    obtain ⟨z, hz⟩ := points_lift_of_presheaf_isPullback (harr f) x y hy.symm
    exact ⟨F.obj W, F.map f, Presieve.map.of hf, z, hz⟩
  · rintro ⟨-, hcov⟩
    refine ⟨fun W g _ => hall g, fun x => ?_⟩
    obtain ⟨x₀, hx₀⟩ := hsurjU x
    obtain ⟨W₀, g, hg, y₀, hy₀⟩ := hcov x₀
    obtain @⟨W, f, hf⟩ := hg
    refine ⟨W, f, hf, Points.map (q W).hom y₀, ?_⟩
    rw [← pointsMap_comp, ← (harr f).w, pointsMap_comp]
    rw [show Points.map (F.map f).φ.hom y₀ = x₀ from hy₀, hx₀]

/-- Topological invariance for the full étale site of algebraic spaces under a
representable square-zero thickening, including its Cartesian and covering data. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.thickening_etale_equivalence_core"]
theorem thickeningEtaleEquivalenceCore {X X' : AlgSpace.{u}} (j : X ⟶ X')
    (hj : MorphismProperty.presheaf
      (@HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening) j.hom) :
      let S := AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor
      let S' := AlgebraicSpaceEtaleObject (ofAlgSpace X').toSchPseudofunctor
      let v (U : S) : U.V ⟶ X :=
        ⟨homOfStrongTrans (X := U.V.obj) (Y := X.obj) U.v⟩
      let v' (U : S') : U.V ⟶ X' :=
        ⟨homOfStrongTrans (X := U.V.obj) (Y := X'.obj) U.v⟩
      ∃ (E : S' ≌ S) (q : ∀ U : S', (E.functor.obj U).V ⟶ U.V),
        (∀ U : S', IsPullback (q U) (v (E.functor.obj U)) (v' U) j) ∧
        (∀ {U W : S'} (f : U ⟶ W),
          IsPullback (EtaleSiteHom.φ (E.functor.map f)) (q U) (q W) (EtaleSiteHom.φ f)) ∧
        (∀ (U : S') (R : Presieve U),
          R ∈ etalePrecoverage (ofAlgSpace X').toSchPseudofunctor U ↔
            R.map E.functor ∈ etalePrecoverage (ofAlgSpace X).toSchPseudofunctor (E.functor.obj U)) ∧
        (∀ (V : S) (U : S') (e : E.functor.obj U ≅ V),
          IsPullback (EtaleSiteHom.φ e.inv ≫ q U) (v V) (v' U) j ∧
          MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion ((EtaleSiteHom.φ e.inv ≫ q U).hom) ∧
          ∀ (W : S') (e' : E.functor.obj W ≅ V),
            ∃! a : U ≅ W, E.functor.mapIso a ≪≫ e' = e) := by
  dsimp only
  obtain ⟨F, q, hq, hψfst, hψsnd, harr⟩ := existsThickeningBaseChangeFunctor j
  haveI : F.Faithful := thickeningEtaleBaseChangeFaithful j hj F q hq hψfst
  haveI : F.Full := thickeningEtaleBaseChangeFull j hj F q hq hψfst hψsnd
  haveI : F.EssSurj := thickeningEtaleBaseChangeEssSurj j hj F q hq
  haveI : F.IsEquivalence :=
    { faithful := inferInstance, full := inferInstance, essSurj := inferInstance }
  refine ⟨F.asEquivalence, q, ?_, ?_, ?_, ?_⟩
  · intro U
    exact IsPullback.of_map AlgSpace.toPresheaf (by ext1; exact (hq U).w) (hq U)
  · intro U W f
    exact IsPullback.of_map AlgSpace.toPresheaf (by ext1; exact (harr f).w) (harr f)
  · intro U R
    exact thickeningEtaleBaseChangeCovering j hj F q hq hψfst harr U R
  · intro V U e
    let eV : V.V ≅ (F.obj U).V :=
      { hom := EtaleSiteHom.φ e.inv
        inv := EtaleSiteHom.φ e.hom
        hom_inv_id := congrArg EtaleSiteHom.φ e.inv_hom_id
        inv_hom_id := congrArg EtaleSiteHom.φ e.hom_inv_id }
    have : IsIso eV.hom.hom :=
      ⟨⟨eV.inv.hom, congrArg (fun f => f.hom) eV.hom_inv_id,
        congrArg (fun f => f.hom) eV.inv_hom_id⟩⟩
    have hsq1P : IsPullback eV.hom.hom (homOfStrongTrans (X := V.V.obj) (Y := X.obj) V.v)
        (homOfStrongTrans (X := (F.obj U).V.obj) (Y := X.obj) (F.obj U).v) (𝟙 X.obj) :=
      IsPullback.of_horiz_isIso ⟨by
        rw [Category.comp_id]
        exact Stack.etaleSiteHom_φ_hom_comp e.inv⟩
    have hsqP : IsPullback (eV.hom ≫ q U).hom
        (homOfStrongTrans (X := V.V.obj) (Y := X.obj) V.v)
        (homOfStrongTrans (X := U.V.obj) (Y := X'.obj) U.v) j.hom := by
      have h := hsq1P.paste_horiz (hq U)
      rw [Category.id_comp] at h
      exact h
    refine ⟨?_, ?_, ?_⟩
    · exact IsPullback.of_map AlgSpace.toPresheaf (by ext1; exact hsqP.w) hsqP
    · haveI : (MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion).IsStableUnderBaseChange :=
        MorphismProperty.relative_isStableUnderBaseChange _
      exact MorphismProperty.of_isPullback hsqP.flip (thickeningEtaleClosedPresheaf j hj)
    · intro W e'
      show ∃! a : U ≅ W, F.mapIso a ≪≫ e' = e
      refine ⟨F.preimageIso (e ≪≫ e'.symm), ?_, ?_⟩
      · apply Iso.ext
        simp
      · intro a ha
        have ha' : F.map a.hom ≫ e'.hom = e.hom := by
          have := congrArg Iso.hom ha
          simpa only [Iso.trans_hom, Functor.mapIso_hom] using this
        apply Iso.ext
        apply F.map_injective
        simp only [Functor.preimageIso_hom, Functor.map_preimage, Iso.trans_hom, Iso.symm_hom]
        rw [← ha', Category.assoc, Iso.hom_inv_id, Category.comp_id]

end HodgeAtoms
