module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
public import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.diagonal_chart_cover
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.diagonal_chart_cover_scheme_space_rep
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.diagonal_chart_cover_point_transport
public import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.space_rep_of_atlas.unique
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.child1_2
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.base_change_rep_etale
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
public import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.diagonal_chart_cover_factor_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_embedding_chart
public import HodgeAtoms.Nodes.def.stack_layer.space_representation_lift
public import TauCeti.CategoryTheory.Sites.Descent.Yoneda
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
import StacksFrontier.AlgebraicGeometry.Limits.DescendingMorphisms.EtaleObject
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.dense_open_dimension_helpers.etaleAtlas_points_surjective
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_to_source
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.lft_helpers
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.scheme_point_injective
public import HodgeAtoms.Nodes.def.stack_layer.scheme_point.api.schemePoint_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.section_pair_smooth_forward_etale_local_split_aux
import HodgeAtoms.Nodes.def.stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits Bicategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

local instance coverStrongTransHomCategory {X Y : SchPseudofunctor.{u}} :
    Category (Pseudofunctor.StrongTrans X Y) :=
  Bicategory.homCategory X Y

lemma etale_of_isRepresentableWith_etale_schemeStackMap {W T : Scheme.{u}} (φ : W ⟶ T)
    (h : IsRepresentableWith (HoldsViaSome @Etale) (HodgeAtoms.schemeStackMap φ)) :
    Etale φ := by
  obtain ⟨R, hR⟩ := h.2.2 T (Pseudofunctor.StrongTrans.id _)
  obtain ⟨R', e, hto⟩ := diagonal_chart_cover_scheme_spaceRep φ
  have hR' : HoldsViaSome @Etale R'.toBase := holdsViaSome_toBase_of_spaceRep_iso hR
  rw [hto] at hR'
  have hR'' : HoldsViaSome @Etale (yoneda.map φ) :=
    (holdsViaSome_comp_iso_iff_aux (eqToIso e) (yoneda.map φ)).mp hR'
  exact (holdsViaSome_etale_iff_scheme_etale_component φ).mp hR''

lemma spaceRep_toSource_isRepresentableEtale {G : SchPseudofunctor.{u}}
    {U T : Scheme.{u}}
    {a : (schemeStack U).toSchPseudofunctor.StrongTrans G}
    {t : (schemeStack T).toSchPseudofunctor.StrongTrans G}
    (R : SpaceRep a t) (ht : IsRepresentableWith (HoldsViaSome @Etale) t) :
    IsRepresentableWith (HoldsViaSome @Etale) (HodgeAtoms.Stack.ofPresheafHom R.toSource) := by
  have hfst : IsRepresentableWith (HoldsViaSome @Etale)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} a t) :=
    isRepresentableEtale_twoFiberProduct_fst ht (schemeStack U).isGroupoid a
  have hcomp := IsRepresentableWith.comp_equivalence R.bicategoricalEquivalence hfst
  exact isRepresentableWith_of_iso R.bicategoricalEquivalenceToSource hcomp

lemma spaceRep_toBase_isRepresentableEtale {G : SchPseudofunctor.{u}}
    {U T : Scheme.{u}}
    {a : (schemeStack U).toSchPseudofunctor.StrongTrans G}
    {t : (schemeStack T).toSchPseudofunctor.StrongTrans G}
    (R : SpaceRep a t) (ha : IsRepresentableWith (HoldsViaSome @Etale) a) :
    IsRepresentableWith (HoldsViaSome @Etale) (HodgeAtoms.Stack.ofPresheafHom R.toBase) := by
  have hfst : IsRepresentableWith (HoldsViaSome @Etale)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} t a) :=
    isRepresentableEtale_twoFiberProduct_fst ha (schemeStack T).isGroupoid t
  have hswap : IsRepresentableWith (HoldsViaSome @Etale)
      ((TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} a t).vcomp
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} t a)) := by
    let e := (TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} a t).equivalenceOfIsEquivalence
    exact IsRepresentableWith.comp_equivalence e hfst
  have hsnd : IsRepresentableWith (HoldsViaSome @Etale)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} a t) :=
    isRepresentableWith_of_iso (TauCeti.Stack.twoFiberProduct.swapCompFst a t) hswap
  have hcomp := IsRepresentableWith.comp_equivalence R.bicategoricalEquivalence hsnd
  exact isRepresentableWith_of_iso R.bicategoricalEquivalenceToBase hcomp

lemma etale_of_atlas_toSource {G : SchPseudofunctor.{u}}
    {U T : Scheme.{u}}
    {a : (schemeStack U).toSchPseudofunctor.StrongTrans G}
    {t : (schemeStack T).toSchPseudofunctor.StrongTrans G}
    (R : SpaceRep a t) (ht : IsRepresentableWith (HoldsViaSome @Etale) t)
    (π : EtalePresentation R.space) :
    Etale (yoneda.preimage (π.a ≫ R.toSource)) := by
  have hsrc := spaceRep_toSource_isRepresentableEtale R ht
  have hatlas := (etalePresentation_representable π).1
  have hcomp := compositionRepresentableEtale (Pseudofunctor.ofPresheafMap π.a)
    (HodgeAtoms.Stack.ofPresheafHom R.toSource) hatlas hsrc
  apply etale_of_isRepresentableWith_etale_schemeStackMap
  change IsRepresentableWith (HoldsViaSome @Etale)
    (Pseudofunctor.ofPresheafMap (yoneda.map (yoneda.preimage (π.a ≫ R.toSource))))
  rw [yoneda.map_preimage]
  exact isRepresentableWith_of_iso (Pseudofunctor.ofPresheafMapComp π.a R.toSource).symm hcomp

lemma etale_of_atlas_toBase {G : SchPseudofunctor.{u}}
    {U T : Scheme.{u}}
    {a : (schemeStack U).toSchPseudofunctor.StrongTrans G}
    {t : (schemeStack T).toSchPseudofunctor.StrongTrans G}
    (R : SpaceRep a t) (ha : IsRepresentableWith (HoldsViaSome @Etale) a)
    (π : EtalePresentation R.space) :
    Etale (yoneda.preimage (π.a ≫ R.toBase)) := by
  have hbase := spaceRep_toBase_isRepresentableEtale R ha
  have hatlas := (etalePresentation_representable π).1
  have hcomp := compositionRepresentableEtale (Pseudofunctor.ofPresheafMap π.a)
    (HodgeAtoms.Stack.ofPresheafHom R.toBase) hatlas hbase
  apply etale_of_isRepresentableWith_etale_schemeStackMap
  change IsRepresentableWith (HoldsViaSome @Etale)
    (Pseudofunctor.ofPresheafMap (yoneda.map (yoneda.preimage (π.a ≫ R.toBase))))
  rw [yoneda.map_preimage]
  exact isRepresentableWith_of_iso (Pseudofunctor.ofPresheafMapComp π.a R.toBase).symm hcomp

/-- A common étale cover of a test scheme with étale lifts to both chart families. -/
lemma exists_small_chart_cover
    {X S : StackInGroupoids.{0}} {I : Type*}
    (p : StackInGroupoids.Hom X S)
    (charts : I → RelativeConeEmbeddingChart p)
    (joint : ∀ (T : Scheme.{0}) (t : StackInGroupoids.Hom (schemeStack T) X) (x : T),
      ∃ (j : I) (R : SpaceRep (charts j).toSource t) (y : Points R.space),
        Points.map R.toBase y = schemePoint T x)
    (T : Scheme.{0}) (t : StackInGroupoids.Hom (schemeStack T) X) :
    ∃ (W : T → Scheme.{0}) (q : ∀ x, W x ⟶ T)
      (c : T → I) (r : ∀ x, W x ⟶ (charts (c x)).U),
      (∀ x, Etale (q x)) ∧ (∀ x, ∃ w, q x w = x) ∧
      ∀ x, Nonempty ((HodgeAtoms.schemeStackMap (q x)).vcomp t ≅
        (HodgeAtoms.schemeStackMap (r x)).vcomp (charts (c x)).toSource) := by
  classical
  choose c R y hy using fun x => joint T t x
  have hR : ∀ x, ∃ π : EtalePresentation (R x).space,
      Etale (yoneda.preimage (π.a ≫ (R x).toBase)) := by
    intro x
    obtain ⟨W, a, ha⟩ := (R x).isAlgebraicSpace.exists_etaleAtlas
    exact ⟨⟨W, a, ha⟩, etale_of_atlas_toBase (R x) (charts (c x)).etale ⟨W, a, ha⟩⟩
  choose π hπ using hR
  refine ⟨fun x => (π x).U, fun x => yoneda.preimage ((π x).a ≫ (R x).toBase),
    c, fun x => yoneda.preimage ((π x).a ≫ (R x).toSource), hπ, ?_, ?_⟩
  · intro x
    obtain ⟨w, hw⟩ := etaleAtlas_points_surjective (π x).a (π x).isEtaleAtlas (y x)
    refine ⟨w, ?_⟩
    apply schemePoint_injective T
    have h := hy x
    rw [← hw, ← pointsMap_comp] at h
    rw [show (π x).a ≫ (R x).toBase = yoneda.map (yoneda.preimage ((π x).a ≫ (R x).toBase)) from
      (yoneda.map_preimage _).symm, schemePoint_map] at h
    exact h
  · intro x
    obtain ⟨r, hr, hiso⟩ := diagonal_chart_cover_factor_iso (R x) (π x).a
    rw [hr] at hiso
    refine ⟨?_⟩
    unfold HodgeAtoms.schemeStackMap
    simp only [yoneda.map_preimage]
    rw [yoneda.map_preimage] at hiso
    exact hiso.some


/-- A common étale refinement of two jointly surjective chart families over a test scheme. -/
lemma exists_common_etale_cover
    {X S : StackInGroupoids.{0}} {I₁ I₂ : Type*}
    (p : StackInGroupoids.Hom X S)
    (charts₁ : I₁ → RelativeConeEmbeddingChart p)
    (charts₂ : I₂ → RelativeConeEmbeddingChart p)
    (joint₁ : ∀ (T : Scheme.{0}) (t : StackInGroupoids.Hom (schemeStack T) X) (x : T),
      ∃ (j : I₁) (R : SpaceRep (charts₁ j).toSource t) (y : Points R.space),
        Points.map R.toBase y = schemePoint T x)
    (joint₂ : ∀ (T : Scheme.{0}) (t : StackInGroupoids.Hom (schemeStack T) X) (x : T),
      ∃ (j : I₂) (R : SpaceRep (charts₂ j).toSource t) (y : Points R.space),
        Points.map R.toBase y = schemePoint T x)
    (T : Scheme.{0}) (t : StackInGroupoids.Hom (schemeStack T) X) :
    ∃ (W : T → Scheme.{0}) (q : ∀ x, W x ⟶ T)
      (c₁ : T → I₁) (c₂ : T → I₂)
      (r₁ : ∀ x, W x ⟶ (charts₁ (c₁ x)).U) (r₂ : ∀ x, W x ⟶ (charts₂ (c₂ x)).U),
      (∀ x, Etale (q x)) ∧ (∀ x, ∃ w, q x w = x) ∧
      (∀ x, Nonempty ((HodgeAtoms.schemeStackMap (r₁ x)).vcomp (charts₁ (c₁ x)).toSource ≅
        (HodgeAtoms.schemeStackMap (r₂ x)).vcomp (charts₂ (c₂ x)).toSource)) ∧
      (∀ x, Nonempty ((HodgeAtoms.schemeStackMap (r₁ x)).vcomp (charts₁ (c₁ x)).toSource ≅
        (HodgeAtoms.schemeStackMap (q x)).vcomp t)) ∧
      (∀ x, Nonempty ((HodgeAtoms.schemeStackMap (r₂ x)).vcomp (charts₂ (c₂ x)).toSource ≅
        (HodgeAtoms.schemeStackMap (q x)).vcomp t)) := by
  classical
  obtain ⟨W₁, q₁, c₁, r₁, hq₁, hsurj₁, hiso₁⟩ :=
    exists_small_chart_cover p charts₁ joint₁ T t
  obtain ⟨W₂, q₂, c₂, r₂, hq₂, hsurj₂, hiso₂⟩ :=
    exists_small_chart_cover p charts₂ joint₂ T t
  let W : T → Scheme.{0} := fun x => pullback (q₁ x) (q₂ x)
  let f₁ : ∀ x, W x ⟶ W₁ x := fun x => pullback.fst _ _
  let f₂ : ∀ x, W x ⟶ W₂ x := fun x => pullback.snd _ _
  let q : ∀ x, W x ⟶ T := fun x => f₁ x ≫ q₁ x
  let r₁' : ∀ x, W x ⟶ (charts₁ (c₁ x)).U := fun x => f₁ x ≫ r₁ x
  let r₂' : ∀ x, W x ⟶ (charts₂ (c₂ x)).U := fun x => f₂ x ≫ r₂ x
  have hf₁ : ∀ x, Etale (f₁ x) := by
    intro x
    letI stab : MorphismProperty.IsStableUnderBaseChange (@AlgebraicGeometry.Etale) :=
      AlgebraicGeometry.Etale.etale_isStableUnderBaseChange
    letI along : MorphismProperty.IsStableUnderBaseChangeAlong
      (@AlgebraicGeometry.Etale) (q₁ x) :=
      ⟨fun pb hg => stab.of_isPullback pb hg⟩
    exact MorphismProperty.pullback_fst (P := @AlgebraicGeometry.Etale) _ _ (hq₂ x)
  have hf₂ : ∀ x, Etale (f₂ x) := by
    intro x
    letI stab : MorphismProperty.IsStableUnderBaseChange (@AlgebraicGeometry.Etale) :=
      AlgebraicGeometry.Etale.etale_isStableUnderBaseChange
    letI along : MorphismProperty.IsStableUnderBaseChangeAlong
      (@AlgebraicGeometry.Etale) (q₂ x) :=
      ⟨fun pb hg => stab.of_isPullback pb hg⟩
    exact MorphismProperty.pullback_snd (P := @AlgebraicGeometry.Etale) _ _ (hq₁ x)
  have hq : ∀ x, Etale (q x) := by
    intro x
    haveI := hf₁ x
    haveI := hq₁ x
    infer_instance
  have hsurj : ∀ x, ∃ w, q x w = x := by
    intro x
    obtain ⟨w₁, hw₁⟩ := hsurj₁ x
    obtain ⟨w₂, hw₂⟩ := hsurj₂ x
    obtain ⟨w, hwfst, hwsnd⟩ :=
      Scheme.Pullback.exists_preimage_pullback w₁ w₂ (hw₁.trans hw₂.symm)
    refine ⟨w, ?_⟩
    show q₁ x (f₁ x w) = x
    rw [hwfst, hw₁]
  have hcompat₁ : ∀ x, Nonempty ((HodgeAtoms.schemeStackMap (r₁' x)).vcomp
      (charts₁ (c₁ x)).toSource ≅ (HodgeAtoms.schemeStackMap (q x)).vcomp t) := by
    intro x
    obtain ⟨e₁⟩ := hiso₁ x
    refine ⟨?_⟩
    change (HodgeAtoms.schemeStackMap (f₁ x ≫ r₁ x)).vcomp
      (charts₁ (c₁ x)).toSource ≅ (HodgeAtoms.schemeStackMap (f₁ x ≫ q₁ x)).vcomp t
    rw [schemeStackMap_comp_eq, schemeStackMap_comp_eq]
    exact Bicategory.associator (B := SchPseudofunctor.{0}) _ _ _ ≪≫
      Bicategory.whiskerLeftIso _ e₁.symm ≪≫ (Bicategory.associator (B := SchPseudofunctor.{0}) _ _ _).symm
  have hcompat₂ : ∀ x, Nonempty ((HodgeAtoms.schemeStackMap (r₂' x)).vcomp
      (charts₂ (c₂ x)).toSource ≅ (HodgeAtoms.schemeStackMap (q x)).vcomp t) := by
    intro x
    obtain ⟨e₂⟩ := hiso₂ x
    refine ⟨?_⟩
    change (HodgeAtoms.schemeStackMap (f₂ x ≫ r₂ x)).vcomp
      (charts₂ (c₂ x)).toSource ≅ (HodgeAtoms.schemeStackMap (f₁ x ≫ q₁ x)).vcomp t
    rw [show f₁ x ≫ q₁ x = f₂ x ≫ q₂ x from pullback.condition]
    rw [schemeStackMap_comp_eq, schemeStackMap_comp_eq]
    exact Bicategory.associator (B := SchPseudofunctor.{0}) _ _ _ ≪≫
      Bicategory.whiskerLeftIso _ e₂.symm ≪≫ (Bicategory.associator (B := SchPseudofunctor.{0}) _ _ _).symm
  have hiso_s : ∀ x, Nonempty ((HodgeAtoms.schemeStackMap (r₁' x)).vcomp
      (charts₁ (c₁ x)).toSource ≅
      (HodgeAtoms.schemeStackMap (r₂' x)).vcomp (charts₂ (c₂ x)).toSource) :=
    fun x => ⟨(hcompat₁ x).some.trans (hcompat₂ x).some.symm⟩
  exact ⟨W, q, c₁, c₂, r₁', r₂', hq, hsurj, hiso_s, hcompat₁, hcompat₂⟩

/-- The normal-stack point over a chart lift is isomorphic via the Yoneda representative
of the test map, using the compatibility 2-isomorphism for the chart lift, to the chart point. -/
noncomputable def chartPoint_iso
    {X N : StackInGroupoids.{0}}
    (πN : StackInGroupoids.Hom N X)
    {T : Scheme.{0}} (z : N.toSchPseudofunctor.obj ⟨op T⟩)
    {W : Scheme.{0}} (q : W ⟶ T)
    {S : StackInGroupoids.{0}} (p : StackInGroupoids.Hom X S)
    (c : RelativeConeEmbeddingChart p) (r : W ⟶ c.U)
    (t : StackInGroupoids.Hom (schemeStack T) X)
    (ht : t = Pseudofunctor.yonedaPullbackObj X.toSchPseudofunctor T
      ((πN.app ⟨op T⟩).toFunctor.obj z))
    (hcompat : (HodgeAtoms.schemeStackMap r).vcomp c.toSource ≅
      (HodgeAtoms.schemeStackMap q).vcomp t) :
    (πN.app ⟨op W⟩).toFunctor.obj
        ((N.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj z) ≅
      (c.toSource.app ⟨op W⟩).toFunctor.obj
        (show (schemeStack c.U).toSchPseudofunctor.obj ⟨op W⟩ from
          ULift.up (Discrete.mk r)) := by
  let t' := Pseudofunctor.yonedaPullbackObj X.toSchPseudofunctor T
    ((πN.app ⟨op T⟩).toFunctor.obj z)
  have ht' : t = t' := ht
  subst t
  have h1 : (t'.app ⟨op W⟩).toFunctor.obj
        (show (schemeStack T).toSchPseudofunctor.obj ⟨op W⟩ from
          ULift.up (Discrete.mk q)) ≅
      (X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
        ((t'.app ⟨op T⟩).toFunctor.obj
          (show (schemeStack T).toSchPseudofunctor.obj ⟨op T⟩ from
            ULift.up (Discrete.mk (𝟙 T)))) :=
    by
      have hmap : ((Pseudofunctor.ofPresheaf.{1} (CategoryTheory.yoneda.obj T)).map q.op.toLoc).toFunctor.obj
          (ULift.up (Discrete.mk (𝟙 T))) = ULift.up (Discrete.mk q) := by
        apply ULift.ext
        apply Discrete.ext
        change (CategoryTheory.yoneda.obj T).map q.op (𝟙 T) = q
        exact Category.id_comp q
      exact (Cat.Hom.toNatIso (t'.naturality q.op.toLoc)).app
          (ULift.up (Discrete.mk (𝟙 T)))
  have h2 : (t'.app ⟨op T⟩).toFunctor.obj
        (show (schemeStack T).toSchPseudofunctor.obj ⟨op T⟩ from
          ULift.up (Discrete.mk (𝟙 T))) ≅
      (πN.app ⟨op T⟩).toFunctor.obj z :=
    (Pseudofunctor.yonedaCounitIso X.toSchPseudofunctor T).app _
  have h3 : (X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
        ((πN.app ⟨op T⟩).toFunctor.obj z) ≅
      (πN.app ⟨op W⟩).toFunctor.obj
        ((N.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj z) :=
    (Cat.Hom.toNatIso (πN.naturality q.op.toLoc)).symm.app z
  have h4 : (c.toSource.app ⟨op W⟩).toFunctor.obj
        (show (schemeStack c.U).toSchPseudofunctor.obj ⟨op W⟩ from
          ULift.up (Discrete.mk r)) ≅
      (t'.app ⟨op W⟩).toFunctor.obj
        (show (schemeStack T).toSchPseudofunctor.obj ⟨op W⟩ from
          ULift.up (Discrete.mk q)) :=
    (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp hcompat ⟨op W⟩)).app
      (show (schemeStack W).toSchPseudofunctor.obj ⟨op W⟩ from
        ULift.up (Discrete.mk (𝟙 W)))
  exact (h3.symm ≪≫ (X.toSchPseudofunctor.map q.op.toLoc).toFunctor.mapIso h2.symm) ≪≫
    h1.symm ≪≫ h4.symm

/-- A common étale refinement of a test scheme mapping to two embedding charts, obtained
from an atlas of their fibre product over the source stack and an atlas of its base change
to the test scheme, with a point over a prescribed point of the test scheme. -/
lemma exists_common_chart_atlas_refinement
    {X S : StackInGroupoids.{0}} (p : StackInGroupoids.Hom X S)
    (c₁ c₂ : RelativeConeEmbeddingChart p)
    {T W : Scheme.{0}} (q : W ⟶ T) (t : StackInGroupoids.Hom (schemeStack T) X)
    (r₁ : W ⟶ c₁.U) (r₂ : W ⟶ c₂.U)
    (compat₁ : (HodgeAtoms.schemeStackMap r₁).vcomp c₁.toSource ≅
      (HodgeAtoms.schemeStackMap q).vcomp t)
    (compat₂ : (HodgeAtoms.schemeStackMap r₂).vcomp c₂.toSource ≅
      (HodgeAtoms.schemeStackMap q).vcomp t)
    (w₀ : W) :
    ∃ (A Ah : Scheme.{0}) (s : Ah ⟶ W) (atilde : Ah ⟶ A) (a₁ : A ⟶ c₁.U) (a₂ : A ⟶ c₂.U)
      (wA : (schemeStack A).toSchPseudofunctor ⟶ X.toSchPseudofunctor),
      Etale a₁ ∧ Etale a₂ ∧ Etale s ∧ (∃ w' : Ah, s w' = w₀) ∧
      Nonempty ((HodgeAtoms.schemeStackMap a₁).vcomp c₁.toSource ≅ wA) ∧
      Nonempty ((HodgeAtoms.schemeStackMap a₂).vcomp c₂.toSource ≅ wA) ∧
      Nonempty ((HodgeAtoms.schemeStackMap atilde).vcomp wA ≅
        (HodgeAtoms.schemeStackMap s).vcomp ((HodgeAtoms.schemeStackMap q).vcomp t)) := by
  classical
  obtain ⟨R₁₂, -⟩ := c₂.etale.2.2 c₁.U c₁.toSource
  obtain ⟨A, α0, hα0⟩ := R₁₂.isAlgebraicSpace.exists_etaleAtlas
  let π₁₂ : EtalePresentation R₁₂.space := ⟨A, α0, hα0⟩
  let a₁ : A ⟶ c₁.U := yoneda.preimage (π₁₂.a ≫ R₁₂.toBase)
  let a₂ : A ⟶ c₂.U := yoneda.preimage (π₁₂.a ≫ R₁₂.toSource)
  have ha₁ : Etale a₁ := etale_of_atlas_toBase R₁₂ c₂.etale π₁₂
  have ha₂ : Etale a₂ := etale_of_atlas_toSource R₁₂ c₁.etale π₁₂
  let γ : (HodgeAtoms.schemeStackMap r₂).vcomp c₂.toSource ≅
      (HodgeAtoms.schemeStackMap r₁).vcomp c₁.toSource :=
    compat₂ ≪≫ compat₁.symm
  let γpt : (c₂.toSource.app ⟨op W⟩).toFunctor.obj
        (show (schemeStack c₂.U).toSchPseudofunctor.obj ⟨op W⟩ from
          ULift.up (Discrete.mk r₂)) ≅
      (c₁.toSource.app ⟨op W⟩).toFunctor.obj
        (show (schemeStack c₁.U).toSchPseudofunctor.obj ⟨op W⟩ from
          ULift.up (Discrete.mk r₁)) :=
    (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp γ ⟨op W⟩)).app
      (show (schemeStack W).toSchPseudofunctor.obj ⟨op W⟩ from
        ULift.up (Discrete.mk (𝟙 W)))
  let e : R₁₂.space.obj (op W) :=
    R₁₂.pointOf ⟨ULift.up (Discrete.mk r₂), ULift.up (Discrete.mk r₁), γpt⟩
  let psh : CategoryTheory.yoneda.obj W ⟶ R₁₂.space := CategoryTheory.yonedaEquiv.symm e
  have hψ₁ : psh ≫ R₁₂.toBase = yoneda.map r₁ := by
    apply CategoryTheory.yonedaEquiv.injective
    rw [CategoryTheory.yonedaEquiv_comp, CategoryTheory.yonedaEquiv_yoneda_map]
    change R₁₂.toBase.app (op W)
      (CategoryTheory.yonedaEquiv (CategoryTheory.yonedaEquiv.symm e)) = r₁
    rw [Equiv.apply_symm_apply, SpaceRep.toBase_app]
    haveI := R₁₂.isEquivalence (op W)
    have hcounit := (R₁₂.equiv (op W)).asEquivalence.counitIso.app
      ⟨ULift.up (Discrete.mk r₂), ULift.up (Discrete.mk r₁), γpt⟩
    have hkey := CategoryTheory.Pseudofunctor.ofPresheaf.eq_of_hom
      hcounit.hom.snd
    exact hkey
  obtain ⟨astar, hastar⟩ := etaleAtlas_points_surjective π₁₂.a π₁₂.isEtaleAtlas
    (Points.map psh (schemePoint W w₀))
  have ha₁eq : a₁ astar = r₁ w₀ := by
    apply schemePoint_injective c₁.U
    calc schemePoint c₁.U (a₁ astar)
        = Points.map (π₁₂.a ≫ R₁₂.toBase) (schemePoint A astar) := by
          rw [← schemePoint_map]
          congr 1
          show yoneda.map (yoneda.preimage (π₁₂.a ≫ R₁₂.toBase)) = π₁₂.a ≫ R₁₂.toBase
          exact yoneda.map_preimage _
      _ = Points.map R₁₂.toBase (Points.map π₁₂.a (schemePoint A astar)) :=
          pointsMap_comp _ _ _
      _ = Points.map R₁₂.toBase (Points.map psh (schemePoint W w₀)) := congrArg _ hastar
      _ = Points.map (psh ≫ R₁₂.toBase) (schemePoint W w₀) := (pointsMap_comp _ _ _).symm
      _ = Points.map (yoneda.map r₁) (schemePoint W w₀) :=
          congrArg (fun f => Points.map f _) hψ₁
      _ = schemePoint c₁.U (r₁ w₀) := schemePoint_map r₁ w₀
  let V : Scheme.{0} := pullback r₁ a₁
  obtain ⟨v₀, hvfst, hvsnd⟩ :=
    Scheme.Pullback.exists_preimage_pullback w₀ astar ha₁eq.symm
  let wA : (schemeStack A).toSchPseudofunctor ⟶ X.toSchPseudofunctor :=
    (HodgeAtoms.schemeStackMap a₁).vcomp c₁.toSource
  have hwA : IsRepresentableWith (HoldsViaSome @Etale) wA := by
    haveI : MorphismProperty.IsStableUnderBaseChange (@AlgebraicGeometry.Etale) :=
      AlgebraicGeometry.Etale.etale_isStableUnderBaseChange
    exact compositionRepresentableEtale (HodgeAtoms.schemeStackMap a₁) c₁.toSource
      (schemeMap_isRepresentableWith a₁ ha₁) c₁.etale
  let wx : (schemeStack W).toSchPseudofunctor ⟶ X.toSchPseudofunctor :=
    (HodgeAtoms.schemeStackMap q).vcomp t
  obtain ⟨R₂, -⟩ := hwA.2.2 W wx
  let isoV : (wA.app ⟨op V⟩).toFunctor.obj
        (show (schemeStack A).toSchPseudofunctor.obj ⟨op V⟩ from
          ULift.up (Discrete.mk (pullback.snd r₁ a₁))) ≅
      (wx.app ⟨op V⟩).toFunctor.obj
        (show (schemeStack W).toSchPseudofunctor.obj ⟨op V⟩ from
          ULift.up (Discrete.mk (pullback.fst r₁ a₁))) := by
    exact (c₁.toSource.app ⟨op V⟩).toFunctor.mapIso
        (eqToIso (congrArg (fun u : V ⟶ c₁.U => ULift.up (Discrete.mk u))
          (pullback.condition (f := r₁) (g := a₁)).symm)) ≪≫
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp compat₁ ⟨op V⟩)).app
        (show (schemeStack W).toSchPseudofunctor.obj ⟨op V⟩ from
          ULift.up (Discrete.mk (pullback.fst r₁ a₁)))
  let elemV : R₂.space.obj (op V) :=
    R₂.pointOf ⟨ULift.up (Discrete.mk (pullback.snd r₁ a₁)),
      ULift.up (Discrete.mk (pullback.fst r₁ a₁)), isoV⟩
  let Y : Points R₂.space :=
    Points.map (CategoryTheory.yonedaEquiv.symm elemV) (schemePoint V v₀)
  have hY : Points.map R₂.toBase Y = schemePoint W w₀ := by
    have hhom : CategoryTheory.yonedaEquiv.symm elemV ≫ R₂.toBase =
        yoneda.map (pullback.fst r₁ a₁) := by
      apply CategoryTheory.yonedaEquiv.injective
      rw [CategoryTheory.yonedaEquiv_comp, CategoryTheory.yonedaEquiv_yoneda_map,
        Equiv.apply_symm_apply, SpaceRep.toBase_app]
      haveI := R₂.isEquivalence (op V)
      have hcounit := (R₂.equiv (op V)).asEquivalence.counitIso.app
        ⟨ULift.up (Discrete.mk (pullback.snd r₁ a₁)),
          ULift.up (Discrete.mk (pullback.fst r₁ a₁)), isoV⟩
      have hkey := CategoryTheory.Pseudofunctor.ofPresheaf.eq_of_hom
        hcounit.hom.snd
      exact hkey
    calc Points.map R₂.toBase Y
        = Points.map (CategoryTheory.yonedaEquiv.symm elemV ≫ R₂.toBase)
            (schemePoint V v₀) := (pointsMap_comp _ _ _).symm
      _ = Points.map (yoneda.map (pullback.fst r₁ a₁)) (schemePoint V v₀) :=
          congrArg (fun f => Points.map f _) hhom
      _ = schemePoint W (pullback.fst r₁ a₁ v₀) := schemePoint_map _ _
      _ = schemePoint W w₀ := congrArg _ hvfst
  obtain ⟨Ah, alphahat0, halphahat0⟩ := R₂.isAlgebraicSpace.exists_etaleAtlas
  let pih : EtalePresentation R₂.space := ⟨Ah, alphahat0, halphahat0⟩
  let s : Ah ⟶ W := yoneda.preimage (pih.a ≫ R₂.toBase)
  have hs : Etale s := etale_of_atlas_toBase R₂ hwA pih
  obtain ⟨ahat, hahat⟩ := etaleAtlas_points_surjective pih.a pih.isEtaleAtlas Y
  have hsahat : s ahat = w₀ := by
    apply schemePoint_injective W
    calc schemePoint W (s ahat)
        = Points.map (pih.a ≫ R₂.toBase) (schemePoint Ah ahat) := by
          rw [← schemePoint_map]
          congr 1
          show yoneda.map (yoneda.preimage (pih.a ≫ R₂.toBase)) = pih.a ≫ R₂.toBase
          exact yoneda.map_preimage _
      _ = Points.map R₂.toBase (Points.map pih.a (schemePoint Ah ahat)) :=
          pointsMap_comp _ _ _
      _ = Points.map R₂.toBase Y := congrArg _ hahat
      _ = schemePoint W w₀ := hY
  let atilde : Ah ⟶ A := yoneda.preimage (pih.a ≫ R₂.toSource)
  have cell₀ : HodgeAtoms.Stack.ofPresheafHom R₂.toSource ≫ wA ≅
      HodgeAtoms.Stack.ofPresheafHom R₂.toBase ≫ wx :=
    Bicategory.whiskerRightIso R₂.bicategoricalEquivalenceToSource.symm wA ≪≫
    Bicategory.associator _ _ _ ≪≫
    Bicategory.whiskerLeftIso _ (twoFibreProductComm wA wx) ≪≫
    (Bicategory.associator _ _ _).symm ≪≫
    Bicategory.whiskerRightIso R₂.bicategoricalEquivalenceToBase wx
  have cell : (HodgeAtoms.schemeStackMap atilde).vcomp wA ≅
      (HodgeAtoms.schemeStackMap s).vcomp wx := by
    have hatilde : HodgeAtoms.schemeStackMap atilde =
        HodgeAtoms.Stack.ofPresheafHom (pih.a ≫ R₂.toSource) := by
      show HodgeAtoms.schemeStackMap (yoneda.preimage (pih.a ≫ R₂.toSource)) = _
      rw [HodgeAtoms.schemeStackMap_def, yoneda.map_preimage]
    have hs' : HodgeAtoms.schemeStackMap s =
        HodgeAtoms.Stack.ofPresheafHom (pih.a ≫ R₂.toBase) := by
      show HodgeAtoms.schemeStackMap (yoneda.preimage (pih.a ≫ R₂.toBase)) = _
      rw [HodgeAtoms.schemeStackMap_def, yoneda.map_preimage]
    rw [hatilde, hs']
    exact Bicategory.whiskerRightIso
        (Pseudofunctor.ofPresheafMapComp pih.a R₂.toSource) wA ≪≫
      Bicategory.associator _ _ _ ≪≫
      Bicategory.whiskerLeftIso _ cell₀ ≪≫
      (Bicategory.associator _ _ _).symm ≪≫
      Bicategory.whiskerRightIso
        (Pseudofunctor.ofPresheafMapComp pih.a R₂.toBase).symm wx
  have over₂ : (HodgeAtoms.schemeStackMap a₂).vcomp c₂.toSource ≅ wA := by
    have cell₀₁₂ : HodgeAtoms.Stack.ofPresheafHom R₁₂.toSource ≫ c₂.toSource ≅
        HodgeAtoms.Stack.ofPresheafHom R₁₂.toBase ≫ c₁.toSource :=
      Bicategory.whiskerRightIso R₁₂.bicategoricalEquivalenceToSource.symm c₂.toSource ≪≫
      Bicategory.associator _ _ _ ≪≫
      Bicategory.whiskerLeftIso _ (twoFibreProductComm c₂.toSource c₁.toSource) ≪≫
      (Bicategory.associator _ _ _).symm ≪≫
      Bicategory.whiskerRightIso R₁₂.bicategoricalEquivalenceToBase c₁.toSource
    have ha₂' : HodgeAtoms.schemeStackMap a₂ =
        HodgeAtoms.Stack.ofPresheafHom (π₁₂.a ≫ R₁₂.toSource) := by
      show HodgeAtoms.schemeStackMap (yoneda.preimage (π₁₂.a ≫ R₁₂.toSource)) = _
      rw [HodgeAtoms.schemeStackMap_def, yoneda.map_preimage]
    have ha₁' : HodgeAtoms.schemeStackMap a₁ =
        HodgeAtoms.Stack.ofPresheafHom (π₁₂.a ≫ R₁₂.toBase) := by
      show HodgeAtoms.schemeStackMap (yoneda.preimage (π₁₂.a ≫ R₁₂.toBase)) = _
      rw [HodgeAtoms.schemeStackMap_def, yoneda.map_preimage]
    show (HodgeAtoms.schemeStackMap a₂).vcomp c₂.toSource ≅
      (HodgeAtoms.schemeStackMap a₁).vcomp c₁.toSource
    rw [ha₂', ha₁']
    refine (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0})
      (Pseudofunctor.ofPresheafMapComp π₁₂.a R₁₂.toSource) c₂.toSource).trans ?_
    refine (Bicategory.associator (B := SchPseudofunctor.{0}) _ _ _).trans ?_
    refine (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) _ cell₀₁₂).trans ?_
    refine (Bicategory.associator (B := SchPseudofunctor.{0}) _ _ _).symm.trans ?_
    exact Bicategory.whiskerRightIso (B := SchPseudofunctor.{0})
      (Pseudofunctor.ofPresheafMapComp π₁₂.a R₁₂.toBase).symm c₁.toSource
  exact ⟨A, Ah, s, atilde, a₁, a₂, wA, ha₁, ha₂, hs, ⟨ahat, hsahat⟩, ⟨Iso.refl _⟩, ⟨over₂⟩, ⟨cell⟩⟩

end HodgeAtoms.Stack
