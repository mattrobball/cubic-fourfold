module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_coproduct_family_covering_mono.fppf_sheaf_sigma_colimit
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.etale_precoverage_stable_base_change.points_lift_of_presheaf_isPullback
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.section_pair_local_cover_lifting
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.section_pair_local_cover_lifting.etale_comp_atlas
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.section_pair_local_cover_lifting.points_surjective_comp_atlas
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.of_scheme_charts.chart_pairs
public import HodgeAtoms.Nodes.def.stack_layer.users.prestable_curves.pullback_is_algebraic_space
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
public import HodgeAtoms.Nodes.def.stack_layer.space_representation_lift
public import HodgeAtoms.Nodes.def.stack_layer.space_rep_first_projection
public import HodgeAtoms.Nodes.def.stack_layer.users.prestable_curves.space_representation_iso_over_base
public import HodgeAtoms.Nodes.def.stack_layer.holds_via_some_etale_presentation.api
public import HodgeAtoms.Nodes.def.stack_layer.users.prestable_curves.smooth_artin_stack_definition
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composition_representable_of_comp
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composition_representable_etale
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.isEtaleSpaceHom_comp
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.dense_open_dimension_helpers.etaleAtlas_points_surjective
public import HodgeAtoms.Nodes.def.stack_layer.scheme_point.api.schemePoint_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.scheme_map_smooth_of_is_representable_smooth
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence
public import HodgeAtoms.Nodes.def.stack_layer.representation_source_projection.toSource_app
public import HodgeAtoms.Nodes.def.stack_layer.representation_projection.toBase_app
public import HodgeAtoms.Nodes.def.stack_layer.space_rep_comparison_mono
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composite_representation.rep_points.api
public import StacksFrontier.AlgebraicGeometry.Limits.SigmaDescent
public import StacksFrontier.AlgebraicGeometry.DeRham.RelativePoincareDuality.TopDifferentialEtaleSection

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_to_source

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

lemma glueSigma_exists_unique {F : SchemePresheaf.{u}} (hF : IsAlgebraicSpace F)
    {ι : Type u} (X : ι → Scheme.{u}) (t : ∀ i, yoneda.obj (X i) ⟶ F) :
    ∃ T : yoneda.obj (∐ X) ⟶ F, (∀ i, yoneda.map (Sigma.ι X i) ≫ T = t i) ∧
      ∀ T' : yoneda.obj (∐ X) ⟶ F, (∀ i, yoneda.map (Sigma.ι X i) ≫ T' = t i) → T' = T := by
  classical
  let J := Scheme.fppfTopology.{u}
  let W : Sheaf J (Type u) := ⟨F, hF.isSheaf⟩
  let Fsh : ι → Sheaf J (Type u) := fun i => J.yoneda.obj (X i)
  let q : ∀ i, (Fsh i).obj ⟶ yoneda.obj (X i) := fun i => 𝟙 _
  let S : Sheaf J (Type u) := J.yoneda.obj (∐ X)
  let p : S.obj ⟶ yoneda.obj (∐ X) := 𝟙 _
  let j : ∀ i, Fsh i ⟶ S := fun i => J.yoneda.map (Sigma.ι X i)
  have h : ∀ i, IsPullback (j i).hom (q i) p (yoneda.map (Sigma.ι X i)) := by
    intro i
    simpa [j, q, p, Fsh, S] using IsPullback.id_vert (yoneda.map (Sigma.ι X i))
  obtain ⟨hc⟩ := fppfSheaf_sigma_isColimit X Fsh q S p j h
  let f_i : ∀ i, Fsh i ⟶ W := fun i => ObjectProperty.homMk (t i)
  let f : S ⟶ W := Cofan.IsColimit.desc hc f_i
  have hf (i : ι) : yoneda.map (Sigma.ι X i) ≫ f.hom = t i := by
    have hi := Cofan.IsColimit.inj_desc (Cofan.mk W f_i) hc i
    exact congrArg (fun k => k.hom) hi
  refine ⟨f.hom, hf, fun T' hT' => ?_⟩
  let f' : S ⟶ W := ObjectProperty.homMk T'
  have hff' : f' = f := by
    apply Cofan.IsColimit.hom_ext hc
    intro i
    show j i ≫ f' = j i ≫ f
    apply ObjectProperty.hom_ext
    exact (hT' i).trans (hf i).symm
  exact congrArg (fun k => k.hom) hff'

lemma holdsViaSome_smooth_of_isRepresentableWith {F : SchemePresheaf.{u}}
    (hF : IsAlgebraicSpace F) {T : Scheme.{u}} (q : F ⟶ yoneda.obj T)
    (hq : IsRepresentableWith (HoldsViaSome @Smooth)
      (HodgeAtoms.Stack.ofPresheafHom q :
        (Pseudofunctor.ofPresheaf.{u + 1} F) ⟶
          (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)))) :
    HoldsViaSome @Smooth q := by
  rw [holdsViaSome_iff_holdsViaEvery (P := @Smooth) (Or.inl rfl) hF q]
  intro π
  let e : π.U ⟶ T := yoneda.preimage (π.a ≫ q)
  have he : yoneda.map e = π.a ≫ q := yoneda.map_preimage _
  apply schemeMap_smooth_of_isRepresentableSmooth e
  rw [he]
  have hcomp : IsRepresentableWith (HoldsViaSome @Smooth)
      ((ofPresheafHom π.a).vcomp (ofPresheafHom q)) := by
    apply compositionRepresentable_of_comp (P₁ := @Etale) (P₂ := @Smooth) (P₃ := @Smooth)
    · intro X Y Z k l hk hl
      letI : Etale k := hk
      letI : Smooth k := inferInstance
      letI : Smooth l := hl
      infer_instance
    · have ha : IsEtaleSpaceHom
          (ObjectProperty.homMk π.a : AlgSpace.ofScheme.obj π.U ⟶
            (⟨F, hF⟩ : AlgSpace.{u})) :=
        isEtaleSpaceHom_of_etaleAtlas _ π.isEtaleAtlas
      exact (isEtaleSpaceHom_iff _).mp ha
    · exact hq
  exact isRepresentableWith_of_iso (Pseudofunctor.ofPresheafMapComp π.a q).symm hcomp

lemma holdsViaSome_comp_iso_iff_aux {P : MorphismProperty Scheme.{u}}
    {X Y : SchemePresheaf.{u}} {T : Scheme.{u}} (e : X ≅ Y) (q : Y ⟶ yoneda.obj T) :
    HoldsViaSome P (e.hom ≫ q) ↔ HoldsViaSome P q := by
  constructor
  · rintro ⟨π, hπ⟩
    let π' : EtalePresentation Y := ⟨π.U, π.a ≫ e.hom, π.isEtaleAtlas.comp_iso e⟩
    refine ⟨π', ?_⟩
    have hπ' : π'.a ≫ q = π.a ≫ (e.hom ≫ q) := by
      simp only [π', Category.assoc]
    rw [hπ']
    exact hπ
  · rintro ⟨π, hπ⟩
    let π' : EtalePresentation X := ⟨π.U, π.a ≫ e.inv, π.isEtaleAtlas.comp_iso e.symm⟩
    refine ⟨π', ?_⟩
    have hπ' : π'.a ≫ (e.hom ≫ q) = π.a ≫ q := by
      show (π.a ≫ e.inv) ≫ (e.hom ≫ q) = π.a ≫ q
      rw [Category.assoc π.a e.inv (e.hom ≫ q), ← Category.assoc e.inv e.hom q,
        Iso.inv_hom_id, Category.id_comp]
    rw [hπ']
    exact hπ

lemma holdsViaSome_toBase_of_spaceRep_iso {P : MorphismProperty Scheme.{u}}
    {F G : SchPseudofunctor.{u}} {f : F.StrongTrans G} {T : Scheme.{u}}
    {t : (schemeStack T).toSchPseudofunctor.StrongTrans G}
    {R R' : SpaceRep f t} (h : HoldsViaSome P R.toBase) : HoldsViaSome P R'.toBase := by
  obtain ⟨e, he⟩ := space_representation_iso_over_base R' R
  rw [← he]
  exact (holdsViaSome_comp_iso_iff_aux e R.toBase).mpr h

lemma holdsViaSome_smooth_toSource {G : SchPseudofunctor.{u}} {U T : Scheme.{u}}
    {p : (schemeStack U).toSchPseudofunctor.StrongTrans G}
    {t : (schemeStack T).toSchPseudofunctor.StrongTrans G}
    (R : SpaceRep p t) (hp : IsGroupoidValued (schemeStack U).toSchPseudofunctor)
    (ht : IsRepresentableWith (HoldsViaSome @Smooth) t) :
    HoldsViaSome @Smooth R.toSource := by
  apply holdsViaSome_smooth_of_isRepresentableWith R.isAlgebraicSpace
  have hrep := SpaceRep.firstProjection_isRepresentableWith R hp ht
  exact isRepresentableWith_of_iso (SpaceRep.bicategoricalEquivalenceToSource R) hrep

lemma exists_etale_section_of_holdsViaSome_smooth {F : SchemePresheaf.{u}}
    (hF : IsAlgebraicSpace F) {T : Scheme.{u}} (q : F ⟶ yoneda.obj T)
    (hq : HoldsViaSome @Smooth q) :
    ∃ (A : Scheme.{u}) (e : A ⟶ T) (t : yoneda.obj A ⟶ F),
      Etale e ∧ t ≫ q = yoneda.map e ∧
      ∀ y : Points F, ∃ a : Points (yoneda.obj A),
        Points.map q y = Points.map (yoneda.map e) a := by
  classical
  obtain ⟨π, hπ⟩ := (holdsViaSome_iff_exists q).mp hq
  let e0 : π.U ⟶ T := yoneda.preimage (π.a ≫ q)
  have he0 : yoneda.map e0 = π.a ≫ q := yoneda.map_preimage _
  have hsmooth : Smooth e0 := hπ
  let ι := Set.range e0
  have hsec : ∀ s : ι, ∃ (R : CommRingCat.{u}) (e : Spec R ⟶ T) (_ : Etale e)
      (σ : Spec R ⟶ π.U), σ ≫ e0 = e ∧ s.1 ∈ Set.range e := by
    intro s
    exact Stacks.AlgebraicGeometry.exists_affine_etale_section_of_smooth e0 s.1 s.2
  choose R q' hq' σ hσ hs using hsec
  let A : Scheme.{u} := ∐ fun s : ι => Spec (R s)
  let e : A ⟶ T := Limits.Sigma.desc (fun s => q' s)
  have he : Etale e := Stacks.AlgebraicGeometry.etale_sigmaDesc _ (fun s => hq' s)
  let t_s : ∀ s : ι, yoneda.obj (Spec (R s)) ⟶ F := fun s => yoneda.map (σ s) ≫ π.a
  obtain ⟨t, ht, ht_uniq⟩ := glueSigma_exists_unique hF (fun s : ι => Spec (R s)) t_s
  have htq : t ≫ q = yoneda.map e := by
    obtain ⟨T0, hT0, hT0_uniq⟩ := glueSigma_exists_unique (F := yoneda.obj T)
      (IsAlgebraicSpace.yoneda_obj T) (fun s : ι => Spec (R s)) (fun s => t_s s ≫ q)
    have h1 : t ≫ q = T0 := hT0_uniq (t ≫ q) (by
      intro s
      rw [← Category.assoc, ht s])
    have h2 : yoneda.map e = T0 := hT0_uniq (yoneda.map e) (by
      intro s
      show yoneda.map (Sigma.ι (fun s : ι => Spec (R s)) s) ≫ yoneda.map e = t_s s ≫ q
      rw [← Functor.map_comp, show Sigma.ι (fun s : ι => Spec (R s)) s ≫ e = q' s from
        Sigma.ι_comp_desc _ _]
      simp only [t_s, Category.assoc, ← he0, ← Functor.map_comp, hσ s])
    exact h1.trans h2.symm
  refine ⟨A, e, t, he, htq, ?_⟩
  intro y
  obtain ⟨u, hu⟩ := etaleAtlas_points_surjective π.a π.isEtaleAtlas y
  have hqy : Points.map q y = schemePoint T (e0 u) := by
    rw [← hu, ← pointsMap_comp, ← he0, schemePoint_map]
  let s : ι := ⟨e0 u, u, rfl⟩
  obtain ⟨w, hw⟩ := hs s
  refine ⟨Points.map (yoneda.map (Sigma.ι (fun s : ι => Spec (R s)) s))
    (schemePoint (Spec (R s)) w), ?_⟩
  rw [← pointsMap_comp, ← Functor.map_comp,
    show Sigma.ι (fun s : ι => Spec (R s)) s ≫ e = q' s from Sigma.ι_comp_desc _ _,
    schemePoint_map, hw, ← hqy]


end HodgeAtoms.Stack
