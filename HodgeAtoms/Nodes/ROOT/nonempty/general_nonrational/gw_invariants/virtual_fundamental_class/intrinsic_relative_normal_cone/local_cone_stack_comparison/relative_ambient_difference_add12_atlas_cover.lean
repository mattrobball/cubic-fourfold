module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_ambient_atlas_cover
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_ambient_cells_agree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_ambient_atlas_lift.square
import HodgeAtoms.Nodes.def.stack_layer.smooth_atlas.atlas_pullback_smooth_surj
import HodgeAtoms.Nodes.def.stack_layer.representable_with.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.composition_representable_etale_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.scheme_stack_map_open_immersion_etale

import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct.RightEquiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_ambient_atlas_lift.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.lft_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.space_rep_presentation_hit_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence.bicategoricalEquivalence_hom_app_obj
import HodgeAtoms.Nodes.def.stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.def.stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composite_representation.rep_points.api
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.representability_for_artin_clauses_transport
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.chart_fibre_presheaf_public.categoricalPullbackULift_eq_of_hom
import HodgeAtoms.Nodes.def.stack_layer.discrete_hom_composition_public.mapNatTransHomOfStrongTransIso
import HodgeAtoms.Nodes.def.stack_layer.discrete_hom_composition.homOfStrongTrans_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_ambient_difference_add_compose_chartwise.local_lift

public section

open CategoryTheory Bicategory Pseudofunctor AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack

local notation "SS" X:arg => StackInGroupoids.toSchPseudofunctor (schemeStack X)

universe u

/-- Lift both sections through one affine open in the presentation. The section of the
second pullback over the closed locus witnesses agreement before shrinking. -/
private theorem relativeAmbient_pair_lift
    {F : SchemePresheaf.{u}} (π : EtalePresentation F) {T P U : Scheme.{u}}
    (r : T ⟶ P) (i : U ⟶ P) [AlgebraicGeometry.IsClosedImmersion i]
    (z : U) (hz : z ∈ Set.range ⇑(pullback.snd r i))
    (a b : yoneda.obj T ⟶ F)
    (hab : ∀ {Y : Scheme.{u}} (y : Y ⟶ T) (g : Y ⟶ U), y ≫ r = g ≫ i →
      yoneda.map y ≫ a = yoneda.map y ≫ b) :
    ∃ (W : π.U.Opens) (_ : IsAffineOpen W) (D : Scheme.{u}) (_ : IsAffine D)
      (d : D ⟶ T) (_ : Etale d) (f g : D ⟶ W.toScheme),
      yoneda.map (f ≫ W.ι) ≫ π.a = yoneda.map d ≫ a ∧
      yoneda.map (g ≫ W.ι) ≫ π.a = yoneda.map d ≫ b ∧
      pullback.fst (d ≫ r) i ≫ f = pullback.fst (d ≫ r) i ≫ g ∧
      z ∈ Set.range ⇑(pullback.snd (d ≫ r) i) := by
  let H := π.isEtaleAtlas.relativelyRepresentable
  let E := H.pullback a
  let t : E ⟶ T := H.snd a
  let f : E ⟶ π.U := H.fst' a
  have ht : Etale t := π.isEtaleAtlas.etale_snd a
  have hts : Surjective t := π.isEtaleAtlas.surjective_snd a
  have hf : yoneda.map f ≫ π.a = yoneda.map t ≫ a := (H.isPullback' a).w
  let B := yoneda.map t ≫ b
  let D := H.pullback B
  let l : D ⟶ E := H.snd B
  let g : D ⟶ π.U := H.fst' B
  have hl : Etale l := π.isEtaleAtlas.etale_snd B
  have hg : yoneda.map g ≫ π.a = yoneda.map l ≫ B := (H.isPullback' B).w
  -- Over the closed locus the first lift gives a section of the second cover.
  let Z := pullback (t ≫ r) i
  let j : Z ⟶ E := pullback.fst (t ≫ r) i
  let k : Z ⟶ U := pullback.snd (t ≫ r) i
  have hj : j ≫ t ≫ r = k ≫ i := pullback.condition
  have hc : yoneda.map (j ≫ f) ≫ π.a = yoneda.map j ≫ B := by
    rw [Functor.map_comp, Category.assoc, hf, ← Category.assoc, ← Functor.map_comp,
      hab (j ≫ t) k (by rw [Category.assoc, hj]), Functor.map_comp, Category.assoc]
  let s : Z ⟶ D := H.lift' (j ≫ f) j hc
  have hs : s ≫ l = j := H.lift'_snd _ _ hc
  have hsg : s ≫ g = j ≫ f := H.lift'_fst _ _ hc
  let p := l ≫ t ≫ r
  let e : Z ⟶ pullback p i :=
    pullback.lift s k (by dsimp only [p]; rw [← Category.assoc, hs, hj])
  have he : e ≫ pullback.fst p i = s := pullback.lift_fst _ _ _
  have hek : e ≫ pullback.snd p i = k := pullback.lift_snd _ _ _
  have he' : Etale e := by
    let m : pullback p i ⟶ Z := pullback.lift (pullback.fst p i ≫ l)
      (pullback.snd p i) (by rw [Category.assoc]; exact pullback.condition)
    have hm : Etale m := by
      have hbig : IsPullback (pullback.fst p i) (m ≫ k) (l ≫ t ≫ r) i := by
        rw [show m ≫ k = pullback.snd p i from pullback.lift_snd _ _ _]
        exact IsPullback.of_hasPullback p i
      have hsm : IsPullback (pullback.fst p i) m l j :=
        IsPullback.of_bot hbig (show pullback.fst p i ≫ l = m ≫ j from
          (pullback.lift_fst _ _ _).symm) (IsPullback.of_hasPullback (t ≫ r) i)
      exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Etale) hsm hl
    have hem : e ≫ m = 𝟙 Z := by
      apply pullback.hom_ext
      · simp only [m, Category.assoc, pullback.lift_fst, Category.id_comp]
        rw [← Category.assoc, he, hs]
      · simp only [m, Category.assoc, pullback.lift_snd, Category.id_comp, hek, k]
    have : Etale (e ≫ m) := by rw [hem]; infer_instance
    exact Etale.of_comp e m
  have hz' : z ∈ Set.range ⇑k := by
    rw [Scheme.Pullback.range_snd] at hz
    obtain ⟨x, hx⟩ := hz
    obtain ⟨w, hw⟩ := t.surjective x
    dsimp only [k]
    rw [Scheme.Pullback.range_snd]
    exact ⟨w, by rw [Scheme.Hom.comp_apply, hw, hx]⟩
  obtain ⟨w, hw⟩ := hz'
  have heq : e ≫ pullback.fst p i ≫ l ≫ f = e ≫ pullback.fst p i ≫ g := by
    rw [← Category.assoc, he, ← Category.assoc, hs, ← Category.assoc, he, hsg]
  obtain ⟨A, _, hwA, hA⟩ :=
    relativeAmbientShrinkAgreement_addCompose (j := pullback.fst p i) (e := e)
      (f := l ≫ f) (g := g) (z := e w) ⟨w, rfl⟩ heq
  let x := pullback.fst p i (e w)
  have hxe : (l ≫ f) x = g x := by
    simpa only [Scheme.Hom.comp_apply, x] using congrArg (fun m : Z ⟶ π.U => m w) heq
  obtain ⟨W, hW, hxW, _⟩ := exists_isAffineOpen_mem_and_subset
    (X := π.U) (U := ⊤) (x := g x) (by simp)
  have hx : x ∈ A ⊓ ((l ≫ f) ⁻¹ᵁ W ⊓ g ⁻¹ᵁ W) :=
    ⟨hwA, (show (l ≫ f) x ∈ W by rw [hxe]; exact hxW), hxW⟩
  obtain ⟨C, hC, hxC, hsub⟩ := exists_isAffineOpen_mem_and_subset hx
  let d := C.ι ≫ l ≫ t
  let f₁ := (l ≫ f).resLE W C (fun _ h => (hsub h).2.1)
  let f₂ := g.resLE W C (fun _ h => (hsub h).2.2)
  have hf₁ : f₁ ≫ W.ι = C.ι ≫ l ≫ f := (l ≫ f).resLE_comp_ι _
  have hf₂ : f₂ ≫ W.ι = C.ι ≫ g := g.resLE_comp_ι _
  have hd : d ≫ r = C.ι ≫ p := by simp only [d, p, Category.assoc]
  refine ⟨W, hW, C.toScheme, hC, d, inferInstance, f₁, f₂, ?_, ?_, ?_, ?_⟩
  · rw [hf₁]
    simp only [d, Functor.map_comp, Category.assoc, hf]
  · rw [hf₂]
    simp only [d, Functor.map_comp, Category.assoc, hg, B]
  · let J := pullback.fst (d ≫ r) i
    let K := pullback.snd (d ≫ r) i
    let c : pullback (d ≫ r) i ⟶ pullback p i :=
      pullback.lift (J ≫ C.ι) K ((Category.assoc J C.ι p).trans
        ((congrArg (J ≫ ·) hd.symm).trans pullback.condition))
    have hcj : c ≫ pullback.fst p i = J ≫ C.ι := pullback.lift_fst _ _ _
    have hcA : Set.range ⇑(c ≫ pullback.fst p i) ⊆ ↑A := by
      rw [hcj]
      rintro _ ⟨y, rfl⟩
      rw [Scheme.Hom.comp_apply]
      exact (Scheme.Opens.ι_apply C (J y)).symm ▸ (show (J y).val ∈ A from
        (hsub (J y).property).1)
    have hh := hA _ c hcA
    rw [← Category.assoc, hcj, ← Category.assoc c, hcj, Category.assoc J C.ι (l ≫ f),
      Category.assoc J C.ι g] at hh
    apply (cancel_mono W.ι).mp
    rw [Category.assoc J f₁, hf₁, Category.assoc J f₂, hf₂]
    exact hh
  · rw [Scheme.Pullback.range_snd]
    refine ⟨⟨x, hxC⟩, ?_⟩
    rw [hd]
    refine (Scheme.Hom.comp_apply C.ι p ⟨x, hxC⟩).trans
      ((congrArg p (Scheme.Opens.ι_apply C ⟨x, hxC⟩)).trans ?_)
    have hcnd : pullback.fst p i ≫ p = pullback.snd p i ≫ i := pullback.condition
    have hez : pullback.snd p i (e w) = z := by rw [← Scheme.Hom.comp_apply, hek, hw]
    exact (Scheme.Hom.comp_apply (pullback.fst p i) p (e w)).symm.trans <|
      (congrArg (fun m : pullback p i ⟶ P => m (e w)) hcnd).trans
      ((Scheme.Hom.comp_apply _ _ _).trans (congrArg i hez))

attribute [local instance] CategoryTheory.uliftCategory

open TauCeti.Stack.twoFiberProduct

/-- Compute both projections of a test point of the presentation. -/
private theorem relativeAmbient_projections
    {G : SchPseudofunctor.{u}} {P V L : Scheme.{u}}
    {v : SS V ⟶ G} {p : SS P ⟶ G} (R : SpaceRep v p)
    (π : EtalePresentation R.space) (y : L ⟶ π.U) :
    let c := R.objOf (π.a.app (op L) y)
    c.fst.down.as = y ≫ yoneda.preimage (π.a ≫ R.toSource) ∧
    c.snd.down.as = y ≫ yoneda.preimage (π.a ≫ R.toBase) := by
  have point {Y : Scheme.{u}} (n : R.space ⟶ yoneda.obj Y) :
      n.app (op L) (π.a.app (op L) y) = y ≫ yoneda.preimage (π.a ≫ n) :=
    congrArg (fun m : yoneda.obj π.U ⟶ yoneda.obj Y => m.app (op L) y)
      (yoneda.map_preimage (π.a ≫ n)).symm
  constructor
  · refine Eq.trans ?_ (point R.toSource)
    rw [R.toSource_app, ← R.objOf_eq]
    rfl
  · exact (R.toBase_app _ _).symm.trans (point R.toBase)

set_option backward.isDefEq.respectTransparency false in
/-- After swapping the factors, a presentation and any étale refinement give a
representably étale chart. Record its projections and its values on test schemes. -/
private theorem relativeAmbient_chart
    {S : StackInGroupoids.{0}} {P V W : Scheme.{0}}
    {v : SS V ⟶ S.toSchPseudofunctor} {p : SS P ⟶ S.toSchPseudofunctor}
    (R : SpaceRep v p) (π : EtalePresentation R.space) (d : W ⟶ π.U) [Etale d] :
    let r := d ≫ yoneda.preimage (π.a ≫ R.toBase)
    let s := d ≫ yoneda.preimage (π.a ≫ R.toSource)
    ∃ x : StackInGroupoids.Hom (schemeStack W) (twoFibreProductStack p v),
      IsRepresentableWith (HoldsViaSome @Etale) x ∧
      Nonempty (x ≫ TauCeti.Stack.twoFiberProduct.fst.{1,0} p v ≅ schemeStackMap r) ∧
      Nonempty (x ≫ TauCeti.Stack.twoFiberProduct.snd.{1,0} p v ≅ schemeStackMap s) ∧
      ∀ (L : Scheme.{0}) (y : L ⟶ W),
        let c := R.objOf (π.a.app (op L) (y ≫ d))
        (x.app ⟨op L⟩).toFunctor.obj (⟨⟨y⟩⟩ : ULift.{1} (Discrete (L ⟶ W))) =
          (⟨c.snd, c.fst, c.iso.symm⟩ :
            CategoricalPullback (p.app ⟨op L⟩).toFunctor (v.app ⟨op L⟩).toFunctor) := by
  intro r s
  let a := (ofPresheafHom (yoneda.map d)) ≫ ofPresheafHom π.a
  let b := a ≫ R.bicategoricalEquivalence.hom
  let x : StackInGroupoids.Hom (schemeStack W) (twoFibreProductStack p v) :=
    b ≫ swap.{1,0} v p
  have ha : IsRepresentableWith (HoldsViaSome @Etale) a :=
    compositionRepresentableEtale _ _ (schemeMap_isRepresentableWith d (P := @Etale) inferInstance)
      (etalePresentation_representable π).1
  have hb : IsRepresentableWith (HoldsViaSome @Etale) b :=
    (isRepresentableWith_vcomp_equivalence_hom_iff _ R.bicategoricalEquivalence a).mp ha
  have hx : IsRepresentableWith (HoldsViaSome @Etale) x := by
    have h := (isRepresentableWith_vcomp_equivalence_hom_iff (HoldsViaSome @Etale)
      (swap.{1,0} v p).equivalenceOfIsEquivalence b).mp hb
    rw [StrongTrans.equivalenceOfIsEquivalence_hom] at h
    exact h
  have obj (L : Scheme.{0}) (y : L ⟶ W) :
      let c := R.objOf (π.a.app (op L) (y ≫ d))
      (x.app ⟨op L⟩).toFunctor.obj (⟨⟨y⟩⟩ : ULift.{1} (Discrete (L ⟶ W))) =
        (⟨c.snd, c.fst, c.iso.symm⟩ :
          CategoricalPullback (p.app ⟨op L⟩).toFunctor (v.app ⟨op L⟩).toFunctor) := by
    let c := R.objOf (π.a.app (op L) (y ≫ d))
    have hb' : (b.app ⟨op L⟩).toFunctor.obj (⟨⟨y⟩⟩ : ULift.{1} (Discrete (L ⟶ W))) = c := by
      refine (R.bicategoricalEquivalence_hom_app_obj (op L) ⟨⟨π.a.app (op L) (y ≫ d)⟩⟩).trans ?_
      exact (R.objOf_eq _).symm
    change ((swap.{1,0} v p).app ⟨op L⟩).toFunctor.obj
      ((b.app ⟨op L⟩).toFunctor.obj (⟨⟨y⟩⟩ : ULift.{1} (Discrete (L ⟶ W)))) = _
    rw [hb', swap_app_toFunctor, CategoricalPullback.swap_obj]
  have iso {Y : Scheme.{0}} (m : SS W ⟶ SS Y) (n : W ⟶ Y)
      (h : ((m.app ⟨op W⟩).toFunctor.obj
        (⟨⟨𝟙 W⟩⟩ : ULift.{1} (Discrete (W ⟶ W)))).down.as = n) :
      Nonempty (m ≅ schemeStackMap n) := by
    have hm : homOfStrongTrans m = yoneda.map n := by
      apply yonedaEquiv.injective
      rw [yonedaEquiv_yoneda_map, yonedaEquiv_apply]
      exact (homOfStrongTrans_app m (op W) (𝟙 W)).trans h
    rw [schemeStackMap_def, ← hm]
    exact ⟨(mapNatTransHomOfStrongTransIso m).symm⟩
  have hd := relativeAmbient_projections R π (𝟙 W ≫ d)
  rw [Category.id_comp] at hd
  refine ⟨x, hx, iso _ r ?_, iso _ s ?_, obj⟩
  · refine (congrArg (fun c => c.fst.down.as) (obj W (𝟙 W))).trans ?_
    rw [Category.id_comp]
    exact hd.2
  · refine (congrArg (fun c => c.snd.down.as) (obj W (𝟙 W))).trans ?_
    rw [Category.id_comp]
    exact hd.1

set_option backward.isDefEq.respectTransparency false in
/-- Transport the source presentation through one ambient map. Swapping the factors
puts the given cell in front of the original comparison isomorphism. -/
private theorem relativeAmbient_transport
    {S : StackInGroupoids.{0}} {P P' V : Scheme.{0}}
    {v : SS V ⟶ S.toSchPseudofunctor} {p : SS P ⟶ S.toSchPseudofunctor}
    {p' : SS P' ⟶ S.toSchPseudofunctor}
    (R : SpaceRep v p) (R' : SpaceRep v p') (π' : EtalePresentation R'.space)
    (q : P' ⟶ P)
    (cell : (show SS P' ⟶ S.toSchPseudofunctor from (schemeStackMap q).vcomp p) ≅ p') :
    ∃ a : yoneda.obj π'.U ⟶ R.space, ∀ (L : Scheme.{0}) (y : L ⟶ π'.U),
      let b := LocallyDiscrete.mk (op L)
      let c := R'.objOf (π'.a.app (op L) y)
      let t := R.objOf (a.app (op L) y)
      (⟨t.snd, t.fst, t.iso.symm⟩ :
        CategoricalPullback (p.app b).toFunctor (v.app b).toFunctor) =
        ⟨((schemeStackMap q).app b).toFunctor.obj c.snd, c.fst,
          (Cat.Hom.toNatIso (StrongTrans.isoApp cell b)).app c.snd ≪≫ c.iso.symm⟩ := by
  let M := (ofPresheafHom π'.a ≫ R'.bicategoricalEquivalence.hom) ≫
    mapRight.{1,0} v (β := p) (schemeStackMap q) cell.symm
  let N := M ≫ R.bicategoricalEquivalence.inv
  let a := homOfStrongTrans N
  let e : ofPresheafHom a ≫ R.bicategoricalEquivalence.hom ≅ M :=
    whiskerRightIso (mapNatTransHomOfStrongTransIso N) _ ≪≫
      (α_ M R.bicategoricalEquivalence.inv R.bicategoricalEquivalence.hom) ≪≫
      whiskerLeftIso M R.bicategoricalEquivalence.counit ≪≫ (ρ_ M)
  refine ⟨a, fun L y => ?_⟩
  let b := LocallyDiscrete.mk (op L)
  let c := R'.objOf (π'.a.app (op L) y)
  let t := R.objOf (a.app (op L) y)
  let E := Cat.Hom.toNatIso (StrongTrans.isoApp cell.symm b)
  have hc : (R'.bicategoricalEquivalence.hom.app b).toFunctor.obj
      (⟨⟨π'.a.app (op L) y⟩⟩ : ULift.{1} (Discrete (R'.space.obj (op L)))) = c :=
    (R'.bicategoricalEquivalence_hom_app_obj _ _).trans (R'.objOf_eq _).symm
  have ht : t = (CategoricalPullback.mapRight (v.app b).toFunctor
      ((schemeStackMap q).app b).toFunctor E).obj c := by
    have h₁ : (R.bicategoricalEquivalence.hom.app b).toFunctor.obj
        (⟨⟨a.app (op L) y⟩⟩ : ULift.{1} (Discrete (R.space.obj (op L)))) = t :=
      (R.bicategoricalEquivalence_hom_app_obj _ _).trans (R.objOf_eq _).symm
    have h₂ : t = (M.app b).toFunctor.obj (⟨⟨y⟩⟩ : ULift.{1} (Discrete (L ⟶ π'.U))) :=
      h₁.symm.trans (categoricalPullbackULift_eq_of_hom
        ((e.hom.as.app b).toNatTrans.app (⟨⟨y⟩⟩ : ULift.{1} (Discrete (L ⟶ π'.U)))))
    refine h₂.trans ?_
    change ((mapRight.{1,0} v (β := p) (schemeStackMap q) cell.symm).app b).toFunctor.obj
      ((R'.bicategoricalEquivalence.hom.app b).toFunctor.obj
        (⟨⟨π'.a.app (op L) y⟩⟩ : ULift.{1} (Discrete (R'.space.obj (op L))))) = _
    rw [hc]
    exact categoricalPullbackULift_eq_of_hom
      ((mapRightAppIso.{1,0} v (β := p) (schemeStackMap q) cell.symm b).inv.app c)
  rw [CategoricalPullback.mapRight_obj] at ht
  dsimp only [t] at ht
  dsimp only
  rw [ht]
  have hE : (E.app c.snd).symm = (Cat.Hom.toNatIso (StrongTrans.isoApp cell b)).app c.snd := by
    apply Iso.ext
    exact (congrArg (fun m => m.toNatTrans.app c.snd)
      (StrongTrans.isoApp_inv cell.symm b)).trans
        (congrArg (fun m => m.toNatTrans.app c.snd) (StrongTrans.isoApp_hom cell b)).symm
  exact congrArg (fun e => (⟨((schemeStackMap q).app b).toFunctor.obj c.snd, c.fst,
      e ≪≫ c.iso.symm⟩ : CategoricalPullback (p.app b).toFunctor (v.app b).toFunctor)) hE

set_option backward.isDefEq.respectTransparency false in
/-- The transported objects agree whenever the ambient projection factors through
the closed source. -/
private theorem relativeAmbient_agree_obj
    {S : StackInGroupoids.{0}} {P P' V U' L : Scheme.{0}}
    {v : SS V ⟶ S.toSchPseudofunctor} {p : SS P ⟶ S.toSchPseudofunctor}
    {p' : SS P' ⟶ S.toSchPseudofunctor}
    {i' : U' ⟶ P'} {q₁ q₂ : P' ⟶ P}
    {cell₁ : (show SS P' ⟶ S.toSchPseudofunctor from (schemeStackMap q₁).vcomp p) ≅ p'}
    {cell₂ : (show SS P' ⟶ S.toSchPseudofunctor from (schemeStackMap q₂).vcomp p) ≅ p'}
    (agree : RelativeAmbientCellsAgree i' q₁ q₂ cell₁ cell₂)
    (c : CategoricalPullback (v.app ⟨op L⟩).toFunctor (p'.app ⟨op L⟩).toFunctor)
    (g : L ⟶ U') (hc : c.snd.down.as = g ≫ i') :
    let b := LocallyDiscrete.mk (op L)
    (⟨((schemeStackMap q₁).app b).toFunctor.obj c.snd, c.fst,
      (Cat.Hom.toNatIso (StrongTrans.isoApp cell₁ b)).app c.snd ≪≫ c.iso.symm⟩ :
        CategoricalPullback (p.app b).toFunctor (v.app b).toFunctor) =
    ⟨((schemeStackMap q₂).app b).toFunctor.obj c.snd, c.fst,
      (Cat.Hom.toNatIso (StrongTrans.isoApp cell₂ b)).app c.snd ≪≫ c.iso.symm⟩ := by
  intro b
  have H (x : ULift.{1} (Discrete (L ⟶ P'))) (hx : x.down.as = g ≫ i') :
      ∃ e : ((schemeStackMap q₁).app b).toFunctor.obj x =
          ((schemeStackMap q₂).app b).toFunctor.obj x,
        ((Cat.Hom.toNatIso (StrongTrans.isoApp cell₁ b)).app x).hom =
          (p.app b).toFunctor.map (eqToHom e) ≫
            ((Cat.Hom.toNatIso (StrongTrans.isoApp cell₂ b)).app x).hom := by
    have he : x = ⟨⟨g ≫ i'⟩⟩ := ULift.ext (Discrete.ext hx)
    subst x
    obtain ⟨e, he⟩ := agree.app_eq L g
    refine ⟨e, ?_⟩
    have h₁ := congrArg (fun m => m.toNatTrans.app (⟨⟨g ≫ i'⟩⟩ :
      ULift.{1} (Discrete (L ⟶ P')))) (StrongTrans.isoApp_hom cell₁ b)
    have h₂ := congrArg (fun m => m.toNatTrans.app (⟨⟨g ≫ i'⟩⟩ :
      ULift.{1} (Discrete (L ⟶ P')))) (StrongTrans.isoApp_hom cell₂ b)
    exact h₁.trans (he.trans (congrArg ((p.app b).toFunctor.map (eqToHom e) ≫ ·) h₂.symm))
  obtain ⟨e, he⟩ := H c.snd hc
  apply categoricalPullbackULift_eq_of_hom
  refine ⟨eqToHom e, 𝟙 c.fst, ?_⟩
  dsimp only [Iso.trans_hom]
  rw [CategoryTheory.Functor.map_id, Category.comp_id, he, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Compatible affine lifts of two ambient maps that agree along the closed immersion
jointly cover the source, on every affine chart of the fixed atlas. -/
@[blueprint "relative_ambient_difference_add12_atlas_cover"]
theorem relativeAmbientDifferenceAdd12AtlasCover
    {S : StackInGroupoids.{0}} {P P' U U' : Scheme.{0}}
    {p : SS P ⟶ S.toSchPseudofunctor} {p' : SS P' ⟶ S.toSchPseudofunctor}
    {i : U ⟶ P} {i' : U' ⟶ P'} {h : U' ⟶ U}
    [AlgebraicGeometry.IsClosedImmersion i] [AlgebraicGeometry.IsClosedImmersion i']
    (a : SmoothAtlas S.toSchPseudofunctor)
    (q₁ q₂ : P' ⟶ P)
    (cell₁ : (show SS P' ⟶ S.toSchPseudofunctor from (schemeStackMap q₁).vcomp p) ≅ p')
    (cell₂ : (show SS P' ⟶ S.toSchPseudofunctor from (schemeStackMap q₂).vcomp p) ≅ p')
    (sq₁ : i' ≫ q₁ = h ≫ i) (sq₂ : i' ≫ q₂ = h ≫ i)
    (agree : RelativeAmbientCellsAgree i' q₁ q₂ cell₁ cell₂) :
    HasRelativeAmbientAtlasCover a i i' h q₁ q₂ cell₁ cell₂ := by
  constructor
  intro z
  -- Agreement of the cells already identifies both composites on the closed source.
  -- The final square only needs the equation for the first one.
  obtain ⟨R₀, π, hsm, hsurj⟩ :=
    a.atlasPullback_smooth_surj_etale_presentation S p'
  let t : π.U ⟶ P' := yoneda.preimage (π.a ≫ R₀.toBase)
  let u : π.U ⟶ a.U := yoneda.preimage (π.a ≫ R₀.toSource)
  have : Surjective t := hsurj
  obtain ⟨w, hw⟩ := t.surjective (i' z)
  obtain ⟨A, hA, hwA, _⟩ :=
    exists_isAffineOpen_mem_and_subset (X := a.U) (U := ⊤) (x := u w) (by simp)
  let B : π.U.Opens := u ⁻¹ᵁ A
  let b : B.toScheme ⟶ A.toScheme := u.resLE A B le_rfl
  have hb : b ≫ A.ι = B.ι ≫ u := u.resLE_comp_ι le_rfl
  have hpoint : z ∈ Set.range ⇑(pullback.snd (B.ι ≫ t) i') := by
    rw [Scheme.Pullback.range_snd]
    refine ⟨⟨w, hwA⟩, ?_⟩
    calc
      (B.ι ≫ t) ⟨w, hwA⟩ = t (B.ι ⟨w, hwA⟩) := Scheme.Hom.comp_apply B.ι t _
      _ = t w := congrArg t (Scheme.Opens.ι_apply B ⟨w, hwA⟩)
      _ = i' z := hw
  let v : StackInGroupoids.Hom (schemeStack A.toScheme) S :=
    (schemeStackMap A.ι).vcomp a.map
  have hv : IsRepresentableWith (HoldsViaSome @Smooth) v :=
    compositionRepresentableEtaleSmooth (schemeStackMap A.ι) a.map
      (schemeStackMap_openImmersion_representableEtale A.ι) a.isSmooth
  obtain ⟨RP, hRP⟩ := ((isRepresentableWith_iff v).mp hv).2.2 P p
  obtain ⟨RP', hRP'⟩ := ((isRepresentableWith_iff v).mp hv).2.2 P' p'
  obtain ⟨WP, aP, haP⟩ := RP.isAlgebraicSpace.exists_etaleAtlas
  obtain ⟨WP', aP', haP'⟩ := RP'.isAlgebraicSpace.exists_etaleAtlas
  let πP : EtalePresentation RP.space := ⟨WP, aP, haP⟩
  let πP' : EtalePresentation RP'.space := ⟨WP', aP', haP'⟩
  refine ⟨Γ(a.U, A), A.toScheme, hA.isoSpec, A.ι, inferInstance, v,
    Iso.refl _, hv, ?_⟩
  let r₀ := yoneda.preimage (πP'.a ≫ RP'.toBase)
  have hz₀ : z ∈ Set.range ⇑(pullback.snd r₀ i') := by
    rw [Scheme.Pullback.range_snd] at hpoint ⊢
    obtain ⟨w', hw'⟩ := hpoint
    let c := R₀.objOf (π.a.app (op B.toScheme) B.ι)
    have hc := relativeAmbient_projections R₀ π B.ι
    have he₁ : ((schemeStackMap A.ι).app ⟨op B.toScheme⟩).toFunctor.obj
        (⟨⟨b⟩⟩ : ULift.{1} (Discrete (B.toScheme ⟶ A.toScheme))) = c.fst := by
      refine (schemeStackMap_app_obj_point A.ι (b := op B.toScheme) b).trans ?_
      exact ULift.ext (Discrete.ext (hb.trans hc.1.symm))
    have he₂ : c.snd = (⟨⟨B.ι ≫ t⟩⟩ : ULift.{1} (Discrete (B.toScheme ⟶ P'))) :=
      ULift.ext (Discrete.ext hc.2)
    obtain ⟨y, _, hy⟩ := spaceRep_presentation_hit_of_iso RP' πP' b (B.ι ≫ t)
      ⟨(a.map.app ⟨op B.toScheme⟩).toFunctor.mapIso (eqToIso he₁) ≪≫ c.iso ≪≫
        (p'.app ⟨op B.toScheme⟩).toFunctor.mapIso (eqToIso he₂)⟩ w'
    exact ⟨y, hy.trans hw'⟩
  obtain ⟨a₁, ha₁⟩ := relativeAmbient_transport RP RP' πP' q₁ cell₁
  obtain ⟨a₂, ha₂⟩ := relativeAmbient_transport RP RP' πP' q₂ cell₂
  have hagree {L : Scheme.{0}} (y : L ⟶ πP'.U) (g : L ⟶ U')
      (hyg : y ≫ r₀ = g ≫ i') : yoneda.map y ≫ a₁ = yoneda.map y ≫ a₂ := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, yonedaEquiv_comp, yonedaEquiv_yoneda_map]
    let c := RP'.objOf (πP'.a.app (op L) y)
    have hc : c.snd.down.as = g ≫ i' :=
      (relativeAmbient_projections RP' πP' y).2.trans hyg
    have hobj := (ha₁ L y).trans ((relativeAmbient_agree_obj agree c g hc).trans (ha₂ L y).symm)
    let back (w : CategoricalPullback (p.app ⟨op L⟩).toFunctor (v.app ⟨op L⟩).toFunctor) :=
      RP.pointOf (b := op L) ⟨w.snd, w.fst, w.iso.symm⟩
    exact (RP.pointOf_objOf (a₁.app (op L) y)).symm.trans
      ((congrArg back hobj).trans (RP.pointOf_objOf (a₂.app (op L) y)))
  obtain ⟨W, hW, D, hD, d, hd, f₁, f₂, hf₁, hf₂, hclosed, hz⟩ :=
    relativeAmbient_pair_lift πP r₀ i' z hz₀ a₁ a₂ hagree
  obtain ⟨x, hx, ⟨er⟩, ⟨es⟩, ex⟩ := relativeAmbient_chart RP πP W.ι
  obtain ⟨x', hx', ⟨er'⟩, _, ex'⟩ := relativeAmbient_chart RP' πP' d
  let s := W.ι ≫ yoneda.preimage (πP.a ≫ RP.toSource)
  let c := RP'.objOf (πP'.a.app (op D) d)
  let o := LocallyDiscrete.mk (op D)
  have lift (q : P' ⟶ P)
      (cell : (show SS P' ⟶ S.toSchPseudofunctor from (schemeStackMap q).vcomp p) ≅ p')
      (f : D ⟶ W.toScheme) (α : yoneda.obj πP'.U ⟶ RP.space)
      (hf : yoneda.map (f ≫ W.ι) ≫ πP.a = yoneda.map d ≫ α)
      (ha : let t := RP.objOf (α.app (op D) d)
            (⟨t.snd, t.fst, t.iso.symm⟩ :
              CategoricalPullback (p.app o).toFunctor (v.app o).toFunctor) =
              ⟨((schemeStackMap q).app o).toFunctor.obj c.snd, c.fst,
                (Cat.Hom.toNatIso (StrongTrans.isoApp cell o)).app c.snd ≪≫ c.iso.symm⟩) :
      IsRelativeAmbientAtlasLift p p' v x x' q f cell ∧ f ≫ s = c.fst.down.as := by
    have hpt : πP.a.app (op D) (f ≫ W.ι) = α.app (op D) d := by
      have hpt := congrArg yonedaEquiv hf
      rwa [yonedaEquiv_comp, yonedaEquiv_comp, yonedaEquiv_yoneda_map,
        yonedaEquiv_yoneda_map] at hpt
    have hobj := ex D f
    dsimp only at hobj
    rw [hpt] at hobj
    have hobj' := ex' D (𝟙 D)
    dsimp only at hobj'
    rw [Category.id_comp] at hobj'
    constructor
    · rw [IsRelativeAmbientAtlasLift_eq]
      dsimp only
      rw [hobj.trans ha, hobj']
      refine ⟨rfl, rfl, ?_⟩
      simp only [eqToHom_refl, CategoryTheory.Functor.map_id, Category.comp_id,
        Category.id_comp, Iso.trans_hom]
      exact congrArg (fun m => m.toNatTrans.app c.snd ≫ c.iso.symm.hom)
        (StrongTrans.isoApp_hom cell o)
    · have hleg := (relativeAmbient_projections RP πP (f ≫ W.ι)).1
      rw [hpt, Category.assoc] at hleg
      exact hleg.symm.trans (congrArg (fun w => w.snd.down.as) ha)
  obtain ⟨hl₁, hs₁⟩ := lift q₁ cell₁ f₁ a₁ hf₁ (ha₁ D d)
  obtain ⟨hl₂, hs₂⟩ := lift q₂ cell₂ f₂ a₂ hf₂ (ha₂ D d)
  let r := W.ι ≫ yoneda.preimage (πP.a ≫ RP.toBase)
  let r' := d ≫ r₀
  refine ⟨W.toScheme, D, hW, hD, x, x', hx, hx', r, s, er, es, r', er',
    f₁, f₂, hl₁, hl₂, ?_, hclosed, ?_, hz⟩
  · rw [← Category.assoc, hs₁, ← Category.assoc, hs₂]
  have hfr : f₁ ≫ r = r' ≫ q₁ :=
    relativeAmbientAtlasLift_fst_eq p p' v q₁ cell₁ x x' r s er r' er' f₁ hl₁
  have hsquare : (pullback.snd r' i' ≫ h) ≫ i =
      (pullback.fst r' i' ≫ f₁) ≫ r := by
    calc
      (pullback.snd r' i' ≫ h) ≫ i = pullback.snd r' i' ≫ (i' ≫ q₁) := by rw [sq₁, Category.assoc]
      _ = (pullback.snd r' i' ≫ i') ≫ q₁ := (Category.assoc _ _ _).symm
      _ = (pullback.fst r' i' ≫ r') ≫ q₁ := by rw [pullback.condition]
      _ = pullback.fst r' i' ≫ (f₁ ≫ r) := by rw [hfr, Category.assoc]
      _ = (pullback.fst r' i' ≫ f₁) ≫ r := (Category.assoc _ _ _).symm
  exact hsquare

end HodgeAtoms.Stack
