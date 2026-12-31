module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.coarsePairPointPreimage_open_dense
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.coarsePairSectionToRationalGerm
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.rational_section.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_topology
public import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.atlas_open_chart
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_hom_is_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_sieve_mem_of_point_surj
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.atlas_open_chart_site_point_lift
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.atlas_open_chart_full_surjective
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.atlas_open_chart.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dense_open_etale_hom_closed
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import StacksFrontier.CategoryTheory.Sites.Stackification.UniversalProperty

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Transfer to every chart from the restriction of a surjective étale atlas of `W`
to the coarse preimage of `U`. If the component of `r` on this atlas chart is the
sheafified pullback of `s`, its component on any chart over this preimage is the
pullback of the same `s` along any compatible map to `h_U`. The fibre product with
the restricted atlas covers the test chart, and `j ∘ i` is a monomorphism. -/
@[blueprint "def.stack_layer.users.cycle_pushforward.substack_function_field.coarse_pair_all_regular_germs.map_surjective.representative_descent.chart_transfer"]
theorem coarsePair_allRegularGerms_mapSurjective_representativeDescent_chartTransfer {B : Scheme.{u}}
    (X : StackOver B)
    (W : IntegralClosedSubstack X) (M : AlgSpace.{u})
    (hDM : IsDeligneMumford W.W.toStack)
    (hSep : dmFiniteTypeProperStacks.IsSeparatedStack (W.W.toStackOver X))
    (hFT : dmFiniteTypeProperStacks.IsFiniteTypeStack (W.W.toStackOver X))
    (π : StackInGroupoids.Hom W.W.toStack (ofAlgSpace M))
    (hc : coarseModuliSpaceDMStack (W.W.toStackOver X) hDM hSep hFT M π)
    (V : Scheme.{u}) (hV : IsAffine V ∧ Nonempty V ∧ AlgebraicGeometry.IsIntegral V)
    (j : yoneda.obj V ⟶ M.obj) (hj : (@IsOpenImmersion).presheaf j)
    (hd : DenseRange (Points.map j)) [AlgebraicGeometry.IsIntegral V]
    (r : rationalSectionRepresentative W.W.toStack
      (SheafOfModules.unit (structureSheaf W.W.toStack.toSchPseudofunctor)))
    (U : { U : Scheme.{u} // IsAffine U ∧ Nonempty U })
    (i : U.1 ⟶ V) [IsOpenImmersion i]
    (hsub : coarseOpenPointPreimage (M := M.obj) π (yoneda.map i ≫ j) ⊆ r.1.1)
    (T0 D : Scheme.{u})
    (p0 : StackInGroupoids.Hom (schemeStack T0) W.W.toStack)
    (hEt0 : IsRepresentableWith (HoldsViaSome @Etale) p0)
    (hSurj0 : IsRepresentableWith (HoldsViaSome @Surjective) p0)
    (ι : D ⟶ T0) (hι : IsOpenImmersion ι) (q : D ⟶ U.1)
    (φ0 : (atlasOpenChart T0 p0 hEt0 D ι hι).V.obj ⟶ yoneda.obj U.1)
    (hpb : IsPullback (yoneda.map q) (yoneda.map ι)
      (yoneda.map i ≫ j)
      (homOfStrongTrans (X := yoneda.obj T0) (Y := M.obj) (p0.vcomp π)))
    (hφ0 : φ0 ≫ (yoneda.map i ≫ j) =
      homOfStrongTrans (X := (atlasOpenChart T0 p0 hEt0 D ι hι).V.obj)
        (Y := M.obj) ((atlasOpenChart T0 p0 hEt0 D ι hι).v.vcomp π))
    (hpts : ∀ (T : Scheme.{u})
      (g : AlgSpace.ofScheme.obj T ⟶ (atlasOpenChart T0 p0 hEt0 D ι hι).V) (t : T),
      dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T
          (Pseudofunctor.StrongTrans.vcomp
            (HodgeAtoms.Stack.ofPresheafHom g.hom)
            (atlasOpenChart T0 p0 hEt0 D ι hι).v) t ∈
        coarseOpenPointPreimage (M := M.obj) π (yoneda.map i ≫ j))
    (s : globalFunctions (yoneda.obj U.1))
    (hs : r.2.1 (op ⟨atlasOpenChart T0 p0 hEt0 D ι hι, fun T g t => hsub (hpts T g t)⟩) =
      (toSheafify (etaleTopology W.W.toStack.toSchPseudofunctor)
        (structurePresheaf W.W.toStack.toSchPseudofunctor ⋙
          forget₂ CommRingCat RingCat)).app
          (op (atlasOpenChart T0 p0 hEt0 D ι hι)) (globalFunctionsMap φ0 s)) :
    ∀ (S : denseOpenEtaleSubcategory W.W.toStack
        ⟨coarseOpenPointPreimage (M := M.obj) π (yoneda.map i ≫ j),
          coarsePairPointPreimage_open_dense X W M hDM hSep hFT π hc V hV j hj hd U i⟩)
      (φ : S.1.V.obj ⟶ yoneda.obj U.1),
      φ ≫ (yoneda.map i ≫ j) =
        homOfStrongTrans (X := S.1.V.obj) (Y := M.obj) (S.1.v.vcomp π) →
      r.2.1 (op ⟨S.1, fun T g t => hsub (S.2 T g t)⟩) =
        (toSheafify (etaleTopology W.W.toStack.toSchPseudofunctor)
          (structurePresheaf W.W.toStack.toSchPseudofunctor ⋙
            forget₂ CommRingCat RingCat)).app (op S.1) (globalFunctionsMap φ s) := by
  intro S φ hφS
  -- The composite `j ∘ i` is a monomorphism of presheaves.
  have hi : (@IsOpenImmersion).presheaf (yoneda.map i) :=
    MorphismProperty.relative_map_iff.mpr inferInstance
  have hJU : (@IsOpenImmersion).presheaf (yoneda.map i ≫ j) :=
    MorphismProperty.comp_mem _ _ _ hi hj
  haveI : Mono (yoneda.map i ≫ j) := by
    apply MorphismProperty.presheaf_mono_of_le (P := @IsOpenImmersion) _ hJU
    intro B C f hf
    exact inferInstance
  -- Compatibility of a site morphism with the coarse map, after composing with `π`.
  have hnat : ∀ {Z A : AlgebraicSpaceEtaleObject W.W.toStack.toSchPseudofunctor}
      (f : Z ⟶ A),
      (EtaleSiteHom.φ f).hom ≫
          homOfStrongTrans (X := A.V.obj) (Y := M.obj) (A.v.vcomp π) =
        homOfStrongTrans (X := Z.V.obj) (Y := M.obj) (Z.v.vcomp π) := by
    intro Z A f
    ext T x
    exact (hom_eq M.obj ((π.app ⟨T⟩).toFunctor.map ((EtaleSiteHom.α f T x).hom))).symm
  -- On a common refinement, the two maps to `h_U` agree: cancelling the monomorphism
  -- `j ∘ i` reduces both composites to `π` composed with the refinement.
  have hEqMaps : ∀ {Z : AlgebraicSpaceEtaleObject W.W.toStack.toSchPseudofunctor}
      (e : Z ⟶ S.1) (k : Z ⟶ atlasOpenChart T0 p0 hEt0 D ι hι),
      (EtaleSiteHom.φ e).hom ≫ φ =
        (EtaleSiteHom.φ k).hom ≫ φ0 := by
    intro Z e k
    apply (cancel_mono (yoneda.map i ≫ j)).mp
    rw [Category.assoc, hφS, hnat e, Category.assoc, hφ0, hnat k]
  -- Every point of `S` lifts, after refinement, to the atlas chart: first lift to the
  -- full atlas chart by surjectivity, then factor through `D` by the pullback `hpb`.
  have hFactor : ∀ x : Points S.1.V.obj,
      ∃ (Z : AlgebraicSpaceEtaleObject W.W.toStack.toSchPseudofunctor)
        (e : Z ⟶ S.1) (k : Z ⟶ atlasOpenChart T0 p0 hEt0 D ι hι)
        (z : Points Z.V.obj),
        Points.map (EtaleSiteHom.φ e).hom z = x := by
    intro x
    obtain ⟨Z, e, g, z, hz⟩ := atlasOpenChart_site_point_lift
      (atlasOpenChart T0 p0 hEt0 T0 (𝟙 T0) (by infer_instance))
      (atlasOpenChart_full_surjective T0 p0 hEt0 hSurj0) S.1 x
    let c : atlasOpenChart T0 p0 hEt0 D ι hι ⟶
        atlasOpenChart T0 p0 hEt0 T0 (𝟙 T0) (by infer_instance) :=
      atlasOpenChartHom T0 p0 hEt0 ι (by rw [Category.comp_id])
    have eA0 : (atlasOpenChart T0 p0 hEt0 T0 (𝟙 T0) (by infer_instance)).V.obj =
        yoneda.obj T0 := by
      rw [atlasOpenChart_V T0 p0 hEt0 T0 (𝟙 T0) (by infer_instance)]
      exact AlgSpace.ofScheme_obj_obj T0
    let ℓT : Z.V.obj ⟶ yoneda.obj T0 := (EtaleSiteHom.φ g).hom ≫ eqToHom eA0
    have hℓT : ℓT ≫ homOfStrongTrans (p0.vcomp π) =
        homOfStrongTrans (X := Z.V.obj) (Y := M.obj) (Z.v.vcomp π) := by
      have h1 := atlasOpenChart_homOfStrongTrans_vcomp T0 p0 hEt0 T0 (𝟙 T0)
        (by infer_instance) π
      calc ℓT ≫ homOfStrongTrans (p0.vcomp π)
          = (EtaleSiteHom.φ g).hom ≫
              (eqToHom eA0 ≫ (yoneda.map (𝟙 T0) ≫ homOfStrongTrans (p0.vcomp π))) := by
            simp only [ℓT, yoneda.map_id, Category.id_comp, Category.assoc]
        _ = (EtaleSiteHom.φ g).hom ≫
              homOfStrongTrans (X :=
                (atlasOpenChart T0 p0 hEt0 T0 (𝟙 T0) (by infer_instance)).V.obj)
                (Y := M.obj)
                ((atlasOpenChart T0 p0 hEt0 T0 (𝟙 T0) (by infer_instance)).v.vcomp π) := by
            erw [h1]
        _ = homOfStrongTrans (X := Z.V.obj) (Y := M.obj) (Z.v.vcomp π) := hnat g
    have hcompat : ((EtaleSiteHom.φ e).hom ≫ φ) ≫ (yoneda.map i ≫ j) =
        ℓT ≫ homOfStrongTrans (p0.vcomp π) := by
      simp only [Category.assoc]
      rw [hφS, hnat e, hℓT]
    let ℓ : Z.V.obj ⟶ yoneda.obj D :=
      hpb.lift ((EtaleSiteHom.φ e).hom ≫ φ) ℓT hcompat
    have hℓι : ℓ ≫ yoneda.map ι = ℓT := hpb.lift_snd _ _ _
    let πalg : Z.V ⟶ (atlasOpenChart T0 p0 hEt0 D ι hι).V :=
      ObjectProperty.homMk ℓ ≫ eqToHom (atlasOpenChart_V T0 p0 hEt0 D ι hι).symm
    have hfactor : EtaleSiteHom.φ g = πalg ≫ EtaleSiteHom.φ c := by
      apply ObjectProperty.hom_ext
      simp [πalg, c, atlasOpenChartHom_φ T0 p0 hEt0 ι (by rw [Category.comp_id]),
        AlgSpace.ofScheme_map_hom]
      show (EtaleSiteHom.φ g).hom = ℓ ≫ yoneda.map ι ≫ eqToHom eA0.symm
      rw [← Category.assoc]
      erw [hℓι]
      simp [ℓT, eqToHom_trans]
    obtain ⟨k, _hk⟩ := atlasOpenChart_exists_hom_of_factors T0 p0 hEt0 Z πalg g c hfactor
    exact ⟨Z, e, k, z, hz⟩
  -- The sieve of arrows to `S.1` factoring through the atlas chart is covering.
  let R : Sieve S.1 :=
    { arrows := fun {Z} f => Nonempty (Z ⟶ atlasOpenChart T0 p0 hEt0 D ι hι)
      downward_closed := by
        intro Y Z f hf g
        obtain ⟨k⟩ := hf
        exact ⟨g ≫ k⟩ }
  have hRcover : R ∈ etaleTopology W.W.toStack.toSchPseudofunctor S.1 := by
    apply etaleTopology_sieve_mem_of_pointSurj
    · intro Z f hf
      exact etaleSiteHom_isEtale W.W.toStack hDM f
    · intro x
      obtain ⟨Z, e, k, z, hz⟩ := hFactor x
      exact ⟨Z, e, ⟨k⟩, z, hz⟩
  -- The sheafified structure presheaf, as a presheaf of types, is a sheaf.
  have hSheaf : Presheaf.IsSheaf (etaleTopology W.W.toStack.toSchPseudofunctor)
      (sheafify (etaleTopology W.W.toStack.toSchPseudofunctor)
        (structurePresheaf W.W.toStack.toSchPseudofunctor ⋙
          forget₂ CommRingCat RingCat) ⋙ forget RingCat.{u + 1}) := by
    have h1 : Presheaf.IsSheaf (etaleTopology W.W.toStack.toSchPseudofunctor)
        (sheafify (etaleTopology W.W.toStack.toSchPseudofunctor)
          (structurePresheaf W.W.toStack.toSchPseudofunctor ⋙
            forget₂ CommRingCat RingCat)) :=
      ((presheafToSheaf (etaleTopology W.W.toStack.toSchPseudofunctor)
        RingCat.{u + 1}).obj (structurePresheaf W.W.toStack.toSchPseudofunctor ⋙
          forget₂ CommRingCat RingCat)).property
    exact (Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget RingCat.{u + 1})).mp h1
  refine Stacks.CategoryTheory.Presheaf.eq_of_restrict_eq
    (T := sheafify (etaleTopology W.W.toStack.toSchPseudofunctor)
      (structurePresheaf W.W.toStack.toSchPseudofunctor ⋙
        forget₂ CommRingCat RingCat) ⋙ forget RingCat.{u + 1})
    (etaleTopology W.W.toStack.toSchPseudofunctor) hSheaf hRcover ?_
  intro Z e he
  obtain ⟨k⟩ := he
  letI : Category (denseOpenEtaleSubcategory W.W.toStack r.1) :=
    ObjectProperty.FullSubcategory.category _
  have hr_e : (structureSheaf W.W.toStack.toSchPseudofunctor).obj.map e.op
        (r.2.1 (op ⟨S.1, fun T g t => hsub (S.2 T g t)⟩)) =
      r.2.1 (op ⟨Z, denseOpenEtale_mem_of_hom r.1.1 e
        (fun T g t => hsub (S.2 T g t))⟩) :=
    Functor.sections_property r.sectionData
      (Quiver.Hom.op ((ObjectProperty.homMk e) :
        (⟨Z, denseOpenEtale_mem_of_hom r.1.1 e
          (fun T g t => hsub (S.2 T g t))⟩ :
          denseOpenEtaleSubcategory W.W.toStack r.1) ⟶
        ⟨S.1, fun T g t => hsub (S.2 T g t)⟩))
  have hr_k : (structureSheaf W.W.toStack.toSchPseudofunctor).obj.map k.op
        (r.2.1 (op ⟨atlasOpenChart T0 p0 hEt0 D ι hι,
          fun T g t => hsub (hpts T g t)⟩)) =
      r.2.1 (op ⟨Z, denseOpenEtale_mem_of_hom r.1.1 e
        (fun T g t => hsub (S.2 T g t))⟩) :=
    Functor.sections_property r.sectionData
      (Quiver.Hom.op ((ObjectProperty.homMk k) :
        (⟨Z, denseOpenEtale_mem_of_hom r.1.1 e
          (fun T g t => hsub (S.2 T g t))⟩ :
          denseOpenEtaleSubcategory W.W.toStack r.1) ⟶
        ⟨atlasOpenChart T0 p0 hEt0 D ι hι, fun T g t => hsub (hpts T g t)⟩))
  change (structureSheaf W.W.toStack.toSchPseudofunctor).obj.map e.op
        (r.2.1 (op ⟨S.1, fun T g t => hsub (S.2 T g t)⟩)) =
      (structureSheaf W.W.toStack.toSchPseudofunctor).obj.map e.op
        ((toSheafify (etaleTopology W.W.toStack.toSchPseudofunctor)
          (structurePresheaf W.W.toStack.toSchPseudofunctor ⋙
            forget₂ CommRingCat RingCat)).app (op S.1) (globalFunctionsMap φ s))
  rw [hr_e, ← hr_k, hs]
  erw [← NatTrans.naturality_apply
    (toSheafify (etaleTopology W.W.toStack.toSchPseudofunctor)
      (structurePresheaf W.W.toStack.toSchPseudofunctor ⋙
        forget₂ CommRingCat RingCat)) k.op]
  erw [← NatTrans.naturality_apply
    (toSheafify (etaleTopology W.W.toStack.toSchPseudofunctor)
      (structurePresheaf W.W.toStack.toSchPseudofunctor ⋙
        forget₂ CommRingCat RingCat)) e.op]
  congr 1
  change globalFunctionsMap (EtaleSiteHom.φ k).hom (globalFunctionsMap φ0 s) =
    globalFunctionsMap (EtaleSiteHom.φ e).hom (globalFunctionsMap φ s)
  rw [globalFunctionsMap_comp_apply, globalFunctionsMap_comp_apply, hEqMaps e k]
end HodgeAtoms.Stack
