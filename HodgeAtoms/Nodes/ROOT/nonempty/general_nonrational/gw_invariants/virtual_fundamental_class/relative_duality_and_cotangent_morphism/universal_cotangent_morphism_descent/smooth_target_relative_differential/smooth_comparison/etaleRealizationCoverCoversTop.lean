module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_object_site_public.schemeObjectSite
public import Mathlib.CategoryTheory.Sites.CoversTop.Basic
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_object_site
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_etale_comparison_public.schemeYoneda_morphism_isEtale_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_hom_is_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_private.helpers_0
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.child1_2
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_scheme_chart_dense_subsite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_sieve_mem_of_point_surj
import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
import Mathlib.AlgebraicGeometry.PullbackCarrier
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory.Limits

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- The objects over a chart `V` of an algebraic space which map to one of the chart objects
over the pieces of an open cover `𝒰` of `V.U` cover the slice site over `V`: pulling `𝒰` back
along any chart over `V` gives an étale cover by such objects. -/
@[blueprint "etale_realization_cover_covers_top"]
theorem etaleRealizationCover_coversTop
    (X : AlgSpace.{u})
    (V : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object))
    (𝒰 : V.U.OpenCover.{u})
    (W : 𝒰.I₀ → InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object))
    (a : ∀ i, W i ⟶ V)
    (hU : ∀ i, (W i).U = 𝒰.X i)
    (hpre : ∀ i, AlgSpace.ofScheme.preimage
      ((W i).chart.inv ≫ (a i).hom.φ ≫ V.chart.hom) = (hU i) ▸ (𝒰.f i)) :
    ((schemeObjectSite (ofAlgSpace X).toSchPseudofunctor).over V).CoversTop
      (fun (p : Σ (i : 𝒰.I₀) (Y : Over V), Y ⟶ Over.mk (a i)) => p.2.1) := by
  classical
  intro q
  rw [GrothendieckTopology.mem_over_iff]
  let S := (ofAlgSpace X).toSchPseudofunctor
  have hDM : IsDeligneMumford (ofAlgSpace X) := algebraicSpace_isDeligneMumford X
  let ρ : q.left.U ⟶ V.U :=
    AlgSpace.ofScheme.preimage (q.left.chart.inv ≫ q.hom.hom.φ ≫ V.chart.hom)
  let Pi (i : 𝒰.I₀) : Scheme.{u} := pullback ρ (𝒰.f i)
  let fst (i : 𝒰.I₀) : Pi i ⟶ q.left.U := pullback.fst ρ (𝒰.f i)
  have hfstE (i : 𝒰.I₀) : Etale (fst i) := by
    have : IsOpenImmersion (𝒰.f i) := inferInstance
    infer_instance
  have hiso : ∀ {A B : AlgSpace.{u}} (e : A ≅ B), IsEtaleSpaceHom e.hom := by
    intro A B e
    refine isEtaleSpaceHom_of_isPullback e.hom (fun T t => ?_)
    refine ⟨yoneda.obj T, IsAlgebraicSpace.yoneda_obj T, t ≫ e.inv.hom,
      yoneda.map (𝟙 T), ?_, ?_⟩
    · exact IsPullback.of_vert_isIso ⟨by simp [Category.assoc]⟩
    · exact (holdsViaSome_etale_iff_scheme_etale_component (𝟙 T)).2
        (inferInstance : Etale (𝟙 T))
  have htoX : IsRepresentableWith (HoldsViaSome @Etale) q.left.toX := by
    have h1 : IsRepresentableWith (HoldsViaSome @Etale)
        (HodgeAtoms.Stack.ofPresheafHom q.left.chart.inv.hom) :=
      (isEtaleSpaceHom_iff _).mp (hiso q.left.chart.symm)
    exact compositionRepresentableEtale _ _ h1 q.left.object.isEtale
  let objY (i : 𝒰.I₀) : AlgebraicSpaceEtaleObject S :=
    { V := AlgSpace.ofScheme.obj (Pi i)
      v := (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (fst i))).vcomp q.left.toX
      isEtale := compositionRepresentableEtale _ _
        ((isEtaleSpaceHom_iff _).mp
          ((schemeYoneda_morphism_isEtale_iff q.left.U (Pi i) (fst i)).1 (hfstE i)))
        htoX }
  let Yi (i : 𝒰.I₀) :
      InducedCategory (AlgebraicSpaceEtaleObject S)
        (fun A : SchemeChartEtaleObjectData S => A.object) :=
    { object := objY i, U := Pi i, chart := Iso.refl _ }
  let φQ (i : 𝒰.I₀) : (objY i).V ⟶ q.left.object.V :=
    AlgSpace.ofScheme.map (fst i) ≫ q.left.chart.inv
  let toQhom (i : 𝒰.I₀) : objY i ⟶ q.left.object :=
    EtaleSiteHom.ofComponents (φQ i) (fun _ _ => Iso.refl _)
      (by intros; exact Subsingleton.elim _ _)
  let toQ (i : 𝒰.I₀) : Yi i ⟶ q.left := InducedCategory.homMk (toQhom i)
  have hcast {A B C : Scheme.{u}} (h : A = B) (f : B ⟶ C) :
      (h ▸ f) = eqToHom h ≫ f := by
    cases h
    simp
  let sW (i : 𝒰.I₀) : Pi i ⟶ (W i).U :=
    pullback.snd ρ (𝒰.f i) ≫ eqToHom (hU i).symm
  let φW (i : 𝒰.I₀) : (objY i).V ⟶ (W i).object.V :=
    AlgSpace.ofScheme.map (sW i) ≫ (W i).chart.inv
  have hφeq (i : 𝒰.I₀) : φW i ≫ (a i).hom.φ = φQ i ≫ q.hom.hom.φ := by
    refine (cancel_mono V.chart.hom).mp ?_
    calc
      (φW i ≫ (a i).hom.φ) ≫ V.chart.hom
          = AlgSpace.ofScheme.map (sW i) ≫
              ((W i).chart.inv ≫ (a i).hom.φ ≫ V.chart.hom) := by
            simp [φW, Category.assoc]
      _ = AlgSpace.ofScheme.map (sW i) ≫
            AlgSpace.ofScheme.map ((hU i) ▸ (𝒰.f i)) := by
          rw [← AlgSpace.ofScheme.map_preimage
            ((W i).chart.inv ≫ (a i).hom.φ ≫ V.chart.hom), hpre i]
      _ = AlgSpace.ofScheme.map (sW i ≫ ((hU i) ▸ (𝒰.f i))) := by
        rw [← Functor.map_comp]
      _ = AlgSpace.ofScheme.map (pullback.snd ρ (𝒰.f i) ≫ 𝒰.f i) := by
        congr 1
        simp [sW, hcast (hU i) (𝒰.f i)]
      _ = AlgSpace.ofScheme.map (fst i ≫ ρ) := by
        rw [← pullback.condition]
      _ = AlgSpace.ofScheme.map (fst i) ≫ AlgSpace.ofScheme.map ρ := by
        rw [Functor.map_comp]
      _ = AlgSpace.ofScheme.map (fst i) ≫
            (q.left.chart.inv ≫ q.hom.hom.φ ≫ V.chart.hom) := by
        rw [AlgSpace.ofScheme.map_preimage]
      _ = (φQ i ≫ q.hom.hom.φ) ≫ V.chart.hom := by
        simp [φQ, Category.assoc]
  have hpresheaf {A B : AlgebraicSpaceEtaleObject S} (f : A ⟶ B) :
      f.φ.hom ≫ homOfStrongTrans B.v = homOfStrongTrans A.v := by
    ext c x
    exact (Pseudofunctor.ofPresheaf.eq_of_hom (f.α c x).hom).symm
  have hsec (i : 𝒰.I₀) :
      homOfStrongTrans (objY i).v =
        (φW i).hom ≫ homOfStrongTrans (W i).object.v := by
    have hq : homOfStrongTrans (objY i).v =
        (φQ i).hom ≫ homOfStrongTrans q.left.object.v :=
      (hpresheaf (toQhom i)).symm
    have hq2 : homOfStrongTrans q.left.object.v =
        q.hom.hom.φ.hom ≫ homOfStrongTrans V.object.v :=
      (hpresheaf q.hom.hom).symm
    have ha : homOfStrongTrans (W i).object.v =
        (a i).hom.φ.hom ≫ homOfStrongTrans V.object.v :=
      (hpresheaf (a i).hom).symm
    have hhom : (φQ i).hom ≫ q.hom.hom.φ.hom =
        (φW i).hom ≫ (a i).hom.φ.hom := by
      have h := congrArg (fun f => f.hom) (hφeq i).symm
      simpa [ObjectProperty.FullSubcategory.comp_hom] using h
    rw [hq, hq2, ha]
    simp only [← Category.assoc]
    rw [hhom]
  let toWhom (i : 𝒰.I₀) : objY i ⟶ (W i).object :=
    EtaleSiteHom.ofComponents (φW i)
      (fun T x => eqToIso <| (Pseudofunctor.ofPresheaf.objEquiv T).injective <| by
        have happ : (homOfStrongTrans (objY i).v).app T x =
            (homOfStrongTrans (W i).object.v).app T ((φW i).hom.app T x) := by
          simpa [NatTrans.comp_app, CategoryTheory.comp_apply] using
            congrArg (fun η => η.app T x) (hsec i)
        exact happ)
      (by intros; exact Subsingleton.elim _ _)
  let toW (i : 𝒰.I₀) : Yi i ⟶ W i := InducedCategory.homMk (toWhom i)
  have hExt {A B : AlgebraicSpaceEtaleObject S} {f g : A ⟶ B}
      (hφ : f.φ = g.φ) : f = g := by
    refine EtaleSiteHom.ext_α hφ (fun T x => ?_)
    cases f with | mk φ₁ iso₁ =>
    cases g with | mk φ₂ iso₂ =>
    dsimp at hφ
    subst hφ
    exact heq_of_eq (Subsingleton.elim _ _)
  have hw (i : 𝒰.I₀) : toW i ≫ a i = toQ i ≫ q.hom := by
    apply InducedCategory.hom_ext
    apply hExt
    show (toWhom i ≫ (a i).hom).φ = (toQhom i ≫ q.hom.hom).φ
    exact hφeq i
  let Yover (i : 𝒰.I₀) : Over V := Over.mk (toQ i ≫ q.hom)
  let m (i : 𝒰.I₀) : Yover i ⟶ Over.mk (a i) :=
    Over.homMk (toW i) (by exact hw i)
  have hArrows :
      Sieve.ofArrows (fun i => Yi i) (fun i => toQ i) ∈
        schemeObjectSite S q.left := by
    refine (schemeChartsDense X).functorPushforward_mem_iff.mp ?_
    rw [Sieve.functorPushforward_ofArrows]
    refine etaleTopology_sieve_mem_of_pointSurj
      (fun W f _ => etaleSiteHom_isEtale (ofAlgSpace X) hDM f) ?_
    intro x
    have schemePoint_surj (T : Scheme.{u}) (p : Points (yoneda.obj T)) :
        ∃ z : T, schemePoint T z = p := by
      refine Points.ind (fun fp => ?_) p
      obtain ⟨K, hK, ⟨e⟩⟩ := fp.isSpecOfField
      let _ := hK.toField
      let e : fp.S ≅ Spec (CommRingCat.of K) := e
      let s0 : fp.S := e.inv default
      let φ : fp.S ⟶ T := fp.x
      refine ⟨φ s0, Points.sound ⟨Spec (fp.S.residueField s0),
        ⟨fp.S.residueField s0, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        Spec.map (φ.residueFieldMap s0), fp.S.fromSpecResidueField s0, ?_⟩⟩
      exact Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField φ s0
    let xU : Points (yoneda.obj q.left.U) := Points.map q.left.chart.hom.hom x
    obtain ⟨z, hz⟩ := schemePoint_surj q.left.U xU
    obtain ⟨i, u, hu⟩ := Scheme.Cover.exists_eq 𝒰 (ρ z)
    obtain ⟨y0, hy0, _⟩ :=
      Scheme.Pullback.exists_preimage_pullback (f := ρ) (g := 𝒰.f i) z u hu.symm
    refine ⟨objY i, toQhom i, Sieve.ofArrows_mk _ _ i, schemePoint (Pi i) y0, ?_⟩
    calc Points.map (φQ i).hom (schemePoint (Pi i) y0)
        = Points.map q.left.chart.inv.hom
            (Points.map (yoneda.map (fst i)) (schemePoint (Pi i) y0)) :=
          pointsMap_comp (yoneda.map (fst i)) q.left.chart.inv.hom _
      _ = Points.map q.left.chart.inv.hom (schemePoint q.left.U ((fst i) y0)) :=
          congrArg _ (schemePoint_map (fst i) y0)
      _ = Points.map q.left.chart.inv.hom (schemePoint q.left.U z) := by
          rw [hy0]
      _ = Points.map q.left.chart.inv.hom xU := by
          rw [hz]
      _ = Points.map q.left.chart.inv.hom (Points.map q.left.chart.hom.hom x) := rfl
      _ = Points.map (q.left.chart.hom.hom ≫ q.left.chart.inv.hom) x :=
          (pointsMap_comp q.left.chart.hom.hom q.left.chart.inv.hom x).symm
      _ = Points.map (𝟙 (q.left.object.V.obj)) x := by
          congr 1
          simp
      _ = x := pointsMap_id _ _
  refine GrothendieckTopology.superset_covering _ ?_ hArrows
  intro Z f hf
  rw [Sieve.overEquiv_iff]
  rw [Sieve.mem_ofArrows_iff] at hf
  obtain ⟨i, b, rfl⟩ := hf
  rw [Sieve.mem_ofObjects_iff]
  exact ⟨⟨i, Yover i, m i⟩, ⟨Over.homMk (U := Over.mk ((b ≫ toQ i) ≫ q.hom))
    (V := Yover i) b (by exact (Category.assoc b (toQ i) q.hom).symm)⟩⟩

end HodgeAtoms.Stack
