module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.simplicial_lisse_module_extension
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_topology
import HodgeAtoms.Nodes.Concepts.simplicial_lisse_module_extension.covering_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.composition_representable_etale_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_site_public.precoverage.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_site_public.topology.api
import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.chart_over_lift
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.chart_pullback
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1
import Mathlib.CategoryTheory.Sites.Continuous

/-!
# Functors from the total smooth-chart site to the charts of a stack

A functor from the total site of smooth charts of a diagram of algebraic spaces to the smooth
charts of a stack which keeps the algebraic spaces and their maps is continuous and cocontinuous
for the étale coverings.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u v w

/-- Smooth charts of a stack remain smooth after precomposition with an étale map. -/
theorem smoothChart_precomp_etale {X : SchPseudofunctor.{u}} {V' V : AlgSpace.{u}} (φ : V' ⟶ V)
    (v : (ofAlgSpace V).toSchPseudofunctor.StrongTrans X) (hφ : IsEtaleSpaceHom φ)
    (hv : IsRepresentableWith (HoldsViaSome @Smooth) v) :
    IsRepresentableWith (HoldsViaSome @Smooth)
      (Pseudofunctor.StrongTrans.vcomp (CategoryTheory.Pseudofunctor.ofPresheafMap φ.hom) v) :=
  compositionRepresentableEtaleSmooth _ v ((isEtaleSpaceHom_iff φ).1 hφ) hv

/-- A lift of points to a fibre product of algebraic spaces. -/
private theorem exists_point_of_isPullback {P W U V : AlgSpace.{u}} {p₁ : P ⟶ W} {p₂ : P ⟶ U}
    {f : W ⟶ V} {r : U ⟶ V} (h : IsPullback p₁.hom p₂.hom f.hom r.hom) (x : Points W.obj)
    (y : Points U.obj) (hxy : Points.map f.hom x = Points.map r.hom y) :
    ∃ z : Points P.obj, Points.map p₁.hom z = x := by
  obtain ⟨Q, a, ha⟩ := P.property.exists_etaleAtlas
  obtain ⟨z, hz⟩ := exists_points_lift_of_isPullback h ha x y hxy
  exact ⟨Points.map a z, (pointsMap_comp _ _ _).symm.trans hz⟩

open SimplicialSpaceEtaleSite

section general

variable {P' : MorphismProperty AlgSpace.{u}}
  (hP' : ∀ {A B E : AlgSpace.{u}} (a : A ⟶ B) (b : B ⟶ E), IsEtaleSpaceHom a → P' b → P' (a ≫ b))
  {C : Type v} [Category.{w} C] {D : Cᵒᵖ ⥤ AlgSpace.{u}} {X : SchPseudofunctor.{u}}
  (F : SimplicialSpaceEtaleSite D P' ⥤ AlgebraicSpaceEtaleObject X @Smooth)
  (e : ∀ U, U.obj.left ≅ (F.obj U).V)
  (he : ∀ ⦃U V : SimplicialSpaceEtaleSite D P'⦄ (r : U ⟶ V),
    r.hom.left ≫ (e V).hom = (e U).hom ≫ EtaleSiteHom.φ (F.map r))

include hP' he

/-- A functor from the total chart site to the smooth charts of a stack which keeps the
algebraic spaces and their maps is continuous for the étale coverings. -/
theorem isContinuous_of_space_iso_of_precomp :
    F.IsContinuous (topology D P') (chartEtaleTopology X @Smooth) := by
  have hS : ∀ {A B E : AlgSpace.{u}} (a : A ⟶ B) (b : B ⟶ E),
      IsEtaleSpaceHom a → P' b → P' (a ≫ b) :=
    fun a b ha hb => hP' a b ha hb
  have := precoverage_isStableUnderBaseChange (X := D) (P := P') hS
  have := precoverage_hasPullbacks (X := D) (P := P') hS
  have := chartEtalePrecoverage_isStableUnderBaseChange (X := X) (P := @Smooth)
    smoothChart_precomp_etale
  have := chartEtalePrecoverage_hasPullbacks (X := X) (P := @Smooth) smoothChart_precomp_etale
  let i (U : SimplicialSpaceEtaleSite D P') : U.obj.left.obj ≅ (F.obj U).V.obj :=
    (ObjectProperty.ι _).mapIso (e U)
  have hi {U V : SimplicialSpaceEtaleSite D P'} (r : U ⟶ V) :
      r.hom.left.hom ≫ (i V).hom = (i U).hom ≫ (EtaleSiteHom.φ (F.map r)).hom :=
    congrArg (fun k => k.hom) (he r)
  have : (precoverage D P').PullbacksPreservedBy F := by
    refine ⟨fun U R hR => ⟨fun W S f g hf hg => ?_⟩⟩
    have hR' := ((precoverage_mem_iff D P' _ _).1 hR).1
    obtain ⟨Z, p, q, hw, hq, hl⟩ := exists_isPullback_left hS f g (hR' f hf).1 (hR' f hf).2
    have h := isPullback_of_left hw hq (hR' f hf).1 hl
    have h' : IsPullback (F.map p) (F.map q) (F.map f) (F.map g) :=
      chart_isPullback_of_space (by rw [← F.map_comp, hw, F.map_comp])
        (hl.of_iso (i Z) (i W) (i S) (i U) (hi p) (hi q) (hi f) (hi g))
    exact preservesLimit_of_preserves_limit_cone h.isLimit
      ((isLimitMapConePullbackConeEquiv F h.w).symm h'.isLimit)
  rw [topology_eq D P', chartEtaleTopology]
  refine Functor.isContinuous_toGrothendieck_of_pullbacksPreservedBy _ _ _ (fun U R hR => ?_)
  obtain ⟨h₁, h₂⟩ := (precoverage_mem_iff D P' _ _).1 hR
  refine ⟨?_, fun x => ?_⟩
  · rintro _ _ ⟨hu⟩
    rename_i V f
    have hsq : IsPullback (EtaleSiteHom.φ (F.map f)).hom (i V).inv (i U).inv f.hom.left.hom :=
      IsPullback.of_vert_isIso ⟨by rw [Iso.comp_inv_eq, Category.assoc, hi, Iso.inv_hom_id_assoc]⟩
    exact isEtaleSpaceHom_of_isPullback_fst (EtaleSiteHom.φ (F.map f)) (e V).inv (e U).inv
      f.hom.left hsq (h₁ _ hu).2
  · obtain ⟨V, f, hf, y, hy⟩ := h₂ (Points.map (i U).inv x)
    refine ⟨_, _, Presieve.map.of hf, Points.map (i V).hom y, ?_⟩
    have hy' : Points.map f.hom.left.hom y = Points.map (i U).inv x := hy
    calc Points.map (EtaleSiteHom.φ (F.map f)).hom (Points.map (i V).hom y)
        = Points.map ((i V).hom ≫ (EtaleSiteHom.φ (F.map f)).hom) y := (pointsMap_comp _ _ _).symm
      _ = Points.map (f.hom.left.hom ≫ (i U).hom) y :=
          congrArg (fun k => Points.map k y) (hi f).symm
      _ = Points.map (i U).hom (Points.map f.hom.left.hom y) := pointsMap_comp _ _ _
      _ = Points.map (i U).hom (Points.map (i U).inv x) := congrArg _ hy'
      _ = Points.map ((i U).inv ≫ (i U).hom) x := (pointsMap_comp _ _ _).symm
      _ = x := (congrArg (fun k => Points.map k x) (i U).inv_hom_id).trans (pointsMap_id _ _)

/-- A covering sieve of any smooth chart of the stack pulls back, along a morphism from the image
of a chart of the diagram, to a covering sieve of that chart. -/
private theorem pullback_mem_of_space_iso {W : AlgebraicSpaceEtaleObject X @Smooth} {S : Sieve W}
    (hS : S ∈ chartEtaleTopology X @Smooth W) :
    ∀ (U : SimplicialSpaceEtaleSite D P') (f : F.obj U ⟶ W),
      (S.pullback f).functorPullback F ∈ topology D P' U := by
  rw [chartEtaleTopology, Precoverage.mem_toGrothendieck_iff] at hS
  induction hS with
  | of W R hR =>
    intro U f
    let R₀ : Presieve U := fun Z a => (IsIso a.hom.right ∧ IsEtaleSpaceHom a.hom.left) ∧
      ∃ (W' : AlgebraicSpaceEtaleObject X @Smooth) (k : F.obj Z ⟶ W') (g : W' ⟶ W),
        R g ∧ k ≫ g = F.map a ≫ f
    rw [topology_eq D P']
    refine GrothendieckTopology.superset_covering _ (S := Sieve.generate R₀) ?_
      (Precoverage.generate_mem_toGrothendieck
        ((precoverage_mem_iff D P' _ _).2 ⟨fun Z a ha => ha.1, fun x => ?_⟩))
    · rw [Sieve.generate_le_iff]
      rintro Z a ⟨_, W', k, g, hg, hk⟩
      exact ⟨W', k, g, hg, hk⟩
    · let fφ : U.obj.left ⟶ W.V := (e U).hom ≫ EtaleSiteHom.φ f
      obtain ⟨W', g, hg, y, hy⟩ := hR.2 (Points.map fφ.hom x)
      let P : AlgSpace.{u} := ⟨pullback fφ.hom (EtaleSiteHom.φ g).hom,
        isAlgebraicSpace_pullback _ _ U.obj.left.property W'.V.property W.V.property⟩
      let q₁ : P ⟶ U.obj.left := ObjectProperty.homMk (pullback.fst _ _)
      let q₂ : P ⟶ W'.V := ObjectProperty.homMk (pullback.snd _ _)
      have hpb : IsPullback q₁.hom q₂.hom fφ.hom (EtaleSiteHom.φ g).hom :=
        IsPullback.of_hasPullback _ _
      have hq₁ : IsEtaleSpaceHom q₁ :=
        isEtaleSpaceHom_of_isPullback_fst q₁ q₂ fφ (EtaleSiteHom.φ g) hpb (hR.1 g hg)
      obtain ⟨z, hz⟩ := exists_point_of_isPullback hpb x y hy.symm
      let Z : SimplicialSpaceEtaleSite D P' :=
        ⟨⟨P, U.obj.right, q₁ ≫ U.obj.hom⟩, hP' q₁ _ hq₁ U.property⟩
      let a : Z ⟶ U := ObjectProperty.homMk
        { left := q₁
          right := 𝟙 _
          w := by
            change q₁ ≫ U.obj.hom = (q₁ ≫ U.obj.hom) ≫ D.map (𝟙 _)
            rw [D.map_id, Category.comp_id] }
      have hsp : q₁ ≫ (e U).hom ≫ EtaleSiteHom.φ f = q₂ ≫ EtaleSiteHom.φ g :=
        ObjectProperty.hom_ext _ hpb.w
      have hk₀ : ((e Z).inv ≫ q₂) ≫ EtaleSiteHom.φ g = EtaleSiteHom.φ (F.map a ≫ f) := by
        rw [Category.assoc, ← hsp, Iso.inv_comp_eq]
        change q₁ ≫ (e U).hom ≫ EtaleSiteHom.φ f =
          (e Z).hom ≫ EtaleSiteHom.φ (F.map a) ≫ EtaleSiteHom.φ f
        rw [← Category.assoc, ← Category.assoc]
        exact congrArg (· ≫ EtaleSiteHom.φ f) (he a)
      obtain ⟨k, _, hk⟩ := chart_overLift (F.map a ≫ f) g ((e Z).inv ≫ q₂) hk₀
      exact ⟨Z, a, ⟨⟨inferInstanceAs (IsIso (𝟙 U.obj.right)), hq₁⟩, W', k, g, hg, hk⟩, z, hz⟩
  | top W =>
    intro U f
    rw [Sieve.pullback_top]
    exact GrothendieckTopology.top_mem _ _
  | pullback W S _ Y g ih =>
    intro U f
    rw [← Sieve.pullback_comp]
    exact ih U (f ≫ g)
  | transitive W S R _ _ ih₁ ih₂ =>
    intro U f
    refine GrothendieckTopology.transitive _ (ih₁ U f) _ fun Z a ha => ?_
    have h₂ := ih₂ ha Z (𝟙 _)
    rw [Sieve.pullback_id, Sieve.pullback_comp] at h₂
    refine GrothendieckTopology.superset_covering _ ?_ h₂
    intro Z' b hb
    change R (F.map (b ≫ a) ≫ f)
    rw [Functor.map_comp]
    exact hb

/-- A functor from the total chart site to the smooth charts of a stack which keeps the
algebraic spaces and their maps is cocontinuous for the étale coverings. -/
theorem isCocontinuous_of_space_iso_of_precomp :
    F.IsCocontinuous (topology D P') (chartEtaleTopology X @Smooth) where
  cover_lift {U S} hS := by
    simpa only [Sieve.pullback_id] using pullback_mem_of_space_iso hP' F e he hS U (𝟙 _)

end general

section legacy

variable {C : Type v} [Category.{w} C] {D : Cᵒᵖ ⥤ AlgSpace.{u}} {X : SchPseudofunctor.{u}}
  (F : SimplicialSpaceEtaleSite D smoothSpaceHom ⥤ AlgebraicSpaceEtaleObject X @Smooth)
  (e : ∀ U, U.obj.left ≅ (F.obj U).V)
  (he : ∀ ⦃U V : SimplicialSpaceEtaleSite D smoothSpaceHom⦄ (r : U ⟶ V),
    r.hom.left ≫ (e V).hom = (e U).hom ≫ EtaleSiteHom.φ (F.map r))

include he

/-- A functor from the total smooth-chart site to the smooth charts of a stack which keeps the
algebraic spaces and their maps is continuous for the étale coverings. -/
theorem isContinuous_of_space_iso :
    F.IsContinuous (topology D smoothSpaceHom) (chartEtaleTopology X @Smooth) :=
  isContinuous_of_space_iso_of_precomp smoothSpaceHom_precomp_etale F e he

/-- A functor from the total smooth-chart site to the smooth charts of a stack which keeps the
algebraic spaces and their maps is cocontinuous for the étale coverings. -/
theorem isCocontinuous_of_space_iso :
    F.IsCocontinuous (topology D smoothSpaceHom) (chartEtaleTopology X @Smooth) :=
  isCocontinuous_of_space_iso_of_precomp smoothSpaceHom_precomp_etale F e he

end legacy

end HodgeAtoms.Stack
