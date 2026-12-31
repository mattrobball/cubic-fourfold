module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.smooth_atlas_chart_postcomposition
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_topology
import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.chart_over_lift
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_precoverage_stable_base_change.points_lift_of_presheaf_isPullback
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

local notation "Small" X:max => AlgebraicSpaceEtaleObject (StackInGroupoids.toSchPseudofunctor X)

/-- An étale morphism of algebraic spaces into the space of an étale chart `U` of `X` is the space
map of a morphism of étale charts of `X` into `U`. -/
private theorem exists_chartHom_of_isEtaleSpaceHom {X : SchPseudofunctor.{u}}
    (U : AlgebraicSpaceEtaleObject X) {V' : AlgSpace.{u}} (φ : V' ⟶ U.V)
    (hφ : IsEtaleSpaceHom φ) :
    ∃ (v : (ofAlgSpace V').toSchPseudofunctor.StrongTrans X)
      (hv : IsRepresentableWith (HoldsViaSome @Etale) v)
      (a : (⟨V', v, hv⟩ : AlgebraicSpaceEtaleObject X) ⟶ U), EtaleSiteHom.φ a = φ := by
  let v : (ofAlgSpace V').toSchPseudofunctor.StrongTrans X :=
    Pseudofunctor.StrongTrans.vcomp (CategoryTheory.Pseudofunctor.ofPresheafMap φ.hom) U.v
  have hv : IsRepresentableWith (HoldsViaSome @Etale) v :=
    compositionRepresentableEtale _ U.v ((isEtaleSpaceHom_iff φ).1 hφ) U.isEtale
  let Z : AlgebraicSpaceEtaleObject X := ⟨V', v, hv⟩
  exact ⟨v, hv, EtaleSiteHom.mk (U := Z) (V := U) φ
    (Iso.refl (C := (ofAlgSpace V').toSchPseudofunctor ⟶ X) v), rfl⟩

/-- A covering sieve of any smooth chart of `Q` pulls back, along a morphism from the image of an
étale chart `U` of `X`, to a covering sieve of `U`. -/
private theorem smoothAtlasChartPostcomp_pullback_mem {X Q : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom X Q)
    (h : ∀ U : Small X, IsRepresentableWith (HoldsViaSome @Smooth) (U.v.vcomp p))
    {W : AlgebraicSpaceEtaleObject Q.toSchPseudofunctor @Smooth} {S : Sieve W}
    (hS : S ∈ chartEtaleTopology Q.toSchPseudofunctor @Smooth W) :
    ∀ (U : Small X) (f : (smoothAtlasChartPostcomp p h).obj U ⟶ W),
      (S.pullback f).functorPullback (smoothAtlasChartPostcomp p h) ∈
        etaleTopology X.toSchPseudofunctor U := by
  rw [chartEtaleTopology, Precoverage.mem_toGrothendieck_iff] at hS
  induction hS with
  | of W R hR =>
    intro U f
    let F := smoothAtlasChartPostcomp p h
    let R₀ : Presieve U := fun Z a => IsEtaleSpaceHom (EtaleSiteHom.φ a) ∧
      ∃ (W' : AlgebraicSpaceEtaleObject Q.toSchPseudofunctor @Smooth) (k : F.obj Z ⟶ W')
        (g : W' ⟶ W), R g ∧ k ≫ g = F.map a ≫ f
    refine GrothendieckTopology.superset_covering _ (S := Sieve.generate R₀) ?_
      (Precoverage.generate_mem_toGrothendieck ⟨fun Z a ha => ha.1, fun x => ?_⟩)
    · rw [Sieve.generate_le_iff]
      rintro Z a ⟨_, W', k, g, hg, hk⟩
      exact ⟨W', k, g, hg, hk⟩
    · let fφ : U.V ⟶ W.V := EtaleSiteHom.φ (U := F.obj U) f
      obtain ⟨W', g, hg, y, hy⟩ := hR.2 (Points.map fφ.hom x)
      let P : AlgSpace.{u} := ⟨pullback fφ.hom (EtaleSiteHom.φ g).hom,
        isAlgebraicSpace_pullback _ _ U.V.property W'.V.property W.V.property⟩
      let q₁ : P ⟶ U.V := ObjectProperty.homMk (pullback.fst _ _)
      let q₂ : P ⟶ W'.V := ObjectProperty.homMk (pullback.snd _ _)
      have hpb : IsPullback q₁.hom q₂.hom fφ.hom (EtaleSiteHom.φ g).hom :=
        IsPullback.of_hasPullback _ _
      have hq₁ : IsEtaleSpaceHom q₁ :=
        isEtaleSpaceHom_of_isPullback_fst q₁ q₂ fφ (EtaleSiteHom.φ g) hpb
          (hR.1 g hg)
      obtain ⟨z, hz⟩ := points_lift_of_presheaf_isPullback hpb x y hy.symm
      obtain ⟨v, hv, a, ha⟩ := exists_chartHom_of_isEtaleSpaceHom U q₁ hq₁
      obtain ⟨k, _, hk⟩ := chart_overLift (F.map a ≫ f) g q₂ (by
        refine ObjectProperty.hom_ext _ ?_
        change q₂.hom ≫ (EtaleSiteHom.φ g).hom =
          (EtaleSiteHom.φ a).hom ≫ fφ.hom
        rw [ha]
        exact hpb.w.symm)
      refine ⟨⟨P, v, hv⟩, a, ⟨?_, W', k, g, hg, hk⟩, z, ?_⟩
      · rw [ha]
        exact hq₁
      · rw [ha]
        exact hz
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
    change R ((smoothAtlasChartPostcomp p h).map (b ≫ a) ≫ f)
    rw [Functor.map_comp]
    exact hb

/-- Postcomposition with a representable smooth morphism, from the small étale site of `X` to the
lisse-étale site of `Q`, is cocontinuous: every covering sieve of the image of a chart pulls back
to a covering sieve of the chart. -/
@[blueprint "smooth_atlas_chart_postcomposition_cocontinuous"]
theorem smoothAtlasChartPostcomp_isCocontinuous {X Q : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom X Q)
    (h : ∀ U : Small X, IsRepresentableWith (HoldsViaSome @Smooth) (U.v.vcomp p)) :
    (smoothAtlasChartPostcomp p h).IsCocontinuous (etaleTopology X.toSchPseudofunctor)
      (chartEtaleTopology Q.toSchPseudofunctor @Smooth) where
  cover_lift {U S} hS := by
    simpa only [Sieve.pullback_id] using smoothAtlasChartPostcomp_pullback_mem p h hS U (𝟙 _)

end HodgeAtoms.Stack
