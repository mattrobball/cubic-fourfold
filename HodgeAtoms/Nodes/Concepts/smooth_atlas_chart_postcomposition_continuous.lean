module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.smooth_atlas_chart_postcomposition
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_topology
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.chart_over_lift
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.underlying_presheaf_overlap_pullback
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_precoverage_has_isos
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_precoverage_has_pullbacks
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_precoverage_stable_base_change
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_precoverage_stable_composition

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

local notation "Small" X:max => AlgebraicSpaceEtaleObject (StackInGroupoids.toSchPseudofunctor X)

/-- Postcomposition with a representable smooth morphism, from the small étale site of `X` to the
lisse-étale site of `Q`, is continuous: it sends sheaves to sheaves under restriction. -/
@[blueprint "smooth_atlas_chart_postcomposition_continuous"]
theorem smoothAtlasChartPostcomp_isContinuous {X Q : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom X Q)
    (h : ∀ U : Small X, IsRepresentableWith (HoldsViaSome @Smooth) (U.v.vcomp p)) :
    (smoothAtlasChartPostcomp p h).IsContinuous (etaleTopology X.toSchPseudofunctor)
      (chartEtaleTopology Q.toSchPseudofunctor @Smooth) := by
  have := etalePrecoverage_stableComposition X.toSchPseudofunctor
  have := etalePrecoverage_stableBaseChange X.toSchPseudofunctor
  have := etalePrecoverage_hasPullbacks X.toSchPseudofunctor
  have := etalePrecoverage_hasIsos X.toSchPseudofunctor
  let F := smoothAtlasChartPostcomp p h
  refine Functor.isContinuous_of_coverPreserving ⟨?_⟩ ⟨?_⟩
  · intro ℱ Z T x hx Y₁ Y₂ A f₁ f₂ g₁ g₂ hg₁ hg₂ e
    obtain ⟨P, p₁, p₂, hp, _, hpb⟩ :=
      underlyingPresheafOverlapPullback X.toSchPseudofunctor Y₁ Y₂ Z g₁ g₂
    have e' : (EtaleSiteHom.φ f₁).hom ≫ (EtaleSiteHom.φ g₁).hom =
        (EtaleSiteHom.φ f₂).hom ≫ (EtaleSiteHom.φ g₂).hom :=
      congrArg (fun k => (EtaleSiteHom.φ k).hom) e
    let b : A.V ⟶ P.V := ObjectProperty.homMk (hpb.lift _ _ e')
    obtain ⟨l, hl, hl₁⟩ := chart_overLift f₁ (F.map p₁) b
      (ObjectProperty.hom_ext _ (hpb.lift_fst _ _ e'))
    have hl₂ : l ≫ F.map p₂ = f₂ := by
      refine chartHom_eq_of_comp_eq (F.map g₂) ?_ ?_
      · refine ObjectProperty.hom_ext _ ?_
        change (EtaleSiteHom.φ l).hom ≫ (EtaleSiteHom.φ p₂).hom = (EtaleSiteHom.φ f₂).hom
        rw [hl]
        exact hpb.lift_snd _ _ e'
      · rw [Category.assoc, ← F.map_comp, ← hp, F.map_comp, ← Category.assoc, hl₁]
        exact e
    have hc : ℱ.obj.map (F.map p₁).op (x g₁ hg₁) = ℱ.obj.map (F.map p₂).op (x g₂ hg₂) :=
      hx p₁ p₂ hg₁ hg₂ hp
    rw [← hl₁, ← hl₂, op_comp, op_comp, ℱ.obj.map_comp, ℱ.obj.map_comp]
    exact congrArg (ℱ.obj.map l.op) hc
  · intro U S hS
    rw [etaleTopology, Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition] at hS
    obtain ⟨R, hR, hRS⟩ := hS
    refine GrothendieckTopology.superset_covering _ (S := Sieve.generate (R.map F)) ?_
      (Precoverage.generate_mem_toGrothendieck ⟨?_, fun x => ?_⟩)
    · rw [Sieve.generate_map_eq_functorPushforward]
      exact Sieve.functorPushforward_monotone F U ((Sieve.generate_le_iff _ _).2 hRS)
    · rintro _ _ ⟨ha⟩
      exact hR.1 _ ha
    · obtain ⟨Z, a, ha, y, hy⟩ := hR.2 x
      exact ⟨F.obj Z, F.map a, ⟨ha⟩, y, hy⟩

end HodgeAtoms.Stack
