module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_site_pullback_underlying_presheaf_comparison
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_precoverage_stable_base_change.points_lift_of_presheaf_isPullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_topology
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- Points on the target of a covering presieve lift through its base change. -/
@[blueprint "etale_precoverage_stable_base_change.points_part"]
theorem etalePrecoverage_stableBaseChange_pointsPart
    (X : SchPseudofunctor.{u}) {ι : Type (u + 1)}
    {S : AlgebraicSpaceEtaleObject X} {Ys : ι → AlgebraicSpaceEtaleObject X}
    (f : ∀ i, Ys i ⟶ S)
    (hR : Presieve.ofArrows Ys f ∈ (etalePrecoverage X).coverings S)
    {Y : AlgebraicSpaceEtaleObject X} (g : Y ⟶ S)
    {P : ι → AlgebraicSpaceEtaleObject X} (p₁ : ∀ i, P i ⟶ Y)
    (p₂ : ∀ i, P i ⟶ Ys i)
    (hpb : ∀ i, IsPullback (p₁ i) (p₂ i) g (f i)) :
    ∀ x : Points Y.V.obj, ∃ (W : AlgebraicSpaceEtaleObject X) (q : W ⟶ Y),
      Presieve.ofArrows P p₁ q ∧ ∃ y : Points W.V.obj, Points.map q.φ.hom y = x := by
  have hcov : Presieve.ofArrows P p₁ ∈ (etalePrecoverage X).coverings Y := by
    have hset := hR
    dsimp only [etalePrecoverage, chartEtalePrecoverage] at hset
    refine ⟨?_, ?_⟩
    · intro W q hq
      rcases hq with ⟨i⟩
      have hP : IsPullback (p₁ i).φ.hom (p₂ i).φ.hom (EtaleSiteHom.φ g).hom
          (EtaleSiteHom.φ (f i)).hom :=
        etaleSitePullbackUnderlyingPresheafComparison X _ (Ys i) S g (f i) (P i)
          (p₁ i) (p₂ i) (hpb i).w (hpb i).isLimit
      exact isEtaleSpaceHom_of_isPullback_fst (p₁ i).φ (p₂ i).φ (EtaleSiteHom.φ g)
        (EtaleSiteHom.φ (f i)) hP (hset.1 (f i) (Presieve.ofArrows.mk i))
    · intro x₀
      obtain ⟨Uc, fc, hfc, y, hy⟩ := hset.2 (Points.map (EtaleSiteHom.φ g).hom x₀)
      rcases hfc with ⟨i⟩
      have hP : IsPullback (p₁ i).φ.hom (p₂ i).φ.hom (EtaleSiteHom.φ g).hom
          (EtaleSiteHom.φ (f i)).hom :=
        etaleSitePullbackUnderlyingPresheafComparison X _ (Ys i) S g (f i) (P i)
          (p₁ i) (p₂ i) (hpb i).w (hpb i).isLimit
      obtain ⟨z, hz⟩ := points_lift_of_presheaf_isPullback hP x₀ y hy.symm
      exact ⟨P i, p₁ i, Presieve.ofArrows.mk i, z, hz⟩
  intro x
  have h := hcov
  dsimp only [etalePrecoverage, chartEtalePrecoverage] at h
  exact h.2 x

end HodgeAtoms.Stack
