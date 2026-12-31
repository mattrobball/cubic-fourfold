module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_site_pullback_underlying_presheaf_comparison
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_topology
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- Under a pullback square, the arrows in the base changed étale covering presieve remain
étale. -/
@[blueprint "etale_precoverage_stable_base_change.etale_part"]
theorem etalePrecoverage_stableBaseChange_etalePart
    (X : SchPseudofunctor.{u}) {ι : Type (u + 1)}
    {S : AlgebraicSpaceEtaleObject X} {Ys : ι → AlgebraicSpaceEtaleObject X}
    (f : ∀ i, Ys i ⟶ S)
    (hR : Presieve.ofArrows Ys f ∈ (etalePrecoverage X).coverings S)
    {Y : AlgebraicSpaceEtaleObject X} (g : Y ⟶ S)
    {P : ι → AlgebraicSpaceEtaleObject X} (p₁ : ∀ i, P i ⟶ Y)
    (p₂ : ∀ i, P i ⟶ Ys i)
    (hpb : ∀ i, IsPullback (p₁ i) (p₂ i) g (f i)) :
    ∀ ⦃W : AlgebraicSpaceEtaleObject X⦄ (q : W ⟶ Y),
      Presieve.ofArrows P p₁ q → IsEtaleSpaceHom (EtaleSiteHom.φ q) := by
  intro W q hq
  have hEt : ∀ i, IsEtaleSpaceHom (EtaleSiteHom.φ (f i)) := by
    intro i
    have hcover : ∀ ⦃W' : AlgebraicSpaceEtaleObject X⦄ (f' : W' ⟶ S),
        Presieve.ofArrows Ys f f' → IsEtaleSpaceHom (EtaleSiteHom.φ f') := by
      dsimp [etalePrecoverage, chartEtalePrecoverage] at hR
      exact hR.1
    exact hcover (f i) (Presieve.ofArrows.mk i)
  cases hq with
  | mk i =>
    exact isEtaleSpaceHom_of_isPullback_fst (p₁ i).φ (p₂ i).φ g.φ (f i).φ
      (etaleSitePullbackUnderlyingPresheafComparison X Y (Ys i) S g (f i) (P i) (p₁ i) (p₂ i)
        (hpb i).w (hpb i).isLimit'.some)
      (hEt i)

end HodgeAtoms.Stack
