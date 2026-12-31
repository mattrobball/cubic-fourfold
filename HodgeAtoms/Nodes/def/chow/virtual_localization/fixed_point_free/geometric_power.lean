module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.component_isogeny
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.power_lift

public section

open AlgebraicGeometry CategoryTheory Limits
open scoped MonObj

namespace HodgeAtoms.Stack

universe u

/-- An infinite group with a finite étale kernel over an integral group curve
lifts some positive power of the target, even if the source is disconnected. -/
theorem exists_power_lift_of_infinite {k : Type u} [Field k] [IsAlgClosed k]
    {G T : Grp (Over (Spec (.of k)))} [LocallyOfFiniteType G.X.hom] [CompactSpace G.X.left]
    [Infinite G.X.left] [IsCommMonObj T.X] [LocallyOfFiniteType T.X.hom]
    [CompactSpace T.X.left] [IrreducibleSpace T.X.left] [IsReduced T.X.left]
    (p : G ⟶ T) [IsFinite (kernel p).X.hom] [Etale (kernel p).X.hom]
    (hdim : topologicalKrullDim T.X.left ≤ 1) :
    ∃ (n : ℕ) (_ : 0 < n) (ψ : T ⟶ G), ψ.hom.hom ≫ p.hom.hom = (𝟙 T.X) ^ n := by
  obtain ⟨hc, h⟩ := isogeny_identityComponent_of_infinite p hdim
  let I := Stacks.AlgebraicGeometry.identityComponent k G
  obtain ⟨hf, hfl, hs⟩ := (TauCeti.GroupScheme.isIsogeny_iff (I.ι ≫ p)).mp h
  have : IsLocallyNoetherian T.X.left := LocallyOfFiniteType.isLocallyNoetherian T.X.hom
  obtain ⟨n, hn, σ, hσ⟩ := exists_power_lift_of_finite_flat (I.ι ≫ p)
  refine ⟨n, hn, σ ≫ I.ι, ?_⟩
  exact (Category.assoc σ.hom.hom I.ι.hom.hom p.hom.hom).trans hσ

end HodgeAtoms.Stack
