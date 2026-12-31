module

public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback

public noncomputable section

open CategoryTheory AlgebraicTopology
open scoped DirectSum

namespace HodgeAtoms

/-- The linear map underlying the cup-algebra pullback acts separately on each degree. -/
theorem ordinaryCohomologyPullback_toLinearMap
    (K : Type) [CommRing K] {X Z : TopCat.{0}} (f : X ⟶ Z) :
    (ordinaryCohomologyPullback K f.hom).toLinearMap =
      DirectSum.lmap (fun n => (TopCat.singularCohomologyMap (R := ModuleCat.of K K)
        (k := K) (M := ModuleCat.of K K) f n).hom) := by
  apply DirectSum.linearMap_ext
  intro n
  apply LinearMap.ext
  intro a
  let H (T : TopCat.{0}) (r : ℕ) : Type :=
    T.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) r
  let pull (r : ℕ) : H Z r →ₗ[K] H X r := (TopCat.singularCohomologyMap f r).hom
  change (ordinaryCohomologyPullback K f.hom) (DirectSum.lof K ℕ (H Z) n a) =
    DirectSum.lmap pull (DirectSum.lof K ℕ (H Z) n a)
  rw [DirectSum.lmap_lof]
  unfold ordinaryCohomologyPullback
  rw [DirectSum.toAlgebra_apply]
  exact DirectSum.toSemiring_of
    (fun r => ((DirectSum.lof K ℕ (H X) r).comp (pull r)).toAddMonoidHom) _ _ n a

end HodgeAtoms

namespace HodgeAtoms.Stack

/-- Cohomology pullback acts degree by degree. -/
theorem ordinaryCohomologyPullback_apply (K : Type) [CommRing K] {X Z : TopCat.{0}} (f : X ⟶ Z)
    (x : ⨁ r : ℕ, ↥(Z.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) r)) (r : ℕ) :
    (ordinaryCohomologyPullback K f.hom x) r = TopCat.singularCohomologyMap f r (x r) := by
  change ((ordinaryCohomologyPullback K f.hom).toLinearMap x) r = _
  rw [ordinaryCohomologyPullback_toLinearMap]
  rfl

end HodgeAtoms.Stack
