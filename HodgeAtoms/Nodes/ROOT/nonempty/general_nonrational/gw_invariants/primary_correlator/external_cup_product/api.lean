module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.external_cup_product
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.external_cup_product
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGSemiring
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGAlgebra

public section

open CategoryTheory
open scoped DirectSum

namespace HodgeAtoms

universe u

/-- The external cup product is the ordered cup product of the pullbacks along the given
maps. -/
theorem externalCupProduct_eq_def (k : Type u) [CommRing k] {X Z : TopCat.{u}} (n : ℕ)
    (f : Fin n → (Z ⟶ X)) :
    externalCupProduct k n f =
      (MultilinearMap.mkPiAlgebraFin k n
        (⨁ r : ℕ, ↥(Z.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) r))).compLinearMap
        (fun i => (ordinaryCohomologyPullback k (f i).hom).toLinearMap) := by
  rfl

/-- The external cup product on three identity maps is the ordered triple cup product. -/
theorem externalCupProduct_id_three (T : TopCat)
    (α β γ : ⨁ r : ℕ, ↥(T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) :
    externalCupProduct ℂ 3 (fun _ => 𝟙 T) ![α, β, γ] = α * β * γ := by
  have hid : ∀ (S : TopCat)
      (x : ⨁ r : ℕ, ↥(S.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)),
      (ordinaryCohomologyPullback ℂ (TopCat.Hom.hom (𝟙 S))).toLinearMap x = x := by
    intro S x
    ext r
    change ((ordinaryCohomologyPullback ℂ (TopCat.Hom.hom (𝟙 S))).toLinearMap x) r = x r
    rw [ordinaryCohomologyPullback_toLinearMap, DirectSum.lmap_apply,
      TopCat.singularCohomologyMap_id]
    rfl
  simp only [externalCupProduct, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebraFin_apply, List.ofFn_succ, List.prod_cons,
    Matrix.cons_val_zero, Matrix.cons_val_succ]
  rw [hid T α, hid T β, hid T γ]
  simp [mul_assoc]

end HodgeAtoms
