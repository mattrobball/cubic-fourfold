module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_generation.coordinates.api
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_projective_space.independence.api
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_relation.monomial
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_relation.decoder
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.iterated_projective_bundle.api
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.iterated_projective_bundle

import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.proj_product_chern_pow_iter

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans TensorProduct

namespace HodgeAtoms.Stack

variable {K : Type} [Field K] (n r : ℕ)
    (X : StackOver (Spec (CommRingCat.of K))) (hX : IsSeparatedDMFiniteType X)
include hX

set_option cleanup.letToHave false in
theorem projProductIter_monomial_recovery (v : ℤ) :
    let Z := projProductIter K (List.replicate r n) X
    let q := projProductIter_proj K (List.replicate r n) X
    let hq := projProductIter_proj_flat_pure K n X hX r
    let H := fun j : Fin r => stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback
      (projProductIter_coordinate K n r X j.rev).left (stackProjSpaceO1 K n))
    letI : ∀ j, TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Z.X.toSchPseudofunctor)
        (H j) := fun j => projProductIter_coordinate_invertible n r X hX j.rev
    ∃ B : rationalChowGroup Z.X (v + ((r*n : ℕ) : ℤ)) →ₗ[ℚ]
      DirectSum ℕ (fun d => EquivariantChowCoefficients.{0} r ⊗[ℚ] rationalChowGroup X.X (d : ℤ)),
      ∀ (k : Fin r → ℕ) (_ : ∀ i, k i ≤ n) (d : ℕ)
        (hd : (d : ℤ) = v + ∑ i, (k i : ℤ)) (x : rationalChowGroup X.X (d : ℤ)),
        B (rationalChowReindex (by omega)
          (multiChernIter Z (projProductIter_dm K _ X hX) H k _
            (rationalChowFlatPullback (projProductIter_dm K _ X hX) hX q hq.1 (r*n) hq.2 d x))) =
          DirectSum.lof ℚ ℕ
            (fun l => EquivariantChowCoefficients.{0} r ⊗[ℚ] rationalChowGroup X.X (l : ℤ))
            d (characterTowerMonomial k ⊗ₜ[ℚ] x) := by
  intro Z q hq H
  let N := v + (r : ℤ) * ((n+1 : ℕ) : ℤ)
  let D := fun k : Fin r → Fin (n+1) =>
    N - (r : ℤ) * ((n+1 : ℕ) : ℤ) + ∑ i, ((k i : ℕ) : ℤ)
  let C := fun k : Fin r → Fin (n+1) => characterTowerMonomial (fun i => (k i : ℕ))
  let hZ := projProductIter_dm K (List.replicate r n) X hX
  let _ : ∀ j, TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Z.X.toSchPseudofunctor)
      (H j) := fun j => projProductIter_coordinate_invertible n r X hX j.rev
  let A := iteratedProjectiveBundleFormulaMap hX hZ r n q hq.1 hq.2 H N
  obtain ⟨B, hB⟩ := towerCoefficientDecoder X.X D C A (projProductIter_chow_injective n r X hX N)
  have hN : v + ((r*n : ℕ) : ℤ) = N - r := by dsimp only [N]; push_cast; ring
  refine ⟨B.comp (rationalChowReindex hN), ?_⟩
  intro k hk d hd x
  let a : Fin r → Fin (n+1) := fun i => ⟨k i, Nat.lt_succ_of_le (hk i)⟩
  have ha : (d : ℤ) = D a := by dsimp only [D, a, N]; rw [add_sub_cancel_right, hd]
  have h := hB a d ha x
  have hs := iteratedProjectiveBundleFormulaMap_single hX hZ r n q hq.1 hq.2 H N a d ha x
  rw [LinearMap.comp_apply, rationalChowReindex_trans]
  exact (congrArg B hs.symm).trans h

end HodgeAtoms.Stack
