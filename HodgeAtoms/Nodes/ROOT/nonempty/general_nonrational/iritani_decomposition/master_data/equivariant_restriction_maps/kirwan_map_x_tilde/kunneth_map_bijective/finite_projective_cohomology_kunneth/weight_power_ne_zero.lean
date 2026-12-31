module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Cohomology.CrossProduct
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.kunneth_map_bijective.finite_projective_cohomology_kunneth.weight_class_eq_topological
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.kunneth_map_bijective.finite_projective_cohomology_kunneth.topological_power_ne_zero
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

open CategoryTheory MonoidalCategory

@[expose] public section

noncomputable section

namespace HodgeAtoms

/-- For `j ≤ n`, the `j`th Alexander--Whitney cup power of the weight-one first Chern class of
`ℂℙⁿ` is nonzero in `H^{2j}(ℂℙⁿ; ℂ)`. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.kunneth_map_bijective.finite_projective_cohomology_kunneth.weight_power_ne_zero"]
theorem weightOneChernClass_cupPower_ne_zero (n j : ℕ) (hj : j ≤ n) :
    (singularCohomologyCupPower (TopCat.of (TauCeti.ComplexProjectiveSpace n)) (K := ℂ)
      (weightOneChernClass n)).1 j ≠ 0 := by
  let P := TopCat.of (TauCeti.ComplexProjectiveSpace n)
  let HP : ℕ → Type := fun d ↦
    (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
      (ModuleCat.of ℂ ℂ) d).obj (Opposite.op P)
  let spec := singularCohomologyCupPower P (K := ℂ) (weightOneChernClass n)
  let weightPower : (j : ℕ) → HP (2 * j) := spec.1
  change weightPower j ≠ 0
  let t : HP 2 := complexIntegralClass P 2
    ((cochainModelComparison ℤ P 2).inv
      (integralLineFirstChernClass
        (TauCeti.ComplexProjectiveSpace n) ℂ (weightOneLineBundle n).Fiber
        (Module.finrank_self ℂ)))
  let tPower : (j : ℕ) → HP (2 * j) := fun j ↦ Nat.rec
    ((P.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).homologyπ 0
      (P.constSingularCocycle ℂ (𝟙 (ModuleCat.of ℂ ℂ))))
    (fun m previous ↦ P.singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv
      (λ_ (ModuleCat.of ℂ ℂ)).hom (2 * m) 2 (2 * (m + 1)) (by omega)
      previous t) j
  have hA : weightOneChernClass n = t ∨ weightOneChernClass n = -t :=
    weightOneChernClass_eq_or_neg_topological n
  have hB : tPower j ≠ 0 := topologicalChernClass_cupPower_ne_zero n j hj
  have key : ∀ i, weightPower i = tPower i ∨ weightPower i = -tPower i := by
    intro i
    induction i with
    | zero => exact Or.inl spec.2.1
    | succ m ih =>
      let cup := P.singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv
        (λ_ (ModuleCat.of ℂ ℂ)).hom (2 * m) 2 (2 * (m + 1)) (by omega)
      have hW : weightPower (m + 1) = cup (weightPower m) (weightOneChernClass n) :=
        spec.2.2.1 m
      have hT : tPower (m + 1) = cup (tPower m) t := rfl
      rw [hW, hT]
      rcases ih with h | h <;> rcases hA with h' | h' <;> rw [h, h']
      · exact Or.inl rfl
      · exact Or.inr (map_neg (cup (tPower m)) t)
      · exact Or.inr ((LinearMap.congr_fun (cup.map_neg (tPower m)) t).trans
          (LinearMap.neg_apply _ _))
      · exact Or.inl (((LinearMap.congr_fun (cup.map_neg (tPower m)) (-t)).trans
          (LinearMap.neg_apply _ _)).trans
          ((congrArg Neg.neg ((cup (tPower m)).map_neg t)).trans (neg_neg _)))
  rcases key j with h | h
  · rw [h]; exact hB
  · rw [h]; exact neg_ne_zero.mpr hB

end HodgeAtoms
