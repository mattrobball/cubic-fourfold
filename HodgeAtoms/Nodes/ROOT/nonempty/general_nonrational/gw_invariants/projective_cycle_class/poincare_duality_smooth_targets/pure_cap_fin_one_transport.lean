module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.child2

public section

open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular

namespace HodgeAtoms.Nodes

local notation "betti" =>
  TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ)

/-- In the one-component case, conjugating the inverse duality by a topological isomorphism
acts by the cap product on that component, with pullback and pushforward along the composite
of the component inclusion and the inverse isomorphism. -/
@[blueprint "rational_pure_cap_fin_one_transport"]
theorem rationalPureCap_fin_one_transport
    (n : ℕ) (d : Fin 1 → ℕ)
    (A : Set (Projectivization ℂ (Fin (n + 1) → ℂ)))
    (S : Fin 1 → Set (Projectivization ℂ (Fin (n + 1) → ℂ)))
    (hS : ∀ a, S a ⊆ A)
    [TopologicalSpace (Projectivization ℂ (Fin (n + 1) → ℂ))]
    (hT2 : ∀ a, T2Space (S a))
    (hChart : ∀ a, ChartedSpace (Fin (2 * d a) → ℝ) (S a))
    (hCompact : ∀ a, CompactSpace (S a))
    (o : ∀ a, @TauCeti.HomologicalOrientation (S a) (Fin (2 * d a) → ℝ)
      inferInstance (hT2 a) inferInstance inferInstance inferInstance (hChart a) (2 * d a))
    (m : ℕ) (hd : ∀ a, d a = m) (k : ℕ) (hk : k ≤ m)
    {T : TopCat.{0}} (e : T ≅ TopCat.of A)
    (PD : Homology ℚ (TopCat.of A) (2 * k) ≃ₗ[ℚ]
      (betti (2 * m - 2 * k)).obj (Opposite.op (TopCat.of A)))
    (hPD : PD.symm.toLinearMap = rationalPureCap n 1 d A S hS hT2 hChart hCompact o m hd k hk) :
    let p := 2 * m - 2 * k
    let q := 2 * k
    let inc : TopCat.of (S 0) ⟶ TopCat.of A :=
      TopCat.ofHom ⟨fun z => ⟨z.val, hS 0 z.property⟩, Continuous.subtype_mk continuous_subtypeVal _⟩
    let f := inc ≫ e.inv
    let hom := ((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj (ModuleCat.of ℚ ℚ)).mapIso e
    let coh := (betti p).mapIso e.op
    (hom.toLinearEquiv.trans (PD.trans coh.toLinearEquiv)).symm.toLinearMap =
      (homologyMap ℚ q f).comp
        ((@rationalCapWithFundamentalClass (2 * d 0) (S 0) _ (hT2 0) (hChart 0)
          (hCompact 0) (o 0) p q
          (by rw [hd 0]; exact Nat.sub_add_cancel (Nat.mul_le_mul_left 2 hk))).comp
          ((betti p).map f.op).hom) := by
  intro p q inc f hom coh
  have hpq : p + q = 2 * d 0 := by
    rw [hd 0]
    exact Nat.sub_add_cancel (Nat.mul_le_mul_left 2 hk)
  rw [LinearEquiv.trans_symm, LinearEquiv.trans_symm]
  apply LinearMap.ext
  intro α
  simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply, LinearMap.comp_apply]
  change homologyMap ℚ q e.inv (PD.symm.toLinearMap (((betti p).map e.inv.op).hom α)) = _
  rw [hPD, rationalPureCap.eq_def, Fin.sum_univ_one]
  change homologyMap ℚ q e.inv (homologyMap ℚ q inc
    (@rationalCapWithFundamentalClass (2 * d 0) (S 0) _ (hT2 0) (hChart 0)
      (hCompact 0) (o 0) p q hpq (((betti p).map inc.op).hom (((betti p).map e.inv.op).hom α)))) = _
  simp only [f, homologyMap_comp, op_comp, Functor.map_comp, ModuleCat.hom_comp,
    LinearMap.comp_apply]

end HodgeAtoms.Nodes
