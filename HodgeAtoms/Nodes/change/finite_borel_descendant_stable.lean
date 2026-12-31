module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.«2fa26c7ccf05cd573ed4aa1b»

@[expose] public noncomputable section

open AlgebraicTopology.Singular CategoryTheory

namespace HodgeAtoms

local notation "Hβ" ":" X =>
  (fun j => (TopCat.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) X j : Type))

/-- The assembled coefficient restricts to the supplied coefficient in the stable range. -/
@[blueprint "finite_borel_descendant_stable"]
theorem tequivariantGromovWittenDescendantTheory_stable
    {D β : Type*} [Zero D] [DecidableEq D]
    {n : ℕ} (d : D) (classes : Finset β) (numerical : β → D) (represented : β → Prop)
    (support : ∀ c, c ∈ classes ↔ represented c ∧ numerical c = d)
    (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (stages : ∀ s, FiniteBorelDescendantStage classes n s (2 * s)
      (borelApproximation Y s) (borelApproximation PUnit s))
    (gamma : Fin n → DirectSum ℕ (fun j => ↥(borelCohomology (ModuleCat.of ℂ ℂ) Y j))) (k : Fin n → ℕ)
    (bound : ℕ) :
    let insertionAt := fun s =>
      DirectSum.toModule ℂ ℕ (DirectSum ℕ (Hβ : borelApproximation Y s)) fun j =>
        (DirectSum.lof ℂ ℕ (Hβ : borelApproximation Y s) j).comp
          (if h : s ≤ j then
            ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j).map
              (finiteModelInclusion Y s j h).op).hom
          else
            let hj : j ≤ s := Nat.le_of_lt (Nat.lt_of_not_ge h)
            (LinearEquiv.ofBijective
              ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j).map
                (finiteModelInclusion Y j s hj).op).hom
              (finiteBorelCohomologyStability Y j s j hj (by omega))).symm.toLinearMap)
    let value := fun s =>
      finiteBorelDescendantCoefficient d classes numerical represented support
        (stages s) (fun i => insertionAt s (gamma i)) k
    ∀ (bounded : ∀ s q, q ≤ 2 * s → bound < q → value s q = 0)
      (compatible : ∀ s t q (hst : s ≤ t), q ≤ 2 * s →
        cohomologyMap ℂ q (finiteModelInclusion PUnit s t hst) (value t q) = value s q)
      (s q : ℕ), q ≤ 2 * s →
      let assembled := tequivariantGromovWittenDescendantTheory
        d classes numerical represented support Y stages gamma k bound bounded compatible
      let a := DirectSum.component ℂ ℕ
        (fun j => ↥(borelCohomology (ModuleCat.of ℂ ℂ) PUnit j)) q assembled
      let comparison := (betti_hc_cochain_comparison ℂ).choose
      let e := fun t => ((HomologicalComplex.homologyFunctor (ModuleCat ℂ)
        (ComplexShape.up ℕ) q).mapIso (comparison (borelApproximation PUnit t))).toLinearEquiv
      let pull := fun (u t : ℕ) (hut : u ≤ t) =>
        ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q).map
          (finiteModelInclusion PUnit u t hut).op).hom
      e s (if h : s ≤ q then pull s q h a
        else
          let hqs : q ≤ s := by omega
          (LinearEquiv.ofBijective (pull q s hqs)
            (finiteBorelCohomologyStability PUnit q s q hqs (by omega))).symm a) = value s q := by
  intro insertionAt value bounded compatible s q hq assembled a comparison e pull
  have hs : q ≤ 2 * q := by omega
  have hproject : e q a = value q q := by
    let H := fun j => ↥(borelCohomology (ModuleCat.of ℂ ℂ) PUnit j)
    have hcomponent (j : ℕ) (x : H j) :
        DirectSum.component ℂ ℕ H q (DirectSum.of H j x) =
          if h : j = q then Eq.recOn h x else 0 :=
      DirectSum.component.of ℂ q j x
    change e q (DirectSum.component ℂ ℕ H q (∑ j ∈ Finset.range (bound + 1),
      DirectSum.of H j
        ((HomologicalComplex.homologyMap (comparison (borelApproximation PUnit j)).inv j).hom
          (value j j)))) = value q q
    rw [map_sum]
    by_cases hqb : q ≤ bound
    · rw [Finset.sum_eq_single q]
      · have hx (x : H q) :
            DirectSum.component ℂ ℕ H q (DirectSum.of H q x) = x :=
          (hcomponent q x).trans (dite_eq_left rfl)
        exact (congrArg (e q) (hx _)).trans ((e q).apply_symm_apply (value q q))
      · intro j _ hj
        exact (hcomponent j _).trans (dite_eq_right hj)
      · intro h
        exact (h (Finset.mem_range.mpr (by omega))).elim
    · rw [Finset.sum_eq_zero]
      · exact ((e q).map_zero).trans (bounded q q hs (by omega)).symm
      · intro j hj
        have hjq : j ≠ q := by
          have := Finset.mem_range.mp hj
          omega
        exact (hcomponent j _).trans (dite_eq_right hjq)
  have hnat (u t : ℕ) (hut : u ≤ t) (x) :
      e u (pull u t hut x) =
        cohomologyMap ℂ q (finiteModelInclusion PUnit u t hut) (e t x) := by
    have h := ((betti_hc_cochain_comparison ℂ).choose_spec.2.2.2.2 q).1
      (finiteModelInclusion PUnit u t hut)
    exact (LinearMap.congr_fun h x).symm
  by_cases h : s ≤ q
  · refine (congrArg (e s) (dite_eq_left h)).trans ((hnat s q h a).trans ?_)
    exact (congrArg (cohomologyMap ℂ q (finiteModelInclusion PUnit s q h)) hproject).trans
      (compatible s q q h hq)
  · let hqs : q ≤ s := by omega
    let R := LinearEquiv.ofBijective (pull q s hqs)
      (finiteBorelCohomologyStability PUnit q s q hqs hs)
    have hback :
        e q (R ((e s).symm (value s q))) = value q q := by
      refine (hnat q s hqs _).trans (Eq.trans ?_ (compatible q s q hqs hs))
      exact congrArg (cohomologyMap ℂ q (finiteModelInclusion PUnit q s hqs))
        ((e s).apply_symm_apply (value s q))
    have ha : a = R ((e s).symm (value s q)) :=
      (e q).injective (hproject.trans hback.symm)
    have hi : R.symm a = (e s).symm (value s q) :=
      (congrArg R.symm ha).trans (R.symm_apply_apply _)
    refine (congrArg (e s) (dite_eq_right h)).trans ?_
    exact (congrArg (e s) hi).trans ((e s).apply_symm_apply (value s q))

end HodgeAtoms
