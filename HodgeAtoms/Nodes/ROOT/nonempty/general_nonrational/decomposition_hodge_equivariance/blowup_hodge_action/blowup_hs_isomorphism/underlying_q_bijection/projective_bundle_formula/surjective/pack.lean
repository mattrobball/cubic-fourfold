module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGSemiring
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.v1.exceptional_power_basis.local_trivialization_power_basis.leray_hirsch_data
public import Mathlib.Algebra.Homology.GrothendieckAbelian
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.v1.exceptional_power_basis.local_trivialization_power_basis.surjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.v1.exceptional_power_basis.local_trivialization_power_basis.leray_hirsch_data.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.api.rational_naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.top_chern_formula.flag_pullback_injective.rank_two_projective_bundle_left_inverse.child1.api.cochain_cup_compatibility.rationalCohomologyTauCetiEquiv_cup
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.top_chern_formula.flag_pullback_injective.rank_two_projective_bundle_left_inverse.child1.api.cochain_cup_compatibility.rationalCohomologyTauCetiEquiv.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.v1.exceptional_power_basis.exceptional_power_basis_hyperplane_comparison.fiber_power_nonzero.cup_power_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.top_chern_formula.flag_pullback_injective.rank_two_projective_bundle_left_inverse.child1
public section

open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular
open scoped BigOperators MonoidalCategory

namespace HodgeAtoms

/-- Transport of the rational cochain-model comparison across a degree equality. -/
theorem projectiveBundleFormula_surjective.castHom {TD : TopCat.{0}} {i j : ℕ} (e : i = j)
    (x : Cohomology ℚ TD i) :
    (cochainModelComparison ℚ TD j).hom (Eq.mp (congrArg (fun j => (Cohomology ℚ TD j : Type)) e) x) =
      Eq.mp (congrArg (fun m => ↥(TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ
        (ModuleCat.of ℚ ℚ) m)) e) ((cochainModelComparison ℚ TD i).hom x) :=
  by subst e; rfl

/-- Transport of a homogeneous DirectSum component across a degree equality. -/
theorem projectiveBundleFormula_surjective.castOf {TD : TopCat.{0}} {i j : ℕ} (e : i = j)
    (x : TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) i) :
    DirectSum.of (fun m => ↥(TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ
        (ModuleCat.of ℚ ℚ) m)) j
        (Eq.mp (congrArg (fun m => ↥(TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ
          (ModuleCat.of ℚ ℚ) m)) e) x) =
      Eq.mp (congrArg (fun _ : ℕ => DirectSum ℕ (fun m => ↥(TD.singularCohomology
          (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) m))) e)
        (DirectSum.of (fun m => ↥(TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ
          (ModuleCat.of ℚ ℚ) m)) i x) :=
  by subst e; rfl

/-- Transport across a degree equality in a constant graded family is the identity. -/
theorem projectiveBundleFormula_surjective.castConst {TD : TopCat.{0}} {i j : ℕ} (e : i = j)
    (x : DirectSum ℕ (fun m => ↥(TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ
      (ModuleCat.of ℚ ℚ) m))) :
    Eq.mp (congrArg (fun _ : ℕ => DirectSum ℕ (fun m => ↥(TD.singularCohomology
        (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) m))) e) x = x :=
  by subst e; rfl

/-- Transport of singular cohomology pullback across a degree equality. -/
theorem projectiveBundleFormula_surjective.castMap {TD TZ : TopCat.{0}} (πTop : TD ⟶ TZ)
    {i j : ℕ} (e : i = j)
    (x : TZ.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) i) :
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
        (M := ModuleCat.of ℚ ℚ) πTop j).hom
        (Eq.mp (congrArg (fun m => ↥(TZ.singularCohomology (ModuleCat.of ℚ ℚ) ℚ
          (ModuleCat.of ℚ ℚ) m)) e) x) =
      Eq.mp (congrArg (fun m => ↥(TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ
          (ModuleCat.of ℚ ℚ) m)) e)
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
          (M := ModuleCat.of ℚ ℚ) πTop i).hom x) :=
  by subst e; rfl

/-- One positive-degree term of the packed sum, transported along the comparison. -/
theorem projectiveBundleFormula_surjective.term_eq
    {TD TZ : TopCat.{0}} (πTop : TD ⟶ TZ)
    (p : TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2)
    (p₀ : Cohomology ℚ TD 2) (hhom_p₀ : (cochainModelComparison ℚ TD 2).hom p₀ = p)
    (k r' : ℕ)
    (γ' : ∀ (a : Fin (r' + 1)) (h : 2 * a.val ≤ k),
      TZ.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (k - 2 * a.val))
    (l : Fin r') (hl : 2 * l.val + 2 ≤ k) (β : Cohomology ℚ TZ (k - 2 * l.val - 2))
    (hγ'succ : γ' l.succ (by simp only [Fin.val_succ]; omega) =
      Eq.mp (congrArg (fun j => ↥(TZ.singularCohomology (ModuleCat.of ℚ ℚ) ℚ
          (ModuleCat.of ℚ ℚ) j))
        (show k - 2 * (l.succ.val - 1) - 2 = k - 2 * l.succ.val by
          simp only [Fin.val_succ]; omega))
        ((cochainModelComparison ℚ TZ (k - 2 * (l.succ.val - 1) - 2)).hom β)) :
    (cochainModelComparison ℚ TD k).hom
        (Eq.mp (congrArg (fun j => (Cohomology ℚ TD j : Type))
          (show 2 * (l.val + 1) + (k - 2 * l.val - 2) = k by omega))
          (rationalCohomologyCupOnHC TD (2 * (l.val + 1)) (k - 2 * l.val - 2)
            (localTrivRationalCohomologyPowers TD p₀ l.val)
            (cohomologyMap ℚ (k - 2 * l.val - 2) πTop β))) =
      Eq.mp (congrArg (fun m => ↥(TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ
          (ModuleCat.of ℚ ℚ) m))
          (show 2 * (l.val + 1) + (k - 2 * (l.val + 1)) = k by omega))
        (TD.singularCup ℚ (λ_ _).inv (λ_ _).hom (2 * (l.val + 1)) (k - 2 * (l.val + 1))
          (2 * (l.val + 1) + (k - 2 * (l.val + 1))) rfl
          ((singularCohomologyCupPower TD p).1 (l.val + 1))
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
            (M := ModuleCat.of ℚ ℚ) πTop (k - 2 * (l.val + 1))).hom
            (γ' l.succ (by simp only [Fin.val_succ]; omega)))) := by
  classical
  have hd : k - 2 * l.val - 2 = k - 2 * (l.val + 1) := by omega
  have e1 : 2 * (l.val + 1) + (k - 2 * l.val - 2) = k := by omega
  have e2 : 2 * (l.val + 1) + (k - 2 * (l.val + 1)) = k := by omega
  have hDS1 : DirectSum.of (fun j => TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ
        (ModuleCat.of ℚ ℚ) j) (2 * (l.val + 1))
        ((cochainModelComparison ℚ TD (2 * (l.val + 1))).hom
          (localTrivRationalCohomologyPowers TD p₀ l.val)) =
      (DirectSum.of (fun j => TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ
        (ModuleCat.of ℚ ℚ) j) 2 p) ^ (l.val + 1) := by
    have h := rationalCohomologyCupOnHC_pow_comparison TD p₀ l.val
    rwa [hhom_p₀] at h
  have hDS2 : DirectSum.of (fun j => TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ
        (ModuleCat.of ℚ ℚ) j) (2 * (l.val + 1))
        ((singularCohomologyCupPower TD p).1 (l.val + 1)) =
      (DirectSum.of (fun j => TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ
        (ModuleCat.of ℚ ℚ) j) 2 p) ^ (l.val + 1) :=
    (singularCohomologyCupPower TD p).2.2.2.1 (l.val + 1)
  have hpow : (cochainModelComparison ℚ TD (2 * (l.val + 1))).hom
        (localTrivRationalCohomologyPowers TD p₀ l.val) =
      (singularCohomologyCupPower TD p).1 (l.val + 1) :=
    DirectSum.of_injective (2 * (l.val + 1)) (hDS1.trans hDS2.symm)
  have hn : (cochainModelComparison ℚ TD (k - 2 * l.val - 2)).hom
        (cohomologyMap ℚ (k - 2 * l.val - 2) πTop β) =
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
        (M := ModuleCat.of ℚ ℚ) πTop (k - 2 * l.val - 2)).hom
        ((cochainModelComparison ℚ TZ (k - 2 * l.val - 2)).hom β) :=
    rationalCochainModelComparison_naturality (k - 2 * l.val - 2) πTop β
  have hcup : (cochainModelComparison ℚ TD (2 * (l.val + 1) + (k - 2 * l.val - 2))).hom
        (rationalCohomologyCupOnHC TD (2 * (l.val + 1)) (k - 2 * l.val - 2)
          (localTrivRationalCohomologyPowers TD p₀ l.val)
          (cohomologyMap ℚ (k - 2 * l.val - 2) πTop β)) =
      TD.singularCup ℚ (λ_ _).inv (λ_ _).hom (2 * (l.val + 1)) (k - 2 * l.val - 2)
        (2 * (l.val + 1) + (k - 2 * l.val - 2)) rfl
        ((singularCohomologyCupPower TD p).1 (l.val + 1))
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
          (M := ModuleCat.of ℚ ℚ) πTop (k - 2 * l.val - 2)).hom
          ((cochainModelComparison ℚ TZ (k - 2 * l.val - 2)).hom β)) := by
    rw [← rationalCohomologyTauCetiEquiv_apply TD (2 * (l.val + 1) + (k - 2 * l.val - 2)),
      rationalCohomologyTauCetiEquiv_cup,
      rationalCohomologyTauCetiEquiv_apply TD (2 * (l.val + 1))
        (localTrivRationalCohomologyPowers TD p₀ l.val),
      rationalCohomologyTauCetiEquiv_apply TD (k - 2 * l.val - 2)
        (cohomologyMap ℚ (k - 2 * l.val - 2) πTop β), hpow, hn]
  have hmapγ : (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
        (M := ModuleCat.of ℚ ℚ) πTop (k - 2 * (l.val + 1))).hom
        (γ' l.succ (by simp only [Fin.val_succ]; omega)) =
      Eq.mp (congrArg (fun m => ↥(TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ
          (ModuleCat.of ℚ ℚ) m)) hd)
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
          (M := ModuleCat.of ℚ ℚ) πTop (k - 2 * l.val - 2)).hom
          ((cochainModelComparison ℚ TZ (k - 2 * l.val - 2)).hom β)) :=
    (congrArg _ hγ'succ).trans (castMap πTop hd _)
  have key {d1 d2 : ℕ} (e : d1 = d2)
      (x : TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) d1)
      (f1 : 2 * (l.val + 1) + d1 = k) (f2 : 2 * (l.val + 1) + d2 = k) :
      Eq.mp (congrArg (fun m => ↥(TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ
          (ModuleCat.of ℚ ℚ) m)) f1)
        (TD.singularCup ℚ (λ_ _).inv (λ_ _).hom (2 * (l.val + 1)) d1
          (2 * (l.val + 1) + d1) rfl ((singularCohomologyCupPower TD p).1 (l.val + 1)) x) =
      Eq.mp (congrArg (fun m => ↥(TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ
          (ModuleCat.of ℚ ℚ) m)) f2)
        (TD.singularCup ℚ (λ_ _).inv (λ_ _).hom (2 * (l.val + 1)) d2
          (2 * (l.val + 1) + d2) rfl ((singularCohomologyCupPower TD p).1 (l.val + 1))
          (Eq.mp (congrArg (fun m => ↥(TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ
            (ModuleCat.of ℚ ℚ) m)) e) x)) := by
    subst e
    rfl
  exact (castHom e1 _).trans
    ((congrArg (fun y => Eq.mp (congrArg (fun m => ↥(TD.singularCohomology
        (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) m)) e1) y) hcup).trans
      ((key hd _ e1 e2).trans (congrArg
        (fun y => Eq.mp (congrArg (fun m => ↥(TD.singularCohomology
            (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) m)) e2)
          (TD.singularCup ℚ (λ_ _).inv (λ_ _).hom (2 * (l.val + 1))
            (k - 2 * (l.val + 1)) (2 * (l.val + 1) + (k - 2 * (l.val + 1))) rfl
            ((singularCohomologyCupPower TD p).1 (l.val + 1)) y)) hmapγ.symm)))

/-- Final assembly of the packed sum from the transported equation. -/
theorem projectiveBundleFormula_surjective.pack_assembly
    {TD TZ : TopCat.{0}} (πTop : TD ⟶ TZ)
    (p : TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2)
    {k r' : ℕ}
    (γ : (a : Fin (r' + 1)) → if h : 2 * a.val ≤ k then
        TZ.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (k - 2 * a.val)
      else PUnit)
    (γ' : ∀ (a : Fin (r' + 1)) (h : 2 * a.val ≤ k),
      TZ.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (k - 2 * a.val))
    (hγeq : ∀ (a : Fin (r' + 1)) (h : 2 * a.val ≤ k), Eq.mp (dite_eq_left h) (γ a) = γ' a h)
    (γ0 : TZ.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k)
    (hγ'0 : ∀ (h : 2 * (0 : Fin (r' + 1)).val ≤ k),
      γ' 0 h = Eq.mp (congrArg (fun j => ↥(TZ.singularCohomology (ModuleCat.of ℚ ℚ) ℚ
          (ModuleCat.of ℚ ℚ) j))
        (show k = k - 2 * (0 : Fin (r' + 1)).val by simp)) γ0)
    (η : TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k)
    (hη : η = (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
        (M := ModuleCat.of ℚ ℚ) πTop k).hom γ0 +
      ∑ l : Fin r', if h : 2 * l.val + 2 ≤ k then
        Eq.mp (congrArg (fun m => ↥(TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ
            (ModuleCat.of ℚ ℚ) m))
            (show 2 * (l.val + 1) + (k - 2 * (l.val + 1)) = k by omega))
          (TD.singularCup ℚ (λ_ _).inv (λ_ _).hom (2 * (l.val + 1)) (k - 2 * (l.val + 1))
            (2 * (l.val + 1) + (k - 2 * (l.val + 1))) rfl
            ((singularCohomologyCupPower TD p).1 (l.val + 1))
            ((TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
              (M := ModuleCat.of ℚ ℚ) πTop (k - 2 * (l.val + 1))).hom
              (γ' l.succ (by simp only [Fin.val_succ]; omega))))
      else 0) :
    DirectSum.of (fun j => TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ
        (ModuleCat.of ℚ ℚ) j) k η =
      ∑ a : Fin (r' + 1),
        if h : 2 * a.val ≤ k then
          let γa : TZ.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ)
              (k - 2 * a.val) :=
            Eq.mp (dite_eq_left h) (γ a)
          (DirectSum.of (fun j => TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ
              (ModuleCat.of ℚ ℚ) j) 2 p) ^ a.val *
            DirectSum.of (fun j => TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ
                (ModuleCat.of ℚ ℚ) j) (k - 2 * a.val)
              ((TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
                (M := ModuleCat.of ℚ ℚ) πTop (k - 2 * a.val)).hom γa)
        else 0 := by
  classical
  rw [hη, map_add, map_sum, Fin.sum_univ_succ]
  congr 1
  · have hk0 : 2 * (0 : Fin (r' + 1)).val ≤ k := by simp
    have hcast : DirectSum.of (fun j => TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ
          (ModuleCat.of ℚ ℚ) j) k
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
            (M := ModuleCat.of ℚ ℚ) πTop k).hom γ0) =
        DirectSum.of (fun j => TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ
          (ModuleCat.of ℚ ℚ) j) (k - 2 * (0 : Fin (r' + 1)).val)
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
            (M := ModuleCat.of ℚ ℚ) πTop (k - 2 * (0 : Fin (r' + 1)).val)).hom
            (γ' 0 hk0)) := by
      rw [hγ'0 hk0]
      have ez : k = k - 2 * (0 : Fin (r' + 1)).val := by simp
      exact ((congrArg (DirectSum.of (fun j => TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ
            (ModuleCat.of ℚ ℚ) j) (k - 2 * (0 : Fin (r' + 1)).val))
          (castMap πTop ez γ0)).trans
        ((castOf ez _).trans (castConst ez _))).symm
    rw [dite_eq_left hk0, hγeq 0 hk0]
    exact hcast.trans (by simp only [Fin.val_zero, pow_zero, one_mul])
  · apply Finset.sum_congr rfl
    intro l _
    by_cases hl : 2 * l.val + 2 ≤ k
    · have hl' : 2 * l.succ.val ≤ k := by simp only [Fin.val_succ]; omega
      have hcup : DirectSum.of (fun j => TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ
            (ModuleCat.of ℚ ℚ) j) (2 * (l.val + 1))
            ((singularCohomologyCupPower TD p).1 (l.val + 1)) *
          DirectSum.of (fun j => TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ
            (ModuleCat.of ℚ ℚ) j) (k - 2 * (l.val + 1))
            ((TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
              (M := ModuleCat.of ℚ ℚ) πTop (k - 2 * (l.val + 1))).hom
              (γ' l.succ (by simp only [Fin.val_succ]; omega))) =
          DirectSum.of (fun j => TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ
            (ModuleCat.of ℚ ℚ) j) (2 * (l.val + 1) + (k - 2 * (l.val + 1)))
            (TD.singularCup ℚ (λ_ _).inv (λ_ _).hom (2 * (l.val + 1))
              (k - 2 * (l.val + 1)) (2 * (l.val + 1) + (k - 2 * (l.val + 1))) rfl
              ((singularCohomologyCupPower TD p).1 (l.val + 1))
              ((TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
                (M := ModuleCat.of ℚ ℚ) πTop (k - 2 * (l.val + 1))).hom
                (γ' l.succ (by simp only [Fin.val_succ]; omega)))) :=
        (singularCohomologyCupAlgebra TD ℚ).1 _ _ _ _
      have hpow : DirectSum.of (fun j => TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ
            (ModuleCat.of ℚ ℚ) j) (2 * (l.val + 1))
            ((singularCohomologyCupPower TD p).1 (l.val + 1)) =
          (DirectSum.of (fun j => TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ
            (ModuleCat.of ℚ ℚ) j) 2 p) ^ (l.val + 1) :=
        (singularCohomologyCupPower TD p).2.2.2.1 (l.val + 1)
      rw [dite_eq_left hl, dite_eq_left hl', hγeq l.succ hl']
      have es : 2 * (l.val + 1) + (k - 2 * (l.val + 1)) = k := by omega
      exact (castOf es _).trans ((castConst es _).trans
        (hcup.symm.trans (congrArg₂ (· * ·) hpow rfl)))
    · have hl' : ¬ 2 * l.succ.val ≤ k := by simp only [Fin.val_succ]; omega
      rw [dite_eq_right hl, dite_eq_right hl', map_zero]

/-- Packaging the local-trivialization surjectivity theorem into the graded
DirectSum form: under the finite trivializing cover hypotheses, every rational
singular cohomology class is a sum of powers of the degree-two class times
pullbacks from the base. -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.projective_bundle_formula.surjective.pack"]
theorem projectiveBundleFormula_surjective.pack
    {TD TZ : TopCat.{0}} (πTop : TD ⟶ TZ)
    (p : TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2)
    (r : ℕ) (hr : 2 ≤ r) (F : TopCat.{0}) (m : ℕ) (U : Fin m → Set TZ)
    (hConnected : ConnectedSpace F)
    (hFinite : ∀ d, Module.Finite ℚ (Cohomology ℚ F d))
    (hDim : ∀ d, Module.finrank ℚ (Cohomology ℚ F d) =
        if ∃ a : Fin r, d = 2 * a.val then 1 else 0)
    (hOpen : ∀ i, IsOpen (U i))
    (hCover : (⋃ i, U i) = Set.univ)
    (hTrivial : ∀ i, ∃ e : TopCat.of (πTop.hom ⁻¹' U i) ≅ TopCat.of (U i × F),
        ∀ x, ((e.hom x).1 : TZ) = πTop.hom x.val)
    (hPow : ∀ z : TZ, ∀ l : Fin (r - 1),
        cohomologyMap ℚ (2 * (l.val + 1))
          (TopCat.ofHom (ContinuousMap.subtypeVal {x : TD | πTop.hom x = z}))
          (localTrivRationalCohomologyPowers TD
            ((cochainModelComparison ℚ TD 2).inv p) l.val) ≠ 0) :
    ∀ (k : ℕ) (η : TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k),
      ∃ γ : (a : Fin r) →
          if h : 2 * a.val ≤ k then
            TZ.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (k - 2 * a.val)
          else PUnit,
        DirectSum.of (fun j => TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ
            (ModuleCat.of ℚ ℚ) j) k η =
          ∑ a : Fin r,
            if h : 2 * a.val ≤ k then
              let γa : TZ.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ)
                  (k - 2 * a.val) :=
                Eq.mp (dite_eq_left h) (γ a)
              (DirectSum.of (fun j => TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ
                  (ModuleCat.of ℚ ℚ) j) 2 p) ^ a.val *
                DirectSum.of (fun j => TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ
                    (ModuleCat.of ℚ ℚ) j) (k - 2 * a.val)
                  ((TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
                    (M := ModuleCat.of ℚ ℚ) πTop (k - 2 * a.val)).hom γa)
            else 0 := by
  classical
  intro k η
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  set p₀ : Cohomology ℚ TD 2 := (cochainModelComparison ℚ TD 2).inv p with hp₀def
  have hhom_p₀ : (cochainModelComparison ℚ TD 2).hom p₀ = p := by
    simp [hp₀def]
  have hPow' : ∀ z : TZ, ∀ l : Fin (r' + 1 - 1),
      cohomologyMap ℚ (2 * (l.val + 1))
        (TopCat.ofHom (ContinuousMap.subtypeVal {x : TD | πTop.hom x = z}))
        (Nat.rec (motive := fun t => Cohomology ℚ TD (2 * (t + 1))) p₀
          (fun s prev => rationalCohomologyCupOnHC TD (2 * (s + 1)) 2 prev p₀) l.val) ≠ 0 := by
    intro z l
    have h := hPow z l
    rw [localTrivRationalCohomologyPowers_apply] at h
    exact h
  have hsurj := local_trivialization_power_basis_surjective πTop p₀ (r' + 1) hr F m U
    hConnected hFinite hDim hOpen hCover hTrivial hPow'
  obtain ⟨c, hc⟩ := hsurj k ((cochainModelComparison ℚ TD k).inv η)
  dsimp only at hc
  set γ' : ∀ (a : Fin (r' + 1)) (h : 2 * a.val ≤ k),
      TZ.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (k - 2 * a.val) :=
    fun a h =>
    if ha : a.val = 0 then
      Eq.mp (congrArg (fun j => ↥(TZ.singularCohomology (ModuleCat.of ℚ ℚ) ℚ
          (ModuleCat.of ℚ ℚ) j)) (by omega : k = k - 2 * a.val))
        ((cochainModelComparison ℚ TZ k).hom c.1)
    else
      Eq.mp (congrArg (fun j => ↥(TZ.singularCohomology (ModuleCat.of ℚ ℚ) ℚ
          (ModuleCat.of ℚ ℚ) j)) (by omega : k - 2 * (a.val - 1) - 2 = k - 2 * a.val))
        ((cochainModelComparison ℚ TZ (k - 2 * (a.val - 1) - 2)).hom
          (Eq.mp (dite_eq_left (show 2 * (a.val - 1) + 2 ≤ k by omega))
            (c.2 ⟨a.val - 1, by omega⟩))) with hγ'def
  set γ : (a : Fin (r' + 1)) →
      if h : 2 * a.val ≤ k then
        TZ.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (k - 2 * a.val)
      else PUnit :=
    fun a => if h : 2 * a.val ≤ k then Eq.mp (dite_eq_left h).symm (γ' a h)
      else Eq.mp (dite_eq_right h).symm PUnit.unit with hγdef
  have hγeq : ∀ (a : Fin (r' + 1)) (h : 2 * a.val ≤ k),
      Eq.mp (dite_eq_left h) (γ a) = γ' a h := by
    intro a h
    have hγa : γ a = Eq.mp (dite_eq_left h).symm (γ' a h) := by
      rw [hγdef]; exact dif_pos h
    have hcast : ∀ {α β : Type} (e : α = β) (x : β), Eq.mp e (Eq.mp e.symm x) = x := by
      intro α β e x
      cases e
      rfl
    rw [hγa]
    exact hcast _ _
  have hγ'0 : ∀ (h : 2 * (0 : Fin (r' + 1)).val ≤ k),
      γ' 0 h = Eq.mp (congrArg (fun j => ↥(TZ.singularCohomology (ModuleCat.of ℚ ℚ) ℚ
          (ModuleCat.of ℚ ℚ) j))
        (show k = k - 2 * (0 : Fin (r' + 1)).val by simp))
        ((cochainModelComparison ℚ TZ k).hom c.1) := by
    intro h
    rw [hγ'def]
    simp only [dite_eq_left (show (0 : Fin (r' + 1)).val = 0 by simp)]
  have hγ'succ : ∀ (l : Fin r') (hl : 2 * l.val + 2 ≤ k),
      γ' l.succ (by simp only [Fin.val_succ]; omega) =
        Eq.mp (congrArg (fun j => ↥(TZ.singularCohomology (ModuleCat.of ℚ ℚ) ℚ
            (ModuleCat.of ℚ ℚ) j))
          (show k - 2 * (l.succ.val - 1) - 2 = k - 2 * l.succ.val by
            simp only [Fin.val_succ]; omega))
          ((cochainModelComparison ℚ TZ (k - 2 * (l.succ.val - 1) - 2)).hom
            (Eq.mp (dite_eq_left (show 2 * (l.succ.val - 1) + 2 ≤ k by
                simp only [Fin.val_succ]; omega))
              (c.2 ⟨l.succ.val - 1, by simp only [Fin.val_succ] at *; omega⟩))) := by
    intro l hl
    rw [hγ'def]
    simp only [dite_eq_right (show l.succ.val ≠ 0 by simp [Fin.val_succ])]
  have hterm : ∀ (l : Fin r') (hl : 2 * l.val + 2 ≤ k),
      (cochainModelComparison ℚ TD k).hom
          (Eq.mp (congrArg (fun j => (Cohomology ℚ TD j : Type))
            (show 2 * (l.val + 1) + (k - 2 * l.val - 2) = k by omega))
            (rationalCohomologyCupOnHC TD (2 * (l.val + 1)) (k - 2 * l.val - 2)
              (Nat.rec (motive := fun t => Cohomology ℚ TD (2 * (t + 1))) p₀
                (fun s prev => rationalCohomologyCupOnHC TD (2 * (s + 1)) 2 prev p₀) l.val)
              (cohomologyMap ℚ (k - 2 * l.val - 2) πTop
                (Eq.mp (dite_eq_left hl) (c.2 l))))) =
        Eq.mp (congrArg (fun m => ↥(TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ
            (ModuleCat.of ℚ ℚ) m))
            (show 2 * (l.val + 1) + (k - 2 * (l.val + 1)) = k by omega))
          (TD.singularCup ℚ (λ_ _).inv (λ_ _).hom (2 * (l.val + 1)) (k - 2 * (l.val + 1))
            (2 * (l.val + 1) + (k - 2 * (l.val + 1))) rfl
            ((singularCohomologyCupPower TD p).1 (l.val + 1))
            ((TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
              (M := ModuleCat.of ℚ ℚ) πTop (k - 2 * (l.val + 1))).hom
              (γ' l.succ (by simp only [Fin.val_succ]; omega)))) := by
    intro l hl
    rw [← localTrivRationalCohomologyPowers_apply]
    convert projectiveBundleFormula_surjective.term_eq πTop p p₀ hhom_p₀ k r' γ' l hl
      (Eq.mp (dite_eq_left hl) (c.2 l)) (hγ'succ l hl) using 2 <;>
      simp only [Fin.val_succ, Nat.add_sub_cancel]
  have hη : η = (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
        (M := ModuleCat.of ℚ ℚ) πTop k).hom
        ((cochainModelComparison ℚ TZ k).hom c.1) +
      ∑ l : Fin r', if h : 2 * l.val + 2 ≤ k then
        Eq.mp (congrArg (fun m => ↥(TD.singularCohomology (ModuleCat.of ℚ ℚ) ℚ
            (ModuleCat.of ℚ ℚ) m))
            (show 2 * (l.val + 1) + (k - 2 * (l.val + 1)) = k by omega))
          (TD.singularCup ℚ (λ_ _).inv (λ_ _).hom (2 * (l.val + 1)) (k - 2 * (l.val + 1))
            (2 * (l.val + 1) + (k - 2 * (l.val + 1))) rfl
            ((singularCohomologyCupPower TD p).1 (l.val + 1))
            ((TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
              (M := ModuleCat.of ℚ ℚ) πTop (k - 2 * (l.val + 1))).hom
              (γ' l.succ (by simp only [Fin.val_succ]; omega))))
      else 0 := by
    have hcc := congrArg (cochainModelComparison ℚ TD k).hom hc
    simp only [map_add, map_sum] at hcc
    rw [Iso.inv_hom_id_apply] at hcc
    rw [← hcc]
    congr 1
    · exact rationalCochainModelComparison_naturality k πTop c.1
    · apply Finset.sum_congr rfl
      intro l _
      by_cases hl : 2 * l.val + 2 ≤ k
      · simp only [dif_pos hl]
        exact hterm l hl
      · simp only [dif_neg hl, map_zero]
  exact ⟨γ, projectiveBundleFormula_surjective.pack_assembly πTop p γ γ' hγeq
    ((cochainModelComparison ℚ TZ k).hom c.1) hγ'0 η hη⟩

end HodgeAtoms

