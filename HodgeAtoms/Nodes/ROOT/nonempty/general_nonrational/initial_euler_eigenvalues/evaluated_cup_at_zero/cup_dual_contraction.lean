module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.poincare_basis
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.bulk_correlator_coefficient
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.cohomology_cup_algebra
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.cup_at_zero.degree_zero_primary_correlators
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.bulk_restriction.transport
import TauCeti.Data.Nat.Factorial.Basic

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum Classical

namespace HodgeAtoms

/-- Dual-basis contraction of the degree-zero, empty-profile bulk correlator coefficients recovers
the cup-product structure constants in the complexified cohomology basis. -/
@[blueprint "ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.evaluated_cup_at_zero.cup_dual_contraction"]
theorem evaluatedCupAtZero_cupDualContraction
    (Y : SmoothProjectiveComplexVariety) {L : ℕ}
    (φ : Module.Basis (Fin (L + 1)) ℚ
      (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
    (deg : Fin (L + 1) → ℕ)
    (hφ : ∀ j, ∃ a, φ j = DirectSum.of _ (deg j) a)
    (i l k : Fin (L + 1)) :
    let bY := (quantumPoincareBasis Y φ).1
    let dual := (quantumPoincareBasis Y φ).2.1
    let T := TopCat.of (ComplexPoint Y.over)
    let H : ℕ → Type := fun r =>
      ↥(T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)
    letI : DirectSum.GSemiring H := singularCohomologyGSemiring T ℂ
    let cupComparison := DirectSum.congrLinearEquiv fun n =>
      (cochainModelComparison ℂ T n).symm.toLinearEquiv
    let ec := bY.map cupComparison.symm
    ∑ m : Fin (L + 1),
        bulkCorrelatorCoefficient Y (⇑φ) deg hφ i l m 0 (fun _ => 0) * bY.repr (dual m) k =
      ec.repr (ec i * ec l) k := by
  intro bY dual T H cupComparison ec
  let J := Fin (L + 1)
  let N' := TopologicalSpace.dim Y.over.left
  let : SmoothOfRelativeDimension N' Y.over.hom :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
  let B := (quantumPoincareBasis Y φ).2.2
  have hcomp_iso (K : Type) [Field K] :
      Classical.choose (betti_hc_cochain_comparison K) (TopCat.of (ComplexPoint Y.over)) =
        bettiHcCochainIso K (TopCat.of (ComplexPoint Y.over)) := by
    apply Iso.ext
    ext n ψ
    exact (Classical.choose_spec (betti_hc_cochain_comparison K)).1
      (TopCat.of (ComplexPoint Y.over)) n ψ
  have hins_eq (t : J) :
      bulkCorrelatorInsertion Y (fun s => φ s) t = ec t := by
    obtain ⟨a, ha⟩ := hφ t
    let a₁ := (cochainModelComparison ℚ T (deg t)).hom.hom a
    let a₂ := (actualComplexPointSingularCohomologyULiftIso Y.over ℚ (deg t)).inv.hom a₁
    let a₃ := ((rationalToComplexBettiCoefficients T).1.2.1 (deg t)).hom a₂
    let a₄ : H (deg t) :=
      (actualComplexPointSingularCohomologyULiftIso Y.over ℂ (deg t)).hom.hom a₃
    have hbulk : bulkCorrelatorInsertion Y (fun s => φ s) t = DirectSum.of H (deg t) a₄ := by
      unfold bulkCorrelatorInsertion
      dsimp only
      rw [ha]
      erw [DirectSum.map_of]
      rfl
    have he0 : bY t =
        DirectSum.of (fun r => Singular.Cohomology ℂ T r) (deg t)
          ((cochainModelComparison ℂ T (deg t)).symm.toLinearEquiv a₄) := by
      dsimp only [bY, quantumPoincareBasis]
      rw [Module.Basis.map_apply, Module.Basis.map_apply, Module.Basis.baseChange_apply,
        Module.Basis.map_apply, ha]
      simp only [DirectSum.coe_congrLinearEquiv]
      change (DirectSum.lmap _)
        ((smoothProjectiveTotalBettiCoefficientComparison Y.over).1
          ((1 : ℂ) ⊗ₜ[ℚ]
            DirectSum.lmap _ (DirectSum.lof ℚ ℕ (fun n => Singular.Cohomology ℚ T n) (deg t) a))) = _
      rw [DirectSum.lmap_lof]
      rw [(smoothProjectiveTotalBettiCoefficientComparison Y.over).2, one_smul]
      let : ∀ n, Module ℚ
          ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
            (ModuleCat.of ℂ (ULift.{0} ℂ)) n).obj (Opposite.op T)) :=
        fun n => Module.compHom _ (algebraMap ℚ ℂ)
      change (DirectSum.lmap _) (DirectSum.lmap _ (DirectSum.lof ℚ ℕ _ (deg t) _)) = _
      rw [DirectSum.lmap_lof]
      change DirectSum.lmap _ (DirectSum.lof ℂ ℕ _ (deg t) _) = _
      rw [DirectSum.lmap_lof]
      have hcc : (@complexCoefficients.{0} (ComplexPoint Y.over) inferInstance (deg t)).1.1 =
          ((rationalToComplexBettiCoefficients T).1.2.1 (deg t)).hom :=
        congrArg Prod.fst (@complexCoefficients.{0} (ComplexPoint Y.over) inferInstance (deg t)).2.1
      rw [hcc, hcomp_iso ℚ, hcomp_iso ℂ]
      rfl
    have he : ec t = DirectSum.of H (deg t) a₄ := by
      rw [show ec t = cupComparison.symm (bY t) from Module.Basis.map_apply _ _ _, he0]
      change DirectSum.lmap _
        (DirectSum.lof ℂ ℕ (fun n => Singular.Cohomology ℂ T n) (deg t)
          ((cochainModelComparison ℂ T (deg t)).symm.toLinearEquiv a₄)) = _
      rw [DirectSum.lmap_lof]
      exact congrArg (DirectSum.of H (deg t))
        ((cochainModelComparison ℂ T (deg t)).symm.toLinearEquiv.symm_apply_apply a₄)
    exact hbulk.trans he.symm
  have hB_eq : B = (poincare_pairing N' Y.over).choose := by
    dsimp only [B, quantumPoincareBasis]
  have heC (r : ℕ) :
      (((Iso.refl _).trans
        ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) r).mapIso
          (Classical.choose (betti_hc_cochain_comparison ℂ)
            (TopCat.of (ComplexPoint Y.over))))).toLinearEquiv :
        (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r).obj
          (Opposite.op (TopCat.of (ComplexPoint Y.over))) ≃ₗ[ℂ]
          Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) r) =
      (cochainModelComparison ℂ T r).symm.toLinearEquiv := by
    rw [hcomp_iso ℂ]
    rfl
  have hint_cup (x y : ⨁ r : ℕ, H r) :
      integration N' Y.over (cupComparison (x * y)) = B (cupComparison x) (cupComparison y) := by
    induction x using DirectSum.induction_on with
    | zero => simp only [zero_mul, map_zero, LinearMap.zero_apply]
    | add x₁ x₂ hx₁ hx₂ => simp only [add_mul, map_add, LinearMap.add_apply, hx₁, hx₂]
    | of p a =>
      induction y using DirectSum.induction_on with
      | zero => simp only [mul_zero, map_zero]
      | add y₁ y₂ hy₁ hy₂ => simp only [mul_add, map_add, hy₁, hy₂]
      | of q b =>
        have hcup := (singularCohomologyCupAlgebra T ℂ).1 p q a b
        have hof (r : ℕ) (z : H r) :
            cupComparison (DirectSum.of H r z) =
              DirectSum.of (fun n => Singular.Cohomology ℂ T n) r
                ((cochainModelComparison ℂ T r).symm.toLinearEquiv z) := by
          change DirectSum.lmap _ (DirectSum.lof ℂ ℕ H r z) = _
          rw [DirectSum.lmap_lof]
          rfl
        rw [hcup, hof (p + q), hof p, hof q, hB_eq]
        have hBval := (poincare_pairing N' Y.over).choose_spec.1 p q
          ((cochainModelComparison ℂ T p).symm.toLinearEquiv a)
          ((cochainModelComparison ℂ T q).symm.toLinearEquiv b)
        rw [hBval]
        dsimp only
        rw [heC (p + q), heC p, heC q]
        have h1 := (cochainModelComparison ℂ T p).symm.toLinearEquiv.symm_apply_apply a
        have h2 := (cochainModelComparison ℂ T q).symm.toLinearEquiv.symm_apply_apply b
        erw [h1, h2]
        rfl
  have hbulk_zero (a : (r : ℕ) → (Fin r → J) → ℂ) (ε : (r : ℕ) → (Fin r → J) → ℤˣ) :
      bulkCoefficient (fun t => (deg t : ℤ)) a ε (0 : J → ℕ) =
        ((ε 0 Fin.elim0 : ℤ) : ℂ) * a 0 Fin.elim0 := by
    unfold bulkCoefficient
    generalize hm0 : (∑ j : J, (0 : J → ℕ) j) = m0
    have hm0' : m0 = 0 := by simpa using hm0.symm
    subst hm0'
    have hfilt :
        Finset.univ.filter (fun ℓ : Fin 0 → J => bulkProfile ℓ = (0 : J → ℕ)) = {Fin.elim0} := by
      ext ℓ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun _ => Subsingleton.elim ℓ Fin.elim0, by rintro rfl; funext x; simp [bulkProfile]⟩
    rw [hfilt, Finset.sum_singleton]
    simp [bulkKoszulSign]
  have hcoeff_c (m : J) :
      bulkCorrelatorCoefficient Y (⇑φ) deg hφ i l m 0 (fun _ => 0) =
        B (cupComparison (ec i * ec l)) (bY m) := by
    unfold bulkCorrelatorCoefficient
    dsimp only
    rw [show (fun _ : Fin (L + 1) => (0 : ℕ)) = (0 : J → ℕ) from rfl, hbulk_zero]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, pow_zero, Units.val_one, Int.cast_one,
      one_mul, Nat.add_zero]
    have happ :
        (Fin.append ![bulkCorrelatorInsertion Y (⇑φ) i, bulkCorrelatorInsertion Y (⇑φ) l,
          bulkCorrelatorInsertion Y (⇑φ) m]
          (fun a : Fin 0 => bulkCorrelatorInsertion Y (⇑φ) a.elim0) : Fin 3 → _) =
          ![ec i, ec l, ec m] := by
      funext t
      fin_cases t <;> exact hins_eq _
    rw [happ]
    have hdeg0 := (degree_zero_primary_correlators Y N').1 (ec i) (ec l) (ec m)
    rw [hdeg0]
    change integration N' Y.over (cupComparison (ec i * ec l * ec m)) = _
    rw [hint_cup (ec i * ec l) (ec m)]
    have hem : cupComparison (ec m) = bY m := by
      rw [show ec m = cupComparison.symm (bY m) from Module.Basis.map_apply _ _ _]
      exact cupComparison.apply_symm_apply (bY m)
    rw [hem]
  have hp := (poincare_pairing N' Y.over).choose_spec
  rw [← hB_eq] at hp
  have hdual_left (t s : Fin (L + 1)) :
      B (dual t) (bY s) = if s = t then (1 : ℂ) else 0 := by
    have hB_canon : B = (canonicalPoincarePairing Y).1 := hB_eq
    rw [hB_canon]
    have hq := quantumPoincareBasis_dual Y φ
    dsimp only [dual, bY]
    generalize (quantumPoincareBasis Y φ).2.1 = d' at hq ⊢
    generalize (quantumPoincareBasis Y φ).1 = b' at hq ⊢
    generalize canonicalPoincarePairing Y = cp at hq ⊢
    rcases cp with ⟨B', hB'⟩
    rw [hq]
    exact LinearMap.BilinForm.apply_dualBasis_left hB' b' t s
  have hsum_dual (v : ⨁ n : ℕ, Singular.Cohomology ℂ T n) :
      ∑ m : Fin (L + 1), B v (bY m) * bY.repr (dual m) k = bY.repr v k := by
    have hv : ∑ m : Fin (L + 1), B v (bY m) • dual m = v := by
      apply sub_eq_zero.mp
      apply hp.2.2.2.2.1
      have hlin : B (∑ m : Fin (L + 1), B v (bY m) • dual m - v) = 0 := by
        apply bY.ext
        intro s
        simp only [map_sub, map_sum, map_smul, LinearMap.sub_apply, LinearMap.sum_apply,
          LinearMap.smul_apply, smul_eq_mul, hdual_left, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sub_self, LinearMap.zero_apply]
      intro y
      simp only [hlin, LinearMap.zero_apply]
    conv_rhs => rw [← hv]
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul,
      Pi.smul_apply, smul_eq_mul]
  have hrepr_map :
      ∀ (b' : Module.Basis J ℂ (⨁ n : ℕ, Singular.Cohomology ℂ T n)) (v : ⨁ r : ℕ, H r),
        b'.repr (cupComparison v) k = (b'.map cupComparison.symm).repr v k := by
    intro b' v
    rw [Module.Basis.map_repr]
    rfl
  calc ∑ m : Fin (L + 1),
          bulkCorrelatorCoefficient Y (⇑φ) deg hφ i l m 0 (fun _ => 0) * bY.repr (dual m) k
      = ∑ m : Fin (L + 1), B (cupComparison (ec i * ec l)) (bY m) * bY.repr (dual m) k :=
        Finset.sum_congr rfl fun m _ => by rw [hcoeff_c m]
    _ = bY.repr (cupComparison (ec i * ec l)) k := hsum_dual (cupComparison (ec i * ec l))
    _ = ec.repr (ec i * ec l) k := hrepr_map bY (ec i * ec l)

end HodgeAtoms
