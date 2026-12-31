module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_entries_restricted.fixed_class_polynomiality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.euler_part.betti_round_trip
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_entries_restricted.euler_operator_basis_independent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.nef_degree_raising.correlator_degree_shift_pairing_arbitrary
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.nef_degree_raising.correlator_degree_shift_span_of_pairing
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_slice
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.RingTheory.Finiteness.Lattice
public import TauCeti.RingTheory.NovikovSeries.TopologicalRing

@[expose] public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory Opposite HodgeAtoms.Stack
open scoped DirectSum CategoryTheory TensorProduct

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- The degree-shift for the restricted correlator `c_x` and the restricted
product `⋆_x` on a smooth connected projective surface `Y` of dimension `2`
with `c_1(T_Y)·β ≤ 0` for stable-map curve classes `β`. This is the Lean
statement for `correlator_degree_shift`. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.nef_degree_raising.correlator_degree_shift"]
theorem correlatorDegreeShift
    (Y : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension 2 Y.structureMap]
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hA : IsAmple Y.scheme A) (s m : ℕ) (hms : m ≤ s)
    (φ : Module.Basis (Fin (s + 1)) ℂ (hodgeClassSpaces Y).1.1)
    (deg : Fin (s + 1) → ℕ)
    (hφ : ∀ j, ∃ (p : ℕ)
      (a : HodgeStructure.Pure.hodgeClasses p (pureHodgeStructureDegree Y p)),
      deg j = 2 * p ∧
        (φ j).val = DirectSum.of _ (2 * p) ((complexCoefficients Y.analyticPoint (2 * p)).1.1 a))
    (hunit : (φ 0).val = DirectSum.of _ 0
      (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 0).mapIso
        (singularCochainULiftIso ℂ (TopCat.of Y.analyticPoint)).1).inv.hom
          (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of Y.analyticPoint))))
    (hdeg2 : ∀ i : Fin (s + 1), 1 ≤ i.val → i.val ≤ m → deg i = 2)
    (hdeg : ∀ i : Fin (s + 1), m < i.val → ∃ k : ℕ, 2 ≤ k ∧ deg i = 2 * k)
    (L : ℕ)
    (e : Module.Basis (Fin (L + 1)) ℂ
      (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n))
    (_hc1deg : ∀ i : Fin (s + 1), m < i.val → deg i = 4)
    (hstable : ∀ (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2
        (ComplexPoint Y.over)) (S : Over (Spec (.of ℂ))) [LocallyOfFiniteType S.hom]
        (_x : ComplexPoint S),
      Nonempty (GenusZeroStableMap Y.over n β S) →
      (tangentFirstChernClass Y.over 2).2.2 β ≤ 0)
    (d : ℕ) (γd : Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) d)
    (kα : ℕ) (hkα : kα = 1 ∨ kα = 2)
    (α : Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) (2 * kα)) :
    let V := ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n
    let αT : V := DirectSum.lof ℂ ℕ (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n)
      (2 * kα) α
    let γT : V := DirectSum.lof ℂ ℕ (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n)
      d γd
    let R := TauCeti.NovikovSeries (MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ)
      (↥(effectiveNumericalCurveClasses Y.structureMap))
      (energyOnEffectiveNumericalClasses Y.structureMap A)
    let c := restrictedCorrelatorSeries Y A hA s m φ
    let star := restrictedProduct Y A hA s m hms φ deg hφ hunit hdeg2 hdeg L e
    let toHC := complexBettiToTauCeti (TopCat.of (ComplexPoint Y.over))
    letI : Module R (V ⊗[ℂ] R) := (TensorProduct.comm ℂ R V).symm.toAddEquiv.module R
    (∀ (δT : V) (dnum : ↥(effectiveNumericalCurveClasses Y.structureMap))
        (ex : Option {i : Fin (s + 1) // m < i.val} →₀ ℕ),
      0 < ex none → ((c αT γT δT).coeff dnum) ex = 0) ∧
    (∀ (dd r : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2
        (ComplexPoint Y.over)) (ψidx : Fin r → Fin (s + 1))
      (hψ : ∀ j, m < (ψidx j).val)
      (δd : Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) dd),
      let δdT : V := DirectSum.lof ℂ ℕ
        (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n) dd δd
      let inv : ℂ := primaryCorrelator Y (3 + r) β
        (Fin.append ![toHC αT, toHC γT, toHC δdT]
          (fun j => toHC (restrictedBulkInsertion Y s φ (ψidx j))))
      (inv = 0 ∨
        ((2 * kα + d + dd + 4 * r : ℤ) = 4 + 2 * ((tangentFirstChernClass Y.over 2).2.2 β) + 2 * r ∧
          (dd : ℤ) = 4 - (d : ℤ) - 2 * (kα : ℤ) - 2 * (r : ℤ) +
            2 * ((tangentFirstChernClass Y.over 2).2.2 β)))) ∧
    (∀ (dd r : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2
        (ComplexPoint Y.over)) (ψidx : Fin r → Fin (s + 1))
      (hψ : ∀ j, m < (ψidx j).val)
      (δd : Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) dd),
      let δdT : V := DirectSum.lof ℂ ℕ
        (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n) dd δd
      let inv : ℂ := primaryCorrelator Y (3 + r) β
        (Fin.append ![toHC αT, toHC γT, toHC δdT]
          (fun j => toHC (restrictedBulkInsertion Y s φ (ψidx j))))
      (inv ≠ 0 → (tangentFirstChernClass Y.over 2).2.2 β ≤ 0 ∧
        2 ≤ 2 * (kα : ℤ) + 2 * (r : ℤ) - 2 * ((tangentFirstChernClass Y.over 2).2.2 β) ∧
        (∃ (n : ℕ) (S : Over (Spec (.of ℂ))) (hS : LocallyOfFiniteType S.hom)
            (_x : ComplexPoint S),
          Nonempty (@GenusZeroStableMap Y.over n β S hS)) ∧
        ((4 : ℤ) - (dd : ℤ) = (d : ℤ) + 2 * (kα : ℤ) + 2 * (r : ℤ) -
          2 * ((tangentFirstChernClass Y.over 2).2.2 β)) ∧
        ((d : ℤ) + 2 ≤ 4 - (dd : ℤ)))) ∧
    (∀ (t : ℕ) (ht : t < d + 2) (τ : Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) (4 - t)),
      let τT : V := DirectSum.lof ℂ ℕ
        (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n) (4 - t) τ
      ((canonicalPoincarePairing Y).1.baseChange R)
        ((TensorProduct.comm ℂ R V).symm (star (αT ⊗ₜ[ℂ] (1 : R)) (γT ⊗ₜ[ℂ] (1 : R))))
        ((1 : R) ⊗ₜ[ℂ] τT) = 0) ∧
    (∀ (z : V ⊗[ℂ] R),
        z ∈ Submodule.span R
          { x : V ⊗[ℂ] R | ∃ (γp : Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) d)
              (w : R),
            x = (DirectSum.lof ℂ ℕ
              (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n) d γp)
              ⊗ₜ[ℂ] w } →
        star (αT ⊗ₜ[ℂ] (1 : R)) z ∈
          Submodule.span R
            { x : V ⊗[ℂ] R | ∃ (ξ : V) (w : R),
              (∀ (t : ℕ) (_ : t < d + 2),
                DirectSum.component ℂ ℕ
                  (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n) t ξ = 0) ∧
              x = ξ ⊗ₜ[ℂ] w }) := by
  intro V αT γT R c star toHC
  letI : Module R (V ⊗[ℂ] R) := (TensorProduct.comm ℂ R V).symm.toAddEquiv.module R
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro δT dnum ex hex
    have hcoeff : ((c αT γT δT).coeff dnum) ex =
        restrictedProductCoefficient Y s m
          (fun j => toHC (restrictedBulkInsertion Y s φ j)) dnum
          (toHC αT) (toHC γT) (toHC δT) ex := rfl
    rw [hcoeff]
    unfold restrictedProductCoefficient
    apply div_eq_zero_iff.2
    left
    unfold numericalPrimaryCorrelator
    rw [_root_.sum_apply]
    apply Finset.sum_eq_zero
    intro β hβ
    classical
    let T : TopCat := TopCat.of (ComplexPoint Y.over)
    let HC : ℕ → Type := fun r =>
      ↥(T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)
    let I := Option {i : Fin (s + 1) // m < i.val}
    let vars : List {i : Fin (s + 1) // m < i.val} :=
      (Finset.univ : Finset {i : Fin (s + 1) // m < i.val}).sort (· ≤ ·)
    let unit : ⨁ r : ℕ, HC r :=
      DirectSum.of HC 0 (T.singularCohomologyZeroOne (k := ℂ))
    let blocks (ex : I →₀ ℕ) : List (⨁ r : ℕ, HC r) :=
      List.replicate (ex none) unit ++
        vars.flatMap (fun i => List.replicate (ex (some i)) ((fun j => toHC (restrictedBulkInsertion Y s φ j)) i.val))
    have hmem : unit ∈ blocks ex := by
      apply List.mem_append.2
      left
      exact List.mem_replicate.2 ⟨by omega, rfl⟩
    obtain ⟨j, hj⟩ := List.get_of_mem hmem
    have hlen : 4 ≤ 3 + (blocks ex).length := by
      have hpos2 := List.length_pos_of_mem hmem
      omega
    refine primaryCorrelator_eq_zero_of_unit Y _ hlen β
      (Fin.append ![toHC αT, toHC γT, toHC δT] (blocks ex).get) (Fin.natAdd 3 j) ?_
    rw [Fin.append_right]
    exact hj
  · intro dd r β ψidx hψ δd δdT inv
    have hαTdef : αT = DirectSum.lof ℂ ℕ (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n) (2 * kα) α := rfl
    have hγTdef : γT = DirectSum.lof ℂ ℕ (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n) d γd := rfl
    have hδdTdef : δdT = DirectSum.lof ℂ ℕ (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n) dd δd := rfl
    have htoHC : toHC = complexBettiToTauCeti (TopCat.of (ComplexPoint Y.over)) := rfl
    have hαH : ∃ a : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * kα)),
        toHC αT = DirectSum.of _ (2 * kα) a := by
      refine ⟨(complexBettiCompare _ (2 * kα)).symm α, ?_⟩
      rw [htoHC, hαTdef, DirectSum.lof_eq_of]
      unfold complexBettiToTauCeti
      exact congrLinearEquiv_of _ _ _
    have hγH : ∃ a : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d),
        toHC γT = DirectSum.of _ d a := by
      refine ⟨(complexBettiCompare _ d).symm γd, ?_⟩
      rw [htoHC, hγTdef, DirectSum.lof_eq_of]
      unfold complexBettiToTauCeti
      exact congrLinearEquiv_of _ _ _
    have hδH : ∃ a : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) dd),
        toHC δdT = DirectSum.of _ dd a := by
      refine ⟨(complexBettiCompare _ dd).symm δd, ?_⟩
      rw [htoHC, hδdTdef, DirectSum.lof_eq_of]
      unfold complexBettiToTauCeti
      exact congrLinearEquiv_of _ _ _
    have hbulkH : ∀ j : Fin (s + 1), m < j.val →
        ∃ a : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 4),
          toHC (restrictedBulkInsertion Y s φ j) = DirectSum.of _ 4 a := by
      intro j hj
      obtain ⟨p, a, hdegj, hval⟩ := hφ j
      have hdeg4 : deg j = 4 := _hc1deg j hj
      have hp : p = 2 := by omega
      subst hp
      have hb : restrictedBulkInsertion Y s φ j =
          DirectSum.of (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n) 4
            (((actualComplexPointSingularCohomologyULiftIso Y.over ℂ 4).toLinearEquiv.trans
              (complexBettiCompare (TopCat.of (ComplexPoint Y.over)) 4))
              ((complexCoefficients Y.analyticPoint (2 * 2)).1.1 a)) := by
        unfold restrictedBulkInsertion
        rw [hval]
        unfold complexPointULiftToBetti
        exact congrLinearEquiv_of _ _ _
      refine ⟨(complexBettiCompare (TopCat.of (ComplexPoint Y.over)) 4).symm
        (((actualComplexPointSingularCohomologyULiftIso Y.over ℂ 4).toLinearEquiv.trans
          (complexBettiCompare (TopCat.of (ComplexPoint Y.over)) 4))
          ((complexCoefficients Y.analyticPoint (2 * 2)).1.1 a)), ?_⟩
      rw [htoHC, hb]
      unfold complexBettiToTauCeti
      exact congrLinearEquiv_of _ _ _
    obtain ⟨aα, haα⟩ := hαH
    obtain ⟨aγ, haγ⟩ := hγH
    obtain ⟨aδ, haδ⟩ := hδH
    have hbulk_r : ∀ t : Fin r, ∃ a : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 4),
        toHC (restrictedBulkInsertion Y s φ (ψidx t)) = DirectSum.of _ 4 a := fun t => hbulkH (ψidx t) (hψ t)
    choose b hb using hbulk_r
    classical
    let e0 : Fin (3 + r) → ℕ := Fin.append ![2 * kα, d, dd] (fun _ => 4)
    have hsuppL : ∀ (j : Fin 3) (t : ℕ),
        t ∈ ((Fin.append ![toHC αT, toHC γT, toHC δdT]
          (fun j => toHC (restrictedBulkInsertion Y s φ (ψidx j)))) (Fin.castAdd r j)).support →
        t = e0 (Fin.castAdd r j) := by
      intro j t ht
      fin_cases j
      · simp only [Fin.append_left, Matrix.cons_val_zero, e0, Fin.append_left] at ht ⊢
        rw [haα] at ht
        by_contra hne
        exact (DFinsupp.mem_support_iff.1 ht) (DirectSum.of_eq_of_ne _ _ _ hne)
      · simp only [Fin.append_left, Matrix.cons_val_one, e0, Fin.append_left] at ht ⊢
        rw [haγ] at ht
        by_contra hne
        exact (DFinsupp.mem_support_iff.1 ht) (DirectSum.of_eq_of_ne _ _ _ hne)
      · simp only [Fin.append_left, Matrix.cons_val_two, e0, Fin.append_left] at ht ⊢
        rw [haδ] at ht
        by_contra hne
        exact (DFinsupp.mem_support_iff.1 ht) (DirectSum.of_eq_of_ne _ _ _ hne)
    have hsuppR : ∀ (j : Fin r) (t : ℕ),
        t ∈ ((Fin.append ![toHC αT, toHC γT, toHC δdT]
          (fun j => toHC (restrictedBulkInsertion Y s φ (ψidx j)))) (Fin.natAdd 3 j)).support →
        t = e0 (Fin.natAdd 3 j) := by
      intro j t ht
      simp only [Fin.append_right, e0, Fin.append_right] at ht ⊢
      rw [hb j] at ht
      by_contra hne
      exact (DFinsupp.mem_support_iff.1 ht) (DirectSum.of_eq_of_ne _ _ _ hne)
    have hExists : ∀ i : Fin (3 + r),
        ∃ (n : ℕ) (a : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n)),
          n = e0 i ∧
          (Fin.append ![toHC αT, toHC γT, toHC δdT]
            (fun j => toHC (restrictedBulkInsertion Y s φ (ψidx j)))) i =
            DirectSum.of _ n a := by
      intro i
      refine Fin.addCases (motive := fun i =>
        ∃ (n : ℕ) (a : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n)),
          n = e0 i ∧
          (Fin.append ![toHC αT, toHC γT, toHC δdT]
            (fun j => toHC (restrictedBulkInsertion Y s φ (ψidx j)))) i =
            DirectSum.of _ n a) ?_ ?_ i
      · intro j
        fin_cases j
        · refine ⟨2 * kα, aα, ?_, ?_⟩
          · simp [e0]
          · simp only [Fin.append_left]
            rw [haα]
            rfl
        · refine ⟨d, aγ, ?_, ?_⟩
          · simp [e0]
          · simp only [Fin.append_left]
            rw [haγ]
            rfl
        · refine ⟨dd, aδ, ?_, ?_⟩
          · simp [e0]
          · simp only [Fin.append_left]
            rw [haδ]
            rfl
      · intro j
        refine ⟨4, b j, ?_, ?_⟩
        · simp [e0, Fin.append_right]
        · simp only [Fin.append_right]
          rw [hb j]
    choose n0 a0 hne0 ha0 using hExists
    have hx : (Fin.append ![toHC αT, toHC γT, toHC δdT]
        (fun j => toHC (restrictedBulkInsertion Y s φ (ψidx j)))) =
        (fun i => DirectSum.of _ (n0 i) (a0 i)) := funext ha0
    let hd := Smooth.exists_smoothOfRelativeDimension Y.structureMap
    letI : SmoothOfRelativeDimension hd.choose Y.structureMap := hd.choose_spec
    letI : SmoothOfRelativeDimension hd.choose Y.over.hom := inferInstanceAs (SmoothOfRelativeDimension hd.choose Y.structureMap)
    have hhd : hd.choose = 2 := by
      have hdim2 := SmoothOfRelativeDimension.orderKrullDim_eq_complex
        (f := Y.structureMap) (d := hd.choose)
      have hdim2' := SmoothOfRelativeDimension.orderKrullDim_eq_complex
        (f := Y.structureMap) (d := 2)
      exact_mod_cast hdim2.symm.trans hdim2'
    have hneV : ∀ j : Fin 3, n0 (Fin.castAdd r j) = ![2 * kα, d, dd] j := by
      intro j
      rw [hne0]
      simp only [e0, Fin.append_left]
    have hneR : ∀ j : Fin r, n0 (Fin.natAdd 3 j) = 4 := by
      intro j
      rw [hne0]
      simp only [e0, Fin.append_right]
    have hsum : ((∑ i : Fin (3 + r), n0 i : ℕ) : ℤ) =
        2 * kα + (d : ℤ) + (dd : ℤ) + 4 * (r : ℤ) := by
      rw [Fin.sum_univ_add]
      simp only [hneV, hneR]
      simp [Fin.sum_univ_three]
      push_cast
      ring
    by_cases hinv : inv = 0
    · exact Or.inl hinv
    · right
      have hD0 := (gwInvariants Y).property.2.2.2.1 (3 + r) β n0 a0
      rw [(gwInvariants Y).property.1.2.2.2.1] at hD0
      have heq : (fun i => DirectSum.of _ (n0 i) (a0 i)) =
          (Fin.append ![toHC αT, toHC γT, toHC δdT]
            (fun j => toHC (restrictedBulkInsertion Y s φ (ψidx j)))) := hx.symm
      have hlof : (fun i => DirectSum.lof ℂ ℕ
          (fun r => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) (n0 i) (a0 i)) =
          (fun i => DirectSum.of _ (n0 i) (a0 i)) := by
        funext i
        rw [DirectSum.lof_eq_of]
      have hinv0 : ((∑ i : Fin (3 + r), n0 i : ℕ) : ℤ) =
          2 * ((hd.choose : ℤ) + (tangentFirstChernClass Y.over hd.choose).2.2 β + ((3 + r : ℕ) : ℤ) - 3) := by
        by_contra hne
        apply hinv
        have hconv : inv = primaryCorrelator Y (3 + r) β (fun i => DirectSum.lof ℂ ℕ
            (fun r => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) (n0 i) (a0 i)) :=
          congrArg (primaryCorrelator Y (3 + r) β) (hx.trans hlof.symm)
        exact hconv.trans (hD0 hne)
      rw [hsum] at hinv0
      have hChernDim (D D' : ℕ) [SmoothOfRelativeDimension D Y.over.hom]
          [SmoothOfRelativeDimension D' Y.over.hom] (h : D = D') :
          (tangentFirstChernClass Y.over D).2.2 β =
          (tangentFirstChernClass Y.over D').2.2 β := by
        subst D'
        rfl
      have hChern := hChernDim hd.choose 2 hhd
      rw [hChern] at hinv0
      rw [hhd] at hinv0
      push_cast at hinv0
      constructor
      · push_cast
        linarith
      · push_cast
        linarith
  · intro dd r β ψidx hψ δd δdT inv hinv
    have hαTdef : αT = DirectSum.lof ℂ ℕ (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n) (2 * kα) α := rfl
    have hγTdef : γT = DirectSum.lof ℂ ℕ (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n) d γd := rfl
    have hδdTdef : δdT = DirectSum.lof ℂ ℕ (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n) dd δd := rfl
    have htoHC : toHC = complexBettiToTauCeti (TopCat.of (ComplexPoint Y.over)) := rfl
    have hαH : ∃ a : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * kα)),
        toHC αT = DirectSum.of _ (2 * kα) a := by
      refine ⟨(complexBettiCompare _ (2 * kα)).symm α, ?_⟩
      rw [htoHC, hαTdef, DirectSum.lof_eq_of]
      unfold complexBettiToTauCeti
      exact congrLinearEquiv_of _ _ _
    have hγH : ∃ a : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d),
        toHC γT = DirectSum.of _ d a := by
      refine ⟨(complexBettiCompare _ d).symm γd, ?_⟩
      rw [htoHC, hγTdef, DirectSum.lof_eq_of]
      unfold complexBettiToTauCeti
      exact congrLinearEquiv_of _ _ _
    have hδH : ∃ a : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) dd),
        toHC δdT = DirectSum.of _ dd a := by
      refine ⟨(complexBettiCompare _ dd).symm δd, ?_⟩
      rw [htoHC, hδdTdef, DirectSum.lof_eq_of]
      unfold complexBettiToTauCeti
      exact congrLinearEquiv_of _ _ _
    have hbulkH : ∀ j : Fin (s + 1), m < j.val →
        ∃ a : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 4),
          toHC (restrictedBulkInsertion Y s φ j) = DirectSum.of _ 4 a := by
      intro j hj
      obtain ⟨p, a, hdegj, hval⟩ := hφ j
      have hdeg4 : deg j = 4 := _hc1deg j hj
      have hp : p = 2 := by omega
      subst hp
      have hb : restrictedBulkInsertion Y s φ j =
          DirectSum.of (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n) 4
            (((actualComplexPointSingularCohomologyULiftIso Y.over ℂ 4).toLinearEquiv.trans
              (complexBettiCompare (TopCat.of (ComplexPoint Y.over)) 4))
              ((complexCoefficients Y.analyticPoint (2 * 2)).1.1 a)) := by
        unfold restrictedBulkInsertion
        rw [hval]
        unfold complexPointULiftToBetti
        exact congrLinearEquiv_of _ _ _
      refine ⟨(complexBettiCompare (TopCat.of (ComplexPoint Y.over)) 4).symm
        (((actualComplexPointSingularCohomologyULiftIso Y.over ℂ 4).toLinearEquiv.trans
          (complexBettiCompare (TopCat.of (ComplexPoint Y.over)) 4))
          ((complexCoefficients Y.analyticPoint (2 * 2)).1.1 a)), ?_⟩
      rw [htoHC, hb]
      unfold complexBettiToTauCeti
      exact congrLinearEquiv_of _ _ _
    obtain ⟨aα, haα⟩ := hαH
    obtain ⟨aγ, haγ⟩ := hγH
    obtain ⟨aδ, haδ⟩ := hδH
    have hbulk_r : ∀ t : Fin r, ∃ a : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 4),
        toHC (restrictedBulkInsertion Y s φ (ψidx t)) = DirectSum.of _ 4 a := fun t => hbulkH (ψidx t) (hψ t)
    choose b hb using hbulk_r
    classical
    let e0 : Fin (3 + r) → ℕ := Fin.append ![2 * kα, d, dd] (fun _ => 4)
    have hExists : ∀ i : Fin (3 + r),
        ∃ (n : ℕ) (a : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n)),
          n = e0 i ∧
          (Fin.append ![toHC αT, toHC γT, toHC δdT]
            (fun j => toHC (restrictedBulkInsertion Y s φ (ψidx j)))) i =
            DirectSum.of _ n a := by
      intro i
      refine Fin.addCases (motive := fun i =>
        ∃ (n : ℕ) (a : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n)),
          n = e0 i ∧
          (Fin.append ![toHC αT, toHC γT, toHC δdT]
            (fun j => toHC (restrictedBulkInsertion Y s φ (ψidx j)))) i =
            DirectSum.of _ n a) ?_ ?_ i
      · intro j
        fin_cases j
        · refine ⟨2 * kα, aα, ?_, ?_⟩
          · simp [e0]
          · simp only [Fin.append_left]
            rw [haα]
            rfl
        · refine ⟨d, aγ, ?_, ?_⟩
          · simp [e0]
          · simp only [Fin.append_left]
            rw [haγ]
            rfl
        · refine ⟨dd, aδ, ?_, ?_⟩
          · simp [e0]
          · simp only [Fin.append_left]
            rw [haδ]
            rfl
      · intro j
        refine ⟨4, b j, ?_, ?_⟩
        · simp [e0, Fin.append_right]
        · simp only [Fin.append_right]
          rw [hb j]
    choose n0 a0 hne0 ha0 using hExists
    have hx : (Fin.append ![toHC αT, toHC γT, toHC δdT]
        (fun j => toHC (restrictedBulkInsertion Y s φ (ψidx j)))) =
        (fun i => DirectSum.of _ (n0 i) (a0 i)) := funext ha0
    let hd := Smooth.exists_smoothOfRelativeDimension Y.structureMap
    letI : SmoothOfRelativeDimension hd.choose Y.structureMap := hd.choose_spec
    letI : SmoothOfRelativeDimension hd.choose Y.over.hom := inferInstanceAs (SmoothOfRelativeDimension hd.choose Y.structureMap)
    have hhd : hd.choose = 2 := by
      have hdim2 := SmoothOfRelativeDimension.orderKrullDim_eq_complex
        (f := Y.structureMap) (d := hd.choose)
      have hdim2' := SmoothOfRelativeDimension.orderKrullDim_eq_complex
        (f := Y.structureMap) (d := 2)
      exact_mod_cast hdim2.symm.trans hdim2'
    have hneV : ∀ j : Fin 3, n0 (Fin.castAdd r j) = ![2 * kα, d, dd] j := by
      intro j
      rw [hne0]
      simp only [e0, Fin.append_left]
    have hneR : ∀ j : Fin r, n0 (Fin.natAdd 3 j) = 4 := by
      intro j
      rw [hne0]
      simp only [e0, Fin.append_right]
    have hsum : ((∑ i : Fin (3 + r), n0 i : ℕ) : ℤ) =
        2 * kα + (d : ℤ) + (dd : ℤ) + 4 * (r : ℤ) := by
      rw [Fin.sum_univ_add]
      simp only [hneV, hneR]
      simp [Fin.sum_univ_three]
      push_cast
      ring
    have hD0 := (gwInvariants Y).property.2.2.2.1 (3 + r) β n0 a0
    rw [(gwInvariants Y).property.1.2.2.2.1] at hD0
    have hlof : (fun i => DirectSum.lof ℂ ℕ
        (fun r => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) (n0 i) (a0 i)) =
        (fun i => DirectSum.of _ (n0 i) (a0 i)) := by
      funext i
      rw [DirectSum.lof_eq_of]
    have hinv0 : ((∑ i : Fin (3 + r), n0 i : ℕ) : ℤ) =
        2 * ((hd.choose : ℤ) + (tangentFirstChernClass Y.over hd.choose).2.2 β + ((3 + r : ℕ) : ℤ) - 3) := by
      by_contra hne
      apply hinv
      have hconv : inv = primaryCorrelator Y (3 + r) β (fun i => DirectSum.lof ℂ ℕ
          (fun r => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) (n0 i) (a0 i)) :=
        congrArg (primaryCorrelator Y (3 + r) β) (hx.trans hlof.symm)
      exact hconv.trans (hD0 hne)
    rw [hsum] at hinv0
    have hChernDim (D D' : ℕ) [SmoothOfRelativeDimension D Y.over.hom]
        [SmoothOfRelativeDimension D' Y.over.hom] (h : D = D') :
        (tangentFirstChernClass Y.over D).2.2 β =
        (tangentFirstChernClass Y.over D').2.2 β := by
      subst D'
      rfl
    have hChern := hChernDim hd.choose 2 hhd
    rw [hChern] at hinv0
    rw [hhd] at hinv0
    push_cast at hinv0
    have hex : (∃ (n : ℕ) (S : Over (Spec (.of ℂ))) (hS : LocallyOfFiniteType S.hom)
        (_x : ComplexPoint S),
      Nonempty (@GenusZeroStableMap Y.over n β S hS)) := by
      classical
      have hneEmpty : ¬ IsEmpty ((degreeStableMapProperty Y (3 + r) β).prop
          (⟨op (Over.mk (𝟙 (Spec (CommRingCat.of ℂ))))⟩)).FullSubcategory := by
        intro hEmpty
        apply hinv
        have hEmptyOr : IsEmpty ((degreeStableMapProperty Y (3 + r) β).prop
            (⟨op (Over.mk (𝟙 (Spec (CommRingCat.of ℂ))))⟩)).FullSubcategory ∨
            (β = 0 ∧ 3 + r < 3) := Or.inl hEmpty
        have hCorr := ((empty_and_degree_zero Y (3 + r) β).1 hEmptyOr).2.2
        show primaryCorrelator Y (3 + r) β
          (Fin.append ![toHC αT, toHC γT, toHC δdT]
            (fun j => toHC (restrictedBulkInsertion Y s φ (ψidx j)))) = 0
        rw [hCorr]
        rfl
      have hne : Nonempty ((degreeStableMapProperty Y (3 + r) β).prop
          (⟨op (Over.mk (𝟙 (Spec (CommRingCat.of ℂ))))⟩)).FullSubcategory :=
        not_isEmpty_iff.1 hneEmpty
      obtain ⟨ξ⟩ := hne
      let S0 : Over (Spec (.of ℂ)) := Over.mk (𝟙 (Spec (CommRingCat.of ℂ)))
      letI : LocallyOfFiniteType S0.hom := inferInstanceAs (LocallyOfFiniteType (𝟙 (Spec (.of ℂ))))
      letI : QuasiCompact S0.hom := inferInstanceAs (QuasiCompact (𝟙 (Spec (.of ℂ))))
      refine ⟨3 + r, S0, inferInstance, Over.homMk (𝟙 _) rfl,
        ⟨⟨ξ.obj, degreeStableMapProperty_stable ξ.property⟩, ?_⟩⟩
      have hB := (@arbitraryBaseStableMapHomologicalDegreeSubstack_baseChange.{0} Y (3 + r)).2.1 S0 β
      have h1 : finiteTypeHomologicalDegreeOpen Y.scheme Y.structureMap (3 + r) S0 ξ.obj β = ⊤ := by
        have hdeg := degreeStableMapProperty_degree ξ.property
        rw [hB] at hdeg
        exact hdeg
      exact congrArg TopologicalSpace.Opens.carrier h1
    obtain ⟨nS, SS, hSS, xS, hneS⟩ := hex
    have hc1 : (tangentFirstChernClass Y.over 2).2.2 β ≤ 0 := hstable nS β SS xS hneS
    have hkαZ : (1 : ℤ) ≤ (kα : ℤ) := by
      rcases hkα with rfl | rfl <;> norm_num
    refine ⟨hc1, ?_, ⟨nS, SS, hSS, xS, hneS⟩, ?_, ?_⟩
    · push_cast
      linarith
    · push_cast at hinv0 ⊢
      linarith
    · have h2le : (2 : ℤ) ≤ 2 * (kα : ℤ) + 2 * (r : ℤ) - 2 * ((tangentFirstChernClass Y.over 2).2.2 β) := by linarith
      push_cast at hinv0 ⊢
      linarith
  · intro t ht τ τT
    have hαTdef : αT = DirectSum.lof ℂ ℕ (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n) (2 * kα) α := rfl
    have hγTdef : γT = DirectSum.lof ℂ ℕ (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n) d γd := rfl
    have hτTdef : τT = DirectSum.lof ℂ ℕ (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n) (4 - t) τ := rfl
    have htoHC : toHC = complexBettiToTauCeti (TopCat.of (ComplexPoint Y.over)) := rfl
    let S := restrictedCorrelatorSeries Y A hA s m φ
    have hS : ∃ Tr : V →ₗ[ℂ] V →ₗ[ℂ] V →ₗ[ℂ] R, ∀ x y z, Tr x y z = S x y z := by
      choose Tc hTc using fun (dnum : ↥(effectiveNumericalCurveClasses Y.structureMap))
          (ex : Option {i : Fin (s + 1) // m < i.val} →₀ ℕ) =>
        exists_trilinear_restrictedProductCoefficient Y s m
          (fun j => toHC (restrictedBulkInsertion Y s φ j)) dnum ex
      have hcoef : ∀ (x y z : V) dnum ex,
          MvPowerSeries.coeff ex ((S x y z).coeff dnum) = Tc dnum ex (toHC x) (toHC y) (toHC z) := by
        intro x y z dnum ex
        rw [hTc]
        rfl
      refine exists_trilinear_of_slots S ?_ ?_ ?_ ?_ ?_ ?_ <;> intros <;>
        (apply TauCeti.NovikovSeries.ext; intro dnum; ext ex
         simp [hcoef, TauCeti.NovikovSeries.coeff_add, TauCeti.NovikovSeries.coeff_smul])
    obtain ⟨Tr, hTr⟩ := hS
    have hconstr : (e.constr ℂ (fun a => e.constr ℂ (fun b => e.constr ℂ (fun cc =>
        S (e a) (e b) (e cc))))) = Tr := by
      refine e.ext fun a => e.ext fun b => e.ext fun cc => ?_
      simp [hTr]
    have hpair : ((canonicalPoincarePairing Y).1.baseChange R)
        ((TensorProduct.comm ℂ R V).symm (star (αT ⊗ₜ[ℂ] (1 : R)) (γT ⊗ₜ[ℂ] (1 : R))))
        ((1 : R) ⊗ₜ[ℂ] τT) = S αT γT τT := by
      have hstar : star = restrictedFiniteDualProduct e (canonicalPoincarePairing Y).1
          (canonicalPoincarePairing Y).2
          (e.constr ℂ (fun a => e.constr ℂ (fun b => e.constr ℂ (fun cc =>
            S (e a) (e b) (e cc))))) := rfl
      have hp := restrictedFiniteDualProduct_pairing_arbitrary e (canonicalPoincarePairing Y).1
        (canonicalPoincarePairing Y).2
        (e.constr ℂ (fun a => e.constr ℂ (fun b => e.constr ℂ (fun cc =>
          S (e a) (e b) (e cc)))))
        αT γT τT
      have hprod : star (αT ⊗ₜ[ℂ] (1 : R)) (γT ⊗ₜ[ℂ] (1 : R))
          = restrictedFiniteDualProduct e (canonicalPoincarePairing Y).1
            (canonicalPoincarePairing Y).2
            (e.constr ℂ (fun a => e.constr ℂ (fun b => e.constr ℂ (fun cc =>
              S (e a) (e b) (e cc)))))
            (αT ⊗ₜ[ℂ] (1 : R)) (γT ⊗ₜ[ℂ] (1 : R)) := by
        rw [hstar]
      have hpairEq : ((canonicalPoincarePairing Y).1.baseChange R)
            ((TensorProduct.comm ℂ R V).symm (star (αT ⊗ₜ[ℂ] (1 : R)) (γT ⊗ₜ[ℂ] (1 : R))))
            ((1 : R) ⊗ₜ[ℂ] τT)
          = ((canonicalPoincarePairing Y).1.baseChange R)
            ((TensorProduct.comm ℂ R V).symm (restrictedFiniteDualProduct e (canonicalPoincarePairing Y).1
              (canonicalPoincarePairing Y).2
              (e.constr ℂ (fun a => e.constr ℂ (fun b => e.constr ℂ (fun cc =>
                S (e a) (e b) (e cc))))) (αT ⊗ₜ[ℂ] (1 : R)) (γT ⊗ₜ[ℂ] (1 : R))))
            ((1 : R) ⊗ₜ[ℂ] τT) :=
        congrArg (fun w : V ⊗[ℂ] R =>
          ((canonicalPoincarePairing Y).1.baseChange R)
            ((TensorProduct.comm ℂ R V).symm w)
            ((1 : R) ⊗ₜ[ℂ] τT)) hprod
      rw [hpairEq]
      exact hp.trans ((congrArg (fun T => T αT γT τT) hconstr).trans (hTr αT γT τT))
    rw [hpair]
    have hαH : ∃ a : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * kα)),
        toHC αT = DirectSum.of _ (2 * kα) a := by
      refine ⟨(complexBettiCompare _ (2 * kα)).symm α, ?_⟩
      rw [htoHC, hαTdef, DirectSum.lof_eq_of]
      unfold complexBettiToTauCeti
      exact congrLinearEquiv_of _ _ _
    have hγH : ∃ a : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d),
        toHC γT = DirectSum.of _ d a := by
      refine ⟨(complexBettiCompare _ d).symm γd, ?_⟩
      rw [htoHC, hγTdef, DirectSum.lof_eq_of]
      unfold complexBettiToTauCeti
      exact congrLinearEquiv_of _ _ _
    have hτH : ∃ a : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (4 - t)),
        toHC τT = DirectSum.of _ (4 - t) a := by
      refine ⟨(complexBettiCompare _ (4 - t)).symm τ, ?_⟩
      rw [htoHC, hτTdef, DirectSum.lof_eq_of]
      unfold complexBettiToTauCeti
      exact congrLinearEquiv_of _ _ _
    have hbulkH : ∀ j : Fin (s + 1), m < j.val →
        ∃ a : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 4),
          toHC (restrictedBulkInsertion Y s φ j) = DirectSum.of _ 4 a := by
      intro j hj
      obtain ⟨p, a, hdegj, hval⟩ := hφ j
      have hdeg4 : deg j = 4 := _hc1deg j hj
      have hp : p = 2 := by omega
      subst hp
      have hb : restrictedBulkInsertion Y s φ j =
          DirectSum.of (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n) 4
            (((actualComplexPointSingularCohomologyULiftIso Y.over ℂ 4).toLinearEquiv.trans
              (complexBettiCompare (TopCat.of (ComplexPoint Y.over)) 4))
              ((complexCoefficients Y.analyticPoint (2 * 2)).1.1 a)) := by
        unfold restrictedBulkInsertion
        rw [hval]
        unfold complexPointULiftToBetti
        exact congrLinearEquiv_of _ _ _
      refine ⟨(complexBettiCompare (TopCat.of (ComplexPoint Y.over)) 4).symm
        (((actualComplexPointSingularCohomologyULiftIso Y.over ℂ 4).toLinearEquiv.trans
          (complexBettiCompare (TopCat.of (ComplexPoint Y.over)) 4))
          ((complexCoefficients Y.analyticPoint (2 * 2)).1.1 a)), ?_⟩
      rw [htoHC, hb]
      unfold complexBettiToTauCeti
      exact congrLinearEquiv_of _ _ _
    obtain ⟨aα, haα⟩ := hαH
    obtain ⟨aγ, haγ⟩ := hγH
    obtain ⟨aτ, haτ⟩ := hτH
    have hS0 : S αT γT τT = 0 := by
      apply TauCeti.NovikovSeries.ext
      intro dnum
      ext ex
      by_cases hex0 : 0 < ex none
      · have hcoeff : (MvPowerSeries.coeff ex) ((S αT γT τT).coeff dnum) =
            restrictedProductCoefficient Y s m
              (fun j => toHC (restrictedBulkInsertion Y s φ j)) dnum
              (toHC αT) (toHC γT) (toHC τT) ex := rfl
        rw [hcoeff]
        unfold restrictedProductCoefficient
        apply div_eq_zero_iff.2
        left
        unfold numericalPrimaryCorrelator
        rw [_root_.sum_apply]
        apply Finset.sum_eq_zero
        intro β hβ
        classical
        let T : TopCat := TopCat.of (ComplexPoint Y.over)
        let HC : ℕ → Type := fun r =>
          ↥(T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)
        let I := Option {i : Fin (s + 1) // m < i.val}
        let vars : List {i : Fin (s + 1) // m < i.val} :=
          (Finset.univ : Finset {i : Fin (s + 1) // m < i.val}).sort (· ≤ ·)
        let unit : ⨁ r : ℕ, HC r :=
          DirectSum.of HC 0 (T.singularCohomologyZeroOne (k := ℂ))
        let blocks (ex : I →₀ ℕ) : List (⨁ r : ℕ, HC r) :=
          List.replicate (ex none) unit ++
            vars.flatMap (fun i => List.replicate (ex (some i)) ((fun j => toHC (restrictedBulkInsertion Y s φ j)) i.val))
        have hmem : unit ∈ blocks ex := by
          apply List.mem_append.2
          left
          exact List.mem_replicate.2 ⟨by omega, rfl⟩
        obtain ⟨j, hj⟩ := List.get_of_mem hmem
        have hlen : 4 ≤ 3 + (blocks ex).length := by
          have hpos2 := List.length_pos_of_mem hmem
          omega
        refine primaryCorrelator_eq_zero_of_unit Y _ hlen β
          (Fin.append ![toHC αT, toHC γT, toHC τT] (blocks ex).get) (Fin.natAdd 3 j) ?_
        rw [Fin.append_right]
        exact hj
      · have hex0' : ex none = 0 := by omega
        have hcoeff : (MvPowerSeries.coeff ex) ((S αT γT τT).coeff dnum) =
            restrictedProductCoefficient Y s m
              (fun j => toHC (restrictedBulkInsertion Y s φ j)) dnum
              (toHC αT) (toHC γT) (toHC τT) ex := rfl
        rw [hcoeff]
        unfold restrictedProductCoefficient
        apply div_eq_zero_iff.2
        left
        unfold numericalPrimaryCorrelator
        rw [_root_.sum_apply]
        apply Finset.sum_eq_zero
        intro β hβ
        have hrep : β ∈ representedStableMapHomologyClasses Y.over dnum :=
          (Set.Finite.mem_toFinset (representedStableMapHomologyClasses_finite Y dnum)).1 hβ
        obtain ⟨nrep, Frep, _⟩ := hrep
        have hc1le : (tangentFirstChernClass Y.over 2).2.2 β ≤ 0 := by
          letI : LocallyOfFiniteType (Over.mk (𝟙 (Spec (.of ℂ)))).hom :=
            inferInstanceAs (LocallyOfFiniteType (𝟙 (Spec (.of ℂ))))
          apply hstable nrep β (Over.mk (𝟙 (Spec (.of ℂ)))) (Over.homMk (𝟙 _) rfl)
          exact ⟨Frep⟩
        classical
        let T1 : TopCat := TopCat.of (ComplexPoint Y.over)
        let HC1 : ℕ → Type := fun r =>
          ↥(T1.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)
        let vars1 : List {i : Fin (s + 1) // m < i.val} :=
          (Finset.univ : Finset {i : Fin (s + 1) // m < i.val}).sort (· ≤ ·)
        let unit1 : ⨁ r : ℕ, HC1 r :=
          DirectSum.of HC1 0 (T1.singularCohomologyZeroOne (k := ℂ))
        let blocks : (Option {i : Fin (s + 1) // m < i.val} →₀ ℕ) → List (⨁ r : ℕ, HC1 r) :=
          fun ex => List.replicate (ex none) unit1 ++
            vars1.flatMap (fun i => List.replicate (ex (some i)) ((fun j => toHC (restrictedBulkInsertion Y s φ j)) i.val))
        let e1 : Fin (3 + (blocks ex).length) → ℕ :=
          Fin.append ![2 * kα, d, 4 - t] (fun _ => 4)
        have hExists1 : ∀ i : Fin (3 + (blocks ex).length),
            ∃ (n : ℕ) (a : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n)),
              n = e1 i ∧
              (Fin.append ![toHC αT, toHC γT, toHC τT] (blocks ex).get) i =
                DirectSum.of _ n a := by
          intro i
          refine Fin.addCases (motive := fun i =>
            ∃ (n : ℕ) (a : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n)),
              n = e1 i ∧
              (Fin.append ![toHC αT, toHC γT, toHC τT] (blocks ex).get) i =
                DirectSum.of _ n a) ?_ ?_ i
          · intro j
            fin_cases j
            · refine ⟨2 * kα, aα, ?_, ?_⟩
              · simp [e1]
              · simp only [Fin.append_left]
                rw [haα]
                rfl
            · refine ⟨d, aγ, ?_, ?_⟩
              · simp [e1]
              · simp only [Fin.append_left]
                rw [haγ]
                rfl
            · refine ⟨4 - t, aτ, ?_, ?_⟩
              · simp [e1]
              · simp only [Fin.append_left]
                rw [haτ]
                rfl
          · intro j
            have hjmem : (blocks ex).get j ∈ blocks ex := (blocks ex).get_mem j
            simp only [blocks, List.mem_append, List.mem_replicate, List.mem_flatMap] at hjmem
            rcases hjmem with ⟨hne, _⟩ | ⟨i, _, _, hget⟩
            · exact (hne hex0').elim
            · obtain ⟨aa, haa⟩ := hbulkH i.1 i.2
              refine ⟨4, aa, ?_, ?_⟩
              · simp [e1, Fin.append_right]
              · simp only [Fin.append_right, blocks]
                rw [hget]
                exact haa
        choose n1 a1 hne1 ha1 using hExists1
        have hx1 : (Fin.append ![toHC αT, toHC γT, toHC τT] (blocks ex).get) =
            (fun i => DirectSum.of _ (n1 i) (a1 i)) := funext ha1
        let hd1 := Smooth.exists_smoothOfRelativeDimension Y.structureMap
        letI : SmoothOfRelativeDimension hd1.choose Y.structureMap := hd1.choose_spec
        letI : SmoothOfRelativeDimension hd1.choose Y.over.hom := inferInstanceAs (SmoothOfRelativeDimension hd1.choose Y.structureMap)
        have hhd1 : hd1.choose = 2 := by
          have hdim2 := SmoothOfRelativeDimension.orderKrullDim_eq_complex
            (f := Y.structureMap) (d := hd1.choose)
          have hdim2' := SmoothOfRelativeDimension.orderKrullDim_eq_complex
            (f := Y.structureMap) (d := 2)
          exact_mod_cast hdim2.symm.trans hdim2'
        have hneV1 : ∀ j : Fin 3, n1 (Fin.castAdd (blocks ex).length j) = ![2 * kα, d, 4 - t] j := by
          intro j
          rw [hne1]
          simp only [e1, Fin.append_left]
        have hneR1 : ∀ j : Fin (blocks ex).length, n1 (Fin.natAdd 3 j) = 4 := by
          intro j
          rw [hne1]
          simp only [e1, Fin.append_right]
        have hsum1 : ((∑ i : Fin (3 + (blocks ex).length), n1 i : ℕ) : ℤ) =
            2 * kα + (d : ℤ) + ((4 - t : ℕ) : ℤ) + 4 * (((blocks ex).length : ℕ) : ℤ) := by
          rw [Fin.sum_univ_add]
          simp only [hneV1, hneR1]
          simp [Fin.sum_univ_three]
          push_cast
          ring
        have hD0 := (gwInvariants Y).property.2.2.2.1 (3 + (blocks ex).length) β n1 a1
        rw [(gwInvariants Y).property.1.2.2.2.1] at hD0
        have hlof1 : (fun i => DirectSum.lof ℂ ℕ
            (fun r => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) (n1 i) (a1 i)) =
            (fun i => DirectSum.of _ (n1 i) (a1 i)) := by
          funext i
          rw [DirectSum.lof_eq_of]
        have hconv1 : primaryCorrelator Y (3 + (blocks ex).length) β
            (Fin.append ![toHC αT, toHC γT, toHC τT] (blocks ex).get) =
            primaryCorrelator Y (3 + (blocks ex).length) β (fun i => DirectSum.lof ℂ ℕ
              (fun r => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) (n1 i) (a1 i)) :=
          congrArg (primaryCorrelator Y (3 + (blocks ex).length) β) (hx1.trans hlof1.symm)
        rw [hconv1]
        apply hD0
        rw [hsum1]
        have hChernDim1 (D D' : ℕ) [SmoothOfRelativeDimension D Y.over.hom]
            [SmoothOfRelativeDimension D' Y.over.hom] (h : D = D') :
            (tangentFirstChernClass Y.over D).2.2 β =
            (tangentFirstChernClass Y.over D').2.2 β := by
          subst D'
          rfl
        have hChern1 := hChernDim1 hd1.choose 2 hhd1
        rw [hChern1]
        rw [hhd1]
        intro heq
        push_cast at heq
        have hkαZ1 : (1 : ℤ) ≤ (kα : ℤ) := by
          rcases hkα with rfl | rfl <;> norm_num
        by_cases ht4 : t ≤ 4
        · have hcast : ((4 - t : ℕ) : ℤ) = 4 - (t : ℤ) := by
            rw [Nat.cast_sub ht4]
            norm_num
          rw [hcast] at heq
          omega
        · have hcast : ((4 - t : ℕ) : ℤ) = 0 := by
            rw [Nat.sub_eq_zero_of_le (by omega : 4 ≤ t)]
            norm_num
          rw [hcast] at heq
          omega
    exact hS0
  · intro z hz
    exact correlatorDegreeShift_span_of_pairing Y A hA s m hms φ deg hφ hunit hdeg2 hdeg L e
      _hc1deg hstable d kα hkα α
      (fun γp t ht τ =>
        correlatorDegreeShift_pairing_arbitrary Y A hA s m hms φ deg hφ hunit hdeg2 hdeg L e
          _hc1deg hstable d kα hkα α γp t ht τ) z hz

end HodgeAtoms
