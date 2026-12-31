module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.one_parameter
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
public import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_stage_models
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_stage_algebra
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.bulk_trr_ordinary
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.bulk_qde_trr_plug
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.bulk_trr_sym
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.bulk_trr_swap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.bulk_trr_contract
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.bulk_trr_rotate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.bulk_trr_primary
import HodgeAtoms.Nodes.«def».iritani.borel_algebraic_basis
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.repr_degree
import HodgeAtoms.Nodes.change.geometric_borel_correlator_slot_linear
import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs.cor_complex
import HodgeAtoms.Nodes.change.effective_curve_antidiagonal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.koszul_reorder
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign.api
import Mathlib.Algebra.Order.Antidiag.Prod
import Mathlib.Data.Finset.Sort
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign.monotone.api

public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs.cor_swap
public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open scoped MonObj TensorProduct Manifold ContDiff BigOperators Classical

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "P" => MvPolynomial Bool ℂ

theorem wordTRRParity (A L R C D : ℕ) (i t e : Bool)
    (ha : A % 2 = (R * ((if i then 1 else 0) + (if t then 1 else 0)) + D) % 2)
    (hc : C + D = L * R)
    (hp : (L + (if i then 1 else 0) + (if e then 1 else 0) + (if t then 1 else 0)) % 2 = 0) :
    (A + (if i = true ∧ t = true then 1 else 0) + (if t then L else 0) +
      (if e then 1 + (if i then 1 else 0) + (if t then 1 else 0) + L else 0) +
      (if e then 1 else 0) * R +
      ((if t then L else 0) + (if e then (if i then 1 else 0) +
        (if t then 1 else 0) + L else 0) + (if i = true ∧ t = true then 1 else 0))) % 2 =
    (C + (if e then 1 else 0)) % 2 := by
  have he : (L + (if i then 1 else 0) + (if e then 1 else 0) + (if t then 1 else 0)) * R ≡
      0 * R [MOD 2] := Nat.ModEq.mul_right R hp
  rw [Nat.ModEq, Nat.add_mul, Nat.add_mul, Nat.add_mul, zero_mul] at he
  rw [Nat.mul_comm R] at ha
  cases i <;> cases t <;> cases e <;>
    simp only [Bool.false_eq_true, and_self, and_false, false_and, if_false, if_true,
      Nat.add_mul, zero_mul, one_mul] at ha he hp ⊢ <;> omega

theorem ordinary_word_trr : ∀ (Y : SmoothProjectiveComplexVariety)
      [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom] {N : ℕ}
      (bY : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
      (degY : Fin N → ℕ) (oddY : Fin N → Bool)
      (hoddY : ∀ t, oddY t = decide (degY t % 2 = 1))
      (hbY : ∀ t, ∃ x : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (degY t)),
        bY t = DirectSum.of _ (degY t) x)
      (BY : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
      (corY : effectiveNumericalCurveClasses Y.structureMap → ℕ →
        List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
          Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
      (hInY : OrdinaryFundamentalSolutionInputs Y BY corY)
      [Finset.HasAntidiagonal (effectiveNumericalCurveClasses Y.structureMap)]
      (d' : effectiveNumericalCurveClasses Y.structureMap) (k' : ℕ) (t i : Fin N)
      (wY : List (Fin N))
      (z : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ),
      corY d' (k' + 1) (bY t :: bY i :: wY.map bY) z =
        ∑ dg ∈ Finset.antidiagonal d', ∑ U : Finset (Fin wY.length),
          ((bulkKoszulSign (fun p => ((degY (wY.get p) : ℕ) : ℤ))
              ((U.sort (· ≤ ·) ++ Uᶜ.sort (· ≤ ·)).get) : ℤ) : ℂ) *
            corY dg.2 k' (BY.symm (corY dg.1 0
                (bY t :: bY i :: ((U.sort (· ≤ ·)).map wY.get).map bY)) ::
              ((Uᶜ.sort (· ≤ ·)).map wY.get).map bY) z := by
    intro Y _inst N bY degY oddY hoddY hbY BY corY hInY _instAD d' k' t i wY z
    classical
    have hofFnSort : ∀ {n : ℕ} (U : Finset (Fin n)),
        List.ofFn (U.orderEmbOfFin rfl) = U.sort (· ≤ ·) := by
      intro n U
      apply List.Perm.eq_of_pairwise' (r := (· ≤ ·)) ?_ (Finset.pairwise_sort U _) ?_
      · rw [List.pairwise_ofFn]
        intro i j hij
        exact le_of_lt ((U.orderEmbOfFin rfl).strictMono hij)
      · exact (List.perm_ext_iff_of_nodup (List.nodup_ofFn.mpr
          (U.orderEmbOfFin rfl).injective) (Finset.sort_nodup U _)).mpr (fun x => by
          simp only [List.mem_ofFn, Finset.mem_sort]
          constructor
          · rintro ⟨i, rfl⟩
            have hmem : (U.orderEmbOfFin rfl) i ∈
                Finset.image (U.orderEmbOfFin rfl) Finset.univ :=
              Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
            rwa [Finset.image_orderEmbOfFin_univ U rfl] at hmem
          · intro hx
            rw [← Finset.image_orderEmbOfFin_univ U rfl] at hx
            obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hx
            exact ⟨i, hi⟩)
    have hoddIff : ∀ j, Odd (degY j) ↔ oddY j = true := by
      intro j
      rw [hoddY, decide_eq_true_eq, Nat.odd_iff]
    have hop : ∀ j, (if oddY j = true then (1 : ℕ) else 0) = degY j % 2 := by
      intro j
      by_cases h : Odd (degY j)
      · rw [if_pos ((hoddIff j).mp h), Nat.odd_iff.mp h]
      · have h2 : degY j % 2 ≠ 1 := fun hh => h (Nat.odd_iff.mpr hh)
        have h3 := Nat.mod_two_eq_zero_or_one (degY j)
        rw [if_neg (fun hj => h ((hoddIff j).mpr hj))]
        omega
    have splitCount : ∀ Sf : Finset (Fin wY.length),
        (List.ofFn (wY.get ∘ Sf.orderEmbOfFin rfl)).countP oddY =
          ∑ p ∈ Sf, if oddY (wY.get p) = true then 1 else 0 := by
      intro Sf
      rw [countP_ofFn_eq_sum]
      exact (Finset.sum_image (f := fun p => if oddY (wY.get p) = true then (1 : ℕ) else 0)
        (s := Finset.univ) (Sf.orderEmbOfFin rfl).injective.injOn).symm.trans
        (congrArg (fun U => ∑ p ∈ U, if oddY (wY.get p) = true then (1 : ℕ) else 0)
          (Sf.image_orderEmbOfFin_univ rfl))
    have hsortsub : ∀ Sf : Finset (Fin wY.length),
        (Sf.sort (· ≤ ·)).map wY.get = List.ofFn (wY.get ∘ Sf.orderEmbOfFin rfl) := by
      intro Sf
      rw [← hofFnSort, List.map_ofFn]
    have countSort : ∀ Sf : Finset (Fin wY.length),
        ((Sf.sort (· ≤ ·)).map wY.get).countP oddY =
          ∑ p ∈ Sf, if oddY (wY.get p) = true then 1 else 0 := by
      intro Sf
      rw [hsortsub, splitCount]
    have hcross : ∀ Sf : Finset (Fin wY.length),
        (∑ p ∈ Sf, ∑ q ∈ Sfᶜ,
          if q < p ∧ oddY (wY.get p) = true ∧ oddY (wY.get q) = true then 1 else 0) +
        (∑ p ∈ Sfᶜ, ∑ q ∈ Sf,
          if q < p ∧ oddY (wY.get p) = true ∧ oddY (wY.get q) = true then 1 else 0) =
        (∑ p ∈ Sf, if oddY (wY.get p) = true then 1 else 0) *
        (∑ p ∈ Sfᶜ, if oddY (wY.get p) = true then 1 else 0) := by
      intro Sf
      have hswap2 : (∑ p ∈ Sfᶜ, ∑ q ∈ Sf,
            if q < p ∧ oddY (wY.get p) = true ∧ oddY (wY.get q) = true then 1 else 0) =
          ∑ q ∈ Sf, ∑ p ∈ Sfᶜ,
            if q < p ∧ oddY (wY.get p) = true ∧ oddY (wY.get q) = true then 1 else 0 :=
        Finset.sum_comm
      rw [hswap2, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q hq => ?_
      have hpq : p ≠ q := by
        intro h
        subst h
        exact (Finset.mem_compl.mp hq) hp
      by_cases h1 : q < p
      · have h2 : ¬ p < q := lt_asymm h1
        cases ho1 : oddY (wY.get p) <;> cases ho2 : oddY (wY.get q) <;>
          simp [h1, h2, ho1, ho2]
      · have h2 : p < q := lt_of_le_of_ne (le_of_not_gt h1) hpq
        cases ho1 : oddY (wY.get p) <;> cases ho2 : oddY (wY.get q) <;>
          simp [h1, h2, ho1, ho2]
    have hoddZ : ∀ j : Fin wY.length,
        Odd (((degY (wY.get j) : ℕ) : ℤ)) ↔ oddY (wY.get j) = true := by
      intro j
      rw [Int.odd_natCast]
      exact hoddIff (wY.get j)
    have hsignList : ∀ (l r : List (Fin wY.length)), l.Pairwise (· < ·) → r.Pairwise (· < ·) →
        l.Nodup → r.Nodup → (∀ x ∈ l, ∀ y ∈ r, x ≠ y) →
        bulkKoszulSign (fun p => ((degY (wY.get p) : ℕ) : ℤ)) (l ++ r).get =
          (-1 : ℤ) ^ ((l.map (fun p => (r.map (fun q =>
            if q < p ∧ oddY (wY.get p) = true ∧ oddY (wY.get q) = true then 1 else 0)).sum)).sum) := by
      intro l r hl hr hnl hnr hdisj
      revert hl hnl hdisj
      induction l with
      | nil =>
        intro hl hnl hdisj
        simp only [List.nil_append, List.map_nil, List.sum_nil, pow_zero]
        apply bulkKoszulSign_of_monotone
        intro a b hab
        exact le_of_lt ((List.pairwise_iff_getElem.mp hr) a.val b.val a.isLt b.isLt hab)
      | cons x l ih =>
        intro hl hnl hdisj
        obtain ⟨hxl, hl'⟩ := List.pairwise_cons.mp hl
        have hnl' : l.Nodup := (List.nodup_cons.mp hnl).2
        have hdisj' : ∀ x' ∈ l, ∀ y ∈ r, x' ≠ y :=
          fun x' hx' y hy => hdisj x' (List.mem_cons_of_mem x hx') y hy
        have hget : ((x :: l) ++ r).get = Fin.cons x (l ++ r).get := by
          funext j
          refine Fin.cases ?_ (fun j => ?_) j
          · simp [List.get_cons_zero]
          · simp [List.get_cons_succ]
        have htail2 : ∀ j : Fin (l ++ r).length,
            (Fin.cons (α := fun _ => Fin wY.length) x (l ++ r).get) j.succ =
              (l ++ r).get j :=
          fun j => by simp only [Fin.cons_succ]
        have hcountl : l.countP (fun y => decide (Odd (((degY (wY.get x) : ℕ) : ℤ)) ∧
              Odd (((degY (wY.get y) : ℕ) : ℤ)) ∧ y < x)) = 0 := by
          rw [List.countP_eq_zero]
          intro y hy
          have hnot : ¬ y < x := not_lt.mpr (le_of_lt (hxl y hy))
          simp [hnot]
        have hcountr : ∀ r' : List (Fin wY.length),
            r'.countP (fun y => decide (Odd (((degY (wY.get x) : ℕ) : ℤ)) ∧
                Odd (((degY (wY.get y) : ℕ) : ℤ)) ∧ y < x)) =
              (r'.map (fun q => if q < x ∧ oddY (wY.get x) = true ∧
                oddY (wY.get q) = true then 1 else 0)).sum := by
          intro r'
          induction r' with
          | nil => rfl
          | cons y r' ih2 =>
            rw [List.countP_cons, List.map_cons, List.sum_cons, ih2]
            cases hox : oddY (wY.get x) <;> cases hoy : oddY (wY.get y) <;>
              by_cases h3 : y < x <;>
              simp only [List.get_eq_getElem] at hox hoy ⊢ <;>
              simp [h3, hox, hoy, hoddZ, hoddIff] <;> omega
        rw [hget, bulkKoszulSign_succ]
        simp only [htail2, Fin.cons_zero]
        rw [ih hl' hnl' hdisj']
        have hof : List.ofFn (fun i => (l ++ r).get i) = (l ++ r) := List.ofFn_get _
        refine Eq.trans (congrArg (fun s : List (Fin wY.length) =>
          (-1 : ℤ) ^ s.countP (fun y => decide (Odd (((degY (wY.get x) : ℕ) : ℤ)) ∧
            Odd (((degY (wY.get y) : ℕ) : ℤ)) ∧ y < x)) *
          (-1 : ℤ) ^ ((l.map (fun p => (r.map (fun q =>
            if q < p ∧ oddY (wY.get p) = true ∧ oddY (wY.get q) = true then 1 else 0)).sum)).sum)) hof) ?_
        rw [List.countP_append, hcountl, hcountr r, zero_add, ← pow_add]
        congr 1
    have hsortedlt : ∀ Sf : Finset (Fin wY.length), (Sf.sort (· ≤ ·)).Pairwise (· < ·) := by
      intro Sf
      have hle := Finset.pairwise_sort Sf (· ≤ ·)
      rw [List.pairwise_iff_getElem] at hle ⊢
      intro i j hi hj hij
      have hne : (Sf.sort (· ≤ ·))[i]'hi ≠ (Sf.sort (· ≤ ·))[j]'hj := by
        intro heq
        have hget : (Sf.sort (· ≤ ·)).get ⟨i, hi⟩ = (Sf.sort (· ≤ ·)).get ⟨j, hj⟩ := heq
        have hEqf := (List.Nodup.get_inj_iff (Finset.sort_nodup Sf _)).mp hget
        have hij2 : i = j := congrArg Fin.val hEqf
        omega
      exact lt_of_le_of_ne (hle i j hi hj hij) hne
    have hsignU : ∀ U : Finset (Fin wY.length),
        ((bulkKoszulSign (fun p => ((degY (wY.get p) : ℕ) : ℤ))
            ((U.sort (· ≤ ·) ++ Uᶜ.sort (· ≤ ·)).get) : ℤ) : ℂ) =
          (-1 : ℂ) ^ (∑ p ∈ U, ∑ q ∈ Uᶜ,
            if q < p ∧ oddY (wY.get p) = true ∧ oddY (wY.get q) = true then 1 else 0) := by
      intro U
      have hlist := hsignList (U.sort (· ≤ ·)) (Uᶜ.sort (· ≤ ·))
        (hsortedlt U) (hsortedlt Uᶜ) (Finset.sort_nodup U _) (Finset.sort_nodup Uᶜ _)
        (fun x hx y hy hxy => by
          rw [Finset.mem_sort] at hx hy
          subst hxy
          exact (Finset.mem_compl.mp hy) hx)
      have hcast : ((bulkKoszulSign (fun p => ((degY (wY.get p) : ℕ) : ℤ))
            ((U.sort (· ≤ ·) ++ Uᶜ.sort (· ≤ ·)).get) : ℤ) : ℂ) =
          (-1 : ℂ) ^ (((U.sort (· ≤ ·)).map (fun p => ((Uᶜ.sort (· ≤ ·)).map (fun q =>
            if q < p ∧ oddY (wY.get p) = true ∧ oddY (wY.get q) = true then 1 else 0)).sum)).sum) := by
        rw [hlist]
        simp
      rw [hcast]
      congr 1
      have hsumconv : ∀ (Sf : Finset (Fin wY.length)) (f : Fin wY.length → ℕ),
          ((Sf.sort (· ≤ ·)).map f).sum = ∑ p ∈ Sf, f p := by
        intro Sf f
        rw [← hofFnSort Sf, List.map_ofFn, List.sum_ofFn]
        exact (Finset.sum_image (f := f) (s := Finset.univ)
          (Sf.orderEmbOfFin rfl).injective.injOn).symm.trans
          (congrArg (fun U => ∑ p ∈ U, f p) (Sf.image_orderEmbOfFin_univ rfl))
      rw [hsumconv U]
      exact Finset.sum_congr rfl fun p _ => hsumconv Uᶜ _
    have hopEq : ∀ j, degY j ≡ (if oddY j = true then 1 else 0) [MOD 2] := by
      intro j
      rw [Nat.ModEq, hop j, Nat.mod_mod]
    have hsumEq : ∀ (s : Finset (Fin wY.length)) (f g : Fin wY.length → ℕ),
        (∀ x ∈ s, f x ≡ g x [MOD 2]) → (∑ x ∈ s, f x) ≡ (∑ x ∈ s, g x) [MOD 2] := by
      intro s f g hfg
      induction s using Finset.induction with
      | empty => simp [Nat.ModEq]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact Nat.ModEq.add (hfg a (Finset.mem_insert_self a s))
          (ih (fun x hx => hfg x (Finset.mem_insert_of_mem hx)))
    have hAmod : ∀ Sf : Finset (Fin wY.length),
        (∑ p ∈ Sf, degY (wY.get p) * (degY i + degY t +
          ∑ q ∈ Sfᶜ.filter (· < p), degY (wY.get q))) % 2 =
        ((∑ p ∈ Sf, if oddY (wY.get p) = true then 1 else 0) *
          ((if oddY i = true then 1 else 0) + (if oddY t = true then 1 else 0)) +
        (∑ p ∈ Sf, ∑ q ∈ Sfᶜ,
          if q < p ∧ oddY (wY.get p) = true ∧ oddY (wY.get q) = true then 1 else 0)) % 2 := by
      intro Sf
      have hterm : ∀ p ∈ Sf,
          degY (wY.get p) * (degY i + degY t + ∑ q ∈ Sfᶜ.filter (· < p), degY (wY.get q)) ≡
          (if oddY (wY.get p) = true then 1 else 0) *
            ((if oddY i = true then 1 else 0) + (if oddY t = true then 1 else 0) +
              ∑ q ∈ Sfᶜ.filter (· < p), if oddY (wY.get q) = true then 1 else 0) [MOD 2] := by
        intro p _
        exact Nat.ModEq.mul (hopEq _) (Nat.ModEq.add (Nat.ModEq.add (hopEq i) (hopEq t))
          (hsumEq _ _ _ fun q _ => hopEq _))
      refine Eq.trans (hsumEq Sf _ _ hterm) ?_
      congr 1
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [mul_add]
      congr 1
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases hqp : q < p <;> cases ho1 : oddY (wY.get p) <;>
        cases ho2 : oddY (wY.get q) <;> simp [hqp, ho1, ho2]
    -- Finish hOrd: HTRR_of_adjacent, contract, glue, and the parity comparison.
    have hswapC : ∀ (D : effectiveNumericalCurveClasses Y.structureMap) (n : ℕ)
        (a b : Fin n), b.val = a.val + 1 → ∀ (p ds : Fin n → ℕ)
        (v : Fin n → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ),
        (∀ i, ∃ z, v i = DirectSum.of _ (ds i) z) →
        complexDescendantCorrelator Y n p D v =
          (if Odd (ds a) ∧ Odd (ds b) then (-1 : ℂ) else 1) *
            complexDescendantCorrelator Y n (p ∘ Equiv.swap a b) D (v ∘ Equiv.swap a b) :=
      fun D n a b h p ds v hv => complexDescendantCorrelator_adjacent_swap Y n a b h D p ds v hv
    have hHTRR := ordinaryCor_hTRR_of_adjacent Y bY degY oddY hoddY hbY BY corY hInY hswapC
      d' k' i t wY z false
    have hpowmod : ∀ {x y : ℕ}, x % 2 = y % 2 → (-1 : ℂ) ^ x = (-1 : ℂ) ^ y := by
      intro x y h
      conv_lhs => rw [← Nat.div_add_mod x 2]
      conv_rhs => rw [← Nat.div_add_mod y 2]
      rw [h, pow_add, pow_add, pow_mul]
      simp
    have hT1gen : ∀ (l : List (Fin N ⊕ Fin N)) (L : List (Fin N)) (e : Fin N)
        (r : List (Fin N ⊕ Fin N)) (D : effectiveNumericalCurveClasses Y.structureMap)
        (k'' : ℕ),
        corY D k'' ((l ++ (L.map Sum.inr) ++ [Sum.inr e] ++ r).map
          (Sum.elim (fun e => BY.symm (bY.coord e)) ⇑bY)) =
        ((-1 : ℂ) ^ ((if oddY e = true then 1 else 0) * L.countP oddY)) •
          corY D k'' ((l ++ [Sum.inr e] ++ (L.map Sum.inr) ++ r).map
            (Sum.elim (fun e => BY.symm (bY.coord e)) ⇑bY)) := by
      intro l L
      induction L generalizing l with
      | nil =>
        intro e r D k''
        simp
      | cons a L ih =>
        intro e r D k''
        have hswap := ordinaryCor_hsymList_of_adjacent Y bY degY oddY hoddY hbY BY corY hInY D
          (fun n a b h p ds v hv => complexDescendantCorrelator_adjacent_swap Y n a b h D p ds v hv)
          k'' l (Sum.inr a) (Sum.inr e) ((L.map Sum.inr) ++ r)
        simp only [Sum.elim_inr] at hswap
        have hlist1 : l ++ ((a :: L).map Sum.inr) ++ [Sum.inr e] ++ r =
            (l ++ [Sum.inr a]) ++ (L.map Sum.inr) ++ [Sum.inr e] ++ r := by
          simp [List.append_assoc]
        have hlist2 : (l ++ [Sum.inr a]) ++ [Sum.inr e] ++ (L.map Sum.inr) ++ r =
            l ++ Sum.inr a :: Sum.inr e :: ((L.map Sum.inr) ++ r) := by
          simp [List.append_assoc]
        have hlist3 : l ++ Sum.inr e :: Sum.inr a :: ((L.map Sum.inr) ++ r) =
            l ++ [Sum.inr e] ++ ((a :: L).map Sum.inr) ++ r := by
          simp [List.append_assoc]
        calc corY D k'' ((l ++ ((a :: L).map Sum.inr) ++ [Sum.inr e] ++ r).map
              (Sum.elim (fun e => BY.symm (bY.coord e)) ⇑bY))
            = ((-1 : ℂ) ^ ((if oddY e = true then 1 else 0) * L.countP oddY)) •
              corY D k'' ((l ++ Sum.inr a :: Sum.inr e :: ((L.map Sum.inr) ++ r)).map
                (Sum.elim (fun e => BY.symm (bY.coord e)) ⇑bY)) := by
              rw [hlist1, ih (l ++ [Sum.inr a]) e r D k'', hlist2]
          _ = ((-1 : ℂ) ^ ((if oddY e = true then 1 else 0) * L.countP oddY)) •
              (((-1 : ℂ) ^ (if oddY a ∧ oddY e then 1 else 0)) •
                corY D k'' ((l ++ Sum.inr e :: Sum.inr a :: ((L.map Sum.inr) ++ r)).map
                  (Sum.elim (fun e => BY.symm (bY.coord e)) ⇑bY))) := by
              exact congrArg _ hswap
          _ = ((-1 : ℂ) ^ ((if oddY e = true then 1 else 0) * (a :: L).countP oddY)) •
              corY D k'' ((l ++ [Sum.inr e] ++ ((a :: L).map Sum.inr) ++ r).map
                (Sum.elim (fun e => BY.symm (bY.coord e)) ⇑bY)) := by
              rw [hlist3, smul_smul, ← pow_add]
              congr 1
              rw [List.countP_cons]
              cases ha : oddY a <;> cases he : oddY e <;> simp [ha, he]
    have hT1 : ∀ (L : List (Fin N)) (e : Fin N)
        (D : effectiveNumericalCurveClasses Y.structureMap) (k'' : ℕ) (zz),
        corY D k'' ((L.map ⇑bY) ++ [bY e]) zz =
          ((-1 : ℂ) ^ ((if oddY e = true then 1 else 0) * L.countP oddY)) *
            corY D k'' (bY e :: L.map ⇑bY) zz := by
      intro L e D k'' zz
      have h := hT1gen [] L e [] D k''
      simp only [List.map_append, List.map_map, Function.comp_def, Sum.elim_inr,
        List.nil_append, List.append_nil, List.map_cons, List.map_nil,
        List.singleton_append] at h
      have h2 := DFunLike.congr_fun h zz
      simp only [LinearMap.smul_apply, smul_eq_mul] at h2
      exact h2
    have hT2 : ∀ (U : Finset (Fin wY.length)) (e : Fin N)
        (D : effectiveNumericalCurveClasses Y.structureMap),
        corY D 0 (BY.symm (bY.coord e) :: bY i ::
          ((U.sort (· ≤ ·)).map wY.get).map ⇑bY) (bY t) =
          ((-1 : ℂ) ^ ((if oddY t = true then ((U.sort (· ≤ ·)).map wY.get).countP oddY else 0) +
            (if oddY e = true then (if oddY i = true then 1 else 0) +
              (if oddY t = true then 1 else 0) +
              ((U.sort (· ≤ ·)).map wY.get).countP oddY else 0) +
            (if oddY i = true ∧ oddY t = true then 1 else 0))) *
          corY D 0 (bY t :: bY i :: ((U.sort (· ≤ ·)).map wY.get).map ⇑bY)
            (BY.symm (bY.coord e)) := by
      intro U e D
      obtain ⟨hle, hdual, -⟩ := ordinaryPairing_dual_properties Y bY degY hbY BY corY hInY
      set Lw := (U.sort (· ≤ ·)).map wY.get with hLw
      have hprim := ordinaryCor_primary_trr_of_adjacent Y bY degY oddY hoddY hbY BY corY hInY D
        (fun n a b h p ds v hv => complexDescendantCorrelator_adjacent_swap Y n a b h D p ds v hv)
        Lw.length Lw.get e i t
      simp only [List.ofFn_get] at hprim
      have ho : ∀ w : Fin N ⊕ Fin N, Odd ((Sum.elim
          (fun e => 2 * TopologicalSpace.dim Y.over.left - degY e) degY) w) ↔
          (Sum.elim oddY oddY) w = true :=
        ordinaryCor_ridx_odd Y degY oddY hoddY hle
      have hfreq : ∀ (v : Fin (Lw.length + 3) → Fin N ⊕ Fin N) (a b : Fin (Lw.length + 3)),
          b.val = a.val + 1 →
          complexDescendantCorrelator Y (Lw.length + 3) (fun _ => 0) D
            ((Sum.elim (fun e => BY.symm (bY.coord e)) ⇑bY) ∘ v) =
          (if (Sum.elim oddY oddY) (v a) ∧ (Sum.elim oddY oddY) (v b) then (-1 : ℂ) else 1) *
            complexDescendantCorrelator Y (Lw.length + 3) (fun _ => 0) D
              ((Sum.elim (fun e => BY.symm (bY.coord e)) ⇑bY) ∘ (v ∘ Equiv.swap a b)) := by
        intro v a b hab
        have hvgen : ∀ x : Fin N ⊕ Fin N, ∃ z,
            (Sum.elim (fun e => BY.symm (bY.coord e)) ⇑bY) x =
              DirectSum.of _ ((Sum.elim (fun e => 2 * TopologicalSpace.dim Y.over.left - degY e)
                degY) x) z := by
          intro x
          cases x with
          | inl e => exact hdual e
          | inr e => exact hbY e
        have h := complexDescendantCorrelator_adjacent_swap Y (Lw.length + 3) a b hab D
          (fun _ => 0) (fun j => (Sum.elim (fun e => 2 * TopologicalSpace.dim Y.over.left - degY e)
            degY) (v j)) ((Sum.elim (fun e => BY.symm (bY.coord e)) ⇑bY) ∘ v)
          (fun j => hvgen (v j))
        simpa only [Function.comp_apply, Function.comp_def, ho, Bool.and_eq_true,
          Function.comp_assoc] using h
      have hcountw : (List.ofFn (Sum.inr ∘ Lw.get)).countP (Sum.elim oddY oddY) =
          Lw.countP oddY := by
        have heq : List.ofFn ((Sum.inr : Fin N → Fin N ⊕ Fin N) ∘ Lw.get) =
            Lw.map (Sum.inr : Fin N → Fin N ⊕ Fin N) := by
          rw [← List.map_ofFn, List.ofFn_get]
        rw [heq, List.countP_map]
        congr 1
      have hrot := bulkTRR_rotate_of_adjacent (Sum.elim oddY oddY) (Lw.length + 2)
        (fun v => complexDescendantCorrelator Y (Lw.length + 3) (fun _ => 0) D
          ((Sum.elim (fun e => BY.symm (bY.coord e)) ⇑bY) ∘ v))
        hfreq (Sum.inl e) (Fin.cons (Sum.inr i) (Fin.cons (Sum.inr t)
          (Sum.inr ∘ Lw.get)))
      simp only [List.ofFn_cons, List.countP_cons, Sum.elim_inl, Sum.elim_inr] at hrot
      rw [hcountw] at hrot
      have hmarkL : (Sum.elim (fun e => BY.symm (bY.coord e)) ⇑bY) ∘
            Fin.cons (Sum.inl e) (Fin.cons (Sum.inr i) (Fin.cons (Sum.inr t)
              (Sum.inr ∘ Lw.get))) =
          Fin.cons (BY.symm (bY.coord e)) (Fin.cons (bY i) (Fin.cons (bY t)
            (⇑bY ∘ Lw.get))) := by
        funext x
        refine Fin.cases ?_ (fun x => Fin.cases ?_ (fun x => Fin.cases ?_ (fun x => ?_) x) x) x <;>
          simp only [Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Sum.elim_inl,
            Sum.elim_inr]
      rw [hmarkL] at hrot
      have hcorR : corY D 0 (bY i :: bY t :: Lw.map ⇑bY) (BY.symm (bY.coord e)) =
          complexDescendantCorrelator Y (Lw.length + 3) (fun _ => 0) D
            ((Sum.elim (fun e => BY.symm (bY.coord e)) ⇑bY) ∘
              Fin.snoc (Fin.cons (Sum.inr i) (Fin.cons (Sum.inr t)
                (Sum.inr ∘ Lw.get))) (Sum.inl e)) := by
        have h := ordinaryCorrelator_eq_complexDescendantCorrelator Y BY corY hInY D 0
          (Lw.length + 2) (Fin.cons (bY i) (Fin.cons (bY t) (⇑bY ∘ Lw.get)))
          (BY.symm (bY.coord e))
        rw [List.ofFn_cons, List.ofFn_cons, ← List.map_ofFn, List.ofFn_get] at h
        have hzpow : Fin.snoc (α := fun _ => ℕ) (fun _ : Fin (Lw.length + 2) => 0) (0 : ℕ) =
            (fun _ => 0) := by
          funext j
          refine Fin.lastCases ?_ (fun _ => ?_) j <;> simp
        rw [hzpow] at h
        refine h.trans (congrArg (complexDescendantCorrelator Y (Lw.length + 3)
          (fun _ => 0) D) ?_)
        funext x
        refine Fin.lastCases ?_ (fun x => ?_) x
        · simp
        · simp only [Function.comp_apply, Fin.snoc_castSucc]
          refine Fin.cases ?_ (fun x => Fin.cases ?_ (fun x => ?_) x) x <;>
            simp only [Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Sum.elim_inr]
      have hswapit := ordinaryCor_hsymList_of_adjacent Y bY degY oddY hoddY hbY BY corY hInY D
        (fun n a b h p ds v hv => complexDescendantCorrelator_adjacent_swap Y n a b h D p ds v hv)
        0 [] (Sum.inr i) (Sum.inr t) (Lw.map Sum.inr)
      simp only [List.nil_append, List.map_cons, List.map_map, Function.comp_def,
        Sum.elim_inr, List.map_nil, Bool.and_eq_true] at hswapit
      have hswapit' := DFunLike.congr_fun hswapit (BY.symm (bY.coord e))
      simp only [LinearMap.smul_apply, smul_eq_mul] at hswapit'
      have hsignsq : ∀ n : ℕ, ((-1 : ℂ) ^ n) * ((-1 : ℂ) ^ n) = 1 := by
        intro n
        rw [← pow_add, ← two_mul, pow_mul]
        simp
      calc corY D 0 (BY.symm (bY.coord e) :: bY i :: Lw.map ⇑bY) (bY t)
          = ((-1 : ℂ) ^ (if oddY t = true then Lw.countP oddY else 0)) *
            complexDescendantCorrelator Y (Lw.length + 3) (fun _ => 0) D
              (Fin.cons (BY.symm (bY.coord e)) (Fin.cons (bY i) (Fin.cons (bY t)
                (⇑bY ∘ Lw.get)))) := by
            rw [hprim, ← mul_assoc, hsignsq, one_mul]
        _ = ((-1 : ℂ) ^ ((if oddY t = true then Lw.countP oddY else 0) +
              (if oddY e = true then Lw.countP oddY +
                (if oddY t = true then 1 else 0) + (if oddY i = true then 1 else 0) else 0))) *
            corY D 0 (bY i :: bY t :: Lw.map ⇑bY) (BY.symm (bY.coord e)) := by
            rw [hrot, ← hcorR, pow_add]
            exact (mul_assoc _ _ _).symm
        _ = ((-1 : ℂ) ^ ((if oddY t = true then Lw.countP oddY else 0) +
              (if oddY e = true then (if oddY i = true then 1 else 0) +
                (if oddY t = true then 1 else 0) + Lw.countP oddY else 0) +
              (if oddY i = true ∧ oddY t = true then 1 else 0))) *
            corY D 0 (bY t :: bY i :: Lw.map ⇑bY) (BY.symm (bY.coord e)) := by
            rw [hswapit', ← mul_assoc, ← pow_add]
            congr 2
            by_cases he : oddY e = true <;> by_cases ht : oddY t = true <;>
              by_cases hi : oddY i = true <;> simp [he, ht, hi] <;> omega
    rw [hHTRR]
    have hswapdiag : (Finset.antidiagonal d').image Prod.swap =
        Finset.antidiagonal d' := by
      ext p
      simp only [Finset.mem_image, Finset.HasAntidiagonal.mem_antidiagonal]
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact (add_comm _ _).trans ha
      · intro hp
        exact ⟨p.swap, (add_comm _ _).trans hp, Prod.swap_swap p⟩
    conv_lhs => rw [← hswapdiag,
      Finset.sum_image (fun x _ y _ h => Prod.swap_injective h)]
    refine Finset.sum_congr rfl fun dg _ => ?_
    let hcomplEquiv : Finset (Fin wY.length) ≃ Finset (Fin wY.length) :=
      ⟨fun S => Sᶜ, fun S => Sᶜ, fun S => compl_compl S, fun S => compl_compl S⟩
    refine Eq.trans (Equiv.sum_comp hcomplEquiv _).symm ?_
    refine Finset.sum_congr rfl fun U _ => ?_
    rw [show hcomplEquiv U = Uᶜ from rfl]
    simp only [← hsortsub]
    simp only [compl_compl, Bool.false_eq_true, if_false, add_zero,
      Prod.fst_swap, Prod.snd_swap]
    let L := (U.sort (· ≤ ·)).map wY.get
    let R := (Uᶜ.sort (· ≤ ·)).map wY.get
    let F := corY dg.1 0 (bY t :: bY i :: L.map bY)
    let G : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ →ₗ[ℂ] ℂ :=
      { toFun := fun a => corY dg.2 k' (a :: R.map bY) z
        map_add' := fun a b => by
          exact DFunLike.congr_fun (ordinaryCor_add_insert Y BY corY hInY dg.2 k' [] (R.map bY) a b) z
        map_smul' := fun c a => by
          exact DFunLike.congr_fun (ordinaryCor_smul_insert Y BY corY hInY dg.2 k' [] (R.map bY) c a) z }
    rw [hsignU U]
    change _ = _ * G (BY.symm F)
    rw [ordinaryCor_hglue Y bY degY oddY hoddY hbY BY corY hInY, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases hh : corY dg.1 0 (BY.symm (bY.coord e) :: bY i :: L.map bY) (bY t) = 0
    · have hh' := hT2 U e dg.1
      unfold L at hh
      rw [hh] at hh'
      have hz : F (BY.symm (bY.coord e)) = 0 :=
        (mul_eq_zero.mp hh'.symm).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      simp only [hh, hz, mul_zero, zero_mul]
    have hp : (L.countP oddY + (if oddY i then 1 else 0) + (if oddY e then 1 else 0) +
        (if oddY t then 1 else 0)) % 2 = 0 := by
      by_contra hn
      apply hh
      have hv := ordinaryCor_hvanish Y bY degY oddY hoddY hbY BY corY hInY dg.1 0
        (Sum.inl e :: Sum.inr i :: L.map Sum.inr) (Sum.inr t)
      simp only [List.countP_cons, List.countP_map, List.map_cons, List.map_map,
        Sum.elim_inl, Sum.elim_inr, Function.comp_def] at hv
      exact hv ((Nat.mod_two_eq_zero_or_one _).resolve_left hn)
    have ha := hAmod Uᶜ
    simp only [compl_compl, ← countSort] at ha
    have hc := hcross U
    rw [← countSort, ← countSort] at hc
    have hx := hpowmod (wordTRRParity _ _ _ _ _ (oddY i) (oddY t) (oddY e) ha hc hp)
    rw [hT1 _ e, hT2 U e]
    rw [pow_add, pow_add _ _ ((if oddY e = true then 1 else 0) * _)] at hx
    conv_rhs at hx => rw [pow_add]
    have mul_reorder : ∀ (u v w x y p q : ℂ), u * v * w = x * y →
        u * (v * p) * (w * q) = x * (y * q * p) := by
      intro u v w x y p q h
      calc
        _ = u * v * w * (q * p) := by ac_rfl
        _ = _ := by rw [h]; ac_rfl
    exact mul_reorder _ _ _ _ _
      (corY dg.2 k' (bY e :: R.map bY) z)
      (corY dg.1 0 (bY t :: bY i :: L.map bY) (BY.symm (bY.coord e))) hx

end HodgeAtoms
