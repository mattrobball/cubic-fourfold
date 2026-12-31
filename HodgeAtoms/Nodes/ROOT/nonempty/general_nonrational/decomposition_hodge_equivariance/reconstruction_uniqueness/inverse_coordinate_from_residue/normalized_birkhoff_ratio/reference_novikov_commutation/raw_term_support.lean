module

public meta import HodgeAtoms.Blueprint.Attr
import TauCeti.Algebra.BigOperators.Group.List
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.ample
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.raw_term
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.raw_term.api
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.api
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.equivariance_clause_public.smoothCenterBlowupVariety_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid_public.effectiveNumericalCurveClasses
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.reference_novikov_commutation.blowup_exponent_effective

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index

namespace HodgeAtoms

open scoped Classical

/-- The support of a nonzero raw term at base exponent `(0, k)`, zero bulk monomial and
loop power `z` is confined to indices `(d, 0, i, ((0, 0), 0), [])` with `expo d = (0, k)`:
the base component of the exponent is effective and the bulk monomial must vanish. -/
theorem ordinaryFourierSolutionRawTerm_support_blowup
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨TauCeti.SplitTorus.groupScheme ℂ (Fin 1),
      projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    {J : Type} [LinearOrder J] (degree : J → ℤ) :
    let Y := smoothCenterBlowupVariety X I r hr hcodim
    let H := OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
    let N := oneCycleGroup X.scheme ⧸
      (⨅ L : InvertibleSheaf X.scheme, (oneCyclePairing X.structureMap L).ker)
    let expo (d : effectiveNumericalCurveClasses Y.structureMap) : N × ℤ :=
      let e := (masterFourierNovikovExponents X I r hr hcodim g).2.1 d
      (e.1, (ramificationIndex (r : ℤ) (by exact_mod_cast hr) : ℤ) * e.2 2)
    ∀ (F : N × ℤ → (J →₀ ℕ) → H)
      (hF : ∀ q m, F q m ≠ 0 → q.1 ∈ effectiveNumericalCurveClasses X.structureMap)
      (hF0 : ∀ k : ℤ, F (0, k) 0 = 0)
      (a : H) (k z : ℤ) {N₀ : ℕ} (b : Module.Basis (Fin N₀) ℂ H) (deg : Fin N₀ → ℕ)
      (B : H ≃ₗ[ℂ] Module.Dual ℂ H)
      (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ → List H → Module.Dual ℂ H)
      (t : effectiveNumericalCurveClasses Y.structureMap × ℕ × Fin N₀ × ((N × ℤ) × (J →₀ ℕ))
          × List (Fin N₀ × ((N × ℤ) × (J →₀ ℕ)))),
      ordinaryFourierSolutionRawTerm degree expo (fun _ => 1) b deg B cor F
        (fun q v => if q = 0 ∧ v = 0 then Polynomial.C a else 0) (0, k) 0 z t ≠ 0 →
      t = (t.1, 0, t.2.2.1, ((0 : N × ℤ), (0 : J →₀ ℕ)), []) ∧ expo t.1 = (0, k) := by
  intro Y H N expo F hF hF0 a k z N₀ b deg B cor t ht
  classical
  obtain ⟨d, j, i, ⟨wL, wV⟩, factors⟩ := t
  rw [ordinaryFourierSolutionRawTerm_def] at ht
  dsimp only at ht
  by_cases hg : (expo d + (List.map Prod.fst ((wL, wV) :: List.map Prod.snd factors)).sum ≠ (0, k) ∨
      (List.map Prod.snd ((wL, wV) :: List.map Prod.snd factors)).sum ≠ 0 ∨
      (j : ℤ) < z ∨ ¬ (List.map Prod.fst factors).Pairwise (· ≤ ·) ∨
      (∃ j', Odd (degree j') ∧ 1 < (0 : J →₀ ℕ) j'))
  · rw [ite_eq_left hg] at ht
    exact (ht rfl).elim
  · rw [ite_eq_right hg] at ht
    push Not at hg
    obtain ⟨hl, hm, hkz, -, -⟩ := hg
    have hl' : expo d + wL + (factors.map fun x => x.2.1).sum = (0, k) := by
      have h := hl
      rw [List.map_cons, List.sum_cons, List.map_map, Function.comp_def] at h
      simpa only [add_assoc] using h
    have hm' : wV + (factors.map fun x => x.2.2).sum = 0 := by
      have h := hm
      rw [List.map_cons, List.sum_cons, List.map_map, Function.comp_def] at h
      exact h
    have hinput : ∀ (q : N × ℤ) (v' : J →₀ ℕ),
        (if q = 0 ∧ v' = 0 then Polynomial.C a else (0 : Polynomial H)).coeff j ≠ 0 →
          q = 0 ∧ v' = 0 ∧ j = 0 := by
      intro q v' h
      by_cases hqv : q = 0 ∧ v' = 0
      · obtain ⟨hq, hv'⟩ := hqv
        rw [ite_eq_left ⟨hq, hv'⟩, Polynomial.coeff_C] at h
        by_cases hj : j = 0
        · exact ⟨hq, hv', hj⟩
        · rw [ite_eq_right hj] at h
          exact (h rfl).elim
      · rw [ite_eq_right hqv, Polynomial.coeff_zero] at h
        exact (h rfl).elim
    have hrep : (if wL = 0 ∧ wV = 0 then Polynomial.C a else
        (0 : Polynomial H)).coeff j ≠ 0 := by
      intro h0
      apply ht
      simp [h0]
    obtain ⟨hwL, hwV, hj⟩ := hinput wL wV hrep
    have hmf : (factors.map fun x => x.2.2).sum = 0 := by
      rw [hwV] at hm'
      simpa using hm' 
    have hfac : ∀ x ∈ factors, F x.2.1 x.2.2 ≠ 0 := by
      intro x hx htx
      have hprod0 : (factors.map fun y => b.repr (F y.2.1 y.2.2) y.1).prod = 0 :=
        List.prod_eq_zero (List.mem_map.mpr ⟨x, hx, by rw [htx]; simp⟩)
      simp only [hprod0, mul_zero, zero_smul] at ht
      exact ht rfl
    have hfacE : ∀ x ∈ factors, x.2.1.1 ∈ effectiveNumericalCurveClasses X.structureMap :=
      fun x hx => hF x.2.1 x.2.2 (hfac x hx)
    have h1 : (expo d).1 + wL.1 +
        (factors.map (fun x : Fin N₀ × ((N × ℤ) × (J →₀ ℕ)) => x.2.1)).sum.1 = 0 :=
      congrArg Prod.fst hl'
    rw [Prod.fst_list_sum,
      show (factors.map (fun x : Fin N₀ × ((N × ℤ) × (J →₀ ℕ)) => x.2.1)).map Prod.fst =
        factors.map fun x => x.2.1.1 from by
        rw [List.map_map]
        rfl] at h1
    have h1' : (expo d).1 + wL.1 + (factors.map fun x => x.2.1.1).sum = 0 := h1
    rw [hwL] at h1'
    have h1'' : (expo d).1 + 0 + (factors.map fun x => x.2.1.1).sum = 0 := h1'
    rw [add_zero] at h1''
    have hsumE : (factors.map fun x => x.2.1.1).sum
        ∈ effectiveNumericalCurveClasses X.structureMap :=
      AddSubmonoid.list_sum_mem _ (fun y hy => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
        exact hfacE x hx)
    have heff : (expo d).1 ∈ effectiveNumericalCurveClasses X.structureMap :=
      masterFourierNovikovExponents_blowup_fst_mem_effective X I r hr hcodim g d
    obtain ⟨hd0, hsum0⟩ := effectiveNumericalCurveClasses_pair_eq_zero X
      (Classical.choice (smoothProjectiveComplexVariety_exists_ample X)) heff hsumE h1''
    have hrw : (factors.attach.map fun y => (⟨y.1.2.1.1, hfacE y.1 y.2⟩ :
        effectiveNumericalCurveClasses X.structureMap)).map Subtype.val =
        factors.map fun y => y.2.1.1 := by
      rw [List.map_map]
      have hcomp : (Subtype.val ∘ (fun y : {x // x ∈ factors} =>
          (⟨y.1.2.1.1, hfacE y.1 y.2⟩ : effectiveNumericalCurveClasses X.structureMap))) =
          ((fun x : Fin N₀ × ((N × ℤ) × (J →₀ ℕ)) => x.2.1.1) ∘ Subtype.val) := by
        funext y
        rfl
      rw [hcomp, ← List.map_map, List.attach_map_subtype_val]
    have hsumE0 : ((factors.attach.map fun y => (⟨y.1.2.1.1, hfacE y.1 y.2⟩ :
        effectiveNumericalCurveClasses X.structureMap)).map Subtype.val).sum = 0 := by
      rw [hrw]
      exact hsum0
    have hzero : ∀ x ∈ factors, x.2.1.1 = 0 := by
      have hlist := effectiveNumericalCurveClasses_list_sum_eq_zero X
        (Classical.choice (smoothProjectiveComplexVariety_exists_ample X))
        (factors.attach.map fun y => (⟨y.1.2.1.1, hfacE y.1 y.2⟩ :
          effectiveNumericalCurveClasses X.structureMap)) hsumE0
      intro x hx
      have hxmem : (⟨x.2.1.1, hfacE x hx⟩ : effectiveNumericalCurveClasses X.structureMap)
          ∈ factors.attach.map (fun y => (⟨y.1.2.1.1, hfacE y.1 y.2⟩ :
            effectiveNumericalCurveClasses X.structureMap)) :=
        List.mem_map.mpr ⟨⟨x, hx⟩, List.mem_attach _ _, rfl⟩
      exact congrArg Subtype.val (hlist _ hxmem)
    have hnil : factors = [] := by
      rcases factors with - | ⟨x, xs⟩
      · rfl
      exfalso
      have hx0 : x.2.1.1 = 0 := hzero x List.mem_cons_self
      have hmcons : x.2.2 + (xs.map fun y => y.2.2).sum = 0 := by
        have h := hmf
        rw [List.map_cons, List.sum_cons] at h
        exact h
      have hx2 : x.2.2 = 0 := by
        refine Finsupp.ext fun jj => ?_
        have hj' := DFunLike.congr_fun hmcons jj
        simp only [Finsupp.add_apply, Finsupp.zero_apply] at hj' ⊢
        have h1 : x.2.2 jj ≤ (x.2.2 + (xs.map fun y => y.2.2).sum) jj := by
          rw [Finsupp.add_apply]
          exact Nat.le_add_right _ _
        omega
      have hx1 : x.2.1 = (0, x.2.1.2) := Prod.ext hx0 rfl
      exact hfac x List.mem_cons_self
        (by rw [hx1, hx2, hF0 x.2.1.2])
    have hfin : expo d = (0, k) := by
      have h2 := hl'
      rw [hwL, hnil] at h2
      simpa using h2
    subst hnil
    subst hj
    refine ⟨?_, hfin⟩
    subst hwL
    subst hwV
    rfl

end HodgeAtoms
