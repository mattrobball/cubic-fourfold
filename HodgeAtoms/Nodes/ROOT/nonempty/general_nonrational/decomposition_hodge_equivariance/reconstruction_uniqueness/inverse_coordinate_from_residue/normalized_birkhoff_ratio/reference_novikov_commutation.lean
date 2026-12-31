module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.equivariance_clause_public.smoothCenterBlowupVariety_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.reference_novikov_commutation.contracted_solution

import HodgeAtoms.Nodes.def.iritani.ordinary_fourier_solution_value.api
import HodgeAtoms.Nodes.def.iritani.ordinary_fourier_solution_value.raw_term.api
import HodgeAtoms.Nodes.def.iritani.divisor_shifted_fourier_solution_value.uniqueness
import HodgeAtoms.Nodes.def.iritani.master_fourier_source_filtration.base_map_basis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.reference_novikov_commutation.raw_term_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.reference_novikov_commutation.raw_term_block
import HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward_public.properNumericalCurvePushforward
import Mathlib.Algebra.BigOperators.Finprod

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
open HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward
open scoped Classical MonObj

namespace HodgeAtoms

/-- Specialization of the geometric descendant solution at zero base degree and zero
bulk monomial commutes with a pulled-back divisor, in every exceptional and loop
degree. This holds for every centered substitution supported in the base effective
cone, in particular for the normalized inverse coordinate. -/
@[blueprint "birkhoff_reference_novikov_commutation"]
theorem birkhoffReferenceNovikovCommutation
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
    let N := oneCycleGroup X.scheme ⧸ (⨅ L : InvertibleSheaf X.scheme, (oneCyclePairing X.structureMap L).ker)
    let π : Y.over ⟶ X.over := eqToHom (smoothCenterBlowupVariety_over X I r hr hcodim) ≫
      Over.homMk I.blowUpπ rfl
    let expo (d : effectiveNumericalCurveClasses Y.structureMap) : N × ℤ :=
      let e := (masterFourierNovikovExponents X I r hr hcodim g).2.1 d
      (e.1, (ramificationIndex (r : ℤ) (by exact_mod_cast hr) : ℤ) * e.2 2)
    let input (a : H) (q : N × ℤ) (v : J →₀ ℕ) : Polynomial H :=
      if q = 0 ∧ v = 0 then Polynomial.C a else 0
    ∀ (F : N × ℤ → (J →₀ ℕ) → H),
      (∀ q m, F q m ≠ 0 → q.1 ∈ effectiveNumericalCurveClasses X.structureMap) →
      (∀ k : ℤ, F (0, k) 0 = 0) →
      ∀ (ξ : (TopCat.of (ComplexPoint X.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2) (a : H),
      let c := ordinaryCohomologyPullback ℂ (Point.continuousMap π) (DirectSum.of _ 2 ξ)
      ∀ (Ma Mca : N × ℤ → (J →₀ ℕ) → ℤ → H),
        OrdinaryFourierSolutionValue Y degree expo (fun _ => 1) F (input a) Ma →
        OrdinaryFourierSolutionValue Y degree expo (fun _ => 1) F (input (c * a)) Mca →
        ∀ k z : ℤ, Mca (0, k) 0 z = c * Ma (0, k) 0 z := by
  intro Y H N π expo input F hF hF0 ξ a c Ma Mca hMa hMca k z
  let D := effectiveNumericalCurveClasses Y.structureMap
  obtain ⟨B, cor, hin, hvMa⟩ :=
    (ordinaryFourierSolutionValue_def_rawTerm Y degree expo (fun _ => 1) F
      (fun q v => if q = 0 ∧ v = 0 then Polynomial.C a else 0) Ma).mp hMa
  obtain ⟨B', cor', hin', hvMca⟩ :=
    (ordinaryFourierSolutionValue_def_rawTerm Y degree expo (fun _ => 1) F
      (fun q v => if q = 0 ∧ v = 0 then Polynomial.C (c * a) else 0) Mca).mp hMca
  obtain ⟨rfl, rfl⟩ :=
    ordinaryFundamentalSolutionInputs_unique Y B B' cor cor' hin hin'
  -- The blowup morphism and its contraction on the curve class.
  have : IsProper I.blowUpπ := by
    let _ := LocallyOfFiniteType.isLocallyNoetherian X.over.hom
    exact Scheme.IdealSheafData.blowUp.isProper_π _
  have hbase_π : π.left ≫ X.structureMap = Y.structureMap := π.w
  have hπ : π.left = I.blowUpπ := by
    change 𝟙 I.blowUp ≫ I.blowUpπ = _
    exact Category.id_comp _
  have : IsProper π.left := hπ.symm ▸ (inferInstance : IsProper I.blowUpπ)
  obtain ⟨A, hA, ht⟩ := ordinaryFundamentalSolutionInputs_contracted Y X π hbase_π B cor hin
  have hd_of_zero : ∀ d : D, (expo d).1 = 0 →
      properNumericalCurvePushforward π.left hbase_π d.val = 0 := by
    intro d hd
    dsimp only [expo] at hd
    rw [masterFourierNovikovExponents_blowup_apply] at hd
    have heq : properNumericalCurvePushforward π.left hbase_π =
        properNumericalCurvePushforward I.blowUpπ
          (rfl : I.blowUpπ ≫ X.structureMap = Y.structureMap) := by
      congr 1
    rw [heq]
    exact hd
  -- Assemble the finite sums of raw terms.
  obtain ⟨Nbas, b, deg, hbdeg⟩ := exists_homogeneous_basis_ordinaryCohomologyRing Y
  have hvMa' := hvMa Nbas b deg hbdeg (0, k) 0 z
  have hvMca' := hvMca Nbas b deg hbdeg (0, k) 0 z
  let SumTuple := D × ℕ × Fin Nbas × ((N × ℤ) × (J →₀ ℕ)) ×
    List (Fin Nbas × ((N × ℤ) × (J →₀ ℕ)))
  let R (x : H) (t : SumTuple) : H :=
    ordinaryFourierSolutionRawTerm degree expo (fun _ => 1) b deg B cor F
      (fun q v => if q = 0 ∧ v = 0 then Polynomial.C x else 0) (0, k) 0 z t
  let emb (d : D) (i : Fin Nbas) : SumTuple :=
    (d, 0, i, ((0 : N × ℤ), (0 : J →₀ ℕ)), [])
  let block (x : H) (d : D) : H :=
    if expo d = (0, k) then
      if z = 0 then (if d = 0 then x else 0)
      else if z < 0 then (if d = 0 then 0 else B.symm (A d ((-z).toNat - 1) x))
      else 0
    else 0
  have hfin_a : (Function.support (R a)).Finite := by
    simpa only [R] using hvMa'.1
  have hfin_ca : (Function.support (R (c * a))).Finite := by
    simpa only [R] using hvMca'.1
  have hMaVal : Ma (0, k) 0 z = ∑ᶠ t, R a t := by
    simpa only [R] using hvMa'.2
  have hMcaVal : Mca (0, k) 0 z = ∑ᶠ t, R (c * a) t := by
    simpa only [R] using hvMca'.2
  let S : Finset D := (hfin_a.toFinset.image Prod.fst) ∪
    (hfin_ca.toFinset.image Prod.fst)
  have hemb_inj : Set.InjOn (fun p : D × Fin Nbas => emb p.1 p.2)
      ((S ×ˢ (Finset.univ : Finset (Fin Nbas))) : Finset (D × Fin Nbas)) := by
    intro p _ q _ h
    have hd : p.1 = q.1 := congrArg (fun t : SumTuple => t.1) h
    have hi : p.2 = q.2 := by
      have := congrArg (fun t : SumTuple => t.2.2.1) h
      simpa only [emb] using this
    exact Prod.ext hd hi
  have hsub_a : Function.support (R a) ⊆
      ↑((S ×ˢ (Finset.univ : Finset (Fin Nbas))).image
        (fun p : D × Fin Nbas => emb p.1 p.2)) := by
    intro t ht
    have hsup := ordinaryFourierSolutionRawTerm_support_blowup X I r hr hcodim g degree
      F hF hF0 a k z b deg B cor t (Function.mem_support.mp ht)
    obtain ⟨hteq, _⟩ := hsup
    have htemb : emb t.1 t.2.2.1 = t := by simpa only [emb] using hteq.symm
    have hdS : t.1 ∈ S := by
      apply Finset.mem_union_left
      apply Finset.mem_image.mpr
      refine ⟨t, ?_, rfl⟩
      rw [Set.Finite.mem_toFinset]
      exact ht
    refine Finset.mem_image.mpr ⟨(t.1, t.2.2.1), ?_, htemb⟩
    exact Finset.mem_product.mpr ⟨hdS, Finset.mem_univ _⟩
  have hsub_ca : Function.support (R (c * a)) ⊆
      ↑((S ×ˢ (Finset.univ : Finset (Fin Nbas))).image
        (fun p : D × Fin Nbas => emb p.1 p.2)) := by
    intro t ht
    have hsup := ordinaryFourierSolutionRawTerm_support_blowup X I r hr hcodim g degree
      F hF hF0 (c * a) k z b deg B cor t (Function.mem_support.mp ht)
    obtain ⟨hteq, _⟩ := hsup
    have htemb : emb t.1 t.2.2.1 = t := by simpa only [emb] using hteq.symm
    have hdS : t.1 ∈ S := by
      apply Finset.mem_union_right
      apply Finset.mem_image.mpr
      refine ⟨t, ?_, rfl⟩
      rw [Set.Finite.mem_toFinset]
      exact ht
    refine Finset.mem_image.mpr ⟨(t.1, t.2.2.1), ?_, htemb⟩
    exact Finset.mem_product.mpr ⟨hdS, Finset.mem_univ _⟩
  have hinner : ∀ (x : H) (d : D), ∑ i : Fin Nbas, R x (emb d i) = block x d := by
    intro x d
    have h := ordinaryFourierSolutionRawTerm_zero_bulk_sum Y (L := N × ℤ) (J := J)
      degree expo (N := Nbas) b deg B cor A hA F x (0, k) z d
    dsimp only [R, emb, block]
    convert h using 1
    · apply Finset.sum_congr rfl
      intro i _
      congr 1
      funext q v
      exact (ite_eq_ite _ _ _).mpr trivial
    · exact (ite_eq_ite _ _ _).mpr trivial
  have hsum_a' : ∑ᶠ t, R a t = ∑ d ∈ S, block a d := by
    rw [finsum_eq_sum_of_support_subset (R a) hsub_a, Finset.sum_image hemb_inj,
      Finset.sum_product]
    apply Finset.sum_congr rfl
    intro d _
    exact hinner a d
  have hsum_ca' : ∑ᶠ t, R (c * a) t = ∑ d ∈ S, block (c * a) d := by
    rw [finsum_eq_sum_of_support_subset (R (c * a)) hsub_ca, Finset.sum_image hemb_inj,
      Finset.sum_product]
    apply Finset.sum_congr rfl
    intro d _
    exact hinner (c * a) d
  have hblock_mul : ∀ d : D, block (c * a) d = c * block a d := by
    intro d
    dsimp only [block]
    by_cases hexp : expo d = (0, k)
    · rw [ite_eq_left hexp, ite_eq_left hexp]
      by_cases hz0 : z = 0
      · rw [ite_eq_left hz0, ite_eq_left hz0]
        by_cases hd0' : d = 0
        · simp [hd0']
        · simp [hd0']
      · rw [ite_eq_right hz0, ite_eq_right hz0]
        by_cases hzneg : z < 0
        · rw [ite_eq_left hzneg, ite_eq_left hzneg]
          by_cases hd0' : d = 0
          · simp [hd0']
          · rw [ite_eq_right hd0', ite_eq_right hd0']
            have hd_first : (expo d).1 = 0 := by rw [hexp]
            have h := ht d (hd_of_zero d hd_first) ((-z).toNat - 1) ξ a
            exact h
        · rw [ite_eq_right hzneg, ite_eq_right hzneg]; simp
    · rw [ite_eq_right hexp, ite_eq_right hexp]; simp
  calc
    Mca (0, k) 0 z = ∑ d ∈ S, block (c * a) d := by rw [hMcaVal, hsum_ca']
    _ = ∑ d ∈ S, c * block a d := by
      apply Finset.sum_congr rfl
      intro d _
      exact hblock_mul d
    _ = c * ∑ d ∈ S, block a d := by
      rw [Finset.mul_sum]
    _ = c * Ma (0, k) 0 z := by rw [hMaVal, hsum_a']

end HodgeAtoms
