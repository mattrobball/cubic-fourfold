module

public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.add_equiv
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_frame
public import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fourier_BC_initial_columns.base_fourier_columns.source_cone
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.api
import HodgeAtoms.Nodes.«def».iritani.master_blowup_ample_divisor
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_rho.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.zero_exponent_exp
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.mem_cones
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.blowup_map_taylor.child3_r_two_q_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_strict_transform_fiber_mem_qw
import Mathlib.RingTheory.HahnSeries.PowerSeries
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.mirror_maps_fixed.base_mirror_origin_fixed.origin_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.mirror_maps_fixed.base_mirror_origin_fixed.origin_split

public noncomputable section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical

namespace HodgeAtoms

open AlgebraicGeometry CategoryTheory
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj DirectSum TensorProduct
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

set_option cleanup.letToHave false

local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

/-- On the inverse q ray, the ordinary solution acts on every chamber input
with nonnegative ray support by left multiplication by the primary exponential. -/
theorem baseMirrorOriginFixed_action
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (n r : ℕ) [SmoothOfRelativeDimension n X.over.hom]
    [SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ X.over.hom)]
    (hr : 2 ≤ r) (hrn : r ≤ n)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    {N : ℕ} (frame : MasterEquivariantFrame X I g N)
    (one : Fin N)
    (P : MasterFourierParameterSpace X I r hr codimension g
      (fun (a : Fin N ×ₗ ℕ) => 2 - (frame.degree a.1 : ℤ) - 2 * (a.2 : ℤ)))
    (hP : GeometricFourierUnitFactorization X I r hr codimension g N
      frame.basis one frame.degree P) :
    let HX := OrdinaryCohomologyRing (ComplexPoint X.over) ℂ
    let τ (k : ℤ) := P.source.primary ((-k) • qExponent _) 0
    let U : PowerSeries (LaurentPolynomial HX) := PowerSeries.mk fun k : ℕ =>
      LaurentPolynomial.C (τ k) * LaurentPolynomial.T (-1)
    let expQ (u : PowerSeries (LaurentPolynomial HX)) :=
      PowerSeries.mk fun k : ℕ => ∑ i ∈ Finset.range (k + 1),
        (i.factorial : ℂ)⁻¹ • PowerSeries.coeff k (u ^ i)
    let J := Fin N ×ₗ ℕ
    let weight (a : J) := 2 - (frame.degree a.1 : ℤ) - 2 * (a.2 : ℤ)
    let ex := (masterFourierNovikovExponents X I r hr codimension g).1
    let C := (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.2.1
    ∀ v bx, OrdinaryFourierSolutionValue X weight ex (fun _ => 1) P.source.primary v bx →
      (∀ l m, l ∉ C → v l m = 0) →
      (∀ k : ℤ, k < 0 → v ((-k) • qExponent _) 0 = 0) →
      ∀ V : PowerSeries (LaurentPolynomial HX),
      (∀ k : ℕ, PowerSeries.coeff k V = Polynomial.toLaurent (v ((-(k : ℤ)) • qExponent _) 0)) →
      ∀ k z : ℤ, bx ((-k) • qExponent _) 0 z =
        if 0 ≤ k then (PowerSeries.coeff k.toNat (expQ U * V)).coeff z else 0 := by
  intro HX τ U expQ J weight ex C v bx hs hv hvneg V hV
  obtain ⟨hneg, ⟨ht0, -⟩, -, -⟩ :=
    baseMirrorOriginFixed_support X I n r hr hrn codimension g frame one P hP
  let NX := oneCycleGroup X.over.left ⧸
    (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)
  let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
  let : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
  let : Smooth X.over.hom := X.smooth
  let : IsProjective X.over.hom := X.projective
  obtain ⟨ω⟩ := (masterBlowup_exists_ample X.over I).2
  obtain ⟨e, D, he, he0, hD, hpt⟩ := baseOrigin_split_cone NX lat.2.1.1 lat.2.1.2.1
    (equivariantCurveLattice_cones ℂ X.over I r hr codimension _ g).1
    (masterSourceCone_add_eq_zero X I r hr codimension g ω)
    (masterFourierBaseOrder_qw_snd_two X I r hr codimension g)
    (BlowupCoefficientRings.blowupStrictTransformFiber_mem_qW ℂ X.over I r hr codimension _ g)
  have hout := ordinaryFourierSolutionValue_addEquiv X e weight ex (fun _ => 1)
    P.source.primary v bx hs
  have hEx (d) : e (ex d) = ((d.val, 0, 0), 0) := by
    unfold ex
    rw [masterFourierNovikovExponents_fst_apply, he0]
  have hτeven (k : ℤ) : ∃ q : ℕ, Even q ∧ ∃ x, τ k = DirectSum.of (fun d : ℕ => ↥((TopCat.of (ComplexPoint X.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d)) q x := by
    by_cases hk : k < 0
    · refine ⟨0, ⟨0, rfl⟩, 0, ?_⟩
      rw [show τ k = 0 from (hneg k hk).1, map_zero]
    let a := 1 + k.toNat * (r - 1)
    refine ⟨a + a, ⟨a, rfl⟩, (τ k) (a + a), ?_⟩
    apply DFinsupp.ext
    intro j
    by_cases hj : j = a + a
    · subst j
      rw [DirectSum.of_eq_same]
    rw [DirectSum.of_eq_of_ne _ _ _ hj]
    by_contra h
    have hd := P.source.primary_degree ((-k) • qExponent NX) 0 j h
    rw [Finsupp.sum_zero_index, add_zero, map_zsmul,
      blowupChart_qExponent_weight X I r hr codimension g, zsmul_eq_mul] at hd
    have hr1 : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
    have hk1 : ((k.toNat : ℕ) : ℤ) = k := by omega
    have heq : (j : ℤ) = (a : ℤ) + a := by
      unfold a
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_mul, hr1, hk1]
      simp only [Int.cast_id] at hd
      linear_combination hd
    omega
  let R := LaurentPolynomial HX
  let ιPS := HahnSeries.ofPowerSeries ℤ R
  have hcoeff : ∀ (u : PowerSeries R) (k : ℤ),
      (ιPS u).coeff k = if 0 ≤ k then PowerSeries.coeff k.toNat u else 0 := by
    intro u k
    unfold ιPS
    split
    next hk =>
      obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hk
      rw [Int.toNat_natCast, HahnSeries.ofPowerSeries_apply_coeff]
    next hk =>
      rw [HahnSeries.ofPowerSeries_apply]
      refine HahnSeries.embDomain_notin_image_support ?_
      rintro ⟨i, -, hi⟩
      have : (i : ℤ) = k := hi
      omega
  have hb := ordinaryFourierSolutionValue_zero_exponent_exp_coeff X weight D hpt
    (fun d => e (ex d)) (fun d => hD _ ((masterFourierNovikovExponents_mem_cones
      X I r hr codimension g).1 d)) (by rw [hEx]; rfl) (by
        intro d hd
        rw [hEx] at hd
        exact Subtype.ext (congrArg Prod.fst hd))
    (fun _ => 1) rfl (fun l => P.source.primary (e.symm l))
    (by
      intro l m hl
      exact (P.source.support _ m (Or.inl (fun h => hl (by
        simpa only [e.apply_symm_apply] using hD (e.symm l) h)))).1)
    (by
      intro k hk
      rw [he]
      rcases hk.eq_or_lt with h | h
      · subst k
        exact ht0
      · exact (hneg k h).1)
    (fun l => v (e.symm l))
    (by
      intro l m hl
      exact hv _ m (fun h => hl (by
        simpa only [e.apply_symm_apply] using hD (e.symm l) h)))
    (fun l => bx (e.symm l)) hout (by intro k; rw [he]; exact hτeven k)
    0 (by intro k hk; rw [he]; exact hvneg k hk) (ιPS V)
    (by
      intro k
      rw [he, hcoeff]
      split
      next hk =>
        exact (hV k.toNat).trans (congrArg (fun j : ℤ => Polynomial.toLaurent (v ((-j) • qExponent NX) 0))
          (Int.toNat_of_nonneg hk))
      next hk =>
        exact ((congrArg Polynomial.toLaurent (hvneg k (by omega))).trans (map_zero _)).symm)
  intro k z
  specialize hb k z
  simp only [he] at hb
  change bx ((-k) • qExponent NX) 0 z = ((ιPS (expQ U) * ιPS V).coeff k).coeff z at hb
  rw [← map_mul, hcoeff] at hb
  refine hb.trans ?_
  split <;> rfl

end HodgeAtoms
