module

public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_frame
public import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.api
import HodgeAtoms.Nodes.«def».iritani.master_blowup_ample_divisor
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_rho.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.mem_cones
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.mirror_maps_fixed.base_mirror_origin_fixed.origin_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.mirror_maps_fixed.base_mirror_origin_fixed.origin_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.mirror_maps_fixed.base_mirror_origin_fixed.origin_constant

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

/-- The constant column through a cohomology class is given on the inverse q ray
by the primary exponential times that class. -/
theorem baseMirrorOriginFixed_constant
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
    let ex := masterFourierNovikovExponents X I r hr codimension g
    ∀ a : HX, ∃ Ma, OrdinaryFourierSolutionValue X weight ex.1 (fun _ => 1)
          P.source.primary (fun d m => if d = 0 ∧ m = 0 then Polynomial.C a else 0) Ma ∧
        ∀ (k z : ℤ), Ma ((-k) • qExponent _) 0 z =
          if 0 ≤ k then ((PowerSeries.coeff k.toNat (expQ U)).coeff z) * a else 0 := by
  intro HX τ U expQ J weight ex a
  obtain ⟨hneg, ⟨ht0, -⟩, -, -⟩ :=
    baseMirrorOriginFixed_support X I n r hr hrn codimension g frame one P hP
  let NX := oneCycleGroup X.over.left ⧸
    (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)
  let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
  let : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
  let : Smooth X.over.hom := X.smooth
  let : IsProjective X.over.hom := X.projective
  obtain ⟨ω⟩ := (masterBlowup_exists_ample X.over I).2
  let C := lat.2.1.2.1
  obtain ⟨ρ, -, hp, hf, -⟩ := exists_masterFourierBaseOrderLattice X I r hr codimension g ω
  have hi : Function.Injective ex.1 := by
    intro d d' hd
    unfold ex at hd
    rw [masterFourierNovikovExponents_fst_apply, masterFourierNovikovExponents_fst_apply] at hd
    exact Subtype.ext (congrArg Prod.fst hd)
  have h0 : P.source.primary 0 0 = 0 := by
    simpa only [neg_zero, zero_zsmul] using ht0
  obtain ⟨Ma, hMa⟩ := baseOrigin_constant_solution X (J := J) (one, 0) C ρ hp hf
    lat.1.2.2.2 (equivariantCurveLattice_degree_even ℂ X.over I r hr codimension _ g)
    weight ex.1 hi (masterFourierNovikovExponents_mem_cones X I r hr codimension g).1
    P.source h0 a
  have hcv : ∀ w w' : _ → (J →₀ ℕ) → Polynomial HX, (∀ l m, w l m = w' l m) →
      OrdinaryFourierSolutionValue X weight ex.1 (fun _ => 1) P.source.primary w Ma →
      OrdinaryFourierSolutionValue X weight ex.1 (fun _ => 1) P.source.primary w' Ma := by
    intro w w' h h'
    obtain rfl : w = w' := funext fun l => funext fun m => h l m
    exact h'
  refine ⟨Ma, hcv _ _ (fun l m => by by_cases h : l = 0 ∧ m = 0 <;> simp [h]) hMa, ?_⟩
  let v (l : NX × (Fin 3 → ℤ)) (m : J →₀ ℕ) :=
    if l = 0 ∧ m = 0 then Polynomial.C a else 0
  have hq (k : ℤ) (hk : k ≠ 0) : (-k) • qExponent NX ≠ 0 := by
    intro h
    have h2 := congrArg (fun x : NX × (Fin 3 → ℤ) => x.2 2) h
    exact hk (by simpa [qExponent] using h2)
  have hv (l m) (hl : l ∉ C) : v l m = 0 := by
    unfold v
    rw [ite_eq_right]
    rintro ⟨rfl, -⟩
    exact hl C.zero_mem
  have hnegv (k : ℤ) (hk : k < 0) : v ((-k) • qExponent NX) 0 = 0 :=
    ite_eq_right (fun h => hq k hk.ne h.1)
  have hV (k : ℕ) : PowerSeries.coeff k (PowerSeries.C (LaurentPolynomial.C a)) =
      Polynomial.toLaurent (v ((-(k : ℤ)) • qExponent NX) 0) := by
    by_cases hk : k = 0
    · subst k
      simp [v, Polynomial.toLaurent_C]
    · have hne := hq k (by omega)
      unfold v
      rw [PowerSeries.coeff_C, ite_eq_right hk, ite_eq_right (fun h => hne h.1), map_zero]
  have hMv : OrdinaryFourierSolutionValue X weight ex.1 (fun _ => 1) P.source.primary v Ma := by
    refine hcv _ _ (fun l m => ?_) hMa
    unfold v
    split_ifs <;> rfl
  have hact := baseMirrorOriginFixed_action X I n r hr hrn codimension g frame one P hP
    v Ma hMv hv hnegv _ hV
  intro k z
  rw [hact, PowerSeries.coeff_mul_C]
  split
  · rw [← LaurentPolynomial.single_eq_C, AddMonoidAlgebra.coeff_mul_single_zero]
  · rfl

end HodgeAtoms
