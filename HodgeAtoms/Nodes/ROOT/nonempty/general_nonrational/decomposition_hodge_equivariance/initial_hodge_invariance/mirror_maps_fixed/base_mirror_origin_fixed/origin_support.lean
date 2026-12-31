module

public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_frame
public import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization
public import HodgeAtoms.Nodes.«def».iritani.iritani_base_euler_series
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots
import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.base_map_taylor.chamber_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fourier_BC_initial_columns.base_fourier_columns.source_cone
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.api
import HodgeAtoms.Nodes.«def».iritani.master_blowup_ample_divisor
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_rho.api

public noncomputable section

open AlgebraicGeometry CategoryTheory
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj DirectSum TensorProduct
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

namespace HodgeAtoms

set_option cleanup.letToHave false

local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

open scoped Classical in
/-- Source support and normalization on the inverse q ray. -/
theorem baseMirrorOriginFixed_support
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
    let E := iritaniBaseEulerSeries X I n r hr hrn codimension
    let V : PowerSeries (LaurentPolynomial HX) := PowerSeries.mk fun k : ℕ =>
      Polynomial.toLaurent (P.source.regular ((-(k : ℤ)) • qExponent _) 0)
    (∀ k : ℤ, k < 0 → τ k = 0 ∧ P.source.regular ((-k) • qExponent _) 0 = 0) ∧
      (τ 0 = 0 ∧ P.source.regular 0 0 = 1) ∧ PowerSeries.coeff 0 E = 1 ∧
      (∀ (k : ℕ) (z : ℤ), z < 0 → (PowerSeries.coeff k V).coeff z = 0) := by
  classical
  intro HX τ E V
  let NX := oneCycleGroup X.over.left ⧸
    (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)
  refine ⟨?_, ?_, ?_, ?_⟩
  ·
    intro k hk
    let l : NX × (Fin 3 → ℤ) := (-k) • qExponent NX
    have hQ2 := masterFourierBaseOrder_qw_snd_two X I r hr codimension g
    have hQ0 : ∀ d ∈ (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1,
        0 ≤ d.2 0 := by
      let : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
      let : Smooth X.over.hom := X.smooth
      let : IsProjective X.over.hom := X.projective
      exact qwCoordZero_nonneg X.over I r hr codimension g
    have hl0 : l.2 0 = 0 := by
      simp [l, qExponent]
    have hl2 : l.2 2 < 0 := by
      simpa [l, qExponent] using hk
    have hlNot : l ∉ (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.2.1 := by
      rw [(equivariantCurveLattice_cones ℂ X.over I r hr codimension _ g).1]
      exact sourceCone_not_mem hQ2 hQ0 hl0 hl2
    have hzs := P.source.support l 0 (Or.inl hlNot)
    change P.source.primary l 0 = 0 ∧ P.source.regular l 0 = 0
    exact hzs
  ·
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let QW := lat.2.1.1
    let CX := lat.2.1.2.1
    let qX : NX × (Fin 3 → ℤ) := (0, ![0, -1, 1])
    have hQ2 := masterFourierBaseOrder_qw_snd_two X I r hr codimension g
    have hQ0 : ∀ d ∈ (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1,
        0 ≤ d.2 0 := by
      let : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
      let : Smooth X.over.hom := X.smooth
      let : IsProjective X.over.hom := X.projective
      exact qwCoordZero_nonneg X.over I r hr codimension g
    have h0mem : (0 : NX × (Fin 3 → ℤ)) ∈ CX := AddSubmonoid.zero_mem _
    have hqNot : (0 : NX × (Fin 3 → ℤ)) - qX ∉ CX := by
      rw [show CX = QW ⊔ AddSubmonoid.closure {(0, ![(1 : ℤ), 0, -1])} ⊔
          AddSubmonoid.closure {(0, ![(0 : ℤ), -1, 1])} from
        (equivariantCurveLattice_cones ℂ X.over I r hr codimension _ g).1]
      refine sourceCone_not_mem hQ2 hQ0 ?_ ?_
      · simp [qX]
      · simp [qX]
    have hdNot : ∀ d ∈ QW, d ≠ 0 → (0 : NX × (Fin 3 → ℤ)) - d ∉ CX := by
      intro d hd hdne hmem
      have : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
      have : Smooth X.over.hom := X.smooth
      have : IsProjective X.over.hom := X.projective
      obtain ⟨_, ⟨ampleW⟩⟩ := masterBlowup_exists_ample X.over I
      have hdCX : d ∈ CX := by
        rw [show CX = QW ⊔ AddSubmonoid.closure {(0, ![(1 : ℤ), 0, -1])} ⊔
            AddSubmonoid.closure {(0, ![(0 : ℤ), -1, 1])} from
          (equivariantCurveLattice_cones ℂ X.over I r hr codimension _ g).1]
        exact AddSubmonoid.mem_sup_left (AddSubmonoid.mem_sup_left hd)
      have hsum : d + ((0 : NX × (Fin 3 → ℤ)) - d) = 0 := by abel
      have hz := masterSourceCone_add_eq_zero X I r hr codimension g ampleW d hdCX
        ((0 : NX × (Fin 3 → ℤ)) - d) hmem hsum
      exact hdne hz.1
    have hnorm := geometricFourierUnitFactorization_source_norm_general X I r hr codimension g
      N frame.basis one frame.degree P hP 0 ⟨h0mem, hqNot, hdNot⟩
    have hlead : (0 : NX × (Fin 3 → ℤ)) ≠ (0, ![(1 : ℤ), 0, -1]) := by
      intro h
      have h0 := congrFun (congrArg Prod.snd h) 0
      simp at h0
    change P.source.primary ((-(0 : ℤ)) • qExponent NX) 0 = 0 ∧ P.source.regular 0 0 = 1
    rw [show (-(0 : ℤ)) • qExponent NX = 0 by simp]
    simp [hnorm.1, hnorm.2, hlead]
  ·
    dsimp only [E]
    rw [iritaniBaseEulerSeries_def]
    simp [PowerSeries.coeff_mk]
  ·
    intro k z hz
    dsimp only [V]
    rw [PowerSeries.coeff_mk]
    rw [LaurentPolynomial.coeff_toLaurent]
    exact Finsupp.mapDomain_of_notMem_range (f := fun m : ℕ => (m : ℤ)) _ z (by
      rintro ⟨m, rfl⟩
      exact (not_lt.mpr (Int.natCast_nonneg m)) hz)

end HodgeAtoms
