module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.base_map_taylor.child3_reduction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.base_map_taylor.child3_euler
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.mirror_maps_fixed.base_mirror_origin_fixed
import TauCeti.Algebra.Polynomial.Laurent.Coeff

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry MonObj TensorProduct Classical
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q

/-- The empty-bulk source primary value at the first inverse exponent is the
centre class. Extract the raw Fourier coefficient before the normalization. -/
theorem source_primary_neg_q_eq_centre
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g)
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (Hℂ (TopCat.of (ComplexPoint X.over)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) q))
    (hUnitX : ∃ i, bX 0 i =
      TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint X.over)))
    (hUnitZ : ∃ i, bZ 0 i =
      TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint Z[X.over,I])))
    (nZ nX : ℕ) (hDim : nX = nZ + r)
    [SmoothOfRelativeDimension nX X.over.hom]
    [hZ : SmoothOfRelativeDimension nZ (Z[X.over,I]).hom]
    [T2Space (ComplexPoint X.over)]
    [T2Space (ComplexPoint Z[X.over,I])]
    [CompactSpace (ComplexPoint X.over)]
    [CompactSpace (ComplexPoint Z[X.over,I])]
    {N : ℕ} (frame : MasterEquivariantFrame X I g N) (one : Fin N)
    (hframe : frame.basis one = 1)
    (P : MasterFourierParameterSpace X I r hr codimension g
      (fun (a : Fin N ×ₗ ℕ) => 2 - (frame.degree a.1 : ℤ) - 2 * (a.2 : ℤ)))
    (hP : GeometricFourierUnitFactorization X I r hr codimension g N frame.basis one frame.degree P) :
    let HX := OrdinaryCohomologyRing (ComplexPoint X.over) ℂ
    let orientedZ := complexChartTauOrientation nZ (ComplexPoint Z[X.over,I])
    letI := orientedZ.choose
    let oZ := orientedZ.choose_spec.choose
    let orientedX := complexChartTauOrientation nX (ComplexPoint X.over)
    letI := orientedX.choose
    let oX := orientedX.choose_spec.choose
    let ιOver : Z[X.over,I] ⟶ X.over := Over.homMk I.subschemeι rfl
    let jTop : TopCat.of (ComplexPoint Z[X.over,I]) ⟶ TopCat.of (ComplexPoint X.over) :=
      TopCat.ofHom (Point.continuousMap ιOver)
    let unitZ : Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) 0 :=
      TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint Z[X.over,I]))
    let pushZ : Hℂ (TopCat.of (ComplexPoint X.over)) (2 * r) :=
      bettiOrientedGysinPushforward ℂ (2 * nZ) (2 * nX) (ComplexPoint Z[X.over,I])
        (ComplexPoint X.over) oZ oX jTop 0 (2 * r) (by omega) unitZ
    let zClass : HX :=
      DirectSum.of (fun q : ℕ => Hℂ (TopCat.of (ComplexPoint X.over)) q) (2 * r) pushZ
    P.source.primary ((0, ![0, -1, 1]) : N₁[X.over] × (Fin 3 → ℤ)) 0 = zClass := by
  have hrn : r ≤ nX := by omega
  have hd : nZ = nX - r := by omega
  subst hd
  let : SmoothOfRelativeDimension (nX - r) (I.subschemeι ≫ X.over.hom) := hZ
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, bx, _, _, _, _, hval, hraw⟩ :=
    baseMirrorOriginFixed X I nX r hr hrn codimension g frame one hframe P hP
  have hQ : (-(1 : ℤ)) • qExponent N₁[X.over] =
      ((0, ![0, -1, 1]) : N₁[X.over] × (Fin 3 → ℤ)) := by
    refine Prod.ext ?_ (funext fun i => ?_)
    · change (-(1 : ℤ)) • (0 : N₁[X.over]) = 0
      rw [smul_zero]
    · fin_cases i <;> simp [qExponent]
  have hcoeff := hraw 1
  simp only [hQ, ite_eq_left (show (0 : ℤ) ≤ 1 by decide), Int.toNat_one,
    iritaniBaseEulerSeries_coeff_one X I nX r hr hrn codimension,
    LaurentPolynomial.coeff_C_mul_T] at hcoeff
  refine source_primary_neg_q_eq_of_fourier_values X I r hr codimension g h bX bZ hUnitX hUnitZ
    frame one hframe P hP _ bx hval ?_ ?_
  · intro p
    exact (hcoeff (p : ℤ)).trans (ite_eq_right (by omega))
  · exact (hcoeff (-1)).trans (ite_eq_left rfl)

end HodgeAtoms
