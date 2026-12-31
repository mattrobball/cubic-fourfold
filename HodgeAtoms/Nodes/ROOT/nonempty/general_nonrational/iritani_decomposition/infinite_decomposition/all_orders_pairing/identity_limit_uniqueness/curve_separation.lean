module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions.child4_weights.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_numerical_character
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_numerical_character.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_numerical_pairing_kernel
import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinates.api
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group_public.equivariantDivisorPairing.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.lambda_directions
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct Classical MonObj AlgebraicGeometry

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "Ttor" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "W[" X "," I "]" => masterBlowup X I

/-- A class of equivariant numerical curves on which every equivariant degree-two class vanishes is
zero, because the classes include all equivariant first Chern classes. -/
theorem masterNumericalCharacter_separates (W : Over Base)
    [MulAction ℂˣ (ComplexPoint W)] [ContinuousSMul ℂˣ (ComplexPoint W)]
    (hker : ∀ ξ : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W) 2,
      equivariantDivisorPairingKernel (ComplexPoint W) (borelGeneratedCurveSubgroup W) ≤
      (((TopCat.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ)
        (borelApproximation (ComplexPoint W) 2) ℂ 2 ξ).hom.toAddMonoidHom).comp
          ((integralToComplexHomology (borelApproximation (ComplexPoint W) 2) 2).comp
            (borelGeneratedCurveSubgroup W).subtype)).ker)
    (x : EquivariantNumericalCurveGroup W)
    (hx : ∀ ξ, masterNumericalCharacter W ξ (hker ξ) x = 0) : x = 0 := by
  induction x using QuotientAddGroup.induction_on with
  | H g₀ =>
    refine (QuotientAddGroup.eq_zero_iff g₀).2 (AddSubgroup.mem_sInf.2 ?_)
    rintro K ⟨L, i1, i2, i3, i4, i5, i6, ρ, h1, h2, h3, rfl⟩
    refine AddMonoidHom.mem_ker.2 ?_
    have h := hx (equivariantFirstChernClass (ComplexPoint W) L ρ h1 h2 h3)
    rw [masterNumericalCharacter_mk] at h
    exact (equivariantDivisorPairing_apply (ComplexPoint W) L ρ h1 h2 h3 g₀.1).trans h

/-- The divisor weights separate the effective curve classes of `W` and the powers of the
exceptional variable: if `w ξ k + χ ξ c = 0` for every equivariant degree-two class `ξ`, then `c` and
`k` are zero. -/
theorem divisorChild4Weights_separates
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I)
    (gKir : degenerationGeometry X.over I
      ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ℓ : ((oneCycleGroup X.over.left ⧸
      (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)) ×
        (Fin 3 → ℤ)) →+ ℝ)
    (hℓ : ∀ x ∈ (equivariantCurveLattice ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g).2.1.1, x ≠ 0 → 0 < ℓ x)
    (c : (equivariantCurveLattice ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g).2.1.1) (k : ℤ) :
    letI : ModObj (Grp.X Ttor) W[X.over,I] := gKir.action
    letI : MulAction (𝟙_ (Over Base) ⟶ Grp.X Ttor) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) :=
      complexPoint_continuousSMul W[X.over,I]
    (∀ ξ, (divisorChild4Weights X I r hr hcodim g gKir).2.2 ξ * k +
      (divisorChild4Weights X I r hr hcodim g gKir).2.1 ξ c = 0) → c = 0 ∧ k = 0 := by
  let : ModObj (Grp.X Ttor) W[X.over,I] := gKir.action
  let : MulAction (𝟙_ (Over Base) ⟶ Grp.X Ttor) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
  let : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) :=
    complexPoint_continuousSMul W[X.over,I]
  let : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
  let : Smooth X.over.hom := X.smooth
  let : IsProjective X.over.hom := X.projective
  intro h
  have hspos : 0 < ramificationIndex (r : ℤ) (by exact_mod_cast hr) := by
    have hr' : (2 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr
    unfold ramificationIndex
    split_ifs
    · show 0 < ((r : ℤ) - 1).toNat
      omega
    · show 0 < (2 * ((r : ℤ) - 1)).toNat
      omega
  let s : ℕ := ramificationIndex (r : ℤ) (by exact_mod_cast hr)
  -- The lattice vector `s c + k (0, 0, -1, 1)` pairs to zero with every class.
  let e := (MasterCurveCoordinate.finAddEquiv
      (oneCycleGroup X.over.left ⧸
        (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker))).symm.trans
    (masterCurveCoordinates X.over I r hr hcodim gKir).symm
  have hv : s • c.val + k • (0, ![0, -1, 1]) = 0 := by
    apply e.injective
    rw [map_zero]
    refine masterNumericalCharacter_separates W[X.over,I]
      (masterNumericalPairingKernel X.over I r hr hcodim gKir) _ fun ξ => ?_
    have hξ := h ξ
    have hcw := divisorChild4Weights_chi_w X I r hr hcodim g gKir ξ
    rw [hcw.1, hcw.2] at hξ
    have hs0 : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hspos.ne'
    let f := (masterNumericalCharacter W[X.over,I] ξ
      (masterNumericalPairingKernel X.over I r hr hcodim gKir ξ)).comp e.toAddMonoidHom
    have h1 : f (0, ![0, -1, 1]) / (s : ℂ) * k + f c.val = 0 := hξ
    change f (s • c.val + k • (0, ![0, -1, 1])) = 0
    rw [map_add, map_nsmul, map_zsmul, nsmul_eq_mul, zsmul_eq_mul]
    have h2 : (s : ℂ) * (f (0, ![0, -1, 1]) / (s : ℂ) * k + f c.val) = 0 := by rw [h1, mul_zero]
    rw [← h2]
    field_simp
    ring
  have hc2 : c.val.2 2 = 0 := by
    obtain ⟨δ, -, hδ⟩ := AddSubmonoid.mem_map.mp c.2
    rw [← hδ]
    exact (equivariantCurveLattice_lambda_directions ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g).2 δ
  have hk : k = 0 := by
    have h2 := congrFun (congrArg Prod.snd hv) 2
    have h3 : (s : ℤ) * c.val.2 2 + k * 1 = 0 := by
      simpa using h2
    rwa [hc2, mul_zero, zero_add, mul_one] at h3
  refine ⟨?_, hk⟩
  by_contra hc
  rw [hk, zero_zsmul, add_zero] at hv
  have hpos := hℓ c.val c.2 fun h0 => hc (Subtype.ext h0)
  have h0 := congrArg ℓ hv
  rw [map_nsmul, map_zero, nsmul_eq_mul] at h0
  exact (mul_pos (Nat.cast_pos.mpr hspos) hpos).ne' h0

end HodgeAtoms
