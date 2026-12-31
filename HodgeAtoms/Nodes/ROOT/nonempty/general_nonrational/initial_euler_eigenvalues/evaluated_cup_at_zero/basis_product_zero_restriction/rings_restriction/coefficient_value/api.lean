module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_lattice_coefficient_rings
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.blowupTargetCompletion
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.blowupTargetCompletion
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped TensorProduct DirectSum

namespace HodgeAtoms

open BlowupCoefficientRings
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.CurveEnergyAndConeFiltrations

set_option quotPrecheck false

local notation "S[" K "]" => Spec (CommRingCat.of K)
local notation "Pline[" S "]" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I

/-- The Laurent completion of the blowup is the graded Laurent completion in degree two. -/
theorem blowupLaurent_eq_laurentGradedCompletion (r : ℤ) (h : (if Even r then -2 else -1 : ℤ) < 0) :
    blowupLaurent ℂ r = laurentGradedCompletion ℂ 2 (by omega) (if Even r then -2 else -1) h := by
  rfl

set_option maxSynthPendingDepth 3 in
set_option cleanup.letToHave false in
/-- The coefficient rings of the blowup are the package of an abstract weighted lattice, and the
target completion is built from the same lattice. -/
theorem blowupCoefficientRings_package
    (X : Over S[ℂ]) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (model : Σ T : Grp (Over S[ℂ]), ModObj T.X Pline[S[ℂ]])
    (g : degenerationGeometry X I model)
    (ω : AmpleRealDivisorClass C[X,I].blowUp)
    (φX : ((oneCycleGroup X.left ⧸
      (⨅ L : InvertibleSheaf X.left, (oneCyclePairing X.hom L).ker)) × (Fin 3 → ℤ)) →+ ℝ)
    (hφX : ∀ x ∈ (equivariantCurveLattice (K := ℂ) ℂ X I r hr hcodim model g).2.1.2.1,
      x ≠ 0 → 0 < φX x)
    (φXt : ((oneCycleGroup X.left ⧸
      (⨅ L : InvertibleSheaf X.left, (oneCyclePairing X.hom L).ker)) × (Fin 3 → ℤ)) →+ ℝ)
    (hφXt : ∀ x ∈ (equivariantCurveLattice (K := ℂ) ℂ X I r hr hcodim model g).2.1.2.2,
      x ≠ 0 → 0 < φXt x)
    (d : {a : ℕ // 0 < a} → ℕ) :
    let lat := equivariantCurveLattice (K := ℂ) ℂ X I r hr hcodim model g
    let degL := lat.1.2.2.2
    let laur := blowupLaurent ℂ (r : ℤ)
    ∃ (QW : AddSubmonoid ((oneCycleGroup X.left ⧸
        (⨅ L : InvertibleSheaf X.left, (oneCyclePairing X.hom L).ker)) × (Fin 3 → ℤ)))
      (hQW : ∀ q ∈ QW, q.2 2 = 0)
      (hfib : (0, ![1, -1, 0]) ∈ QW ∧ (0, ![0, 1, 0]) ∈ QW)
      (hs : 0 < (lat.2.2.2.1 : ℤ)) (hdegA : (if Even (r : ℤ) then -2 else -1 : ℤ) < 0)
      (hcompat : ∀ v, degL ((blowupSubstitutionCoordinates _ lat.2.2.2.1).1 v) +
        (blowupSubstitutionCoordinates _ lat.2.2.2.1).2 v * (if Even (r : ℤ) then -2 else -1) = degL v)
      (hg1 : degL (0, ![0, 1, -1]) = 2 * ((r : ℤ) - 1))
      (hg2 : degL (0, ![0, 0, 1]) = 2)
      (eQW : QW →+ ℝ) (hpos : ∀ q : QW, q ≠ 0 → 0 < eQW q) (hnn : ∀ q : QW, 0 ≤ eQW q)
      (hfin : ∀ B : ℝ, ({q : QW | eQW q < B}).Finite)
      (hX : ∀ x ∈ QW ⊔ AddSubmonoid.closure {(0, ![1, 0, -1])} ⊔
        AddSubmonoid.closure {(0, ![0, -1, 1])}, x ≠ 0 → 0 < φX x)
      (hXt : ∀ x ∈ QW ⊔ AddSubmonoid.closure {(0, ![0, 1, -1])} ⊔
        AddSubmonoid.closure {(0, ![0, 0, 1])}, x ≠ 0 → 0 < φXt x),
      lat.2.1.2.1 = QW ⊔ AddSubmonoid.closure {(0, ![1, 0, -1])} ⊔
        AddSubmonoid.closure {(0, ![0, -1, 1])} ∧
      (∃ p a b c₀, p = (blowupLatticeCoefficientRings _ ℂ QW hQW hfib degL r hr lat.2.2.2.1 hs _ hdegA hcompat
          hg1 hg2 eQW hpos hnn hfin d φX hX φXt hXt).1 ∧
        blowupCoefficientRings (K := ℂ) ℂ X I r hr hcodim model g ω φX hφX φXt hφXt d =
          ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, a, b, p.2.2.2.2.1, p.2.2.2.2.2, c₀⟩) ∧
      blowupTargetCompletion (K := ℂ) ℂ X I r hr hcodim model g ω d =
        ⟨QW, degL.comp QW.subtype, eQW,
          @coneBulkGradedCompletion ℂ inferInstance laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1
            laur.2.2.2.2.2.1 laur.2.2.2.2.2.2.1 laur.2.2.2.2.2.2.2.2.1
            QW inferInstance (degL.comp QW.subtype) eQW hnn d⟩ := by
  intro lat degL laur
  have h4 := congrArg (fun packed => packed φX hφX φXt hφXt d)
    (blowupCoefficientRings.eq_def (K := ℂ) ℂ X I r hr hcodim model g ω)
  have h5 := blowupTargetCompletion.eq_def (K := ℂ) ℂ X I r hr hcodim model g ω d
  beta_reduce at h4
  rw [h4, h5]
  clear h4 h5
  extract_lets XP1 pr1 hpr1 hXP1 phiHat hphiHat w hw NX hrZ hp1 hp2 hp3 hp4 NW hrZ' lat' CX CXt NW' MW
    coord degL' QW s degA hdegA hsVal hsPos hsDegA hInj hQW eMW ceq eQW hPF hePos heNN hfin piR nuR
    hcompat hg1 hg2 QW1 hfib
  refine ⟨QW, hQW, hfib, hsPos, hdegA, hcompat, hg1, hg2, eQW, hePos, heNN, hfin, hφX, hφXt,
    ?_, ?_, ?_⟩
  · rfl
  · beta_reduce
    refine ⟨(blowupLatticeCoefficientRings NX ℂ QW hQW hfib degL' r hr s hsPos degA hdegA hcompat hg1
      hg2 eQW hePos heNN hfin d φX hφX φXt hφXt).1, lat'.2.2.1, s, lat'.2.2.2.2, rfl, ?_⟩
    extract_lets packed
    with_reducible rfl
  · rfl

end HodgeAtoms
