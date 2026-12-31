module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.BlowUpSequence.SmoothCenter
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.fixed_degree_determines_exceptional_intersection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.numerical_degree_tensor_additive
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.sheaf_toModules_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

open Nodes.«def».proper_numerical_curve_pushforward
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.source_map_injective

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.grading_of_curve_monomials (gradingOfCurveMonomials)

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)

/-- The lattice degree restricts to the tangent grading on both fixed components: `(d, 0)` has
degree `2 c₁(T_X) · d`, and `(φ_* d̃, 0, -D · d̃, D · d̃)` has degree `2 c₁(T_X̃) · d̃`. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.kirwan_novikov_landing.tangent_grading"]
theorem kirwanTangentGrading
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData) [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I)
    (n : ℕ) [SmoothOfRelativeDimension n X.hom] :
    let hphi : IsProper I.blowUpπ := by
      let := LocallyOfFiniteType.isLocallyNoetherian X.hom
      exact Scheme.IdealSheafData.blowUp.isProper_π _
    let Xt : Over S := Over.mk (I.blowUpπ ≫ X.hom)
    let hXt : IsProper Xt.hom := inferInstanceAs (IsProper (I.blowUpπ ≫ X.hom))
    let phiPush := properNumericalCurvePushforward I.blowUpπ
      (rfl : I.blowUpπ ≫ X.hom = Xt.hom)
    let hXtdim : SmoothOfRelativeDimension n Xt.hom :=
      smoothOfRelativeDimension_blowUpπ_comp_of_smooth X.hom n I
    let excDegree := degreeOnNumericalQuotient Xt.hom g.ordinaryCartier.toInvertibleSheaf.dual
    let lat := equivariantCurveLattice ℂ X I r hr hcodim (standardProjectiveLineScalingAction S) g
    let degree := lat.1.2.2.2
    (∀ d : effectiveNumericalCurveClasses X.hom,
      degree (d.val, 0) = novikov_ring.actualNovikovGrading X n d) ∧
    ∀ d : effectiveNumericalCurveClasses Xt.hom,
      degree (phiPush d.val, ![0, -excDegree d.val, excDegree d.val]) =
        novikov_ring.actualNovikovGrading Xt n d := by
  intro hphi Xt hXt phiPush hXtdim excDegree lat degree
  let : X.left.Over S := ⟨X.hom⟩
  let : IsProper (X.left ↘ S) := inferInstanceAs (IsProper X.hom)
  let : SmoothOfRelativeDimension n (X.left ↘ S) :=
    inferInstanceAs (SmoothOfRelativeDimension n X.hom)
  let : Smooth (X.left ↘ S) := inferInstanceAs (Smooth X.hom)
  have grading_eq (m : ℕ) [SmoothOfRelativeDimension m (X.left ↘ S)] :
      gradingOfCurveMonomials (k := ℂ) (X := X.left) m (r : ℤ) =
        gradingOfCurveMonomials (k := ℂ) (X := X.left) n (r : ℤ) := by
    have hmn : m = n :=
      (SmoothOfRelativeDimension.dim_eq (X.left ↘ S) m).symm.trans
        (SmoothOfRelativeDimension.dim_eq (X.left ↘ S) n)
    subst m
    rfl
  have hdegree : degree = gradingOfCurveMonomials (k := ℂ) (X := X.left) n (r : ℤ) := by
    refine @grading_eq _ ?_
    apply smoothOfRelativeDimension_of_topologicalKrullDim_eq X.hom
    change topologicalKrullDim X.left = WithBot.some (WithTop.some _)
    have decode (a : WithBot ℕ∞) (ha : a ≠ ⊥) (hb : a.unbot ha ≠ ⊤) :
        a = WithBot.some (WithTop.some ((a.unbot ha).untop hb)) :=
      (WithBot.coe_unbot a ha).symm.trans (congrArg WithBot.some (WithTop.coe_untop _ hb).symm)
    generalize_proofs
    exact decode _ (by assumption) (by assumption)
  have hbase (d : effectiveNumericalCurveClasses X.hom) :
      degree (d.val, 0) = novikov_ring.actualNovikovGrading X n d := by
    rw [hdegree]
    change gradingOfCurveMonomials (k := ℂ) (X := X.left) n (r : ℤ) (d.val, 0) =
      gradingOfCurveMonomials (k := ℂ) (X := X.left) n 0 (d.val, 0)
    simp [gradingOfCurveMonomials]
  refine ⟨hbase, ?_⟩
  intro d
  let Y : SmoothProjectiveComplexVariety := ⟨X.left, X.hom⟩
  let : SmoothOfRelativeDimension n Y.structureMap :=
    inferInstanceAs (SmoothOfRelativeDimension n X.hom)
  have hclosed (z : I.subscheme) (hz : IsClosed ({z} : Set I.subscheme)) :
      ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧ m + r = n := by
    obtain ⟨m, hm, hmr⟩ := hcodim z
    have hzX : IsClosed ({I.subschemeι z} : Set X.left) := by
      simpa using I.subschemeι.isClosedEmbedding.isClosedMap {z} hz
    have hcoX : Order.coheight (I.subschemeι z) = (n : ℕ∞) :=
      coheight_eq_of_isClosed_of_smoothOfRelativeDimension (f := X.hom) hzX
    exact ⟨m, hm, Nat.cast_injective (hmr.trans hcoX)⟩
  have hrn : r ≤ n := by
    have : JacobsonSpace I.subscheme :=
      LocallyOfFiniteType.jacobsonSpace (I.subschemeι ≫ X.hom)
    obtain ⟨z, _, hz⟩ :=
      (jacobsonSpace_iff_locallyClosed.mp ‹JacobsonSpace I.subscheme›)
        Set.univ Set.univ_nonempty isClosed_univ.isLocallyClosed
    obtain ⟨m, _, hmr⟩ := hclosed z hz
    omega
  have hZdim : SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ Y.structureMap) := by
    rw [smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq]
    refine ⟨inferInstance, fun z hz => ?_⟩
    obtain ⟨m, hm, hmr⟩ := hclosed z hz
    have hmn : m = n - r := by omega
    rw [ringKrullDim_stalk_eq_coheight, ← hm, hmn]
    rfl
  have hZ : SmoothConnectedClosedSubvariety Y.structureMap I.subschemeι
      (I.subschemeι ≫ Y.structureMap) :=
    ⟨inferInstance, inferInstance, ⟨⟩, inferInstance, inferInstance,
     ⟨⟩, inferInstance, rfl, inferInstance, inferInstance⟩
  let D := I.exceptionalDivisor
  let L := «ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf»
    D ((Scheme.IdealSheafData.isEffectiveCartier_iff_isInvertible D).mpr
      (Scheme.IdealSheafData.blowUp.isInvertible_comap_π I))
  have eObj : g.ordinaryCartier.toInvertibleSheaf.dual.obj ≅ L.obj :=
    eqToIso (by
      rw [InvertibleSheaf.dual_obj, Scheme.IdealSheafData.IsEffectiveCartier.toInvertibleSheaf_obj]
      rfl) ≪≫
      SheafOfModules.dualIso (R := Xt.left.sheaf) (sheafToModulesIso D)
  have hExc : excDegree d.val = degreeOnNumericalQuotient Xt.hom L d.val :=
    (numericalDegreeTensorAdditive Xt.hom).2.1 _ _
      ⟨ObjectProperty.isoMk _ eObj⟩ d.val
  have hBlowup := (fixedDegreeDeterminesExceptionalIntersection Y n r I hZ hr hrn
    (m := 0) (s := 0) (Nat.le_refl 0) (fun _ => 2) (fun _ => le_rfl) 0
    (novikov_ring.actualNovikovGrading Xt n d)).1 d
  simp only [map_zero, add_zero] at hBlowup
  have hFormula :
      novikov_ring.actualNovikovGrading Xt n d =
        gradingOfCurveMonomials (k := ℂ) (X := X.left) n 0 (phiPush d.val, 0) -
          2 * ((r : ℤ) - 1) * excDegree d.val := by
    rw [hExc]
    exact hBlowup rfl
  rw [hFormula, hdegree]
  let q := phiPush d.val
  let e := excDegree d.val
  let v : Fin 3 → ℤ := ![0, -e, e]
  change
    2 * degreeOnNumericalQuotient (X.left ↘ S) _ q +
      4 * v 0 + 2 * (r : ℤ) * v 1 + 2 * v 2 =
    2 * degreeOnNumericalQuotient (X.left ↘ S) _ q +
      4 * (0 : Fin 3 → ℤ) 0 + 2 * 0 * (0 : Fin 3 → ℤ) 1 + 2 * (0 : Fin 3 → ℤ) 2 -
      2 * ((r : ℤ) - 1) * e
  simp [v, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  ring

end HodgeAtoms
