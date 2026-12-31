module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.api
import HodgeAtoms.Nodes.«def».iritani.master_effective_degree.lattice_degree
import HodgeAtoms.Nodes.«def».iritani.master_effective_degree.blowup_degree
import HodgeAtoms.Nodes.«def».iritani.master_effective_degree.codimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.sheaf_toModules_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.numerical_degree_tensor_additive
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional
import Mathlib.Tactic
public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward

namespace HodgeAtoms
set_option quotPrecheck false
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)

open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.source_map_injective
variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)

theorem masterFourierNovikovExponents_source_degree :
    letI := smoothOfRelativeDimension_dim X
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let ex := masterFourierNovikovExponents X I r hr codimension g
    ∀ a, lat.1.2.2.2 (ex.1 a) =
      novikov_ring.actualNovikovGrading X.over (TopologicalSpace.dim X.over.left) a := by
  let n := TopologicalSpace.dim X.over.left
  letI : SmoothOfRelativeDimension n X.over.hom := smoothOfRelativeDimension_dim X
  letI : X.over.left.Over (Spec (.of ℂ)) := ⟨X.over.hom⟩
  letI : IsProper (X.over.left ↘ Spec (.of ℂ)) := inferInstanceAs (IsProper X.over.hom)
  letI : SmoothOfRelativeDimension n (X.over.left ↘ Spec (.of ℂ)) := smoothOfRelativeDimension_dim X
  refine fun a => ?_
  have h := equivariantCurveLattice_degree_apply X.over I r hr codimension _ g n a.val 0
  simp only [Pi.zero_apply, mul_zero, add_zero] at h
  refine (congrArg _ (masterFourierNovikovExponents_fst_apply X I r hr codimension g a)).trans ?_
  exact h.trans (actualNovikovGrading_eq_two_mul_numericalTangentFirstChernDegree X.over n a).symm

theorem masterFourierNovikovExponents_blowup_degree :
    let Y := smoothCenterBlowupVariety X I r hr codimension
    letI := smoothOfRelativeDimension_dim Y
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let ex := masterFourierNovikovExponents X I r hr codimension g
    ∀ a, lat.1.2.2.2 (ex.2.1 a) =
      novikov_ring.actualNovikovGrading Y.over (TopologicalSpace.dim Y.over.left) a := by
  let Y := smoothCenterBlowupVariety X I r hr codimension
  let n := TopologicalSpace.dim X.over.left
  letI : SmoothOfRelativeDimension n X.over.hom := smoothOfRelativeDimension_dim X
  letI : IsProper I.blowUpπ := by
    let := LocallyOfFiniteType.isLocallyNoetherian X.over.hom
    exact Scheme.IdealSheafData.blowUp.isProper_π _
  letI : IsProper (I.blowUpπ ≫ X.over.hom) := inferInstance
  letI : SmoothOfRelativeDimension n (I.blowUpπ ≫ X.over.hom) :=
    smoothOfRelativeDimension_blowUpπ_comp_of_smooth X.over.hom n I
  letI : SmoothOfRelativeDimension n Y.over.hom :=
    inferInstanceAs (SmoothOfRelativeDimension n (I.blowUpπ ≫ X.over.hom))
  have hdim : TopologicalSpace.dim Y.over.left = n := SmoothOfRelativeDimension.dim_eq Y.over.hom n
  have hrn := codimension_le_dimension X I r n codimension
  letI : SmoothOfRelativeDimension (n-r) (I.subschemeι ≫ X.over.hom) := by
    rw [smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq]
    refine ⟨inferInstance, fun z hz => ?_⟩
    obtain ⟨m, hm, he⟩ := codimension z
    have hzX : IsClosed ({I.subschemeι z} : Set X.scheme) := by
      simpa using I.subschemeι.isClosedEmbedding.isClosedMap {z} hz
    have hc : Order.coheight (I.subschemeι z) = (n : ℕ∞) :=
      coheight_eq_of_isClosed_of_smoothOfRelativeDimension (f := X.over.hom) hzX
    have hmn : m + r = n := Nat.cast_injective (he.trans hc)
    rw [ringKrullDim_stalk_eq_coheight, ← hm, show m = n-r by omega]
    rfl
  have hZ : SmoothConnectedClosedSubvariety X.over.hom I.subschemeι (I.subschemeι ≫ X.over.hom) :=
    ⟨inferInstance, inferInstance, ⟨⟩, inferInstance, inferInstance,
     ⟨⟩, inferInstance, rfl, inferInstance, inferInstance⟩
  let D := I.exceptionalDivisor
  let L := «ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf»
    D ((Scheme.IdealSheafData.isEffectiveCartier_iff_isInvertible D).mpr
      (Scheme.IdealSheafData.blowUp.isInvertible_comap_π I))
  have eObj : g.ordinaryCartier.toInvertibleSheaf.dual.obj ≅ L.obj :=
    eqToIso (by
      rw [InvertibleSheaf.dual_obj, Scheme.IdealSheafData.IsEffectiveCartier.toInvertibleSheaf_obj]) ≪≫ SheafOfModules.dualIso (R := I.blowUp.sheaf) (sheafToModulesIso D)
  let E := degreeOnNumericalQuotient (I.blowUpπ ≫ X.over.hom) g.ordinaryCartier.toInvertibleSheaf.dual
  let push := properNumericalCurvePushforward I.blowUpπ (rfl : I.blowUpπ ≫ X.over.hom = (Bl[X.over,I]).hom)
  refine fun a => ?_
  have he : E a.val = degreeOnNumericalQuotient (I.blowUpπ ≫ X.over.hom) L a.val :=
    (numericalDegreeTensorAdditive (I.blowUpπ ≫ X.over.hom)).2.1 _ _
      ⟨ObjectProperty.isoMk _ eObj⟩ a.val
  have hgrade : @novikov_ring.actualNovikovGrading ℂ _ Y.over _ (TopologicalSpace.dim Y.over.left)
      (smoothOfRelativeDimension_dim Y) a = novikov_ring.actualNovikovGrading Y.over n a := by
    have h (m : ℕ) [SmoothOfRelativeDimension m Y.over.hom] (hm : m = n) :
        novikov_ring.actualNovikovGrading Y.over m a = novikov_ring.actualNovikovGrading Y.over n a := by
      subst m
      rfl
    exact @h _ (smoothOfRelativeDimension_dim Y) hdim
  refine Eq.trans ?_ hgrade.symm
  refine (congrArg _ (masterFourierNovikovExponents_blowup_apply X I r hr codimension g a)).trans ?_
  refine (equivariantCurveLattice_degree_apply X.over I r hr codimension _ g n
    (push a.val) ![0,-E a.val,E a.val]).trans ?_
  refine Eq.trans ?_ (actualNovikovGrading_blowUp X.over n r I hZ hr hrn a).symm
  have h2 : (![0, -E a.val, E a.val] : Fin 3 → ℤ) 2 = E a.val := rfl
  rw [h2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, he]
  ring

end HodgeAtoms
