module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_substitution_coordinates
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.mem_cones
import HodgeAtoms.Nodes.«def».iritani.chamber_givental_membership.grading
import HodgeAtoms.Nodes.«def».iritani.chamber_givental_membership.lattice
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.values.exponent_facts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.string_divisor_pullback.novikov_substitution_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.coordinates.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fourier_connection_intertwining.base_fourier_maps.child1.lattice_independent_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_substitution_properties
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_fiber_classes_in_qw
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index.api

/-!
The curve exponents of the source, of the blowup and of the center after the blowup substitution:
they lie in the effective monoid, they carry the degree of the curve class, and only finitely many
curve classes (for the blowup: in each degree) lie below a given weight.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open HodgeAtoms.BlowupCoefficientRings
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers

namespace HodgeAtoms

set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

/-- Curve classes embedded in a chamber cone, after a substitution which is injective together with
its Laurent exponent and preserves the degree. -/
private theorem substituted_exponent_data {Λ E : Type} [AddCommGroup Λ] (D : AddSubmonoid Λ)
    (deg : Λ →+ ℤ) (π : Λ → Λ) (ν : Λ → ℤ) (du : ℤ) (hdu : du ≠ 0)
    (hinj : Function.Injective fun l => (π l, ν l)) (hdeg : ∀ l, deg (π l) + ν l * du = deg l)
    (κ : E → Λ) (hκ : Function.Injective κ) (hmem : ∀ β, π (κ β) ∈ D) (gr : E → ℤ)
    (hgr : ∀ β, deg (κ β) = gr β) (wt : D → ℝ) (hwt : ∀ B : ℝ, {b | wt b < B}.Finite)
    (B : ℝ) (n : ℤ) : {β | wt ⟨π (κ β), hmem β⟩ < B ∧ gr β = n}.Finite := by
  refine Set.Finite.of_finite_image (f := fun β => (⟨π (κ β), hmem β⟩ : D))
    ((hwt B).subset ?_) ?_
  · rintro _ ⟨β, hβ, rfl⟩
    exact hβ.1
  · intro β hβ β' hβ' h
    have h1 : π (κ β) = π (κ β') := congrArg Subtype.val h
    have h2 := hdeg (κ β)
    have h3 := hdeg (κ β')
    rw [hgr, hβ.2] at h2
    rw [hgr, hβ'.2] at h3
    rw [h1] at h2
    have h4 : ν (κ β) * du = ν (κ β') * du := by linarith
    exact hκ (hinj (Prod.ext h1 (mul_right_cancel₀ hdu h4)))

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
  [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (r : ℕ) (hr : 2 ≤ r)
  (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)

/-- The substitution maps both chamber cones to the effective monoid. -/
private theorem substitution_mem_effective :
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let sub := blowupSubstitutionCoordinates N₁[X.over]
      (ramificationIndex (r : ℤ) (by exact_mod_cast hr))
    (Function.Injective fun l => (sub.1 l, sub.2 l)) ∧
      (∀ l ∈ lat.2.1.2.1, sub.1 l ∈ lat.2.1.1) ∧ ∀ l ∈ lat.2.1.2.2, sub.1 l ∈ lat.2.1.1 := by
  intro lat sub
  have hs : 0 < ((ramificationIndex (r : ℤ) (by exact_mod_cast hr) : ℕ) : ℤ) := by
    exact_mod_cast ramificationIndex_pos (r : ℤ) (by exact_mod_cast hr)
  have hfib := blowupFiberClasses_mem_qW ℂ X.over I r hr codimension _ g
  have h := blowupSubstitutionProperties _ hs lat.2.1.1
    (fun q hq => equivariantCurveLattice_qW_snd_two_eq_zero ℂ X.over I r hr codimension _ g hq)
    hfib.1 hfib.2
  have hc := equivariantCurveLattice_cones ℂ X.over I r hr codimension _ g
  refine ⟨h.1, fun l hl => h.2.1 l ?_, fun l hl => h.2.2 l ?_⟩
  · rw [← hc.1]
    exact hl
  · rw [← hc.2]
    exact hl

/-- The Laurent variable has a nonzero degree. -/
private theorem laurent_degree_ne_zero (r : ℕ) : (if Even (r : ℤ) then (-2 : ℤ) else -1) ≠ 0 := by
  split_ifs <;> decide

/-- Exponents of the curve classes of the source. -/
theorem finiteSlice_source_exponent_data :
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let ex := masterFourierNovikovExponents X I r hr codimension g
    let sub := blowupSubstitutionCoordinates N₁[X.over]
      (ramificationIndex (r : ℤ) (by exact_mod_cast hr))
    let du : ℤ := if Even (r : ℤ) then -2 else -1
    ∃ hmem : ∀ β, sub.1 (ex.1 β) ∈ lat.2.1.1,
      (∀ β, lat.1.2.2.2 (sub.1 (ex.1 β)) + sub.2 (ex.1 β) * du =
        actualNovikovGrading X.over (TopologicalSpace.dim X.over.left) β) ∧
      ∀ wt : lat.2.1.1 →+ ℝ, (∀ B : ℝ, {b | wt b < B}.Finite) →
        ∀ B : ℝ, {β | wt ⟨sub.1 (ex.1 β), hmem β⟩ < B}.Finite := by
  intro lat ex sub du
  have hex : ∀ β, ex.1 β = (β.val, 0) :=
    masterFourierNovikovExponents_fst_apply X I r hr codimension g
  have hsub : ∀ β, sub.1 (ex.1 β) = (β.val, 0) := fun β => by
    rw [hex]
    exact (blowupSubstitutionCoordinates_base _ _ _).1
  have hmem : ∀ β, sub.1 (ex.1 β) ∈ lat.2.1.1 := fun β =>
    (substitution_mem_effective X I r hr codimension g).2.1 _
      ((masterFourierNovikovExponents_mem_cones X I r hr codimension g).1 β)
  refine ⟨hmem, fun β => ?_, fun wt hwt B => ?_⟩
  · exact (weight_blowupSubstitution_of_model ℂ X.over I r hr codimension _ g (ex.1 β)).trans
      (masterFourierNovikovExponents_source_degree X I r hr codimension g β)
  · refine Set.Finite.of_finite_image (f := fun β => (⟨sub.1 (ex.1 β), hmem β⟩ : lat.2.1.1))
      ((hwt B).subset ?_) fun β _ β' _ h => ?_
    · rintro _ ⟨β, hβ, rfl⟩
      exact hβ
    · have h1 : sub.1 (ex.1 β) = sub.1 (ex.1 β') := congrArg Subtype.val h
      rw [hsub, hsub] at h1
      exact Subtype.ext (congrArg Prod.fst h1)

/-- Exponents of the curve classes of the blowup. -/
theorem finiteSlice_blowup_exponent_data :
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let ex := masterFourierNovikovExponents X I r hr codimension g
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let sub := blowupSubstitutionCoordinates N₁[X.over]
      (ramificationIndex (r : ℤ) (by exact_mod_cast hr))
    let du : ℤ := if Even (r : ℤ) then -2 else -1
    ∃ hmem : ∀ β, sub.1 (ex.2.1 β) ∈ lat.2.1.1,
      (∀ β, lat.1.2.2.2 (sub.1 (ex.2.1 β)) + sub.2 (ex.2.1 β) * du =
        actualNovikovGrading Xt.over (TopologicalSpace.dim Xt.over.left) β) ∧
      ∀ wt : lat.2.1.1 →+ ℝ, (∀ B : ℝ, {b | wt b < B}.Finite) →
        ∀ (B : ℝ) (n : ℤ), {β | wt ⟨sub.1 (ex.2.1 β), hmem β⟩ < B ∧
          actualNovikovGrading Xt.over (TopologicalSpace.dim Xt.over.left) β = n}.Finite := by
  intro lat ex Xt sub du
  have hS := substitution_mem_effective X I r hr codimension g
  have hmem : ∀ β, sub.1 (ex.2.1 β) ∈ lat.2.1.1 := fun β =>
    hS.2.2 _ ((masterFourierNovikovExponents_mem_cones X I r hr codimension g).2.1 β)
  have hw := weight_blowupSubstitution_of_model ℂ X.over I r hr codimension _ g
  have hd := masterFourierNovikovExponents_blowup_degree X I r hr codimension g
  obtain ⟨j, hj, hje⟩ := (masterFourierNovikovExponents_embeddings X I r hr codimension g).2
  have hκ : Function.Injective ex.2.1 := fun β β' h =>
    Subtype.ext (hj ((hje β).symm.trans (h.trans (hje β'))))
  refine ⟨hmem, fun β => (hw (ex.2.1 β)).trans (hd β), fun wt hwt B n => ?_⟩
  exact substituted_exponent_data lat.2.1.1 lat.1.2.2.2 sub.1 sub.2 du (laurent_degree_ne_zero r)
    hS.1 hw ex.2.1 hκ hmem _ hd wt hwt B n

/-- Exponents of the curve classes of the center, with the Laurent exponent multiplied by the
ramification stride. -/
theorem finiteSlice_center_exponent_data :
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let ex := masterFourierNovikovExponents X I r hr codimension g
    let Z := (masterCenterNormalData X I r hr codimension).1
    let stride : ℤ := (ramificationIndex (r : ℤ) (by exact_mod_cast hr) : ℤ) / ((r : ℤ) - 1)
    let du : ℤ := if Even (r : ℤ) then -2 else -1
    ∃ hmem : ∀ β, (ex.2.2 β).1 ∈ lat.2.1.1,
      (∀ β, lat.1.2.2.2 (ex.2.2 β).1 + (stride * (ex.2.2 β).2) * du =
        actualNovikovGrading Z.over (TopologicalSpace.dim Z.over.left) β) ∧
      ∀ wt : lat.2.1.1 →+ ℝ, (∀ B : ℝ, {b | wt b < B}.Finite) →
        ∀ B : ℝ, {β | wt ⟨(ex.2.2 β).1, hmem β⟩ < B}.Finite := by
  intro lat ex Z stride du
  let _ : Z.over.left.Over (Spec (.of ℂ)) := ⟨Z.over.hom⟩
  have hprop : IsProper (Z.over.left ↘ Spec (.of ℂ)) := inferInstanceAs (IsProper Z.over.hom)
  have hsm : SmoothOfRelativeDimension (TopologicalSpace.dim Z.over.left)
      (Z.over.left ↘ Spec (.of ℂ)) :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Z.over.left) Z.over.hom)
  have hF := centerExponentFacts X I r hr codimension g
  have hmem : ∀ β, (ex.2.2 β).1 ∈ lat.2.1.1 := hF.2.2.2.1
  refine ⟨hmem, fun β => ?_, fun wt hwt B => ?_⟩
  · have h1 := hF.2.2.2.2 β
    have h2 : du * stride = -2 := du_mul_stride r hr
    have h3 : actualNovikovGrading Z.over (TopologicalSpace.dim Z.over.left) β = _ :=
      actualNovikovGrading_eq_two_mul_numericalTangentFirstChernDegree Z.over
        (TopologicalSpace.dim Z.over.left) β
    rw [h3]
    refine Eq.trans ?_ h1
    linear_combination (ex.2.2 β).2 * h2
  · let incl : Z.scheme ⟶ X.scheme :=
      (masterCenterNormalData X I r hr codimension).2.1.hom.left ≫ I.subschemeι
    have hincl : IsClosedImmersion incl := by dsimp only [incl]; infer_instance
    have commutes : incl ≫ X.structureMap = Z.structureMap := by
      rw [Category.assoc]
      exact Over.w (masterCenterNormalData X I r hr codimension).2.1.hom
    have hf : ∀ β, (ex.2.2 β).1 = ((numericalInclusionPushforward incl commutes β).val, 0) :=
      masterFourierNovikovExponents_center_fst_apply X I r hr codimension g
    refine Set.Finite.subset ((hwt B).preimage' (f := fun β => (⟨(ex.2.2 β).1, hmem β⟩ : lat.2.1.1))
      fun b _ => ?_) fun β hβ => hβ
    by_cases hb : ∃ β₀, (⟨(ex.2.2 β₀).1, hmem β₀⟩ : lat.2.1.1) = b
    · obtain ⟨β₀, rfl⟩ := hb
      refine (finitePushforwardFibers incl commutes
        (numericalInclusionPushforward incl commutes β₀)).subset fun β hβ => ?_
      have h1 : (ex.2.2 β).1 = (ex.2.2 β₀).1 := congrArg Subtype.val hβ
      rw [hf, hf] at h1
      exact Subtype.ext (congrArg Prod.fst h1)
    · exact Set.finite_empty.subset fun β hβ => hb ⟨β, hβ⟩

end HodgeAtoms
