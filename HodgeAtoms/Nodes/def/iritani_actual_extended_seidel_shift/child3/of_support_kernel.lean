module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.coordinates
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_action_coordinates
public import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinates.api
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.novikovCurveDegree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring.ample_curve_energy_public.AmpleRealDivisorClass
public import HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.recognition
import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.section_coefficient.represent
import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.child4_public.gradedNovikovBulkCompletion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations.homogeneous_module_completion.api.functoriality_public.limitProj.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.section_support
import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.master_ordinary_torsion
import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.cleared.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing.seidelFibrePairing_separating
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.generation.homogeneous_family
import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.bulk_split
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.inverse_section_empty.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.homological_ample_energy.api

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

attribute [local instance] Classical.propDecidable

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "BulkIndex[" d "]" => (({a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ) ×
  Finset {a : {n : ℕ // 0 < n} // Odd (d a)})

universe u

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)] (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I
    ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)

/-- The inverse equivalence on a single direct-summand limit lies in the corresponding
homogeneous piece of the completion. -/
theorem nativeFiltered_equiv_symm_lof_mem_piece
    {C K : Type u} [Ring C] [AddCommGroup K] [Module C K]
    (G : ℤ → Submodule C K) (F : ℕ → Submodule C K) (hF : Antitone F) (w : ℤ)
    (a : ↥(CategoryTheory.Limits.limit
      (NativeFilteredGradedModuleCompletion.tower G F hF w))) :
    (NativeFilteredGradedModuleCompletion.equiv G F hF).symm
      (DirectSum.lof C ℤ _ w a) ∈
      NativeFilteredGradedModuleCompletion.piece G F hF w := by
  refine (NativeFilteredGradedModuleCompletion.mem_piece_iff G F hF w _).mpr ?_
  intro v n hv
  rw [NativeFilteredGradedModuleCompletion.proj_eq_limit_π G F hF v n,
    LinearEquiv.apply_symm_apply, DirectSum.lof_eq_of,
    DirectSum.of_eq_of_ne w v _ hv, map_zero]
  rfl

/-- An element of the completion is the finite sum of the inverse equivalence images of its
nonzero degreewise limit components. -/
theorem nativeFiltered_equiv_sum_lof
    {C K : Type u} [Ring C] [AddCommGroup K] [Module C K]
    (G : ℤ → Submodule C K) (F : ℕ → Submodule C K) (hF : Antitone F)
    (x : NativeFilteredGradedModuleCompletion.completion G F hF) :
    x = ∑ v ∈ ((NativeFilteredGradedModuleCompletion.equiv G F hF) x).support,
      (NativeFilteredGradedModuleCompletion.equiv G F hF).symm
        (DirectSum.lof C ℤ _ v
          (((NativeFilteredGradedModuleCompletion.equiv G F hF) x) v)) := by
  classical
  let e := NativeFilteredGradedModuleCompletion.equiv G F hF
  have h1 : e x = ∑ v ∈ (e x).support,
      DirectSum.lof C ℤ _ v ((e x) v) := by
    apply DFinsupp.ext
    intro v
    rw [DirectSum.sum_apply]
    by_cases hv : v ∈ (e x).support
    · rw [Finset.sum_eq_single v]
      · simp [DirectSum.lof_eq_of]
      · intro w' _ hne
        simp [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne w' v _ (Ne.symm hne)]
      · intro hnot; exact absurd hv hnot
    · rw [DFinsupp.notMem_support_iff.mp hv]
      symm
      refine Finset.sum_eq_zero fun w' hw' => ?_
      simp [DirectSum.lof_eq_of,
        DirectSum.of_eq_of_ne w' v _ (fun h => hv (h.symm ▸ hw'))]
  nth_rewrite 1 [← e.symm_apply_apply x]
  nth_rewrite 1 [h1]
  rw [map_sum]

/-- For a section class `sec` and bulk exponent `p`, the unique additive map of Seidel fibres
whose pairing with every target class is the bulk section coefficient. -/
noncomputable def masterSeidelSectionKernel
    (β : letI := masterTargetMulAction g
      letI := masterTarget_continuousSMul g
      EquivariantNumericalCurveGroup (masterEquivariantTarget X I).over)
    (E : letI := masterTargetMulAction g
      SeidelVariety (masterSeidelCocharacter X I r hr hcodim g β)
        (masterEquivariantTarget X I))
    (d : {a : ℕ // 0 < a} → ℕ)
    (e : letI := masterTargetMulAction g
      letI := masterTarget_continuousSMul g
      {a : ℕ // 0 < a} →
        BorelCohomologyRing (ComplexPoint (masterEquivariantTarget X I).over) ℂ)
    (he : ∀ a q, q ≠ d a → (e a) q = 0)
    (hfin : letI := masterTargetMulAction g
      letI := masterTarget_continuousSMul g
      ∀ sec : EquivariantNumericalCurveGroup (masterEquivariantTarget X I).over,
        {ε : effectiveNumericalCurveClasses E.variety.structureMap |
          E.IsSectionClass ε sec}.Finite)
    (sec : letI := masterTargetMulAction g
      letI := masterTarget_continuousSMul g
      EquivariantNumericalCurveGroup (masterEquivariantTarget X I).over)
    (p : {a : ℕ // 0 < a} →₀ ℕ) :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    SeidelFibreCohomology 0 (ComplexPoint (masterEquivariantTarget X I).over) →+
      SeidelFibreCohomology (masterSeidelCocharacter X I r hr hcodim g β)
        (ComplexPoint (masterEquivariantTarget X I).over) := by
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  exact (seidelSectionCoefficient_existsUnique_map (masterTarget_action_coordinates g) E d e he
    (fun a => decide (d a % 2 = 1)) sec (hfin sec) p).choose

/-- The kernel satisfies its defining pairing formula, its degree shift under a common section
degree, and vanishes when no section class exists. -/
theorem masterSeidelSectionKernel_properties
    (β : letI := masterTargetMulAction g
      letI := masterTarget_continuousSMul g
      EquivariantNumericalCurveGroup (masterEquivariantTarget X I).over)
    (E : letI := masterTargetMulAction g
      SeidelVariety (masterSeidelCocharacter X I r hr hcodim g β)
        (masterEquivariantTarget X I))
    (d : {a : ℕ // 0 < a} → ℕ)
    (e : letI := masterTargetMulAction g
      letI := masterTarget_continuousSMul g
      {a : ℕ // 0 < a} →
        BorelCohomologyRing (ComplexPoint (masterEquivariantTarget X I).over) ℂ)
    (he : ∀ a q, q ≠ d a → (e a) q = 0)
    (hfin : letI := masterTargetMulAction g
      letI := masterTarget_continuousSMul g
      ∀ sec : EquivariantNumericalCurveGroup (masterEquivariantTarget X I).over,
        {ε : effectiveNumericalCurveClasses E.variety.structureMap |
          E.IsSectionClass ε sec}.Finite)
    (sec : letI := masterTargetMulAction g
      letI := masterTarget_continuousSMul g
      EquivariantNumericalCurveGroup (masterEquivariantTarget X I).over)
    (p : {a : ℕ // 0 < a} →₀ ℕ) :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    let k := masterSeidelCocharacter X I r hr hcodim g β
    let odd : {a : ℕ // 0 < a} → Bool := fun a => decide (d a % 2 = 1)
    (∀ (x : SeidelFibreCohomology 0 (ComplexPoint (masterEquivariantTarget X I).over))
        (y : SeidelFibreCohomology k (ComplexPoint (masterEquivariantTarget X I).over)),
      seidelFibrePairing k (masterEquivariantTarget X I) (masterTarget_action_coordinates g)
          (masterSeidelSectionKernel X I r hr hcodim g β E d e he hfin sec p x) y =
        seidelSectionCoefficient E e odd sec p x y) ∧
      (∀ (b : ℤ), (∀ ε, E.IsSectionClass ε sec →
          novikovCurveDegree E.variety ε = b) →
        ∀ (w : ℤ) (x : SeidelFibreCohomology 0 (ComplexPoint (masterEquivariantTarget X I).over)),
          x ∈ (seidelFibreGrading 0 (ComplexPoint (masterEquivariantTarget X I).over)).piece w →
          masterSeidelSectionKernel X I r hr hcodim g β E d e he hfin sec p x ∈
            (seidelFibreGrading k (ComplexPoint (masterEquivariantTarget X I).over)).piece
              (w - (p.sum fun j c => (c : ℤ) * (2 - (d j : ℤ))) + 4 - b)) ∧
      (∀ (x : SeidelFibreCohomology 0 (ComplexPoint (masterEquivariantTarget X I).over)),
        (¬ ∃ ε, E.IsSectionClass ε sec) →
        masterSeidelSectionKernel X I r hr hcodim g β E d e he hfin sec p x = 0) := by
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  let k := masterSeidelCocharacter X I r hr hcodim g β
  let odd : {a : ℕ // 0 < a} → Bool := fun a => decide (d a % 2 = 1)
  have h := (seidelSectionCoefficient_existsUnique_map (masterTarget_action_coordinates g) E d e he
    odd sec (hfin sec) p).choose_spec
  let K := (seidelSectionCoefficient_existsUnique_map (masterTarget_action_coordinates g) E d e he
    odd sec (hfin sec) p).choose
  have hK : masterSeidelSectionKernel X I r hr hcodim g β E d e he hfin sec p = K := rfl
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    rw [hK]
    exact h.1.1 x y
  · intro b hb w x hx
    rw [hK]
    exact h.1.2 b hb w x hx
  · intro x hn
    apply seidelFibrePairing_separating k (masterEquivariantTarget X I)
      (masterTarget_action_coordinates g)
    intro y
    rw [hK, h.1.1 x y]
    exact seidelSectionCoefficient_eq_zero_of_no_section E e odd sec p x y hn


end HodgeAtoms
