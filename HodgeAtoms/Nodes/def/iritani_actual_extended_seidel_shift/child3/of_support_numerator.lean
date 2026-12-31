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

public import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.of_support_kernel
public import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.of_support_term
public import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.of_support_zfun.api
import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.of_support_term.api
public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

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

/-- The completed numerator of the Seidel correspondence as the signed convolution of the
graded additive fibre kernels. -/
theorem masterSeidelCorrespondence_numerator
    (β : letI := masterTargetMulAction g
      letI := masterTarget_continuousSMul g
      EquivariantNumericalCurveGroup (masterEquivariantTarget X I).over)
    (E : letI := masterTargetMulAction g
      SeidelVariety (masterSeidelCocharacter X I r hr hcodim g β)
        (masterEquivariantTarget X I))
    (ω : AmpleRealDivisorClass (masterEquivariantTarget X I).scheme)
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
    (Δ : ↥(projectiveEffectiveCurveHomology (masterEquivariantTarget X I).over))
    (c₀ : ℤ)
    (hdeg : letI := masterTargetMulAction g
      letI := masterTarget_continuousSMul g
      ∀ (q t : ↥(projectiveEffectiveCurveHomology
          (masterEquivariantTarget X I).over))
        (ε : effectiveNumericalCurveClasses E.variety.structureMap),
        E.IsSectionClass ε (-β + masterOrdinaryCurveClass X I g q -
          masterOrdinaryCurveClass X I g Δ - masterOrdinaryCurveClass X I g t) →
          novikovCurveDegree E.variety ε =
            c₀ + homologicalNovikovDegree (masterEquivariantTarget X I) q -
              homologicalNovikovDegree (masterEquivariantTarget X I) t)
    (hfinT : letI := masterTargetMulAction g
      letI := masterTarget_continuousSMul g
      ∀ q δ : ↥(projectiveEffectiveCurveHomology
          (masterEquivariantTarget X I).over),
        {t : ↥(projectiveEffectiveCurveHomology (masterEquivariantTarget X I).over) |
          ∃ ε : effectiveNumericalCurveClasses E.variety.structureMap,
            E.IsSectionClass ε (-β + masterOrdinaryCurveClass X I g q -
              masterOrdinaryCurveClass X I g δ - masterOrdinaryCurveClass X I g t)}.Finite) :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    let W := masterEquivariantTarget X I
    let M := ↥(projectiveEffectiveCurveHomology W.over)
    let k := masterSeidelCocharacter X I r hr hcodim g β
    let degM := homologicalNovikovDegree W
    let wt := homologicalAmpleEnergy W ω
    ∃ Z : seidelFibreCompletion 0 (ComplexPoint W.over) M degM wt d →+
        seidelFibreCompletion k (ComplexPoint W.over) M degM wt d,
      ∀ (x : seidelFibreCompletion 0 (ComplexPoint W.over) M degM wt d)
        (q : M) (mb : BulkIndex[d])
        (aInf : SeidelFibreCohomology k (ComplexPoint W.over)),
        seidelFibrePairing k W (masterTarget_action_coordinates g)
            (gradedNovikovBulkCoeff ℂ (SeidelFibreCohomology k (ComplexPoint W.over))
              (seidelFibreGrading k (ComplexPoint W.over)) M degM wt d q mb (Z x)) aInf =
          ∑ᶠ t : M × BulkIndex[d] × BulkIndex[d],
            if bulkIndexExponent t.2.1 + bulkIndexExponent t.2.2 = bulkIndexExponent mb then
              ((bulkKoszulSign (fun a => (d a : ℤ))
                ((bulkIndexExponent t.2.1).toMultiset.sort ++
                  (bulkIndexExponent t.2.2).toMultiset.sort).get : ℤ) : ℂ) •
                seidelSectionCoefficient E e (fun a => decide (d a % 2 = 1))
                  (-β + masterOrdinaryCurveClass X I g q -
                    masterOrdinaryCurveClass X I g Δ - masterOrdinaryCurveClass X I g t.1)
                  (bulkIndexExponent t.2.2)
                  (gradedNovikovBulkCoeff ℂ (SeidelFibreCohomology 0 (ComplexPoint W.over))
                    (seidelFibreGrading 0 (ComplexPoint W.over)) M degM wt d t.1 t.2.1 x) aInf
            else 0 := by
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  classical
  let W := masterEquivariantTarget X I
  let M := ↥(projectiveEffectiveCurveHomology W.over)
  let k := masterSeidelCocharacter X I r hr hcodim g β
  let degM := homologicalNovikovDegree W
  let wt := homologicalAmpleEnergy W ω
  obtain ⟨Z, hZcoeff⟩ := masterSeidelCorrespondenceZ_exists X I r hr hcodim g
    β E ω d e he hfin Δ c₀ hdeg hfinT
  refine ⟨Z, ?_⟩
  intro x q mb aInf
  rw [hZcoeff x q mb]
  let S : Set (M × BulkIndex[d] × BulkIndex[d]) :=
    {t : M × BulkIndex[d] × BulkIndex[d] |
      t.1 ∈ {t₁ : M | ∃ ε : effectiveNumericalCurveClasses E.variety.structureMap,
        E.IsSectionClass ε (-β + masterOrdinaryCurveClass X I g q -
          masterOrdinaryCurveClass X I g Δ - masterOrdinaryCurveClass X I g t₁)} ∧
      bulkIndexExponent (d := d) t.2.1 + bulkIndexExponent (d := d) t.2.2 =
        bulkIndexExponent (d := d) mb}
  have hT : Set.Finite {t₁ : M | ∃ ε : effectiveNumericalCurveClasses E.variety.structureMap,
      E.IsSectionClass ε (-β + masterOrdinaryCurveClass X I g q -
        masterOrdinaryCurveClass X I g Δ - masterOrdinaryCurveClass X I g t₁)} := hfinT q Δ
  have hB : Set.Finite {p : BulkIndex[d] × BulkIndex[d] |
      bulkIndexExponent (d := d) p.1 + bulkIndexExponent (d := d) p.2 =
        bulkIndexExponent (d := d) mb} := seidelBulkSplit_finite d mb
  have hS : Set.Finite S := by
    refine (hT.prod hB).subset ?_
    intro t ht
    exact ⟨ht.1, ht.2⟩
  have hsub : Function.support (fun t : M × BulkIndex[d] × BulkIndex[d] =>
      masterSeidelCorrespondenceTerm X I r hr hcodim g β E ω d e he hfin Δ x q mb t) ⊆ S := by
    intro t ht
    change masterSeidelCorrespondenceTerm X I r hr hcodim g β E ω d e he hfin Δ x q mb t ≠ 0 at ht
    constructor
    · by_contra hnot
      have hn : ¬ ∃ ε, E.IsSectionClass ε
          (-β + masterOrdinaryCurveClass X I g q -
            masterOrdinaryCurveClass X I g Δ - masterOrdinaryCurveClass X I g t.1) := by
        intro hex
        exact hnot hex
      have hsplit : bulkIndexExponent (d := d) t.2.1 + bulkIndexExponent (d := d) t.2.2 =
          bulkIndexExponent (d := d) mb := by
        by_contra hsp
        apply ht
        rw [masterSeidelCorrespondenceTerm_def (X := X) (I := I) (r := r) (hr := hr)
          (hcodim := hcodim) (g := g) (β := β) (E := E) (ω := ω) (d := d) (e := e)
          (he := he) (hfin := hfin) (Δ := Δ) (x := x) (q := q) (mb := mb) (t := t),
          if_neg hsp]
      have hzero := (masterSeidelSectionKernel_properties X I r hr hcodim g β E d e he hfin
        (-β + masterOrdinaryCurveClass X I g q -
          masterOrdinaryCurveClass X I g Δ - masterOrdinaryCurveClass X I g t.1)
        (bulkIndexExponent t.2.2)).2.2
        (gradedNovikovBulkCoeff ℂ
          (SeidelFibreCohomology 0 (ComplexPoint W.over))
          (seidelFibreGrading 0 (ComplexPoint W.over)) M degM wt d t.1 t.2.1 x) hn
      apply ht
      rw [masterSeidelCorrespondenceTerm_def (X := X) (I := I) (r := r) (hr := hr)
        (hcodim := hcodim) (g := g) (β := β) (E := E) (ω := ω) (d := d) (e := e)
        (he := he) (hfin := hfin) (Δ := Δ) (x := x) (q := q) (mb := mb) (t := t)]
      rw [if_pos hsplit, hzero, smul_zero]
    · by_contra hsp
      apply ht
      rw [masterSeidelCorrespondenceTerm_def (X := X) (I := I) (r := r) (hr := hr)
        (hcodim := hcodim) (g := g) (β := β) (E := E) (ω := ω) (d := d) (e := e)
        (he := he) (hfin := hfin) (Δ := Δ) (x := x) (q := q) (mb := mb) (t := t),
        if_neg hsp]
  let rhsTerm (t : M × BulkIndex[d] × BulkIndex[d]) : MvPolynomial Bool ℂ :=
    if bulkIndexExponent (d := d) t.2.1 + bulkIndexExponent (d := d) t.2.2 =
        bulkIndexExponent (d := d) mb then
      ((bulkKoszulSign (fun a => (d a : ℤ))
        ((bulkIndexExponent t.2.1).toMultiset.sort ++
          (bulkIndexExponent t.2.2).toMultiset.sort).get : ℤ) : ℂ) •
        seidelSectionCoefficient E e (fun a => decide (d a % 2 = 1))
          (-β + masterOrdinaryCurveClass X I g q -
            masterOrdinaryCurveClass X I g Δ - masterOrdinaryCurveClass X I g t.1)
          (bulkIndexExponent t.2.2)
          (gradedNovikovBulkCoeff ℂ (SeidelFibreCohomology 0 (ComplexPoint W.over))
            (seidelFibreGrading 0 (ComplexPoint W.over)) M degM wt d t.1 t.2.1 x) aInf
    else 0
  have hsubR : Function.support rhsTerm ⊆ S := by
    intro t ht
    change rhsTerm t ≠ 0 at ht
    constructor
    · by_contra hnot
      have hn : ¬ ∃ ε, E.IsSectionClass ε
          (-β + masterOrdinaryCurveClass X I g q -
            masterOrdinaryCurveClass X I g Δ - masterOrdinaryCurveClass X I g t.1) := by
        intro hex
        exact hnot hex
      have hsplit : bulkIndexExponent (d := d) t.2.1 + bulkIndexExponent (d := d) t.2.2 =
          bulkIndexExponent (d := d) mb := by
        by_contra hsp
        apply ht
        unfold rhsTerm
        rw [if_neg hsp]
      apply ht
      unfold rhsTerm
      rw [if_pos hsplit]
      rw [seidelSectionCoefficient_eq_zero_of_no_section E e
        (fun a => decide (d a % 2 = 1)) _
        (bulkIndexExponent t.2.2) _ _ hn, smul_zero]
    · by_contra hsp
      apply ht
      unfold rhsTerm
      rw [if_neg hsp]
  rw [masterSeidelCorrespondenceU_def (X := X) (I := I) (r := r) (hr := hr)
    (hcodim := hcodim) (g := g) (β := β) (E := E) (ω := ω) (d := d) (e := e)
    (he := he) (hfin := hfin) (Δ := Δ) (x := x) (q := q) (mb := mb)]
  change seidelFibrePairing k W (masterTarget_action_coordinates g)
    (∑ᶠ t : M × BulkIndex[d] × BulkIndex[d],
      masterSeidelCorrespondenceTerm X I r hr hcodim g β E ω d e he hfin Δ x q mb t) aInf =
    ∑ᶠ t : M × BulkIndex[d] × BulkIndex[d], rhsTerm t
  rw [finsum_eq_sum_of_support_subset
    (fun t : M × BulkIndex[d] × BulkIndex[d] =>
      masterSeidelCorrespondenceTerm X I r hr hcodim g β E ω d e he hfin Δ x q mb t)
    (s := hS.toFinset)
    (by intro t ht; exact hS.mem_toFinset.mpr (hsub ht))]
  rw [finsum_eq_sum_of_support_subset rhsTerm (s := hS.toFinset)
    (by intro t ht; exact hS.mem_toFinset.mpr (hsubR ht))]
  rw [map_sum]
  rw [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun t ht => ?_
  have hsp := (hS.mem_toFinset.mp ht).2
  rw [masterSeidelCorrespondenceTerm_def (X := X) (I := I) (r := r) (hr := hr)
    (hcodim := hcodim) (g := g) (β := β) (E := E) (ω := ω) (d := d) (e := e)
    (he := he) (hfin := hfin) (Δ := Δ) (x := x) (q := q) (mb := mb) (t := t)]
  unfold rhsTerm
  rw [if_pos hsp]
  rw [map_smul]
  have h := ((masterSeidelSectionKernel_properties X I r hr hcodim g β E d e he hfin
    (-β + masterOrdinaryCurveClass X I g q -
      masterOrdinaryCurveClass X I g Δ - masterOrdinaryCurveClass X I g t.1)
    (bulkIndexExponent t.2.2)).1
    (gradedNovikovBulkCoeff ℂ (SeidelFibreCohomology 0 (ComplexPoint W.over))
      (seidelFibreGrading 0 (ComplexPoint W.over)) M degM wt d t.1 t.2.1 x) aInf)
  rw [LinearMap.smul_apply, h]
  rw [if_pos hsp]

end HodgeAtoms

