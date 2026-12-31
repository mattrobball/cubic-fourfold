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
public import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.of_support_term.coefficients
import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.of_support_term.additivity.api
public import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.of_support_z
public import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.of_support_zfun
import all HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.of_support_zfun
public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj
open scoped TensorProduct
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

/-- The coefficient of the completed numerator at `(q, mb)` is the convolution coefficient. -/
theorem masterSeidelCorrespondenceZfun_coeff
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
              masterOrdinaryCurveClass X I g δ - masterOrdinaryCurveClass X I g t)}.Finite)
    (x : letI := masterTargetMulAction g
      letI := masterTarget_continuousSMul g
      seidelFibreCompletion 0 (ComplexPoint (masterEquivariantTarget X I).over)
        ↥(projectiveEffectiveCurveHomology (masterEquivariantTarget X I).over)
        (homologicalNovikovDegree (masterEquivariantTarget X I))
        (homologicalAmpleEnergy (masterEquivariantTarget X I) ω) d)
    (q : ↥(projectiveEffectiveCurveHomology (masterEquivariantTarget X I).over))
    (mb : BulkIndex[d]) :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    gradedNovikovBulkCoeff ℂ
      (SeidelFibreCohomology (masterSeidelCocharacter X I r hr hcodim g β)
        (ComplexPoint (masterEquivariantTarget X I).over))
      (seidelFibreGrading (masterSeidelCocharacter X I r hr hcodim g β)
        (ComplexPoint (masterEquivariantTarget X I).over))
      ↥(projectiveEffectiveCurveHomology (masterEquivariantTarget X I).over)
      (homologicalNovikovDegree (masterEquivariantTarget X I))
      (homologicalAmpleEnergy (masterEquivariantTarget X I) ω) d q mb
      (masterSeidelCorrespondenceZfun X I r hr hcodim g β E ω d e he hfin Δ c₀ hdeg hfinT x) =
    masterSeidelCorrespondenceU X I r hr hcodim g β E ω d e he hfin Δ x q mb := by
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  classical
  let W := masterEquivariantTarget X I
  let F := ComplexPoint W.over
  let M := ↥(projectiveEffectiveCurveHomology W.over)
  let k := masterSeidelCocharacter X I r hr hcodim g β
  let degM := homologicalNovikovDegree W
  let wt := homologicalAmpleEnergy W ω
  let H0 := SeidelFibreCohomology 0 F
  let Hk := SeidelFibreCohomology k F
  let GH0 := seidelFibreGrading 0 F
  let GHk := seidelFibreGrading k F
  let K0 := ((H0 ⊗[ℂ] AddMonoidAlgebra ℂ M) ⊗[ℂ]
    BulkSuperPolynomialAlgebra ℂ (fun a : {a : ℕ // 0 < a} => (d a : ℤ)))
  letI : AddCommGroup (H0 ⊗[ℂ] AddMonoidAlgebra ℂ M) := inferInstance
  letI : AddCommGroup K0 := inferInstance
  letI : Module ℂ K0 := inferInstance
  let GS0 : ℤ → Submodule ℂ K0 :=
    (gradedNovikovBulkGrading ℂ H0 GH0 M degM d).piece
  let FS0 : ℕ → Submodule ℂ K0 :=
    fun n => (gradedNovikovBulkFiltration ℂ H0 M wt d n).map
      (gradedNovikovBulkTensorEquiv ℂ (H := H0) (M := M) d).toLinearMap
  let hFS0 : Antitone FS0 := fun _ _ hmn =>
    Submodule.map_mono (f := (gradedNovikovBulkTensorEquiv ℂ (H := H0) (M := M) d).toLinearMap)
      (gradedNovikovBulkFiltration_antitone ℂ H0 M wt d hmn)
  let zHom (w : ℤ) : gradedNovikovBulkPiece ℂ GH0 degM wt d w →+
      gradedNovikovBulkCompletion ℂ Hk GHk M degM wt d :=
    AddMonoidHom.mk' (masterSeidelCorrespondenceZHom X I r hr hcodim g β E ω d e he hfin Δ c₀ hdeg hfinT w)
      (masterSeidelCorrespondenceZHom_add X I r hr hcodim g β E ω d e he hfin Δ c₀ hdeg hfinT w)
  let e0 := @NativeFilteredGradedModuleCompletion.equiv ℂ K0 _ _ _ GS0 FS0 hFS0
  calc
    gradedNovikovBulkCoeff ℂ Hk GHk M degM wt d q mb (masterSeidelCorrespondenceZfun X I r hr hcodim g β E ω d e he hfin Δ c₀ hdeg hfinT x)
      = ∑ v ∈ (e0 x).support,
          gradedNovikovBulkCoeff ℂ Hk GHk M degM wt d q mb
            (zHom v ⟨e0.symm (DirectSum.lof ℂ ℤ _ v ((e0 x) v)),
              @nativeFiltered_equiv_symm_lof_mem_piece ℂ K0 _ _ _ GS0 FS0 hFS0 v _⟩) := by
        dsimp only [masterSeidelCorrespondenceZfun]
        exact map_sum _ _ _
    _ = ∑ v ∈ (e0 x).support,
          masterSeidelCorrespondenceU X I r hr hcodim g β E ω d e he hfin Δ (e0.symm (DirectSum.lof ℂ ℤ _ v ((e0 x) v))) q mb := by
        refine Finset.sum_congr rfl fun v _ => ?_
        exact masterSeidelCorrespondenceZHom_coeff X I r hr hcodim g β E ω d e he hfin Δ c₀ hdeg hfinT v
          ⟨e0.symm (DirectSum.lof ℂ ℤ _ v ((e0 x) v)),
            @nativeFiltered_equiv_symm_lof_mem_piece ℂ K0 _ _ _ GS0 FS0 hFS0 v _⟩ q mb
    _ = masterSeidelCorrespondenceU X I r hr hcodim g β E ω d e he hfin Δ (∑ v ∈ (e0 x).support,
          e0.symm (DirectSum.lof ℂ ℤ _ v ((e0 x) v))) q mb := by
        have hsum : ∀ (s : Finset ℤ)
            (f : ℤ → gradedNovikovBulkCompletion ℂ H0 GH0 M degM wt d),
            (∑ v ∈ s, masterSeidelCorrespondenceU X I r hr hcodim g β E ω d e he hfin Δ
                (f v) q mb) =
              masterSeidelCorrespondenceU X I r hr hcodim g β E ω d e he hfin Δ
                (∑ v ∈ s, f v) q mb := by
          intro s
          induction s using Finset.induction_on with
          | empty =>
              intro f
              simp only [Finset.sum_empty]
              exact ((masterSeidelCorrespondenceU_add_zero X I r hr hcodim g β E ω d e he hfin Δ
                hfinT).2 q mb).symm
          | insert a s ha ih =>
              intro f
              rw [Finset.sum_insert ha, Finset.sum_insert ha,
                (masterSeidelCorrespondenceU_add_zero X I r hr hcodim g β E ω d e he hfin Δ
                  hfinT).1 (f a) (∑ v ∈ s, f v) q mb, ih f]
        exact hsum (e0 x).support
          (fun v => e0.symm (DirectSum.lof ℂ ℤ _ v ((e0 x) v)))
    _ = masterSeidelCorrespondenceU X I r hr hcodim g β E ω d e he hfin Δ x q mb := by
        exact congrArg
          (fun z : gradedNovikovBulkCompletion ℂ H0 GH0 M degM wt d =>
            masterSeidelCorrespondenceU X I r hr hcodim g β E ω d e he hfin Δ z q mb)
          (@nativeFiltered_equiv_sum_lof ℂ K0 _ _ _ GS0 FS0 hFS0 x).symm

/-- The completed numerator map is additive in the input. -/
theorem masterSeidelCorrespondenceZfun_add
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
              masterOrdinaryCurveClass X I g δ - masterOrdinaryCurveClass X I g t)}.Finite)
    (x : letI := masterTargetMulAction g
      letI := masterTarget_continuousSMul g
      seidelFibreCompletion 0 (ComplexPoint (masterEquivariantTarget X I).over)
        ↥(projectiveEffectiveCurveHomology (masterEquivariantTarget X I).over)
        (homologicalNovikovDegree (masterEquivariantTarget X I))
        (homologicalAmpleEnergy (masterEquivariantTarget X I) ω) d)
    (y : letI := masterTargetMulAction g
      letI := masterTarget_continuousSMul g
      seidelFibreCompletion 0 (ComplexPoint (masterEquivariantTarget X I).over)
        ↥(projectiveEffectiveCurveHomology (masterEquivariantTarget X I).over)
        (homologicalNovikovDegree (masterEquivariantTarget X I))
        (homologicalAmpleEnergy (masterEquivariantTarget X I) ω) d) :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    masterSeidelCorrespondenceZfun X I r hr hcodim g β E ω d e he hfin Δ c₀ hdeg hfinT (x + y) = masterSeidelCorrespondenceZfun X I r hr hcodim g β E ω d e he hfin Δ c₀ hdeg hfinT x + masterSeidelCorrespondenceZfun X I r hr hcodim g β E ω d e he hfin Δ c₀ hdeg hfinT y := by
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  apply gradedNovikovBulkCoeff_ext ℂ
    (SeidelFibreCohomology (masterSeidelCocharacter X I r hr hcodim g β)
      (ComplexPoint (masterEquivariantTarget X I).over))
    (seidelFibreGrading (masterSeidelCocharacter X I r hr hcodim g β)
      (ComplexPoint (masterEquivariantTarget X I).over))
    ↥(projectiveEffectiveCurveHomology (masterEquivariantTarget X I).over)
    (homologicalNovikovDegree (masterEquivariantTarget X I))
    (homologicalAmpleEnergy (masterEquivariantTarget X I) ω) d
  intro q mb
  have hxy := masterSeidelCorrespondenceZfun_coeff X I r hr hcodim g β E ω d e he hfin Δ c₀ hdeg hfinT (x + y) q mb
  have hx := masterSeidelCorrespondenceZfun_coeff X I r hr hcodim g β E ω d e he hfin Δ c₀ hdeg hfinT x q mb
  have hy := masterSeidelCorrespondenceZfun_coeff X I r hr hcodim g β E ω d e he hfin Δ c₀ hdeg hfinT y q mb
  have hu := (masterSeidelCorrespondenceU_add_zero X I r hr hcodim g β E ω d e he hfin Δ hfinT).1 x y q mb
  calc
    gradedNovikovBulkCoeff ℂ
        (SeidelFibreCohomology (masterSeidelCocharacter X I r hr hcodim g β)
          (ComplexPoint (masterEquivariantTarget X I).over))
        (seidelFibreGrading (masterSeidelCocharacter X I r hr hcodim g β)
          (ComplexPoint (masterEquivariantTarget X I).over))
        ↥(projectiveEffectiveCurveHomology (masterEquivariantTarget X I).over)
        (homologicalNovikovDegree (masterEquivariantTarget X I))
        (homologicalAmpleEnergy (masterEquivariantTarget X I) ω) d q mb
        (masterSeidelCorrespondenceZfun X I r hr hcodim g β E ω d e he hfin Δ c₀ hdeg hfinT (x + y))
      = masterSeidelCorrespondenceU X I r hr hcodim g β E ω d e he hfin Δ (x + y) q mb := hxy
    _ = masterSeidelCorrespondenceU X I r hr hcodim g β E ω d e he hfin Δ x q mb +
          masterSeidelCorrespondenceU X I r hr hcodim g β E ω d e he hfin Δ y q mb := hu
    _ = gradedNovikovBulkCoeff ℂ
          (SeidelFibreCohomology (masterSeidelCocharacter X I r hr hcodim g β)
            (ComplexPoint (masterEquivariantTarget X I).over))
          (seidelFibreGrading (masterSeidelCocharacter X I r hr hcodim g β)
            (ComplexPoint (masterEquivariantTarget X I).over))
          ↥(projectiveEffectiveCurveHomology (masterEquivariantTarget X I).over)
          (homologicalNovikovDegree (masterEquivariantTarget X I))
          (homologicalAmpleEnergy (masterEquivariantTarget X I) ω) d q mb
          (masterSeidelCorrespondenceZfun X I r hr hcodim g β E ω d e he hfin Δ c₀ hdeg hfinT x) +
        gradedNovikovBulkCoeff ℂ
          (SeidelFibreCohomology (masterSeidelCocharacter X I r hr hcodim g β)
            (ComplexPoint (masterEquivariantTarget X I).over))
          (seidelFibreGrading (masterSeidelCocharacter X I r hr hcodim g β)
            (ComplexPoint (masterEquivariantTarget X I).over))
          ↥(projectiveEffectiveCurveHomology (masterEquivariantTarget X I).over)
          (homologicalNovikovDegree (masterEquivariantTarget X I))
          (homologicalAmpleEnergy (masterEquivariantTarget X I) ω) d q mb
          (masterSeidelCorrespondenceZfun X I r hr hcodim g β E ω d e he hfin Δ c₀ hdeg hfinT y) := by
        rw [hx, hy]
    _ = gradedNovikovBulkCoeff ℂ
          (SeidelFibreCohomology (masterSeidelCocharacter X I r hr hcodim g β)
            (ComplexPoint (masterEquivariantTarget X I).over))
          (seidelFibreGrading (masterSeidelCocharacter X I r hr hcodim g β)
            (ComplexPoint (masterEquivariantTarget X I).over))
          ↥(projectiveEffectiveCurveHomology (masterEquivariantTarget X I).over)
          (homologicalNovikovDegree (masterEquivariantTarget X I))
          (homologicalAmpleEnergy (masterEquivariantTarget X I) ω) d q mb
          (masterSeidelCorrespondenceZfun X I r hr hcodim g β E ω d e he hfin Δ c₀ hdeg hfinT x +
            masterSeidelCorrespondenceZfun X I r hr hcodim g β E ω d e he hfin Δ c₀ hdeg hfinT y) := by
        have hmap := map_add (gradedNovikovBulkCoeff ℂ
          (SeidelFibreCohomology (masterSeidelCocharacter X I r hr hcodim g β)
            (ComplexPoint (masterEquivariantTarget X I).over))
          (seidelFibreGrading (masterSeidelCocharacter X I r hr hcodim g β)
            (ComplexPoint (masterEquivariantTarget X I).over))
          ↥(projectiveEffectiveCurveHomology (masterEquivariantTarget X I).over)
          (homologicalNovikovDegree (masterEquivariantTarget X I))
          (homologicalAmpleEnergy (masterEquivariantTarget X I) ω) d q mb)
        exact (hmap _ _).symm

/-- For every input there is a completed numerator with the convolution coefficient family. -/
theorem masterSeidelCorrespondenceZ_exists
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
    ∃ Z : seidelFibreCompletion 0
          (ComplexPoint (masterEquivariantTarget X I).over)
          ↥(projectiveEffectiveCurveHomology (masterEquivariantTarget X I).over)
          (homologicalNovikovDegree (masterEquivariantTarget X I))
          (homologicalAmpleEnergy (masterEquivariantTarget X I) ω) d →+
        seidelFibreCompletion (masterSeidelCocharacter X I r hr hcodim g β)
          (ComplexPoint (masterEquivariantTarget X I).over)
          ↥(projectiveEffectiveCurveHomology (masterEquivariantTarget X I).over)
          (homologicalNovikovDegree (masterEquivariantTarget X I))
          (homologicalAmpleEnergy (masterEquivariantTarget X I) ω) d,
      ∀ (x : seidelFibreCompletion 0
          (ComplexPoint (masterEquivariantTarget X I).over)
          ↥(projectiveEffectiveCurveHomology (masterEquivariantTarget X I).over)
          (homologicalNovikovDegree (masterEquivariantTarget X I))
          (homologicalAmpleEnergy (masterEquivariantTarget X I) ω) d)
        (q : ↥(projectiveEffectiveCurveHomology (masterEquivariantTarget X I).over))
        (mb : BulkIndex[d]),
        gradedNovikovBulkCoeff ℂ
          (SeidelFibreCohomology (masterSeidelCocharacter X I r hr hcodim g β)
            (ComplexPoint (masterEquivariantTarget X I).over))
          (seidelFibreGrading (masterSeidelCocharacter X I r hr hcodim g β)
            (ComplexPoint (masterEquivariantTarget X I).over))
          ↥(projectiveEffectiveCurveHomology (masterEquivariantTarget X I).over)
          (homologicalNovikovDegree (masterEquivariantTarget X I))
          (homologicalAmpleEnergy (masterEquivariantTarget X I) ω) d q mb (Z x) =
        masterSeidelCorrespondenceU X I r hr hcodim g β E ω d e he hfin Δ x q mb := by
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  let Z : seidelFibreCompletion 0
        (ComplexPoint (masterEquivariantTarget X I).over)
        ↥(projectiveEffectiveCurveHomology (masterEquivariantTarget X I).over)
        (homologicalNovikovDegree (masterEquivariantTarget X I))
        (homologicalAmpleEnergy (masterEquivariantTarget X I) ω) d →+
      seidelFibreCompletion (masterSeidelCocharacter X I r hr hcodim g β)
        (ComplexPoint (masterEquivariantTarget X I).over)
        ↥(projectiveEffectiveCurveHomology (masterEquivariantTarget X I).over)
        (homologicalNovikovDegree (masterEquivariantTarget X I))
        (homologicalAmpleEnergy (masterEquivariantTarget X I) ω) d :=
    AddMonoidHom.mk'
      (masterSeidelCorrespondenceZfun X I r hr hcodim g β E ω d e he hfin Δ c₀ hdeg hfinT)
      (fun x y => masterSeidelCorrespondenceZfun_add X I r hr hcodim g β E ω d e he hfin Δ c₀ hdeg hfinT x y)
  refine ⟨Z, ?_⟩
  intro x q mb
  exact masterSeidelCorrespondenceZfun_coeff X I r hr hcodim g β E ω d e he hfin Δ c₀ hdeg hfinT x q mb

end HodgeAtoms
