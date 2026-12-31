module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.coordinates
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_action_coordinates
public import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinates.api
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.novikovCurveDegree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring.ample_curve_energy_public.AmpleRealDivisorClass
import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.of_support_numerator
import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.coordinates.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.inverse_section_empty.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.section_support
import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.master_ordinary_torsion
import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.cleared.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.homological_ample_energy.api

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

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)] (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I
    ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)

/-- The untransported section-class correspondence of an equivariant curve class of the master
blowup exists and is unique, assuming section finiteness, the constant Novikov-degree shift,
and a translated effective-cone support bound for the supplied Seidel variety. -/
theorem masterSeidelCorrespondence_existsUnique_of_support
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
    (hdeg : letI := masterTargetMulAction g
      letI := masterTarget_continuousSMul g
      ∀ (δ : ↥(projectiveEffectiveCurveHomology
          (masterEquivariantTarget X I).over)),
        ∃ c : ℤ, ∀ (q t : ↥(projectiveEffectiveCurveHomology
            (masterEquivariantTarget X I).over))
          (ε : effectiveNumericalCurveClasses E.variety.structureMap),
          E.IsSectionClass ε (-β + masterOrdinaryCurveClass X I g q -
            masterOrdinaryCurveClass X I g δ - masterOrdinaryCurveClass X I g t) →
            novikovCurveDegree E.variety ε =
              c + homologicalNovikovDegree (masterEquivariantTarget X I) q -
                homologicalNovikovDegree (masterEquivariantTarget X I) t)
    (hsupport : letI := masterTargetMulAction g
      letI := masterTarget_continuousSMul g
      ∃ σ : EquivariantNumericalCurveGroup (masterEquivariantTarget X I).over,
        ∀ (q δ t : ↥(projectiveEffectiveCurveHomology
              (masterEquivariantTarget X I).over))
          (ε : effectiveNumericalCurveClasses E.variety.structureMap),
          E.IsSectionClass ε (-β + masterOrdinaryCurveClass X I g q -
            masterOrdinaryCurveClass X I g δ - masterOrdinaryCurveClass X I g t) →
            ∃ d' : ↥(projectiveEffectiveCurveHomology (masterEquivariantTarget X I).over),
              -β + masterOrdinaryCurveClass X I g q -
                masterOrdinaryCurveClass X I g δ - masterOrdinaryCurveClass X I g t =
              σ + masterOrdinaryCurveClass X I g d') :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    ∃! F, IsSeidelCorrespondence (masterTarget_action_coordinates g)
      E d e (homologicalNovikovDegree (masterEquivariantTarget X I))
      (homologicalAmpleEnergy (masterEquivariantTarget X I) ω)
      (masterNovikovEnergy_nonneg X I ω)
      (masterOrdinaryCurveClass X I g)
      (masterOrdinaryCurveClass_eq_ordinaryEquivariantCurveClass X I g)
      β (masterCocharacterHom X I r hr hcodim g)
      (masterCocharacterHom_cast_eq X I r hr hcodim g)
      (by rw [masterCocharacterHom_apply X I r hr hcodim g β]
          exact masterSeidelCocharacter_eq X I r hr hcodim g β) F := by
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  classical
  let W := masterEquivariantTarget X I
  let M := ↥(projectiveEffectiveCurveHomology W.over)
  let ord := masterOrdinaryCurveClass X I g
  let degM := homologicalNovikovDegree W
  let wt := homologicalAmpleEnergy W ω
  let k := masterSeidelCocharacter X I r hr hcodim g β
  obtain ⟨σ, hs⟩ := hsupport
  obtain ⟨A, hA⟩ := masterOrdinaryCurveClass_torsion_absorber X I r hr hcodim g
  by_cases hsec : ∃ (q δ t : M)
      (ε : effectiveNumericalCurveClasses E.variety.structureMap),
      E.IsSectionClass ε (-β + ord q - ord δ - ord t)
  · obtain ⟨q₀, δ₀, t₀, ε₀, hε₀⟩ := hsec
    obtain ⟨d₀, hd₀⟩ := hs q₀ δ₀ t₀ ε₀ hε₀
    have hdiff : ∃ a b : M, β + σ = ord a - ord b := by
      refine ⟨q₀, d₀ + δ₀ + t₀, ?_⟩
      have hβσ : β + σ = ord q₀ - ord δ₀ - ord t₀ - ord d₀ := by
        calc
          β + σ = (σ + ord d₀) + β - ord d₀ := by abel
          _ = (-β + ord q₀ - ord δ₀ - ord t₀) + β - ord d₀ := by rw [hd₀]
          _ = ord q₀ - ord δ₀ - ord t₀ - ord d₀ := by abel
      rw [map_add, map_add, hβσ]
      abel
    obtain ⟨Δ, hclear, hfinT⟩ := E.exists_denominator_of_section_support
      (M := projectiveEffectiveCurveHomology W.over) (ord := ord) (β := β) (σ := σ)
      hdiff ⟨A, hA⟩ hs (wt := wt) (hw := masterNovikovEnergy_nonneg X I ω)
      (hf := homologicalAmpleEnergy_finite_sublevel W ω)
    obtain ⟨c₀, hc₀⟩ := hdeg Δ
    obtain ⟨Z, hZ⟩ := masterSeidelCorrespondence_numerator X I r hr hcodim g
      β E ω d e he hfin Δ c₀ hc₀ hfinT
    exact seidelCorrespondence_existsUnique_of_cleared
      (masterTarget_action_coordinates g) E d e degM wt
      (masterNovikovEnergy_nonneg X I ω) ord
      (masterOrdinaryCurveClass_eq_ordinaryEquivariantCurveClass X I g)
      β (masterCocharacterHom X I r hr hcodim g)
      (masterCocharacterHom_cast_eq X I r hr hcodim g)
      (by rw [masterCocharacterHom_apply X I r hr hcodim g β]
          exact masterSeidelCocharacter_eq X I r hr hcodim g β)
      Δ hclear Z hZ
  · have hn : ∀ (q δ t : M)
        (ε : effectiveNumericalCurveClasses E.variety.structureMap),
        ¬ E.IsSectionClass ε (-β + ord q - ord δ - ord t) := by
      intro q δ t ε hε
      exact hsec ⟨q, δ, t, ε, hε⟩
    refine seidelCorrespondence_existsUnique_of_cleared
      (masterTarget_action_coordinates g) E d e degM wt
      (masterNovikovEnergy_nonneg X I ω) ord
      (masterOrdinaryCurveClass_eq_ordinaryEquivariantCurveClass X I g)
      β (masterCocharacterHom X I r hr hcodim g)
      (masterCocharacterHom_cast_eq X I r hr hcodim g)
      (by rw [masterCocharacterHom_apply X I r hr hcodim g β]
          exact masterSeidelCocharacter_eq X I r hr hcodim g β)
      0 ?_ 0 ?_
    · intro q δ t ε hε
      exact absurd hε (hn q δ t ε)
    · intro x q mb aInf
      have hL : seidelFibrePairing k W (masterTarget_action_coordinates g)
          (gradedNovikovBulkCoeff ℂ (SeidelFibreCohomology k (ComplexPoint W.over))
            (seidelFibreGrading k (ComplexPoint W.over)) M degM wt d q mb
            ((0 : seidelFibreCompletion 0 (ComplexPoint W.over) M degM wt d →+
              seidelFibreCompletion k (ComplexPoint W.over) M degM wt d) x)) aInf = 0 := by
        rw [show (0 : seidelFibreCompletion 0 (ComplexPoint W.over) M degM wt d →+
              seidelFibreCompletion k (ComplexPoint W.over) M degM wt d) x = 0 from
            AddMonoidHom.zero_apply x]
        calc
          seidelFibrePairing k W (masterTarget_action_coordinates g)
              ((gradedNovikovBulkCoeff ℂ (SeidelFibreCohomology k (ComplexPoint W.over))
                (seidelFibreGrading k (ComplexPoint W.over)) M degM wt d q mb) 0) aInf
            = seidelFibrePairing k W (masterTarget_action_coordinates g)
                (0 : SeidelFibreCohomology k (ComplexPoint W.over)) aInf :=
              congrArg (fun v => seidelFibrePairing k W (masterTarget_action_coordinates g) v aInf)
                (map_zero (gradedNovikovBulkCoeff ℂ (SeidelFibreCohomology k (ComplexPoint W.over))
                  (seidelFibreGrading k (ComplexPoint W.over)) M degM wt d q mb))
          _ = (0 : SeidelFibreCohomology k (ComplexPoint W.over) →ₗ[ℂ]
                MvPolynomial Bool ℂ) aInf :=
              congrArg (fun f => f aInf)
                (map_zero (seidelFibrePairing k W (masterTarget_action_coordinates g)))
          _ = 0 := LinearMap.zero_apply aInf
      rw [hL]
      symm
      apply finsum_eq_zero_of_forall_eq_zero
      intro t
      split_ifs with hsp
      · have hno : ¬ ∃ ε : effectiveNumericalCurveClasses E.variety.structureMap,
            E.IsSectionClass ε (-β + ord q - ord (0 : M) - ord t.1) := by
          rintro ⟨ε, hε⟩
          exact hsec ⟨q, 0, t.1, ε, hε⟩
        rw [seidelSectionCoefficient_eq_zero_of_no_section E e
          (fun a => decide (d a % 2 = 1)) _ (bulkIndexExponent t.2.2) _ _ hno, smul_zero]
      · rfl

end HodgeAtoms
