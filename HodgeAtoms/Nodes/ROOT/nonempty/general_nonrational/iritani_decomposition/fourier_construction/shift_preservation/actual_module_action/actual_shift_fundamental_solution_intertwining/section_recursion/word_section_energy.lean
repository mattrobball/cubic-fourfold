module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetMulAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_section.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.borel_comparison.numerical.character.ample
import HodgeAtoms.Nodes.«def».iritani.master_section_and_maximal_component.masterSectionClass.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_marked_spine
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_nonzero.api
import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinates.character
import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.master_ordinary_torsion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_ample_energy_on_effective_numerical_classes.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_ample_energy_pos_and_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.curve_cycle_decomposition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.bounded_degree_finiteness.rational_curve_classes_finite.binary_form_map_family.ample_power_embedding.proper_ample_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_factN_geom
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Ample
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.grassmannian_integration.flag_pushforward.projective_space_top_intersection.chow_degree_comparison.chern_cap_cycle_class.nonzero_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.component_residual
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_section_energy.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.component_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.section_class_intro.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring.ample_curve_energy_public.AmpleRealDivisorClass.api
import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinate_equiv.numerical_curve_map_generators
import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.seidelVariety_fibre_zero.chart_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_numerical_pairing

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped MonObj TensorProduct Manifold ContDiff BigOperators Classical

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "P" => MvPolynomial Bool ℂ
local notation "A" => HomogeneousParameterLocalization ℂ

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I
    ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)

local notation "W[" X ", " I "]" => masterEquivariantTarget X I
local notation "F[" X ", " I "]" => ComplexPoint (W[X, I]).over
local notation "D[" X ", " I "]" => effectiveNumericalCurveClasses (W[X, I]).structureMap
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)
local notation "L[" X ", " I "]" => LocalizedBorelLoopCohomology F[X, I] ℂ
local notation "Zc[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Blc[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "κ[" q "]" =>
  (MasterCurveCoordinate.finAddEquiv N₁[X.over]).symm
    (masterEffectiveOrdinaryCoordinate X I r hr hcodim g q).val


/-- There is an integral degree on the curve lattice of the master space that is positive on
nonzero effective classes, takes bounded values on finitely many effective classes only, and is
bounded below on the classes with a nonzero section invariant. -/
@[blueprint "HodgeAtoms.seidelWordSection_energy"]
theorem seidelWordSection_energy (k : ℤ) (hk : k = -1 ∨ k = 1) :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    ∃ (m : MasterCurveCoordinate N₁[X.over] →+ ℤ) (c : ℤ),
      (∀ e : D[X, I], e ≠ 0 → 0 < m κ[e]) ∧ (∀ n : ℤ, {e : D[X, I] | m κ[e] ≤ n}.Finite) ∧
      ∀ (d : MasterCurveCoordinate N₁[X.over]) (a : BorelCohomologyRing F[X, I] ℂ)
        (w : List (BorelCohomologyRing F[X, I] ℂ)) (b : BorelCohomologyRing F[X, I] ℂ),
        d.cocharacter = k → seidelWordSection X I r hr hcodim g k d a w b ≠ 0 → c ≤ m d := by
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  set E := seidelVarietyOf k W[X, I] (masterTarget_action_coordinates g) with hE
  letI : E.variety.scheme.Over (Spec (CommRingCat.of ℂ)) := ⟨E.variety.structureMap⟩
  have hproj : IsProjective (E.variety.scheme ↘ Spec (CommRingCat.of ℂ)) := by
    convert E.variety.projective using 2
    rfl
  haveI : E.variety.scheme.IsProjectiveOver ℂ :=
    HodgeAtoms.isProjectiveOver_complex _ hproj
  obtain ⟨L, hL⟩ := AlgebraicGeometry.Scheme.IsProjectiveOver.exists_isAmple ℂ E.variety.scheme
  have hLample : HodgeAtoms.IsAmple E.variety.scheme L := hL
  obtain ⟨j, hj, χ, hsecχ, hordχ⟩ := E.exists_ample_character (k := k)
    (by rcases hk with rfl | rfl <;> simp) (masterTarget_action_coordinates g)
    (masterEquivariantNumericalPairing X.over I r hr hcodim g) L
  have hjfin : IsFinite j.left := by
    have hA : ∀ (t : 𝟙_ (Over S) ⟶ (T₁).X) (y : ComplexPoint (W[X, I]).over),
        lift t y ≫ ModObj.smul (M := (T₁).X) (X := (W[X, I]).over) =
          HodgeAtoms.SeidelVarietyHelpers.torusPt (ULift.{0} (Fin 1)) t ⟨0⟩ • y := by
      intro t y
      rw [HodgeAtoms.SeidelVarietyHelpers.torusPt_apply]
      exact ((masterTarget_action_coordinates g) t y).symm
    obtain ⟨e0, he0⟩ := HodgeAtoms.SeidelVarietyHelpers.exists_chartIso
      (k := k) (Y := W[X, I]) hA 0 1 (by decide)
    have hj_eq : j = HodgeAtoms.SeidelVarietyHelpers.fibreZeroSection E e0 := by
      apply HodgeAtoms.SeidelVarietyHelpers.hom_ext_points
      intro p
      change Point.map j p =
        Point.map (HodgeAtoms.SeidelVarietyHelpers.fibreZeroSection E e0) p
      rw [hj p, HodgeAtoms.SeidelVarietyHelpers.map_fibreZeroSection E e0 he0 p]
    have hproper : IsProper j.left := by
      haveI : IsProper (j.left ≫ E.variety.over.hom) := by
        rw [Over.w j]
        infer_instance
      exact IsProper.of_comp j.left E.variety.over.hom
    have hquasi : LocallyQuasiFinite j.left := by
      rw [hj_eq]
      exact fibreZeroSection_locallyQuasiFinite E
        (HodgeAtoms.SeidelVarietyHelpers.chartZeroSection_etale E e0 he0)
    haveI : IsProper j.left := hproper
    haveI : LocallyQuasiFinite j.left := hquasi
    exact HodgeAtoms.isFinite_of_isProper_of_finite_fibres j.left
      (fun y => j.left.finite_preimage_singleton y)
  haveI : IsFinite j.left := hjfin
  haveI : IsAffineHom j.left := inferInstance
  have hjamp : HodgeAtoms.IsAmple (W[X, I]).scheme ((InvertibleSheaf.pullback j.left).obj L) := by
    have h := hL.pullback j.left
    rwa [TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk] at h
  let chiT : MasterCurveCoordinate N₁[X.over] →+ ℂ :=
    χ.comp (masterCurveCoordinates X.over I r hr hcodim g).symm.toAddMonoidHom
  have hκord : ∀ e : D[X, I], chiT κ[e] =
      (degreeOnNumericalQuotient (W[X, I]).structureMap
        ((InvertibleSheaf.pullback j.left).obj L) e.val : ℂ) := by
    intro e
    obtain ⟨b, hb⟩ := integralToNumericalCurveClass_surjective (W[X, I]).over e.val e.property
    have heq : (⟨integralToNumericalCurveClass (W[X, I]).over b,
        integralToNumericalCurveClass_mem_effective (W[X, I]).over b⟩ : D[X, I]) = e :=
      Subtype.ext hb
    have he : masterOrdinaryCurveClass X I g b =
        (masterCurveCoordinates X.over I r hr hcodim g).symm κ[e] := by
      apply (masterCurveCoordinates X.over I r hr hcodim g).injective
      rw [AddEquiv.apply_symm_apply, masterOrdinaryCurveClass_coords, heq]
    show χ ((masterCurveCoordinates X.over I r hr hcodim g).symm κ[e]) = _
    rw [← he, masterOrdinaryCurveClass_eq_ordinaryEquivariantCurveClass]
    exact (hordχ e b hb).symm
  have hσint : ∀ F : MasterFixedComponent, F ≠ .whole →
      ∃ z : ℤ, chiT (masterSectionClass F k) = (z : ℂ) := by
    intro F hF
    haveI : LocallyOfFiniteType (Over.mk (𝟙 (Spec (CommRingCat.of ℂ)))).hom :=
      inferInstanceAs (LocallyOfFiniteType (𝟙 (Spec (CommRingCat.of ℂ))))
    obtain ⟨x⟩ : Nonempty (ComplexPoint (seidelMasterComponent g F).1) :=
      seidelMasterComponent_nonempty X I r hr hcodim g F hF
    obtain ⟨s, f, -, -, φ, hφ, hπ, hcB, hmk⟩ :=
      seidelMarkedSpine X I r hr hcodim g k hk F hF x
    let ε : effectiveNumericalCurveClasses E.variety.structureMap :=
      ⟨_, markedMapPointImageCycle_mem_effective E.variety.structureMap 2 f.toStableMap.obj⟩
    have hsec : E.IsSectionClass ε
        ((masterCurveCoordinates X.over I r hr hcodim g).symm (masterSectionClass F k)) :=
      (E.isSectionClass_iff _ _).mpr ⟨φ, hφ, s, ⟨2, f, rfl⟩, hπ, hcB, hmk⟩
    refine ⟨degreeOnNumericalQuotient E.variety.structureMap L ε.1, ?_⟩
    show χ ((masterCurveCoordinates X.over I r hr hcodim g).symm (masterSectionClass F k)) = _
    exact (hsecχ ε _ hsec).symm
  have hmk0 : ∀ n : N₁[X.over], ∃ z : ℤ, chiT (MasterCurveCoordinate.mk n 0 0 0) = (z : ℂ) := by
    let Q : AddSubgroup N₁[X.over] :=
      { carrier := {n | ∃ z : ℤ, chiT (MasterCurveCoordinate.mk n 0 0 0) = (z : ℂ)}
        zero_mem' := ⟨0, by
          have h0 : MasterCurveCoordinate.mk (0 : N₁[X.over]) 0 0 0 = 0 := by
            apply (MasterCurveCoordinate.finAddEquiv _).injective
            rw [map_zero]
            simp only [MasterCurveCoordinate.finAddEquiv_apply]
            exact Prod.ext rfl (funext fun j => by fin_cases j <;> rfl)
          rw [h0, map_zero]
          simp⟩
        add_mem' := by
          rintro a b ⟨za, hza⟩ ⟨zb, hzb⟩
          refine ⟨za + zb, ?_⟩
          have hmk : MasterCurveCoordinate.mk (a + b) 0 0 0 =
              MasterCurveCoordinate.mk a 0 0 0 + MasterCurveCoordinate.mk b 0 0 0 := by
            apply (MasterCurveCoordinate.finAddEquiv _).injective
            simp [map_add, MasterCurveCoordinate.finAddEquiv_apply]
          rw [hmk, map_add, hza, hzb, Int.cast_add]
        neg_mem' := by
          rintro a ⟨za, hza⟩
          refine ⟨-za, ?_⟩
          have hmk : MasterCurveCoordinate.mk (-a) 0 0 0 =
              -MasterCurveCoordinate.mk a 0 0 0 := by
            apply (MasterCurveCoordinate.finAddEquiv _).injective
            simp [map_neg, MasterCurveCoordinate.finAddEquiv_apply]
          rw [hmk, map_neg, hza, Int.cast_neg] }
    have hQ : Q = ⊤ := by
      apply numericalCurveMapGenerators X.over Q
      intro C _ _ _ _ f
      haveI : IsProper (masterBlowup X.over I).hom :=
        inferInstanceAs (IsProper (masterEquivariantTarget X I).structureMap)
      haveI : IsProper ((masterBlowupCentre X.over I).blowUpπ ≫
          (X.over ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of ℂ)))).hom) :=
        masterBlowup_blowUpπ_comp_hom_isProper X.over I
      let δ := numericalCurveClassOfMap
        ((masterBlowupCentre X.over I).blowUpπ ≫
          (X.over ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of ℂ)))).hom)
        ((f ≫ g.infinityComponent).left ≫ eqToHom (masterBlowup_left X.over I))
      let e : D[X, I] := ⟨(masterBlowupCurveEquiv X.over I).symm δ,
        masterBlowupCurveEquiv_symm_mem_effective X.over I
          (numericalCurveClassOfMap_mem_effective _
            ((f ≫ g.infinityComponent).left ≫ eqToHom (masterBlowup_left X.over I)))⟩
      have hκe : κ[e] = MasterCurveCoordinate.mk
          (numericalCurveClassOfMap X.over.hom f.left) 0 0 0 := by
        apply (MasterCurveCoordinate.finAddEquiv _).injective
        have h1 : MasterCurveCoordinate.finAddEquiv N₁[X.over] κ[e] =
            (masterEffectiveOrdinaryCoordinate X I r hr hcodim g e).val :=
          AddEquiv.apply_symm_apply _ _
        rw [h1, masterEffectiveOrdinaryCoordinate_val, AddEquiv.apply_symm_apply]
        have hcoord := masterInfinityCurve_coordinates X.over I r hr hcodim g C f
        simp only [MasterCurveCoordinate.finAddEquiv_apply]
        exact hcoord.trans (Prod.ext rfl (funext fun j => by
          fin_cases j <;> rfl))
      refine ⟨degreeOnNumericalQuotient (W[X, I]).structureMap
        ((InvertibleSheaf.pullback j.left).obj L) e.val, ?_⟩
      show chiT (MasterCurveCoordinate.mk (numericalCurveClassOfMap X.over.hom f.left) 0 0 0) = _
      rw [← hκe]
      exact hκord e
    intro n
    have hn : n ∈ Q := by
      rw [hQ]
      exact AddSubgroup.mem_top n
    exact hn
  have hint : ∀ d : MasterCurveCoordinate N₁[X.over], ∃ z : ℤ, chiT d = (z : ℂ) := by
    intro d
    have hdecomp : d = MasterCurveCoordinate.mk d.curveDegree 0 0 0
        + (-(k * d.infinityDegree)) • masterSectionClass .X k
        + (-(k * d.exceptionalDegree)) • masterSectionClass .Z k
        + (k * d.cocharacter + k * d.infinityDegree + k * d.exceptionalDegree) •
          masterSectionClass .Xt k := by
      rcases hk with rfl | rfl <;>
        apply (MasterCurveCoordinate.finAddEquiv _).injective <;>
        simp only [MasterCurveCoordinate.finAddEquiv_apply, masterSectionClass_X,
          masterSectionClass_Z, masterSectionClass_Xt, map_add, map_zsmul]
      all_goals
        refine Prod.ext_iff.mpr ⟨by simp; simp only [zsmul_zero, neg_zero, add_zero], funext fun j => ?_⟩
        fin_cases j <;> simp <;> ring
    obtain ⟨z0, hz0⟩ := hmk0 d.curveDegree
    obtain ⟨zX, hzX⟩ := hσint .X (by simp)
    obtain ⟨zZ, hzZ⟩ := hσint .Z (by simp)
    obtain ⟨zT, hzT⟩ := hσint .Xt (by simp)
    refine ⟨z0 + (-(k * d.infinityDegree)) * zX + (-(k * d.exceptionalDegree)) * zZ
      + (k * d.cocharacter + k * d.infinityDegree + k * d.exceptionalDegree) * zT, ?_⟩
    conv_lhs => rw [hdecomp]
    rw [map_add, map_add, map_add, map_zsmul, map_zsmul, map_zsmul,
      hz0, hzX, hzZ, hzT]
    simp only [zsmul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_neg]
  choose! mz hmz using hint
  let m : MasterCurveCoordinate N₁[X.over] →+ ℤ :=
    { toFun := mz
      map_zero' := by
        apply Int.cast_injective (α := ℂ)
        rw [← hmz 0, map_zero, Int.cast_zero]
      map_add' := by
        intro d₁ d₂
        apply Int.cast_injective (α := ℂ)
        rw [← hmz (d₁ + d₂), Int.cast_add, ← hmz d₁, ← hmz d₂, ← map_add] }
  have hmχ : ∀ d, (m d : ℂ) = chiT d := fun d => (hmz d).symm
  have hmκ : ∀ e : D[X, I], m κ[e] =
      degreeOnNumericalQuotient (W[X, I]).structureMap
        ((InvertibleSheaf.pullback j.left).obj L) e.val := by
    intro e
    apply Int.cast_injective (α := ℂ)
    rw [hmχ, hκord]
  have hposW : ∀ e : D[X, I], e ≠ 0 →
      0 < degreeOnNumericalQuotient (W[X, I]).structureMap
        ((InvertibleSheaf.pullback j.left).obj L) e.val := by
    intro e he
    have h := HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.positiveEnergyOnEffectiveNumericalClasses
      W[X, I] ((InvertibleSheaf.pullback j.left).obj L)
      (HodgeAtoms.properAmpleGrothendieckProjective _ _ hjamp) hjamp e he
    have h' : (0 : ℝ) < (degreeOnNumericalQuotient (W[X, I]).structureMap
        ((InvertibleSheaf.pullback j.left).obj L) e.val : ℝ) := by
      simpa [energyOnEffectiveNumericalClasses] using h
    exact_mod_cast h'
  have hposE : ∀ ε : effectiveNumericalCurveClasses E.variety.structureMap, ε ≠ 0 →
      0 < degreeOnNumericalQuotient E.variety.structureMap L ε.1 := by
    intro ε hε
    have h := HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.positiveEnergyOnEffectiveNumericalClasses
      E.variety L (HodgeAtoms.properAmpleGrothendieckProjective _ _ hLample) hLample ε hε
    have h' : (0 : ℝ) < (degreeOnNumericalQuotient E.variety.structureMap L ε.1 : ℝ) := by
      simpa [energyOnEffectiveNumericalClasses] using h
    exact_mod_cast h'
  refine ⟨m, 1, fun e he => by rw [hmκ]; exact hposW e he, ?_, ?_⟩
  · intro n
    let om : AmpleRealDivisorClass (W[X, I]).scheme :=
      ⟨1, Nat.one_pos, fun _ => (InvertibleSheaf.pullback j.left).obj L,
        fun _ => hjamp, fun _ => 1, fun _ => zero_lt_one⟩
    have hfinOm := (HodgeAtoms.BlowupCoefficientRings.ampleCurveEnergy_pos_and_finite
      (W[X, I]).structureMap om).2 ((n : ℝ) + 1)
    apply Set.Finite.subset hfinOm
    intro e he
    have hOmE : ampleCurveEnergy (W[X, I]).structureMap om e.val =
        (degreeOnNumericalQuotient (W[X, I]).structureMap
          ((InvertibleSheaf.pullback j.left).obj L) e.val : ℝ) := by
      rw [ampleCurveEnergy_apply]
      simp [om]
    show e ∈ {m : D[X, I] | ampleCurveEnergy (W[X, I]).structureMap om m.val < (n : ℝ) + 1}
    rw [Set.mem_setOf_eq, hOmE]
    have hle : m κ[e] ≤ n := he
    rw [hmκ] at hle
    have : (degreeOnNumericalQuotient (W[X, I]).structureMap
        ((InvertibleSheaf.pullback j.left).obj L) e.val : ℝ) < (n : ℝ) + 1 := by
      have h1 : (degreeOnNumericalQuotient (W[X, I]).structureMap
          ((InvertibleSheaf.pullback j.left).obj L) e.val : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast hle
      linarith
    exact this
  · intro d a w b _ hne
    obtain ⟨ε, hε⟩ := seidelWordSection_exists_isSectionClass
      X I r hr hcodim g k d a b w hne
    have hε' : E.IsSectionClass ε
        ((masterCurveCoordinates X.over I r hr hcodim g).symm d) := hε
    have hχd : (m d : ℂ) =
        (degreeOnNumericalQuotient E.variety.structureMap L ε.1 : ℂ) := by
      rw [hmχ]
      show χ ((masterCurveCoordinates X.over I r hr hcodim g).symm d) = _
      exact (hsecχ ε _ hε').symm
    have hε0 : ε ≠ 0 := E.isSectionClass_ne_zero hε'
    have hpos := hposE ε hε0
    have hmd : m d = degreeOnNumericalQuotient E.variety.structureMap L ε.1 :=
      Int.cast_injective (α := ℂ) hχd
    omega

end HodgeAtoms

