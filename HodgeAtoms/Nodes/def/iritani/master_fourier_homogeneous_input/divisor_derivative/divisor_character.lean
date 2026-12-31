module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».iritani.master_blowup.curve_equiv.api
public import HodgeAtoms.Nodes.«def».iritani.master_blowup_stable_map_target
public import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinates.api
public import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate.api
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.master_ordinary_torsion
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.divisor_derivative.numerical_pairing_kronecker
public import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group_public.borelGeneratedCurveSubgroup.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.projective_effective_curve_homology.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.integral_to_numerical_curve_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.smooth_curve_image_cycle_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_curve_classes.api.numericalCurveClassOfMap_mk
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.mixedKroneckerPairing_apply.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.reduced_structure_constants.bulk_correlator_coefficient_divisor.coefficient_change_compat
public import HodgeAtoms.Nodes.«def».iritani.borel_point_cocharacter_generator.fixed_point_pushforward.kronecker_pushforward
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.equivariantDegreeTwoCharacter
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.divisor_derivative.api
public import Other.AlgebraicGeometry.SmoothProjectiveVariety

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open AlgebraicTopology Singular
open scoped MonObj BigOperators TensorProduct

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.blowup_curve_coordinate_homomorphism
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "W[" X "," I "]" => masterBlowup X I

local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

/-- On effective numerical curve classes of the master blowup, any additive character of the
curve lattice agreeing on the Borel-generated curve subgroup with the singular Kronecker
pairing of a degree-two equivariant class equals the equivariant degree-two character. -/
theorem masterFourierDivisorCharacter
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ω : AmpleRealDivisorClass C[X.over,I].blowUp) (N : ℕ) :
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    letI : ModObj (T).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    letI : MulAction ℂˣ (ComplexPoint (masterEquivariantTarget X I).over) :=
      masterTargetMulAction g
    letI : ContinuousSMul ℂˣ (ComplexPoint (masterEquivariantTarget X I).over) :=
      masterTarget_continuousSMul g
    let F := ComplexPoint W[X.over,I]
    let D := effectiveNumericalCurveClasses (W[X.over,I]).hom
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let index (d : D) : lat.2.1.1 :=
      ⟨lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val),
        ⟨masterBlowupCurveEquiv X.over I d.val,
          masterBlowupCurveEquiv_mem_effective X.over I d.property, rfl⟩⟩
    let curves := borelGeneratedCurveSubgroup W[X.over,I]
    let pack (v : MasterCurveCoordinate N₁[X.over]) : N₁[X.over] × (Fin 3 → ℤ) :=
      MasterCurveCoordinate.finAddEquiv _ v
    ∀ (ξ : borelCohomology (ModuleCat.of ℂ ℂ) F 2)
      (χ : N₁[X.over] × (Fin 3 → ℤ) →+ ℂ),
      (∀ β : curves, χ (pack (masterCurveCoordinates X.over I r hr codimension g
          (QuotientAddGroup.mk' (equivariantDivisorPairingKernel F curves) β))) =
        (TopCat.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ)
          (borelApproximation F 2) ℂ 2 ξ).hom
            (integralToComplexHomology (borelApproximation F 2) 2 β.val)) →
      ∀ d : D, χ ((index d).val) =
        equivariantDegreeTwoCharacter (masterEquivariantTarget X I) ξ d := by
  classical
  intro F D lat index curves pack ξ χ hχ d
  let Wt := masterEquivariantTarget X I
  letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  haveI hProperW : IsProjective (masterBlowup X.over I).hom := (masterBlowupStableMapTarget X I).2.2
  haveI hWtProper : IsProper Wt.structureMap := by
    change IsProper (W[X.over,I]).hom
    infer_instance
  letI : AlgebraicGeometry.IsIntegral Wt.scheme := (masterBlowupStableMapTarget X I).1
  letI : Smooth Wt.structureMap := (masterBlowupStableMapTarget X I).2.1
  letI : IsProjective Wt.structureMap := (masterBlowupStableMapTarget X I).2.2
  letI : ModObj (T).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  letI : MulAction ℂˣ (ComplexPoint (masterEquivariantTarget X I).over) := masterTargetMulAction g
  letI : ContinuousSMul ℂˣ (ComplexPoint (masterEquivariantTarget X I).over) :=
    masterTarget_continuousSMul g
  let ν : ↥(projectiveEffectiveCurveHomology Wt.over) → D := fun β0 =>
    ⟨integralToNumericalCurveClass Wt.over β0,
      integralToNumericalCurveClass_mem_effective Wt.over β0⟩
  -- Coordinates of the ordinary master curve class.
  have hcoords : ∀ β0 : ↥(projectiveEffectiveCurveHomology Wt.over),
      pack (masterCurveCoordinates X.over I r hr codimension g
          (ordinaryEquivariantCurveClass Wt.over β0)) =
        (index (ν β0)).val := by
    intro β0
    rw [show ordinaryEquivariantCurveClass Wt.over = masterOrdinaryCurveClass X I g
        from (masterOrdinaryCurveClass_eq_ordinaryEquivariantCurveClass X I g).symm]
    show MasterCurveCoordinate.finAddEquiv _ (masterCurveCoordinates X.over I r hr codimension g
        (masterOrdinaryCurveClass X I g β0)) = (index (ν β0)).val
    have hfin := congrArg (MasterCurveCoordinate.finAddEquiv (N₁[X.over]))
      (masterOrdinaryCurveClass_coords X I r hr codimension g β0)
    rw [AddEquiv.apply_symm_apply] at hfin
    rw [hfin]
    rw [masterEffectiveOrdinaryCoordinate_val]
  -- The pairing comparison on all effective integral homology classes.
  have hB : ∀ β0 : ↥(projectiveEffectiveCurveHomology Wt.over),
      χ ((index (ν β0)).val) =
        (TopCat.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ)
          (borelApproximation F 2) ℂ 2 ξ).hom
          (integralToComplexHomology (borelApproximation F 2) 2
            ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
                (borelFibreInclusion F 2)).hom
              (IntegralKronecker.homologyComparison (TopCat.of F) 2 β0.1))) := by
    intro β0
    have hindex_add : ∀ a b : D,
          (index (a + b)).val = (index a).val + (index b).val := by
        intro a b
        show lat.1.2.1 (masterBlowupCurveEquiv X.over I (a + b).val) =
          lat.1.2.1 (masterBlowupCurveEquiv X.over I a.val) +
            lat.1.2.1 (masterBlowupCurveEquiv X.over I b.val)
        rw [show (a + b).val = a.val + b.val from rfl]
        rw [map_add (masterBlowupCurveEquiv X.over I) a.val b.val, map_add lat.1.2.1]
    have hindex_zero : (index 0).val = 0 := by
        show lat.1.2.1 (masterBlowupCurveEquiv X.over I (0 : D).val) = 0
        rw [show (0 : D).val = 0 from rfl, map_zero (masterBlowupCurveEquiv X.over I),
          map_zero lat.1.2.1]
    have hkeyB : ∀ (x : IntegralSingularHomology 2 (ComplexPoint Wt.over))
          (hx : x ∈ AddSubmonoid.closure {β | IsOrientedProjectiveCurveImage Wt.over β}),
          χ ((index (ν ⟨x, by rw [projectiveEffectiveCurveHomology_def]; exact hx⟩)).val) =
            (TopCat.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ)
              (borelApproximation F 2) ℂ 2 ξ).hom
              (integralToComplexHomology (borelApproximation F 2) 2
                ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
                    (borelFibreInclusion F 2)).hom
                  (IntegralKronecker.homologyComparison (TopCat.of F) 2 x))) := by
        intro x hx
        induction hx using AddSubmonoid.closure_induction with
        | zero =>
          have h0mem : (0 : IntegralSingularHomology 2 (ComplexPoint Wt.over)) ∈
              AddSubmonoid.closure {β | IsOrientedProjectiveCurveImage Wt.over β} :=
            AddSubmonoid.zero_mem _
          have h0 : (⟨0, by rw [projectiveEffectiveCurveHomology_def]; exact h0mem⟩ :
              ↥(projectiveEffectiveCurveHomology Wt.over)) = 0 := Subtype.ext rfl
          rw [h0, show ν 0 = 0 from Subtype.ext (map_zero _), hindex_zero]
          erw [map_zero (IntegralKronecker.homologyComparison (TopCat.of F) 2),
            map_zero ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
              (ModuleCat.of ℤ ℤ)).map (borelFibreInclusion F 2)).hom),
            map_zero (integralToComplexHomology (borelApproximation F 2) 2),
            map_zero ((TopCat.singularKronecker (R := ModuleCat.of ℂ ℂ)
              (M := ModuleCat.of ℂ ℂ) (borelApproximation F 2) ℂ 2 ξ).hom)]
          exact map_zero χ
        | add x y hx hy ihx ihy =>
          have hx' : x ∈ projectiveEffectiveCurveHomology Wt.over := by
            rw [projectiveEffectiveCurveHomology_def]; exact hx
          have hy' : y ∈ projectiveEffectiveCurveHomology Wt.over := by
            rw [projectiveEffectiveCurveHomology_def]; exact hy
          have hadd : ∀ p : x + y ∈ projectiveEffectiveCurveHomology Wt.over,
              (⟨x + y, p⟩ : ↥(projectiveEffectiveCurveHomology Wt.over)) =
                ⟨x, hx'⟩ + ⟨y, hy'⟩ :=
            fun p => Subtype.ext rfl
          rw [hadd]
          have hν_add : ν (⟨x, hx'⟩ + ⟨y, hy'⟩) = ν ⟨x, hx'⟩ + ν ⟨y, hy'⟩ :=
            Subtype.ext (map_add _ _ _)
          rw [hν_add, hindex_add, map_add χ]
          erw [map_add (IntegralKronecker.homologyComparison (TopCat.of F) 2),
            map_add ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
              (ModuleCat.of ℤ ℤ)).map (borelFibreInclusion F 2)).hom),
            map_add (integralToComplexHomology (borelApproximation F 2) 2),
            map_add ((TopCat.singularKronecker (R := ModuleCat.of ℂ ℂ)
              (M := ModuleCat.of ℂ ℂ) (borelApproximation F 2) ℂ 2 ξ).hom)]
          exact congrArg₂ (· + ·) ihx ihy
        | mem x hx =>
          obtain ⟨C, hConnected, hSmooth, hProjective, f, c, hc, rfl⟩ :=
            isOrientedProjectiveCurveImage_iff.mp hx
          haveI : ConnectedSpace C.left := hConnected
          haveI : SmoothOfRelativeDimension 1 C.hom := hSmooth
          haveI : IsProjective C.hom := hProjective
          haveI : AlgebraicGeometry.IsNoetherian C.left :=
            TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType C.hom
          let q : ↥(projectiveEffectiveCurveHomology Wt.over) :=
            ⟨IntegralKronecker.integralHomologyMap 2 (TopCat.ofHom (Point.continuousMap f))
                ((IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint C)) 2).symm c),
              isOrientedProjectiveCurveImage_mem
                (isOrientedProjectiveCurveImage_mk Wt.over C hConnected hSmooth hProjective f c hc)⟩
          change χ ((index (ν q)).val) =
            (TopCat.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ)
              (borelApproximation F 2) ℂ 2 ξ).hom
              (integralToComplexHomology (borelApproximation F 2) 2
                ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
                    (borelFibreInclusion (ComplexPoint Wt.over) 2)).hom
                  (IntegralKronecker.homologyComparison
                    (TopCat.of (ComplexPoint Wt.over)) 2 q.1)))
          have hmem : ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
                  (ModuleCat.of ℤ ℤ)).map (borelFibreInclusion (ComplexPoint Wt.over) 2)).hom
                  (IntegralKronecker.homologyComparison
                    (TopCat.of (ComplexPoint Wt.over)) 2 q.1)) ∈ curves := by
            apply AddSubgroup.subset_closure
            left
            have hceq : Classical.choose (integral_complex_fundamental_class 1 C) = c :=
              (integral_complex_fundamental_class 1 C).unique
                (Classical.choose_spec (integral_complex_fundamental_class 1 C)).1 hc
            refine ⟨C, hSmooth, hProjective, hConnected, f, ?_⟩
            dsimp only []
            rw [show q.1 = IntegralKronecker.integralHomologyMap 2
                  (TopCat.ofHom (Point.continuousMap f))
                  ((IntegralKronecker.homologyComparison
                    (TopCat.of (ComplexPoint C)) 2).symm c) from rfl]
            rw [IntegralKronecker.homologyComparison_naturality 2
              (TopCat.ofHom (Point.continuousMap f))
              ((IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint C)) 2).symm c),
              AddEquiv.apply_symm_apply, hceq, Functor.map_comp, ModuleCat.hom_comp,
              LinearMap.comp_apply]
            rfl
          let βBorel : curves := ⟨(((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
              (ModuleCat.of ℤ ℤ)).map (borelFibreInclusion (ComplexPoint Wt.over) 2)).hom
              (IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint Wt.over)) 2 q.1),
            hmem⟩
          have hceqqt : Classical.choose (integral_complex_fundamental_class 1 C) = c :=
            (integral_complex_fundamental_class 1 C).unique
              (Classical.choose_spec (integral_complex_fundamental_class 1 C)).1 hc
          have hrep : ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
                  (ModuleCat.of ℤ ℤ)).map
                  (borelFibreInclusion (ComplexPoint Wt.over) 2)).hom
                (IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint Wt.over)) 2 q.1)) =
              ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
                  (ModuleCat.of ℤ ℤ)).map
                  (TopCat.ofHom (Point.continuousMap f) ≫
                    borelFibreInclusion (ComplexPoint Wt.over) 2)).hom
                (Classical.choose (integral_complex_fundamental_class 1 C))) := by
            rw [show q.1 = IntegralKronecker.integralHomologyMap 2
                  (TopCat.ofHom (Point.continuousMap f))
                  ((IntegralKronecker.homologyComparison
                    (TopCat.of (ComplexPoint C)) 2).symm c) from rfl,
              IntegralKronecker.homologyComparison_naturality 2
                (TopCat.ofHom (Point.continuousMap f))
                ((IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint C)) 2).symm c),
              AddEquiv.apply_symm_apply, hceqqt, Functor.map_comp, ModuleCat.hom_comp,
              LinearMap.comp_apply]
            rfl
          have hmem2 : ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
                  (ModuleCat.of ℤ ℤ)).map
                  (TopCat.ofHom (Point.continuousMap f) ≫
                    borelFibreInclusion (ComplexPoint Wt.over) 2)).hom
                (Classical.choose (integral_complex_fundamental_class 1 C))) ∈ curves :=
            hrep ▸ hmem
          have hqmk : QuotientAddGroup.mk' (equivariantDivisorPairingKernel F curves) βBorel =
              ordinaryEquivariantCurveClass Wt.over q := by
            rw [ordinaryEquivariantCurveClass_apply_generator Wt.over C f c hc q rfl]
            show QuotientAddGroup.mk (⟨((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
                    (ModuleCat.of ℤ ℤ)).map
                    (borelFibreInclusion (ComplexPoint Wt.over) 2)).hom
                  (IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint Wt.over)) 2 q.1)),
                  hmem⟩ : curves) =
              QuotientAddGroup.mk (⟨((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
                    (ModuleCat.of ℤ ℤ)).map
                    (TopCat.ofHom (Point.continuousMap f) ≫
                      borelFibreInclusion (ComplexPoint Wt.over) 2)).hom
                  (Classical.choose (integral_complex_fundamental_class 1 C))), hmem2⟩ : curves)
            exact congrArg QuotientAddGroup.mk (Subtype.ext hrep)
          have hh := hχ βBorel
          rw [hqmk, hcoords q] at hh
          exact hh
    obtain ⟨v, hv⟩ := β0
    rw [projectiveEffectiveCurveHomology_def] at hv
    exact hkeyB v hv
  -- Reduce the target character to the pairing on the chosen class.
  obtain ⟨β0, hβ0⟩ := integralToNumericalCurveClass_surjective Wt.over d.val d.property
  have hνβ0 : ν β0 = d := Subtype.ext hβ0
  have hchar : equivariantDegreeTwoCharacter (masterEquivariantTarget X I) ξ (ν β0) =
      letI : IsLocallyNoetherian (masterEquivariantTarget X I).over.left :=
        inferInstanceAs (IsLocallyNoetherian (masterEquivariantTarget X I).scheme)
      letI : LocallyOfFiniteType ((masterEquivariantTarget X I).over.left ↘
          Spec (CommRingCat.of ℂ)) :=
        inferInstanceAs (LocallyOfFiniteType (masterEquivariantTarget X I).structureMap)
      letI : SmoothOfRelativeDimension (TopologicalSpace.dim
          (masterEquivariantTarget X I).over.left) (masterEquivariantTarget X I).over.hom :=
        inferInstance
      letI : SecondCountableTopology (ComplexPoint (masterEquivariantTarget X I).over) :=
        ComplexPoint.secondCountableTopology (masterEquivariantTarget X I).over
      Classical.choose (numericalPairing (masterEquivariantTarget X I).over
          (TopologicalSpace.dim (masterEquivariantTarget X I).over.left)).2
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ)
          (borelFibreInclusion (ComplexPoint (masterEquivariantTarget X I).over) 2) 2).hom ξ)
        (ν β0).val :=
    equivariantDegreeTwoCharacter_apply (masterEquivariantTarget X I) ξ (ν β0)
  have hnat := singularKronecker_integralToComplexHomology_naturality
    (borelFibreInclusion F 2) ξ (IntegralKronecker.homologyComparison (TopCat.of F) 2 β0.1)
  have hstep4 := numericalPairing_projectiveEffectiveCurveHomology Wt
    ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
      (M := ModuleCat.of ℂ ℂ)
      (borelFibreInclusion (ComplexPoint Wt.over) 2) 2).hom ξ) β0
  calc χ ((index d).val)
      = χ ((index (ν β0)).val) := by rw [← hνβ0]
    _ = (TopCat.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ)
          (borelApproximation F 2) ℂ 2 ξ).hom
            (integralToComplexHomology (borelApproximation F 2) 2
              ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
                  (borelFibreInclusion F 2)).hom
                (IntegralKronecker.homologyComparison (TopCat.of F) 2 β0.1))) :=
        hB β0
    _ = (TopCat.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ)
          (TopCat.of F) ℂ 2
          (((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2).map
            (borelFibreInclusion F 2).op).hom ξ)).hom
            (integralToComplexHomology (TopCat.of F) 2
              (IntegralKronecker.homologyComparison (TopCat.of F) 2 β0.1)) :=
        hnat.symm
    _ = equivariantDegreeTwoCharacter (masterEquivariantTarget X I) ξ (ν β0) := by
        rw [hchar]
        exact hstep4.symm
    _ = equivariantDegreeTwoCharacter (masterEquivariantTarget X I) ξ d := by
        rw [hνβ0]

end HodgeAtoms
