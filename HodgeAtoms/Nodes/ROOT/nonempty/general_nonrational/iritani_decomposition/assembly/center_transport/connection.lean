module

public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.connection_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.parameter_laurent_support
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.homogeneity_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.degree_two_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.jacobian_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.xy_free_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.reconstruction_link.is_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.connection_clause.iff.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.pullback_operators.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.bulk_projections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.blowup_projection.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.pullback_z_connection.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.center_transport.operators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.center_transport.normal_chern
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.center_transport.cohomology_equiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.center_iso_transport.quantum_poincare_basis_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.tangent_chern_class_invariance
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.center_transport.pullback_explicit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.center_transport.connection_z_congr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.center_transport.clause_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.center_transport.kappa_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.center_transport.geometry_facts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.complex_integral_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.analytic_manifold_orientation_fundamental_class.complex_points_connected

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct Classical MonObj AlgebraicGeometry

namespace HodgeAtoms

open BlowupCoefficientRings CurveEnergyAndConeFiltrations
open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration

set_option quotPrecheck false

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "Ttor" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) Base)
local notation "DeformationCenter[" X "," I "]" => masterBlowupCentre X I
local notation "Zover[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "Hℂ[" Y "]" => ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint (Y).over)) n


local notation "Center[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "HCat" => fun (U : TopCat) n =>
  U.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n

section

attribute [local irreducible] blowupCoefficientRings actualZBulkSeriesRing
attribute [local irreducible] degreewiseBulkCoordinateCompletion
attribute [local irreducible] Scheme.IdealSheafData.blowUp
attribute [local irreducible] admissibleSubstitution quantumPoincareBasis
attribute [local irreducible] masterCenterNormalData
attribute [local irreducible] oneCycleGroup
attribute [local irreducible] equivariantCurveLattice laurentQuantumModules

variable (X Z : SmoothProjectiveComplexVariety)
  (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (eZ : Z.over ≅ Over.mk (I.subschemeι ≫ X.over.hom))
  (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I)
  (ω : AmpleRealDivisorClass DeformationCenter[X.over,I].blowUp)
  (N : FiniteLocallyFreeSheaf.FixedRank Z.scheme r)
  (hN : Nonempty (N.1.obj ≅ SheafOfModules.dual
    (Scheme.Hom.conormal (eZ.hom.left ≫ I.subschemeι)).obj))
  (ℓX : ((oneCycleGroup X.over.left ⧸
    (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)) ×
      (Fin 3 → ℤ)) →+ ℝ)
  (hℓX : ∀ x ∈ (equivariantCurveLattice ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g).2.1.2.1, x ≠ 0 → 0 < ℓX x)
  (hiX : ℓX ∈ @interior _
    (TopologicalSpace.induced (fun f : _ →+ ℝ => (f : _ → ℝ)) inferInstance)
    {f | ∀ c : (equivariantCurveLattice ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g).2.1.2.1, 0 ≤ f c.val})
  (ℓXt : ((oneCycleGroup X.over.left ⧸
    (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)) ×
      (Fin 3 → ℤ)) →+ ℝ)
  (hℓXt : ∀ x ∈ (equivariantCurveLattice ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g).2.1.2.2, x ≠ 0 → 0 < ℓXt x)
  (hiXt : ℓXt ∈ @interior _
    (TopologicalSpace.induced (fun f : _ →+ ℝ => (f : _ → ℝ)) inferInstance)
    {f | ∀ c : (equivariantCurveLattice ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g).2.1.2.2, 0 ≤ f c.val})
  (db : {a : ℕ // 0 < a} → ℕ)

local notation "𝔸" => (blowupCoefficientRings (K := ℂ) ℂ X.over I r hr hcodim
  (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db).2.2.2.1

local notation "X̃" => smoothCenterBlowupVariety X I r hr hcodim

local notation "cn" => masterCenterNormalData X I r hr hcodim

set_option cleanup.letToHave false in
/-- The connection equation passes from the standard center to the center `Z`. -/
theorem iritaniConnectionClause_centerTransport
    (grading : ℤ × ZMod 2 → Submodule ℂ 𝔸) [GradedRing grading]
    [SupercommutativeAlgebra 𝔸 grading]
    (𝒜 : ZMod 2 → Submodule ℂ 𝔸) [GradedAlgebra 𝒜]
    (F : ℕ → Ideal 𝔸)
    (gKir : degenerationGeometry X.over I
      ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (hKir : DegenerationHyperplaneClasses gKir)
    (hg : g = masterDegenerationGeometryStandard gKir)
    (AX : InvertibleSheaf X.scheme) (hAX : IsAmple X.scheme AX)
    (AXt : InvertibleSheaf (X̃).scheme) (hAXt : IsAmple (X̃).scheme AXt)
    (LX : ℕ) (φX : Module.Basis (Fin (LX + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint X.over)) n)))
    (eX : Fin (LX + 1) → ℕ) (hφX : ∀ i, ∃ a, φX i = DirectSum.of _ (eX i) a)
    (hunitX : φX 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint X.over))))
    (jX : Fin (LX + 1) → {a : ℕ // 0 < a}) (hjX : StrictMono jX)
    (hdegreeX : ∀ i, db (jX i) = eX i)
    (LXt : ℕ) (φXt : Module.Basis (Fin (LXt + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint (X̃).over)) n)))
    (eXt : Fin (LXt + 1) → ℕ) (hφXt : ∀ i, ∃ a, φXt i = DirectSum.of _ (eXt i) a)
    (hunitXt : φXt 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint (X̃).over))))
    (jXt : Fin (LXt + 1) → {a : ℕ // 0 < a}) (hjXt : StrictMono jXt)
    (hdegreeXt : ∀ i, db (jXt i) = eXt i)
    (AZ : InvertibleSheaf Z.scheme) (hAZ : IsAmple Z.scheme AZ)
    (LZ : ℕ) (φZ : Module.Basis (Fin (LZ + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Z.over)) n)))
    (eC : Fin (LZ + 1) → ℕ) (hφZ : ∀ i, ∃ a, φZ i = DirectSum.of _ (eC i) a)
    (hunitZ : φZ 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint Z.over))))
    (jZ : Fin (LZ + 1) → {a : ℕ // 0 < a}) (hjZ : StrictMono jZ)
    (hdZ : ∀ i, db (jZ i) = eC i)
    (τA : TopologicalSpace 𝔸) (z a : 𝔸)
    (Q : (equivariantCurveLattice ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g).2.1.1 → 𝔸)
    (b : {k : ℕ // 0 < k} → 𝔸)
    (hpres : CenterLaurentOperatorsPresented X Z I eZ r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω N hN AZ hAZ LZ φZ eC hφZ hunitZ
      db jZ hjZ.injective hdZ ℓX hℓX ℓXt hℓXt τA z a Q b)
    (ops : @LaurentConeBulkOperators 𝔸 _ _ τA _ _ db z a Q b)
    (hb : ∀ k, b k ∈ grading (2 - (db k : ℤ), (db k : ZMod 2)))
    (_hstruct : IsActualConeBulkStructure (blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g ω db).2.2.2
      (((fun {A B : AlgCat ℂ} (i : A ≅ B) => (i.toAlgEquiv : A ≃ₐ[ℂ] B)) (eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db)))) grading 𝒜 F)
    (hAZ' : IsAmple cn.1.scheme ((InvertibleSheaf.pullback (cn.2.1.hom ≫ eZ.inv).left).obj AZ))
    (φZ' : Module.Basis (Fin (LZ + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint cn.1.over)) n)))
    (hφZ' : ∀ i, ∃ a, φZ' i = DirectSum.of _ (eC i) a)
    (hunitZ' : φZ' 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint cn.1.over))))
    (hφrel : ∀ i, φZ' i = DirectSum.lmap (fun n => Singular.cohomologyMap ℚ n
      (TopCat.ofHom (Point.continuousMap (cn.2.1.hom ≫ eZ.inv)))) (φZ i))
    (hpres' : CenterLaurentOperatorsPresented X cn.1 I cn.2.1 r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω cn.2.2.2.2.2.2.1 ⟨cn.2.2.2.2.2.2.2.1⟩ ((InvertibleSheaf.pullback (cn.2.1.hom ≫ eZ.inv).left).obj AZ) hAZ' LZ φZ' eC hφZ' hunitZ'
      db jZ hjZ.injective hdZ ℓX hℓX ℓXt hℓXt τA z a Q b)
    (ε : Hℂ[cn.1] ≃ₗ[ℂ] Hℂ[Z])
    (hε : ∀ y, ε.symm y = DirectSum.lmap (fun n => Singular.cohomologyMap ℂ n
      (TopCat.ofHom (Point.continuousMap (cn.2.1.hom ≫ eZ.inv)))) y)
    (sXt : ParameterSubstitutionData X cn.1 I cn.2.1 r hr hcodim g ω cn.2.2.2.2.2.2.1 ⟨cn.2.2.2.2.2.2.2.1⟩ ℓX hℓX hiX ℓXt hℓXt hiXt db
        grading 𝒜 F
        (IsLaurentCoefficientMap.ofBlowup AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
          LXt φXt eXt hφXt hunitXt jXt hjXt.injective hdegreeXt))
    (sXt' : ParameterSubstitutionData X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db
        grading 𝒜 F
        (IsLaurentCoefficientMap.ofBlowup AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
          LXt φXt eXt hφXt hunitXt jXt hjXt.injective hdegreeXt))
    (D : IritaniDecompositionData X cn.1 I cn.2.1 r hr hcodim g ω cn.2.2.2.2.2.2.1 ⟨cn.2.2.2.2.2.2.2.1⟩ ℓX hℓX hiX ℓXt hℓXt hiXt db
      grading 𝒜 F gKir hKir AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
      LXt φXt eXt hφXt hunitXt jXt hjXt.injective hdegreeXt ((InvertibleSheaf.pullback (cn.2.1.hom ≫ eZ.inv).left).obj AZ) hAZ' LZ φZ' eC hφZ' hunitZ' jZ hjZ.injective hdZ hg _hstruct)
    (D' : IritaniDecompositionData X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db
      grading 𝒜 F gKir hKir AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
      LXt φXt eXt hφXt hunitXt jXt hjXt.injective hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ.injective hdZ hg _hstruct)
    (hu : sXt'.1.1 = sXt.1.1) (hus : sXt'.1.2 = sXt.1.2)
    (hτ : ∀ l, D'.1.1.1 l = D.1.1.1 l)
    (hς : ∀ j l, (D'.2.1 j).1.1 l = (D.2.1 j).1.1 l)
    (hs : D'.1.1.2 = D.1.1.2)
    (hsς : ∀ j, ∀ x y, (D'.2.1 j).1.2 x y = ε.lTensor 𝔸 ((D.2.1 j).1.2 ((ε.lTensor 𝔸).symm x) ((ε.lTensor 𝔸).symm y)))
    (hΨ : ∀ x, D'.2.2.1 x = ((D.2.2.1 x).1, fun j => ε.rTensor 𝔸 ((D.2.2.1 x).2 j)))
    (h : IritaniConnectionClause X cn.1 I cn.2.1 r hr hcodim g ω cn.2.2.2.2.2.2.1 ⟨cn.2.2.2.2.2.2.2.1⟩ ℓX hℓX hiX ℓXt hℓXt hiXt db grading 𝒜 F gKir hKir AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
      LXt φXt eXt hφXt hunitXt jXt hjXt.injective hdegreeXt ((InvertibleSheaf.pullback (cn.2.1.hom ≫ eZ.inv).left).obj AZ) hAZ' LZ φZ' eC hφZ' hunitZ' jZ hjZ.injective hdZ τA z a Q b hpres' ops hb sXt hg _hstruct D) :
    IritaniConnectionClause X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db grading 𝒜 F gKir hKir AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
      LXt φXt eXt hφXt hunitXt jXt hjXt.injective hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ.injective hdZ τA z a Q b hpres ops hb sXt' hg _hstruct D' := by
  letI : TopologicalSpace 𝔸 := τA
  have h1 := (iritaniConnectionClause_iff X cn.1 I cn.2.1 r hr hcodim g ω
    cn.2.2.2.2.2.2.1 ⟨cn.2.2.2.2.2.2.2.1⟩ ℓX hℓX hiX ℓXt hℓXt hiXt db
    grading 𝒜 F gKir hKir AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
    LXt φXt eXt hφXt hunitXt jXt hjXt.injective hdegreeXt
    ((InvertibleSheaf.pullback (cn.2.1.hom ≫ eZ.inv).left).obj AZ) hAZ' LZ φZ' eC hφZ' hunitZ'
    jZ hjZ.injective hdZ τA z a Q b hpres' ops hb sXt hg _hstruct D).mp h
  have hbulk := h1.1
  have hdiv := h1.2.1
  have hz := h1.2.2
  refine (iritaniConnectionClause_iff X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db
    grading 𝒜 F gKir hKir AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
    LXt φXt eXt hφXt hunitXt jXt hjXt.injective hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ
    jZ hjZ.injective hdZ τA z a Q b hpres ops hb sXt' hg _hstruct D').mpr ?_
  letI : ModObj (Grp.X Ttor) W[X.over,I] := gKir.action
  letI : MulAction (𝟙_ (Over Base) ⟶ Grp.X Ttor) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) :=
    complexPoint_continuousSMul W[X.over,I]
  let lat := equivariantCurveLattice ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g
  let Ξ : Type := borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X.over,I]) 2
  let P := admissibleParameterPullback X cn.1 I cn.2.1 r hr hcodim g ω
    cn.2.2.2.2.2.2.1 ⟨cn.2.2.2.2.2.2.2.1⟩ ℓX hℓX hiX ℓXt hℓXt hiXt db
    grading 𝒜 F gKir hKir AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
    LXt φXt eXt hφXt hunitXt jXt hjXt.injective hdegreeXt
    ((InvertibleSheaf.pullback (cn.2.1.hom ≫ eZ.inv).left).obj AZ) hAZ' LZ φZ' eC hφZ' hunitZ'
    jZ hjZ.injective hdZ τA z a Q b hpres' ops hb
  let P' := admissibleParameterPullback X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db
    grading 𝒜 F gKir hKir AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
    LXt φXt eXt hφXt hunitXt jXt hjXt.injective hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ
    jZ hjZ.injective hdZ τA z a Q b hpres ops hb
  let κX : Ξ → Hℂ[X] := fun ξ => DirectSum.of _ 2
    ((cochainModelComparison ℂ (TopCat.of (ComplexPoint X.over)) 2).inv.hom
      (ConcreteCategory.hom (kirwanMapX gKir 2) ξ))
  let κXt : Ξ → Hℂ[X̃] := fun ξ => DirectSum.of _ 2
    ((cochainModelComparison ℂ (TopCat.of (ComplexPoint Bl[X.over,I])) 2).inv.hom
      (ConcreteCategory.hom (kirwanMapXTilde hKir 2) ξ))
  let NX := oneCycleGroup X.over.left ⧸
    (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)
  let unpack : (NX × (Fin 3 → ℤ)) →+ MasterCurveCoordinate NX :=
    (MasterCurveCoordinate.finAddEquiv NX).symm.toAddMonoidHom
  let pair : Ξ → EquivariantNumericalCurveGroup W[X.over,I] →+ ℂ := fun ξ =>
    masterNumericalCharacter W[X.over,I] ξ
      (masterNumericalPairingKernel X.over I r hr hcodim gKir ξ)
  let weight : Ξ → (NX × (Fin 3 → ℤ)) →+ ℂ := fun ξ =>
    (pair ξ).comp
      ((masterCurveCoordinates X.over I r hr hcodim gKir).symm.toAddMonoidHom.comp unpack)
  let s := ramificationIndex (r : ℤ) (by exact_mod_cast hr)
  let χ : Ξ → lat.2.1.1 →+ ℂ := fun ξ => (weight ξ).comp lat.2.1.1.subtype
  let w : Ξ → ℂ := fun ξ => weight ξ (0, ![0, -1, 1]) / (s : ℂ)
  rcases centerTransport_geometry_facts (X := X) (Z := Z) (I := I) (eZ := eZ)
    (r := r) (hr := hr) (hcodim := hcodim) (N := N)
    (gKir := gKir) (LZ := LZ) (φZ := φZ) (φZ' := φZ') (hφrel := hφrel)
    (ε := ε) (hε := hε) (hN := hN) with
    ⟨hdim, ⟨eDeg, hε_deg⟩, hbasis, hc₁, κZcn, κZz, hκZcn_eq, hκZz_eq, hκ⟩
  have hPall := admissibleParameterPullback_component_eq_operators
    (gKir := gKir) (X := X) (Z := cn.1) (I := I) (eZ := cn.2.1) (r := r) (hr := hr)
    (hcodim := hcodim) (g := g) (ω := ω)
    (N := cn.2.2.2.2.2.2.1) (hN := ⟨cn.2.2.2.2.2.2.2.1⟩)
    (ℓX := ℓX) (hℓX := hℓX) (hiX := hiX) (ℓXt := ℓXt) (hℓXt := hℓXt) (hiXt := hiXt) (db := db)
    (grading := grading) (hKir := hKir) (AX := AX) (hAX := hAX) (AXt := AXt) (hAXt := hAXt)
    (LX := LX) (φX := φX) (eX := eX) (hφX := hφX) (hunitX := hunitX)
    (jX := jX) (hjX := hjX.injective) (hdegreeX := hdegreeX)
    (LXt := LXt) (φXt := φXt) (eXt := eXt) (hφXt := hφXt) (hunitXt := hunitXt)
    (jXt := jXt) (hjXt := hjXt.injective) (hdegreeXt := hdegreeXt)
    (AZ := (InvertibleSheaf.pullback (cn.2.1.hom ≫ eZ.inv).left).obj AZ) (hAZ := hAZ')
    (LZ := LZ) (φZ := φZ') (eC := eC) (hφZ := hφZ') (hunitZ := hunitZ')
    (jZ := jZ) (hjZ := hjZ.injective) (hdZ := hdZ)
    (𝒜 := 𝒜) (F := F)
    (τA := τA) (z := z) (a := a) (Q := Q) (b := b)
    (hpres := hpres') (ops := ops) (hb := hb)
    κX κXt κZcn χ w rfl rfl hκZcn_eq rfl rfl
  have hPall' := admissibleParameterPullback_component_eq_operators
    (gKir := gKir) (X := X) (Z := Z) (I := I) (eZ := eZ) (r := r) (hr := hr)
    (hcodim := hcodim) (g := g) (ω := ω)
    (N := N) (hN := hN)
    (ℓX := ℓX) (hℓX := hℓX) (hiX := hiX) (ℓXt := ℓXt) (hℓXt := hℓXt) (hiXt := hiXt) (db := db)
    (grading := grading) (hKir := hKir) (AX := AX) (hAX := hAX) (AXt := AXt) (hAXt := hAXt)
    (LX := LX) (φX := φX) (eX := eX) (hφX := hφX) (hunitX := hunitX)
    (jX := jX) (hjX := hjX.injective) (hdegreeX := hdegreeX)
    (LXt := LXt) (φXt := φXt) (eXt := eXt) (hφXt := hφXt) (hunitXt := hunitXt)
    (jXt := jXt) (hjXt := hjXt.injective) (hdegreeXt := hdegreeXt)
    (AZ := AZ) (hAZ := hAZ)
    (LZ := LZ) (φZ := φZ) (eC := eC) (hφZ := hφZ) (hunitZ := hunitZ)
    (jZ := jZ) (hjZ := hjZ.injective) (hdZ := hdZ)
    (𝒜 := 𝒜) (F := F)
    (τA := τA) (z := z) (a := a) (Q := Q) (b := b)
    (hpres := hpres) (ops := ops) (hb := hb)
    κX κXt κZz χ w rfl rfl hκZz_eq rfl rfl
  have hP_X : P.1 D.1 = parameterPullbackOperators 𝔸 db ops (quantumPoincareBasis X φX).1
      D.1.1.1 D.1.1.2 κX χ w := hPall.1 D.1
  have hP_X' : P'.1 D'.1 = parameterPullbackOperators 𝔸 db ops (quantumPoincareBasis X φX).1
      D'.1.1.1 D'.1.1.2 κX χ w := hPall'.1 D'.1
  have hP_Xt : P.2.1 sXt = parameterPullbackOperators 𝔸 db ops (quantumPoincareBasis X̃ φXt).1
      sXt.1.1 sXt.1.2 κXt χ w := hPall.2.1 sXt
  have hP_Xt' : P'.2.1 sXt' = parameterPullbackOperators 𝔸 db ops (quantumPoincareBasis X̃ φXt).1
      sXt'.1.1 sXt'.1.2 κXt χ w := hPall'.2.1 sXt'
  have hP_Z : ∀ sZ, P.2.2 sZ = parameterPullbackOperators 𝔸 db ops (quantumPoincareBasis cn.1 φZ').1
      sZ.1.1 sZ.1.2 κZcn χ w := hPall.2.2
  have hP_Z' : ∀ sZ, P'.2.2 sZ = parameterPullbackOperators 𝔸 db ops (quantumPoincareBasis Z φZ).1
      sZ.1.1 sZ.1.2 κZz χ w := hPall'.2.2
  have hXop : P'.1 D'.1 = P.1 D.1 := by
    rw [hP_X', hP_X, show D'.1.1.1 = D.1.1.1 from funext hτ, hs]
  have hblow : P'.2.1 sXt' = P.2.1 sXt := by
    rw [hP_Xt', hP_Xt, hu, hus]
  have hZtrans (j : Fin (r - 1)) :
      (∀ k (f : Hℂ[cn.1] ⊗[ℂ] 𝔸), (P'.2.2 (D'.2.1 j)).1 k (ε.rTensor 𝔸 f) =
        ε.rTensor 𝔸 ((P.2.2 (D.2.1 j)).1 k f)) ∧
      (∀ (ξ : Ξ) (f : Hℂ[cn.1] ⊗[ℂ] 𝔸), (P'.2.2 (D'.2.1 j)).2 ξ (ε.rTensor 𝔸 f) =
        ε.rTensor 𝔸 ((P.2.2 (D.2.1 j)).2 ξ f)) := by
    have hu_j : (D'.2.1 j).1.1 = (D.2.1 j).1.1 := funext (hς j)
    have hcongr := parameterPullbackOperators_congr
      (H := Hℂ[cn.1]) (H' := Hℂ[Z]) (J := Fin (LZ + 1))
      (T := 𝔸) (C := lat.2.1.1) (d := db) (z := z) (a := a) (Q := Q) (b := b) (ops := ops) (ε := ε)
      (basis := (quantumPoincareBasis cn.1 φZ').1)
      (basis' := (quantumPoincareBasis Z φZ).1) hbasis
      (u := (D.2.1 j).1.1) (s := (D.2.1 j).1.2) (t := (D'.2.1 j).1.2)
      (by intro x y; exact hsς j x y)
      (Ξ := Ξ) (κ := κZcn) (κ' := κZz) hκ (χ := χ) (w := w)
    constructor
    · intro k f
      rw [hP_Z' (D'.2.1 j), hu_j, hP_Z (D.2.1 j)]
      exact hcongr.1 k f
    · intro ξ f
      rw [hP_Z' (D'.2.1 j), hu_j, hP_Z (D.2.1 j)]
      exact hcongr.2 ξ f
  have hzX : iritaniZConnection X φX eX 𝔸 db ops D'.1.1.1 D'.1.1.2 =
      iritaniZConnection X φX eX 𝔸 db ops D.1.1.1 D.1.1.2 := by
    rw [show D'.1.1.1 = D.1.1.1 from funext hτ, hs]
  have hzZtrans (j : Fin (r - 1)) (f : Hℂ[cn.1] ⊗[ℂ] 𝔸) :
      iritaniZConnection Z φZ eC 𝔸 db ops (D'.2.1 j).1.1 (D'.2.1 j).1.2 (ε.rTensor 𝔸 f) =
        ε.rTensor 𝔸 (iritaniZConnection cn.1 φZ' eC 𝔸 db ops
          (D.2.1 j).1.1 (D.2.1 j).1.2 f) := by
    have hu_j : (D'.2.1 j).1.1 = (D.2.1 j).1.1 := funext (hς j)
    rw [hu_j]
    exact iritaniZConnection_congr_cohomology
      (Y₁ := cn.1) (Y₂ := Z) (φ₁ := φZ') (φ₂ := φZ) (deg := eC)
      (T := 𝔸) (τ := τA) (C := lat.2.1.1) (d := db) (z := z) (a := a) (Q := Q) (b := b) (ops := ops)
      hdim eDeg ε hε_deg hc₁ hbasis (D.2.1 j).1.1
      (D.2.1 j).1.2 (D'.2.1 j).1.2 (hsς j) f
  have hpar := centerTransport_parameter_clauses
    (e := fun y => ε.rTensor 𝔸 y)
    (Ψ := D'.2.2.1) (Ψ₀ := D.2.2.1)
    (PX := ((fun α => (P.1 D.1).1 (jXt α)), fun ξ => (P.1 D.1).2 ξ))
    (PX' := ((fun α => (P'.1 D'.1).1 (jXt α)), fun ξ => (P'.1 D'.1).2 ξ))
    (PXt := ((fun α => (P.2.1 sXt).1 (jXt α)), fun ξ => (P.2.1 sXt).2 ξ))
    (PXt' := ((fun α => (P'.2.1 sXt').1 (jXt α)), fun ξ => (P'.2.1 sXt').2 ξ))
    (PZ := fun j => ((fun α => (P.2.2 (D.2.1 j)).1 (jXt α)),
      fun ξ => (P.2.2 (D.2.1 j)).2 ξ))
    (PZ' := fun j => ((fun α => (P'.2.2 (D'.2.1 j)).1 (jXt α)),
      fun ξ => (P'.2.2 (D'.2.1 j)).2 ξ))
    (hΨ := hΨ)
    (hbulk := hbulk)
    (hdiv := hdiv)
    (hX := congrArg (fun Q => ((fun α => Q.1 (jXt α)), fun ξ => Q.2 ξ)) hXop)
    (hXt := congrArg (fun Q => ((fun α => Q.1 (jXt α)), fun ξ => Q.2 ξ)) hblow)
    (hZ₁ := fun j α f => (hZtrans j).1 (jXt α) f)
    (hZ₂ := fun j ξ f => (hZtrans j).2 ξ f)
  have hzt : ∀ f,
      iritaniZConnection (X̃) φXt eXt 𝔸 db ops sXt'.1.1 sXt'.1.2 f =
        iritaniZConnection (X̃) φXt eXt 𝔸 db ops sXt.1.1 sXt.1.2 f := fun f =>
    (congrArg (fun u => iritaniZConnection (X̃) φXt eXt 𝔸 db ops u sXt'.1.2 f) hu).trans
      (congrArg (fun s => iritaniZConnection (X̃) φXt eXt 𝔸 db ops sXt.1.1 s f) hus)
  have hzcl := centerTransport_z_clause
    (e := fun y => ε.rTensor 𝔸 y)
    (Ψ := D'.2.2.1) (Ψ₀ := D.2.2.1)
    (zXt := fun f => iritaniZConnection (X̃) φXt eXt 𝔸 db ops sXt.1.1 sXt.1.2 f)
    (zXt' := fun f => iritaniZConnection (X̃) φXt eXt 𝔸 db ops sXt'.1.1 sXt'.1.2 f)
    (zX := fun y => iritaniZConnection X φX eX 𝔸 db ops D.1.1.1 D.1.1.2 y)
    (zX' := fun y => iritaniZConnection X φX eX 𝔸 db ops D'.1.1.1 D'.1.1.2 y)
    (zZ := fun j y => iritaniZConnection cn.1 φZ' eC 𝔸 db ops
      (D.2.1 j).1.1 (D.2.1 j).1.2 y)
    (zZ' := fun j y => iritaniZConnection Z φZ eC 𝔸 db ops
      (D'.2.1 j).1.1 (D'.2.1 j).1.2 y)
    (hΨ := hΨ) (hz := hz) (hXt := hzt) (hX := fun f => congrFun hzX f)
    (hZ := fun j y => hzZtrans j y)
  exact ⟨hpar.1, hpar.2, hzcl⟩
end

end HodgeAtoms
