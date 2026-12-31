module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions
public import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinates.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.product_extensions.quantum_product_descent_spec
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.product_extensions.graded_product_descent.cone_bulk_parity_involutive
public import TauCeti.Algebra.DirectSum.Internal
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Normal
public import Mathlib.FieldTheory.Finite.Polynomial
public import Mathlib.RingTheory.Finiteness.Lattice
public import TauCeti.AlgebraicGeometry.IdealSheaf.Over
public import Mathlib.Topology.MetricSpace.Closeds
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.cone_quantum_connection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.blowup_cone_bulk_completion_eq
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_numerical_pairing_kernel
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.kirwanMapX
public import Mathlib.AlgebraicTopology.SimplicialSet.HoFunctorMonoidal
public import Mathlib.CategoryTheory.MarkovCategory.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.GrpLimits
public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension_public.pairingExtension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.NormalCoordinates
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional
public import TauCeti.AlgebraicGeometry.IdealSheaf.Section
public import Hironaka.Algebra.Util.JacobsonCover
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild4_public.projectiveSpace_fin_isIntegral
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterCenterNormalData
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterDegenerationGeometryStandard
public import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
public import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.Basic
public import TauCeti.Topology.Separation.Sigma
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class

@[expose] public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped DirectSum TensorProduct Classical MonObj AlgebraicGeometry

namespace HodgeAtoms

open BlowupCoefficientRings CurveEnergyAndConeFiltrations GradedCompletions
open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration
open Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
  (AmpleRealDivisorClass)

set_option quotPrecheck false

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "Ttor" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) Base)
local notation "Zover[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "DeformationCenter[" X "," I "]" => masterBlowupCentre X I
local notation "W[" X "," I "]" => masterBlowup X I


/-- The ordinary projective example `X = ℙ²_ℂ`, `Z = {[1:0:0]} ≅ Spec ℂ`, `r = 2` satisfying
all hypotheses of the master blowup-degeneration data. -/
noncomputable def masterDataP2PointExample :
    Σ' (X : SmoothProjectiveComplexVariety)
      (I : X.scheme.IdealSheafData)
      (_ : AlgebraicGeometry.IsIntegral I.subscheme)
      (_ : Smooth (I.subschemeι ≫ X.over.hom))
      (r : ℕ) (_ : 2 ≤ r)
      (_ : ∀ z : I.subscheme, ∃ m : ℕ,
        (m : ℕ∞) = Order.coheight z ∧
        ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z)),
      PProd (X.over = Over.mk (ProjectiveSpace.toBase (Fin 3) Base) ∧ r = 2)
        (I.subscheme ≅ Base) := by
  let X_P2 : SmoothProjectiveComplexVariety :=
    { scheme := _root_.ProjectiveSpace (Fin 3) Base
      isIntegral := TwistInvariance.projectiveSpace_fin_isIntegral ℂ 2
      structureMap := ProjectiveSpace.toBase (Fin 3) Base
      smooth :=
        letI : SmoothOfRelativeDimension 2 (ProjectiveSpace.toBase (Fin 3) Base) :=
          projective_space_smooth_relative_dimension 2
        SmoothOfRelativeDimension.smooth 2 (ProjectiveSpace.toBase (Fin 3) Base)
      projective := ⟨⟨{
        ambientDimension := 2
        immersion := 𝟙 _
        isClosedImmersion := inferInstance
        immersion_toBase := Category.id_comp _ }⟩⟩ }
  let ptVec : ComplexProjectiveSpace.CoordinateSpace 2 := ![1, 0, 0]
  have hptVec : ptVec ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    simp [ptVec] at h0
  let pt : Base ⟶ X_P2.scheme := ComplexProjectiveSpace.vectorToProjectiveSpace ptVec hptVec
  have hpt_toBase : pt ≫ X_P2.over.hom = 𝟙 Base :=
    ComplexProjectiveSpace.vectorToProjectiveSpace_toBase ptVec hptVec
  haveI : IsSeparated X_P2.over.hom :=
    letI : IsProjective X_P2.over.hom := X_P2.projective
    inferInstance
  haveI : IsClosedImmersion pt :=
    Scheme.Hom.isClosedImmersion_of_comp_eq_id pt hpt_toBase
  let I_pt : X_P2.scheme.IdealSheafData := pt.ker
  haveI hIsoPt : IsIso (I_pt.subschemeι ≫ X_P2.over.hom) :=
    Scheme.Hom.isIso_ker_subschemeι_comp pt hpt_toBase
  haveI : AlgebraicGeometry.IsIntegral I_pt.subscheme :=
    IsIntegral.of_isIso (asIso (I_pt.subschemeι ≫ X_P2.over.hom)).inv
  haveI : Smooth (I_pt.subschemeι ≫ X_P2.over.hom) := inferInstance
  have hcodim_pt : ∀ z : I_pt.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + 2 : ℕ) : ℕ∞) = Order.coheight (I_pt.subschemeι z) := by
    intro z
    refine ⟨0, ?_, ?_⟩
    · have hsub : Subsingleton I_pt.subscheme :=
        (asIso (I_pt.subschemeι ≫ X_P2.over.hom)).schemeIsoToHomeo.injective.subsingleton
      have hmax : IsMax z := fun y _ => le_of_eq (Subsingleton.elim y z)
      exact (Order.IsMax.coheight_eq_zero hmax).symm
    · have hsub : Subsingleton I_pt.subscheme :=
        (asIso (I_pt.subschemeι ≫ X_P2.over.hom)).schemeIsoToHomeo.injective.subsingleton
      have hzClosed : IsClosed ({z} : Set I_pt.subscheme) := by
        convert isClosed_univ
        ext y
        simp [Subsingleton.elim y z]
      have hzXClosed : IsClosed ({I_pt.subschemeι z} : Set X_P2.scheme) := by
        have hcm := I_pt.subschemeι.isClosedMap _ hzClosed
        simpa [Set.image_singleton] using hcm
      have : AlgebraicGeometry.IsIntegral X_P2.over.left := X_P2.isIntegral
      have : SmoothOfRelativeDimension 2 X_P2.over.hom :=
        projective_space_smooth_relative_dimension 2
      have hc := SmoothOfRelativeDimension.coheight_eq_dimension_of_isClosed
        (f := X_P2.over.hom) (d := 2) (I_pt.subschemeι z) hzXClosed
      simpa using hc.symm
  exact ⟨X_P2, I_pt, inferInstance, inferInstance, 2, le_rfl, hcodim_pt,
    ⟨⟨rfl, rfl⟩, asIso (I_pt.subschemeι ≫ X_P2.over.hom)⟩⟩


section

attribute [local irreducible] blowupCoefficientRings actualZBulkSeriesRing
attribute [local irreducible] Scheme.IdealSheafData.blowUp smoothCenterBlowupVariety
attribute [local irreducible] oneCycleGroup
attribute [local irreducible] admissibleSubstitution quantumPoincareBasis
attribute [local irreducible] ParameterSubstitutionData
attribute [local irreducible] masterDegenerationGeometryStandard masterCenterNormalData
attribute [local irreducible] masterDataP2PointExample
attribute [local irreducible] gwInvariants equivariantCurveLattice gradedCompletions
attribute [local irreducible] coefficientExtensions
attribute [local irreducible] pairingExtension laurentQuantumModules admissibleParameterPullback
attribute [local irreducible] finiteSliceBasis fourierInitialConstants equivariantRestrictionMaps

/-- For every smooth connected projective complex variety `X` and smooth connected closed
subvariety `Z ⊂ X` of codimension `r ≥ 2`, bundles the geometric, equivariant-cohomology,
curve-lattice, completion, slice-basis, and Fourier-constant components of Iritani's master data:
1. the canonical blowups `φ : X̃ = Bl_Z X → X` and `φ̂ : W = Bl_{Z × {0}}(X × ℙ¹) → X × ℙ¹`,
   the given complex `T = ℂˣ`-degeneration geometry `gKir` and its exceptional hyperplane classes `p, p̂`
   (with standard-scaling transport `g`), normal class `ρ = c₁(N_{Z/X})`, and weight-one class `λ`;
2. the equivariant restriction maps `κ_X, κ_X̃` (all degrees) and `κ_Z` (degree 2);
3. the actual genus-zero Gromov–Witten data and effective numerical curve monoids `M_Y` for
   `Y ∈ {X, X̃, Z}`;
4. the equivariant curve lattice `L = N₁(X) ⊕ ℤ³`, curve monomials, cones `Q_W, C_X, C_X̃`,
   `𝔮 = y S⁻¹`, ramification index `𝔰`, and scalar bidegrees specialized to `ℂ`;
5. the graded completions `R_X(b), R_X̃(b), A(b)` and embeddings `R_Y(b) → A(b)` specialized
   to `ℂ`, for functionals `φX, φXt` positive on the nonzero elements of `C_X, C_X̃` and lying in
   the interior of the dual cone of `C_X`, resp. `C_X̃`, for the topology of pointwise convergence,
   together with the degree-two equivariant numerical pairing `⟨ξ, (d, k, l, m)⟩`;
6. the finite homogeneous slice basis `c_i, c_{l,m}` of `H` and its dual coordinates `ϑ^α`;
7. Iritani's Fourier initial constants `(λ_j, q_j, h_j)` for `0 ≤ j ≤ r - 2`.

The two values defined through a chosen witness do not depend on the choice: the coordinate
isomorphism `masterCurveCoordinates` in the divisor pairing is unique by
`master_curve_coordinate_equiv_unique`, and the virtual classes inside `gwInvariants` equal every
class meeting their specification by `Stack.virtualFundamentalClass_eq_of_spec` (from
`Stack.stableMapVirtualClassWithDegree_unique`). -/
noncomputable def masterGeometricData
    (X : SmoothProjectiveComplexVariety)
    (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (gKir : degenerationGeometry X.over I
      ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (hKir : DegenerationHyperplaneClasses gKir) :=
  let blX := Nodes.ROOT.nonempty.general_nonrational.blowup X.scheme I
  let blW := Nodes.ROOT.nonempty.general_nonrational.blowup (X.over ⊗ Pline).left
    DeformationCenter[X.over,I]
  let hX : «def.projective_variety» X.over.left X.over.hom := ⟨X.isIntegral, X.projective⟩
  letI : ConnectedSpace X.over.left := inferInstance
  letI : ConnectedSpace I.subscheme := inferInstance
  let g := masterDegenerationGeometryStandard gKir
  let cn := masterCenterNormalData X I r hr hcodim
  let Z := cn.1
  let dZ := cn.2.2.1
  letI : SmoothOfRelativeDimension dZ (Zover[X.over,I]).hom := cn.2.2.2.1
  let hXdim := cn.2.2.2.2.1
  let hZdim := cn.2.2.2.2.2.1
  letI : T2Space (ComplexPoint (Zover[X.over,I])) := cn.2.2.2.2.2.2.2.2.1
  letI : SecondCountableTopology (ComplexPoint (Zover[X.over,I])) := cn.2.2.2.2.2.2.2.2.2.1
  let ρ := cn.2.2.2.2.2.2.2.2.2.2.2.2
  let Xtilde : SmoothProjectiveComplexVariety :=
    smoothCenterBlowupVariety X I r hr hcodim
  let lat := equivariantCurveLattice (K := ℂ) ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g
  let NX := oneCycleGroup X.over.left ⧸
    (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)
  let Λ := NX × (Fin 3 → ℤ)
  let CX : AddSubmonoid Λ := lat.2.1.2.1
  let CXt : AddSubmonoid Λ := lat.2.1.2.2
  let inInteriorDual (C : AddSubmonoid Λ) (φ : Λ →+ ℝ) : Prop :=
    φ ∈ @interior (Λ →+ ℝ)
      (TopologicalSpace.induced (fun f : Λ →+ ℝ => (f : Λ → ℝ)) inferInstance)
      {f | ∀ c : C, 0 ≤ f c.val}
  let completions (ω : AmpleRealDivisorClass DeformationCenter[X.over,I].blowUp)
      (φX : Λ →+ ℝ) (hφX : ∀ x ∈ CX, x ≠ 0 → 0 < φX x) (_hiX : inInteriorDual CX φX)
      (φXt : Λ →+ ℝ) (hφXt : ∀ x ∈ CXt, x ≠ 0 → 0 < φXt x) (_hiXt : inInteriorDual CXt φXt)
      (d : {a : ℕ // 0 < a} → ℕ) :=
    gradedCompletions (K := ℂ) ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω φX hφX φXt hφXt d
  let unpack : Λ →+ MasterCurveCoordinate NX :=
    (MasterCurveCoordinate.finAddEquiv NX).symm.toAddMonoidHom
  letI : ModObj (Grp.X Ttor) W[X.over,I] := gKir.action
  letI : MulAction (𝟙_ (Over Base) ⟶ Grp.X Ttor) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) :=
    complexPoint_continuousSMul W[X.over,I]
  let divisorPairing (ξ : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X.over,I]) 2) :
      Λ →+ ℂ :=
    (masterNumericalCharacter W[X.over,I] ξ
      (masterNumericalPairingKernel X.over I r hr hcodim gKir ξ)).comp
      ((masterCurveCoordinates X.over I r hr hcodim gKir).symm.toAddMonoidHom.comp unpack)
  ((blX, blW, gKir, hKir, g, ρ, weightOneChernClass),
    equivariantRestrictionMaps gKir hKir ρ r hr,
    (gwInvariants X, gwInvariants Xtilde, gwInvariants Z),
    lat,
    (completions, divisorPairing),
    fun (ιX ιZ : ℕ → Type) =>
      @finiteSliceBasis X.over hX _ _ I _ _ _ r hr hcodim gKir hKir ιX ιZ,
    fun j : Fin (r - 1) =>
      fourierInitialConstants X.over I dZ r j.1 hr hXdim hZdim)


/-- For every smooth connected projective complex variety `X` and smooth connected closed
subvariety `Z ⊂ X` of codimension `r ≥ 2`, specializes `laurentQuantumModules`
(`QDM(X)^La`, `QDM(X̃)^La`, `QDM(Z)^La`) to the degeneration geometry and center of
`masterGeometricData`. -/
noncomputable def masterLaurentQuantumData
    (X : SmoothProjectiveComplexVariety)
    (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (gKir : degenerationGeometry X.over I
      ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (hKir : DegenerationHyperplaneClasses gKir) :=
  let g := masterDegenerationGeometryStandard gKir
  let cn := masterCenterNormalData X I r hr hcodim
  laurentQuantumModules X cn.1 I cn.2.1 r hr hcodim g gKir hKir

set_option cleanup.letToHave false in
/-- For every smooth connected projective complex variety `X` and smooth connected closed
subvariety `Z ⊂ X` of codimension `r ≥ 2`, specializes `admissibleParameterPullback` to the
degeneration geometry and center of `masterGeometricData`. -/
noncomputable def masterAdmissiblePullbackData
    (X : SmoothProjectiveComplexVariety)
    (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (gKir : degenerationGeometry X.over I
      ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (hKir : DegenerationHyperplaneClasses gKir) :=
  let g := masterDegenerationGeometryStandard gKir
  let cn := masterCenterNormalData X I r hr hcodim
  fun ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db grading [gR : _] [sA : _] 𝒜 [gA : _] F =>
    @admissibleParameterPullback X cn.1 I _ _ cn.2.1 r hr hcodim g ω N hN
      ℓX hℓX hiX ℓXt hℓXt hiXt db grading gR sA 𝒜 gA F gKir hKir

attribute [local irreducible] masterGeometricData
attribute [local irreducible] masterLaurentQuantumData masterAdmissiblePullbackData


end

end HodgeAtoms
