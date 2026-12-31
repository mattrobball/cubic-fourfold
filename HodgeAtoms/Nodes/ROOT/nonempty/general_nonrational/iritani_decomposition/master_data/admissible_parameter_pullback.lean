module

public import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinates.api
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_vector_bundle_first_chern_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.degree_two_center_specialization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_numerical_character
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_numerical_pairing_kernel
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.center_laurent_operators_presented
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.kirwanMapX
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_operators
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterFixedInclusion_equivariant
public import Mathlib.Algebra.Category.Ring.FilteredColimitsLocal
public import Mathlib.Algebra.Group.Action.Option
public import Mathlib.AlgebraicGeometry.Group.Abelian
public import Mathlib.AlgebraicGeometry.LimitsOver
public import Mathlib.AlgebraicTopology.SimplicialSet.HoFunctorMonoidal
public import Mathlib.AlgebraicTopology.SimplicialSet.RegularEpi
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.CategoryTheory.Adhesive.Over
public import Mathlib.CategoryTheory.Comma.LocallySmall
public import Mathlib.CategoryTheory.Functor.RegularEpi
public import Mathlib.CategoryTheory.MarkovCategory.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.GrpLimits
public import Mathlib.CategoryTheory.Presentable.Comma
public import Mathlib.CategoryTheory.Presentable.Presheaf
public import Mathlib.CategoryTheory.Presentable.«Type»
public import Mathlib.CategoryTheory.Sites.RegularEpi
public import Mathlib.CategoryTheory.Topos.Sheaf
public import Mathlib.Data.FinEnum.Option
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Data.Finsupp.Pointwise
public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
public import Mathlib.Topology.List
public import Mathlib.Topology.MetricSpace.Closeds

@[expose] public section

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
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration

set_option quotPrecheck false

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "Ttor" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) Base)
local notation "DeformationCenter[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "Hℂ[" Y "]" => ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint (Y).over)) n

/-- The two families of pulled-back connection operators on `H ⊗ T`, with the formal factor
`z⁻¹` removed as in `quantumModuleOfCoefficientOperators`: for a parameter vector
`u = ∑ l, basis l ⊗ u l` and an evaluated product `star` on `T ⊗ H`,
`z∇_{b^k} f = z ∂_k f + (∂_k u) ⋆ f` and `z∇_x f = z D_x f + (κ x + D_x u) ⋆ f`, where
`∂_k` and `D_x` act on coefficients. -/
noncomputable def parameterPullbackOperators
    {H : Type} [AddCommGroup H] [Module ℂ H] {J : Type} [Fintype J]
    (T : AlgCat.{0} ℂ) [TopologicalSpace T] {C : Type} [AddCommMonoid C]
    (d : {k : ℕ // 0 < k} → ℕ) {z a : T} {Q : C → T} {b : {k : ℕ // 0 < k} → T}
    (ops : LaurentConeBulkOperators T C d z a Q b)
    (basis : J → H) (u : J → T)
    (star : (T ⊗[ℂ] H) →+ (T ⊗[ℂ] H) →+ (T ⊗[ℂ] H))
    {Ξ : Type} (κ : Ξ → H) (χ : Ξ → C →+ ℂ) (w : Ξ → ℂ) :
    ({k : ℕ // 0 < k} → H ⊗[ℂ] T → H ⊗[ℂ] T) × (Ξ → H ⊗[ℂ] T → H ⊗[ℂ] T) :=
  let swap : H ⊗[ℂ] T ≃ₗ[ℂ] T ⊗[ℂ] H := TensorProduct.comm ℂ H T
  let starU (x y : H ⊗[ℂ] T) : H ⊗[ℂ] T := swap.symm (star (swap x) (swap y))
  let uVec : H ⊗[ℂ] T := ∑ l, basis l ⊗ₜ[ℂ] u l
  let onCoeff (D : T →ₗ[ℂ] T) : H ⊗[ℂ] T →ₗ[ℂ] H ⊗[ℂ] T := LinearMap.lTensor H D
  let zTimes (D : T →ₗ[ℂ] T) : H ⊗[ℂ] T →ₗ[ℂ] H ⊗[ℂ] T :=
    onCoeff (LinearMap.mulLeft ℂ z ∘ₗ D)
  (fun k f => zTimes (ops.bulkDerivative k) f +
      starU (onCoeff (ops.bulkDerivative k) uVec) f,
    fun x f => zTimes (ops.curveDerivation (χ x) (w x)) f +
      starU (κ x ⊗ₜ[ℂ] (1 : T) + onCoeff (ops.curveDerivation (χ x) (w x)) uVec) f)

section

attribute [local irreducible] blowupCoefficientRings actualZBulkSeriesRing
attribute [local irreducible] Scheme.IdealSheafData.blowUp
attribute [local irreducible] admissibleSubstitution quantumPoincareBasis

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

/-- An admissible degree-two parameter substitution for `Y ∈ {X, X̃, Z}` with actual coefficient
map `Fc`: a pair `(u, ⋆)` consisting of the coordinates `u^l` of the parameter map and the
evaluated quantum product `⋆` on `𝔸 ⊗_ℂ H*(Y; ℂ)`, together with the defining admissibility and
compatibility condition that there exist a parity decomposition of `H*(Y; ℂ)`, a Koszul-signed
`𝔸`-valued pairing extension, a coordinate splitting `h + v` and `u′`, exponentials `exp(v · d)`,
and evaluated structure constants `c_{ijk}` satisfying `admissibleSubstitution` for the actual
cohomology, basis, left dual basis and Poincaré form of `Y`. -/
def ParameterSubstitutionData
    (grading : ℤ × ZMod 2 → Submodule ℂ 𝔸) [GradedRing grading]
    [SupercommutativeAlgebra 𝔸 grading]
    (𝒜 : ZMod 2 → Submodule ℂ 𝔸) [GradedAlgebra 𝒜]
    (F : ℕ → Ideal 𝔸)
    {Y : SmoothProjectiveComplexVariety}
    {E : InvertibleSheaf Y.scheme} {hE : IsAmple Y.scheme E} {L : ℕ}
    {φ : Module.Basis (Fin (L + 1)) ℚ
      (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n)}
    {deg : Fin (L + 1) → ℕ} {hφ : ∀ j, ∃ a, φ j = DirectSum.of _ (deg j) a}
    {hunit : φ 0 = DirectSum.of _ 0
      (Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint Y.over)))}
    {Fc : actualZBulkSeriesRing Y E hE L φ deg hφ hunit →+* 𝔸}
    (hFc : IsLaurentCoefficientMap X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db
      Y E hE L φ deg hφ hunit Fc) : Type :=
  { p : (Fin (L + 1) → 𝔸) × ((𝔸 ⊗[ℂ] Hℂ[Y]) →+ (𝔸 ⊗[ℂ] Hℂ[Y]) →+ (𝔸 ⊗[ℂ] Hℂ[Y])) //
    ∃ (parityPieces : ZMod 2 → Submodule ℂ Hℂ[Y])
      (parityDecomposition : DirectSum.Decomposition parityPieces)
      (pairingExtension : (𝔸 ⊗[ℂ] Hℂ[Y]) →+ (𝔸 ⊗[ℂ] Hℂ[Y]) →+ 𝔸)
      (h : {l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) = 2} → ℂ)
      (v : {l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) = 2} → 𝔸)
      (u' : {l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) ≠ 2} → 𝔸)
      (expV : Multiplicative (effectiveNumericalCurveClasses Y.over.hom) → 𝔸)
      (cEval : Fin (L + 1) → Fin (L + 1) → Fin (L + 1) → 𝔸),
      letI := parityDecomposition
      haveI : FiniteDimensional ℂ Hℂ[Y] := Module.Finite.of_basis (quantumPoincareBasis Y φ).1
      admissibleSubstitution X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db
        Y E hE L φ deg hφ hunit Fc hFc grading 𝒜 parityPieces F
        (quantumPoincareBasis Y φ).1 (quantumPoincareBasis Y φ).2.2
        (quantumPoincareBasis Y φ).2.1
        ⟨LinearEquiv.refl ℂ _, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
        pairingExtension p.1 h v u' expV cEval p.2 }

/-- The coordinates of the parameter used by the admissible pullback operators. -/
@[no_expose] def ParameterSubstitutionData.coordinates
    (grading : ℤ × ZMod 2 → Submodule ℂ 𝔸) [GradedRing grading]
    [SupercommutativeAlgebra 𝔸 grading]
    (𝒜 : ZMod 2 → Submodule ℂ 𝔸) [GradedAlgebra 𝒜]
    (F : ℕ → Ideal 𝔸)
    {Y : SmoothProjectiveComplexVariety}
    {E : InvertibleSheaf Y.scheme} {hE : IsAmple Y.scheme E} {L : ℕ}
    {φ : Module.Basis (Fin (L + 1)) ℚ
      (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n)}
    {deg : Fin (L + 1) → ℕ} {hφ : ∀ j, ∃ a, φ j = DirectSum.of _ (deg j) a}
    {hunit : φ 0 = DirectSum.of _ 0
      (Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint Y.over)))}
    {Fc : actualZBulkSeriesRing Y E hE L φ deg hφ hunit →+* 𝔸}
    (hFc : IsLaurentCoefficientMap X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db
      Y E hE L φ deg hφ hunit Fc)
    (p : ParameterSubstitutionData X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db
      grading 𝒜 F hFc) : Fin (L + 1) → 𝔸 :=
  p.1.1

set_option cleanup.letToHave false in
/-- The pullback of the Laurent quantum D-modules of `Y ∈ {X, X̃, Z}` along admissible
degree-two parameter maps `u_Y(b)`. Each module is `H*(Y) ⊗ A(b)` over the common algebra of
`laurentQuantumModules`, taking the presented topology, coordinates `z, a, Q, b`, and coefficient
operators `LaurentConeBulkOperators` explicitly as arguments. As there, a connection output has
the formal factor `z⁻¹` removed: `z∇_{b^a} = z∂_{b^a} + (∂_{b^a} u_Y)⋆` and
`z∇_{D_ξ} = zD_ξ + (κ_Y(ξ) + D_ξ u_Y)⋆`, where `⋆` is the evaluated product of
`admissibleSubstitution`, `κ_Y` are the actual restriction maps transported along the explicit
`cochainModelComparison`, and the equivariant curve weight is `masterNumericalCharacter`
with kernel vanishing `masterNumericalPairingKernel`. Admissibility asserts only defined substitution in the
actual coefficients, and each of the three components depends only on the admissible
`ParameterSubstitutionData` for its own `Y`. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback"]
noncomputable def admissibleParameterPullback
    (grading : ℤ × ZMod 2 → Submodule ℂ 𝔸) [GradedRing grading]
    [SupercommutativeAlgebra 𝔸 grading]
    (𝒜 : ZMod 2 → Submodule ℂ 𝔸) [GradedAlgebra 𝒜]
    (F : ℕ → Ideal 𝔸)
    (gKir : degenerationGeometry X.over I
      ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (hKir : DegenerationHyperplaneClasses gKir)
    (AX : InvertibleSheaf X.scheme) (hAX : IsAmple X.scheme AX)
    (AXt : InvertibleSheaf (X̃).scheme) (hAXt : IsAmple (X̃).scheme AXt)
    (LX : ℕ) (φX : Module.Basis (Fin (LX + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint X.over)) n)))
    (eX : Fin (LX + 1) → ℕ) (hφX : ∀ i, ∃ a, φX i = DirectSum.of _ (eX i) a)
    (hunitX : φX 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint X.over))))
    (jX : Fin (LX + 1) → {a : ℕ // 0 < a}) (hjX : Function.Injective jX)
    (hdegreeX : ∀ i, db (jX i) = eX i)
    (LXt : ℕ) (φXt : Module.Basis (Fin (LXt + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint (X̃).over)) n)))
    (eXt : Fin (LXt + 1) → ℕ) (hφXt : ∀ i, ∃ a, φXt i = DirectSum.of _ (eXt i) a)
    (hunitXt : φXt 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint (X̃).over))))
    (jXt : Fin (LXt + 1) → {a : ℕ // 0 < a}) (hjXt : Function.Injective jXt)
    (hdegreeXt : ∀ i, db (jXt i) = eXt i)
    (AZ : InvertibleSheaf Z.scheme) (hAZ : IsAmple Z.scheme AZ)
    (LZ : ℕ) (φZ : Module.Basis (Fin (LZ + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Z.over)) n)))
    (eC : Fin (LZ + 1) → ℕ) (hφZ : ∀ i, ∃ a, φZ i = DirectSum.of _ (eC i) a)
    (hunitZ : φZ 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint Z.over))))
    (jZ : Fin (LZ + 1) → {a : ℕ // 0 < a}) (hjZ : Function.Injective jZ)
    (hdZ : ∀ i, db (jZ i) = eC i) :
    let lat := equivariantCurveLattice ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g
    let Ξ : Type :=
      letI : ModObj (Grp.X Ttor) W[X.over,I] := gKir.action
      letI : MulAction (𝟙_ (Over Base) ⟶ Grp.X Ttor) (ComplexPoint W[X.over,I]) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
      letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
        MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
      letI := complexPoint_continuousSMul W[X.over,I]
      borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X.over,I]) 2
    ∀ (τ : TopologicalSpace 𝔸) (z a : 𝔸) (Q : lat.2.1.1 → 𝔸) (b : {k : ℕ // 0 < k} → 𝔸),
      CenterLaurentOperatorsPresented X Z I eZ r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω N hN AZ hAZ LZ φZ eC hφZ hunitZ
        db jZ hjZ hdZ ℓX hℓX ℓXt hℓXt τ z a Q b →
      @LaurentConeBulkOperators 𝔸 _ _ τ lat.2.1.1 _ db z a Q b →
      (∀ k, b k ∈ grading (2 - (db k : ℤ), (db k : ZMod 2))) →
      (ParameterSubstitutionData X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db
          grading 𝒜 F
          (IsLaurentCoefficientMap.ofX AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX hdegreeX
            LXt φXt eXt hφXt hunitXt jXt hjXt hdegreeXt) →
        ({k : ℕ // 0 < k} → Hℂ[X] ⊗[ℂ] 𝔸 → Hℂ[X] ⊗[ℂ] 𝔸) × (Ξ → Hℂ[X] ⊗[ℂ] 𝔸 → Hℂ[X] ⊗[ℂ] 𝔸)) ×
      (ParameterSubstitutionData X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db
          grading 𝒜 F
          (IsLaurentCoefficientMap.ofBlowup AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX hdegreeX
            LXt φXt eXt hφXt hunitXt jXt hjXt hdegreeXt) →
        ({k : ℕ // 0 < k} → Hℂ[X̃] ⊗[ℂ] 𝔸 → Hℂ[X̃] ⊗[ℂ] 𝔸) ×
          (Ξ → Hℂ[X̃] ⊗[ℂ] 𝔸 → Hℂ[X̃] ⊗[ℂ] 𝔸)) ×
      (ParameterSubstitutionData X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db
          grading 𝒜 F
          (IsLaurentCoefficientMap.ofCenter AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ) →
        ({k : ℕ // 0 < k} → Hℂ[Z] ⊗[ℂ] 𝔸 → Hℂ[Z] ⊗[ℂ] 𝔸) × (Ξ → Hℂ[Z] ⊗[ℂ] 𝔸 → Hℂ[Z] ⊗[ℂ] 𝔸)) := by
  intro lat Ξ τ z a Q b _hpres ops _
  letI : ModObj (Grp.X Ttor) W[X.over,I] := gKir.action
  letI : MulAction (𝟙_ (Over Base) ⟶ Grp.X Ttor) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) :=
    complexPoint_continuousSMul W[X.over,I]
  letI : TopologicalSpace 𝔸 := τ
  let κX (ξ : Ξ) : Hℂ[X] := DirectSum.of _ 2
    ((cochainModelComparison ℂ (TopCat.of (ComplexPoint X.over)) 2).inv.hom
      (ConcreteCategory.hom (kirwanMapX gKir 2) ξ))
  let κXt (ξ : Ξ) : Hℂ[X̃] := DirectSum.of _ 2
    ((cochainModelComparison ℂ (TopCat.of (ComplexPoint Bl[X.over,I])) 2).inv.hom
      (ConcreteCategory.hom (kirwanMapXTilde hKir 2) ξ))
  let dZ := TopologicalSpace.dim Z.over.left
  letI : SmoothOfRelativeDimension dZ Z.over.hom :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Z.over.left) Z.over.hom)
  letI : SecondCountableTopology (ComplexPoint Z.over) :=
    AlgebraicGeometry.ComplexPoint.secondCountableTopology (X := Z.over)
  let ρ := complexIntegralClass (TopCat.of (ComplexPoint Z.over)) 2
    (algebraicVectorBundleFirstChernClass Z.over dZ r N)
  let iZ : Z.over ⟶ W[X.over,I] := eZ.hom ≫ gKir.centerComponent
  have hfix (t : ℂˣ) (z : ComplexPoint Z.over) :
      t • Point.map iZ z = Point.map iZ z :=
    (masterFixedInclusion_equivariant gKir (eZ.hom ≫ coprod.inr) (iF := iZ)
      (by simp only [iZ, Category.assoc, coprod.inr_desc]) t z).symm
  let κH := kappaZ Z.over W[X.over,I] iZ hfix ρ r hr
  let κZ (ξ : Ξ) : Hℂ[Z] := DirectSum.of _ 2
    ((cochainModelComparison ℂ (TopCat.of (ComplexPoint Z.over)) 2).inv.hom
      (ConcreteCategory.hom κH ξ))
  let NX := oneCycleGroup X.over.left ⧸
    (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)
  let unpack : (NX × (Fin 3 → ℤ)) →+ MasterCurveCoordinate NX :=
    (MasterCurveCoordinate.finAddEquiv NX).symm.toAddMonoidHom
  let pair (ξ : Ξ) : EquivariantNumericalCurveGroup W[X.over,I] →+ ℂ :=
    masterNumericalCharacter W[X.over,I] ξ
      (masterNumericalPairingKernel X.over I r hr hcodim gKir ξ)
  let weight (ξ : Ξ) : (NX × (Fin 3 → ℤ)) →+ ℂ :=
    (pair ξ).comp
      ((masterCurveCoordinates X.over I r hr hcodim gKir).symm.toAddMonoidHom.comp unpack)
  let s := ramificationIndex (r : ℤ) (by exact_mod_cast hr)
  let χ (ξ : Ξ) : lat.2.1.1 →+ ℂ := (weight ξ).comp lat.2.1.1.subtype
  let w (ξ : Ξ) : ℂ := weight ξ (0, ![0, -1, 1]) / (s : ℂ)
  exact
    (fun sX => parameterPullbackOperators 𝔸 db ops (quantumPoincareBasis X φX).1
        sX.1.1 sX.1.2 κX χ w,
      fun sXt => parameterPullbackOperators 𝔸 db ops (quantumPoincareBasis (X̃) φXt).1
        sXt.1.1 sXt.1.2 κXt χ w,
      fun sZ => parameterPullbackOperators 𝔸 db ops (quantumPoincareBasis Z φZ).1
        sZ.1.1 sZ.1.2 κZ χ w)

end

end HodgeAtoms
