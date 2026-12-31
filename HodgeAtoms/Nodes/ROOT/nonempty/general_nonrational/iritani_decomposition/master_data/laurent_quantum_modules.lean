module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.laurent_coefficient_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde
public import Hironaka.Resolution.Algebraic.Hir64.SingleCenterTools
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.kirwanMapX
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations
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

set_option quotPrecheck false

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "Ttor" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) Base)
local notation "DeformationCenter[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I

attribute [local irreducible] blowupCoefficientRings actualZBulkSeriesRing in
attribute [local irreducible] Scheme.IdealSheafData.blowUp equivariantCurveLattice in
set_option cleanup.letToHave false in
/-- The formal Laurent quantum D-modules `QDM(Y)^La` for `Y ∈ {X, X̃, Z}` over the common
completed coefficient algebra `A(u_Y)` from `blowupCoefficientRings` with `K = R = ℂ`:
the underlying module of each is `H*(Y) ⊗[ℂ] A`. For `X` and `X̃` the coefficient map is
`(R_Y(b) → A(b)) ∘ η_Y` from `coefficientExtensions`, and the actual quantum structure
constants, Euler vector, grading matrix and pairing kernel are pushed forward along it;
the divisor connection uses the curve derivation on `A` including the Laurent variable
(weight `⟨ξ, y⁻¹S⟩/𝔰`) with `κ_X` and `κ_X̃`, and the pairing uses `z ↦ -z` on `A`.
For `Z` it is the center Laurent module by its degree-preserving map. All three share
one `A` from the same `blowupCoefficientRings` data, and one supplied topology, coordinates
`z`, `a`, `Q`, `b` and operators on `A`. By `CenterLaurentOperatorsPresented` these are the
coordinates of the completion for the ample curve energy, the completion that `R_X` and `R_X̃`
embed into. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules"]
noncomputable def laurentQuantumModules
    (X Z : SmoothProjectiveComplexVariety)
    (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (eZ : Z.over ≅ Over.mk (I.subschemeι ≫ X.over.hom))
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I)
    (gKir : degenerationGeometry X.over I ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (hKir : DegenerationHyperplaneClasses gKir)
    (ω : AmpleRealDivisorClass DeformationCenter[X.over,I].blowUp) :
  let Xt := smoothCenterBlowupVariety X I r hr hcodim
  let lat := equivariantCurveLattice ℂ X.over I r hr hcodim (standardProjectiveLineScalingAction Base) g
  let NX := oneCycleGroup X.over.left ⧸
    (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)
  let Λ := NX × (Fin 3 → ℤ)
  let CX : AddSubmonoid Λ := lat.2.1.2.1
  let CXt : AddSubmonoid Λ := lat.2.1.2.2
  let inInteriorDual (C : AddSubmonoid Λ) (ℓ : Λ →+ ℝ) : Prop :=
    ℓ ∈ @interior (Λ →+ ℝ)
      (TopologicalSpace.induced (fun f : Λ →+ ℝ => (f : Λ → ℝ)) inferInstance)
      {f | ∀ c : C, 0 ≤ f c.val}
  let Ξ : Type :=
    letI : ModObj (Grp.X Ttor) W[X.over,I] := gKir.action
    letI : MulAction (𝟙_ (Over Base) ⟶ Grp.X Ttor) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul W[X.over,I]
    borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X.over,I]) 2
  ∀ (ℓX : Λ →+ ℝ) (hℓX : ∀ x ∈ CX, x ≠ 0 → 0 < ℓX x) (hiX : inInteriorDual CX ℓX)
      (ℓXt : Λ →+ ℝ) (hℓXt : ∀ x ∈ CXt, x ≠ 0 → 0 < ℓXt x) (hiXt : inInteriorDual CXt ℓXt)
      (d : {a : ℕ // 0 < a} → ℕ)
      (AX : InvertibleSheaf X.scheme) (hAX : IsAmple X.scheme AX)
      (AXt : InvertibleSheaf Xt.scheme) (hAXt : IsAmple Xt.scheme AXt)
      (LX : ℕ) (φX : Module.Basis (Fin (LX + 1)) ℚ (DirectSum ℕ (fun n =>
        Singular.Cohomology ℚ (TopCat.of (ComplexPoint X.over)) n)))
      (eX : Fin (LX + 1) → ℕ) (hφX : ∀ i, ∃ a, φX i = DirectSum.of _ (eX i) a)
      (hunitX : φX 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
        (TopCat.of (ComplexPoint X.over))))
      (jX : Fin (LX + 1) → {a : ℕ // 0 < a}) (hjX : StrictMono jX)
      (hdegreeX : ∀ i, d (jX i) = eX i)
      (LXt : ℕ) (φXt : Module.Basis (Fin (LXt + 1)) ℚ (DirectSum ℕ (fun n =>
        Singular.Cohomology ℚ (TopCat.of (ComplexPoint Xt.over)) n)))
      (eXt : Fin (LXt + 1) → ℕ) (hφXt : ∀ i, ∃ a, φXt i = DirectSum.of _ (eXt i) a)
      (hunitXt : φXt 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
        (TopCat.of (ComplexPoint Xt.over))))
      (jXt : Fin (LXt + 1) → {a : ℕ // 0 < a}) (hjXt : StrictMono jXt)
      (hdegreeXt : ∀ i, d (jXt i) = eXt i)
      (N : FiniteLocallyFreeSheaf.FixedRank Z.scheme r)
      (hN : Nonempty (N.1.obj ≅ SheafOfModules.dual
        (Scheme.Hom.conormal (eZ.hom.left ≫ I.subschemeι)).obj))
      (AZ : InvertibleSheaf Z.scheme) (hAZ : IsAmple Z.scheme AZ)
      (L : ℕ) (φ : Module.Basis (Fin (L + 1)) ℚ (DirectSum ℕ (fun n =>
        Singular.Cohomology ℚ (TopCat.of (ComplexPoint Z.over)) n)))
      (e : Fin (L + 1) → ℕ) (hφ : ∀ i, ∃ a, φ i = DirectSum.of _ (e i) a)
      (hunit : φ 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
        (TopCat.of (ComplexPoint Z.over))))
      (j : Fin (L + 1) → {a : ℕ // 0 < a}) (hj : StrictMono j)
      (hd : ∀ i, d (j i) = e i),
    let A : AlgCat.{0} ℂ := (blowupCoefficientRings (K := ℂ) ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt d).2.2.2.1
    let HX : Type := ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint X.over)) n
    let UX : Type := HX ⊗[ℂ] A
    let HXt : Type := ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Xt.over)) n
    let UXt : Type := HXt ⊗[ℂ] A
    let HZ : Type := ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Z.over)) n
    let UZ : Type := HZ ⊗[ℂ] A
    ∀ (τ : TopologicalSpace A) (z a : A)
      (Q : ↥(equivariantCurveLattice (K := ℂ) ℂ X.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g).2.1.1 → A)
      (b : {k : ℕ // 0 < k} → A)
      (ops : @LaurentConeBulkOperators A _ _ τ
        ↥(equivariantCurveLattice (K := ℂ) ℂ X.over I r hr hcodim
          (standardProjectiveLineScalingAction Base) g).2.1.1 _ d z a Q b)
      (hpresentation : CenterLaurentOperatorsPresented X Z I eZ r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω N hN AZ hAZ L φ e hφ hunit
        d j hj.injective hd ℓX hℓX ℓXt hℓXt τ z a Q b),
    ((UX →ₗ[ℂ] UX →ₗ[ℂ] UX) × (Fin (LX + 1) → UX → UX) × (UX → UX) × (Ξ → UX → UX) ×
      (UX →ₗ[ℂ] UX →ₗ[ℂ] A)) ×
    ((UXt →ₗ[ℂ] UXt →ₗ[ℂ] UXt) × (Fin (LXt + 1) → UXt → UXt) × (UXt → UXt) ×
      (Ξ → UXt → UXt) × (UXt →ₗ[ℂ] UXt →ₗ[ℂ] A)) ×
    ((UZ →ₗ[ℂ] UZ →ₗ[ℂ] UZ) × (Fin (L + 1) → UZ → UZ) × (UZ → UZ) ×
      (Ξ → UZ → UZ) × (UZ →ₗ[ℂ] UZ →ₗ[ℂ] A)) := by
  intro Xt lat NX Λ CX CXt inInteriorDual Ξ
  intro ℓX hℓX hiX ℓXt hℓXt hiXt d AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX hdegreeX
    LXt φXt eXt hφXt hunitXt jXt hjXt hdegreeXt N hN AZ hAZ
    L φ e hφ hunit j hj hd
  intro A HX UX HXt UXt HZ UZ τ z a Q b ops hpresentation
  letI : ModObj (Grp.X Ttor) W[X.over,I] := gKir.action
  letI : MulAction (𝟙_ (Over Base) ⟶ Grp.X Ttor) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) :=
    complexPoint_continuousSMul W[X.over,I]
  let bcr := blowupCoefficientRings (K := ℂ) ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt d
  have hA : A = bcr.2.2.2.1 := rfl
  letI : TopologicalSpace A := τ
  let eta := coefficientExtensions X I r hr hcodim g ω ℓX hℓX hiX ℓXt hℓXt hiXt d
    AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
    LXt φXt eXt hφXt hunitXt jXt hjXt.injective hdegreeXt
  let FX : actualZBulkSeriesRing X AX hAX LX φX eX hφX hunitX →+* A :=
    (((bcr.2.2.2.2.2.2.1).1.hom).toRingHom).comp eta.1
  let FXt := (((bcr.2.2.2.2.2.2.2.1).1.hom).toRingHom).comp eta.2
  let compare (T : TopCat) : T.singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2
      ≃ₗ[ℂ] Singular.Cohomology ℂ T 2 :=
    (cochainModelComparison ℂ T 2).symm.toLinearEquiv
  let κX (ξ : Ξ) : Singular.Cohomology ℂ (TopCat.of (ComplexPoint X.over)) 2 :=
    compare (TopCat.of (ComplexPoint X.over)) (ConcreteCategory.hom (kirwanMapX gKir 2) ξ)
  let κXt (ξ : Ξ) : Singular.Cohomology ℂ (TopCat.of (ComplexPoint Xt.over)) 2 :=
    compare (TopCat.of (ComplexPoint Bl[X.over,I]))
      (ConcreteCategory.hom (kirwanMapXTilde hKir 2) ξ)
  let pair (ξ : Ξ) := masterNumericalCharacter W[X.over,I] ξ
    (masterNumericalPairingKernel X.over I r hr hcodim gKir ξ)
  let coordinates := masterCurveCoordinates X.over I r hr hcodim gKir
  let unpack : Λ →+ MasterCurveCoordinate NX :=
    (MasterCurveCoordinate.finAddEquiv NX).symm.toAddMonoidHom
  let weight (ξ : Ξ) : Λ →+ ℂ := (pair ξ).comp (coordinates.symm.toAddMonoidHom.comp unpack)
  let s := ramificationIndex (r : ℤ) (by exact_mod_cast hr)
  let χ (ξ : Ξ) : lat.2.1.1 →+ ℂ := (weight ξ).comp lat.2.1.1.subtype
  let w (ξ : Ξ) : ℂ := weight ξ (0, ![0, -1, 1]) / (s : ℂ)
  let modX := quantumModuleOfCoefficientOperators X AX hAX LX φX eX hφX hunitX
    A FX d jX ops κX χ w
  let modXt := quantumModuleOfCoefficientOperators _ AXt hAXt LXt φXt eXt hφXt hunitXt
    A FXt d jXt ops κXt χ w
  let modZ := centerLaurentQuantumModule X Z I eZ r hr hcodim
    (standardProjectiveLineScalingAction Base) g gKir ω N hN AZ hAZ L φ e hφ hunit
    d j hj hd ℓX hℓX ℓXt hℓXt τ z a Q b ops hpresentation
  refine ⟨?_, ?_, ?_⟩
  · exact modX
  · exact modXt
  · exact modZ

end HodgeAtoms
