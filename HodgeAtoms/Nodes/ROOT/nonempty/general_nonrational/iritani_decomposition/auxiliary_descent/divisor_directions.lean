module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_normalized_series
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_kirwan_classes
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions.child4_weights
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions.child4_kappa_z
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterDegenerationGeometryStandard
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_degree_two
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda.api.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction.api
import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinates.character_components
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions.child1_lam_weight
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions.child2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions.child4_kappa_z.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions.child4_weights.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions.clauses
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelCohomology.api

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped AlgebraicGeometry MonObj DirectSum TensorProduct BigOperators Classical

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
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "Hℂ[" Y "]" => ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint (Y).over)) n
local notation "HCat" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q

attribute [local irreducible] blowupCoefficientRings actualZBulkSeriesRing
attribute [local irreducible] Scheme.IdealSheafData.blowUp
attribute [local irreducible] admissibleSubstitution quantumPoincareBasis
attribute [local irreducible] oneCycleGroup equivariantCurveLattice laurentQuantumModules
attribute [local irreducible] admissibleParameterPullback ParameterSubstitutionData

variable
    (X Z : SmoothProjectiveComplexVariety)
    (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (eZ : Z.over ≅ Over.mk (I.subschemeι ≫ X.over.hom))
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (gKir : degenerationGeometry X.over I
      ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (hKir : DegenerationHyperplaneClasses gKir)

local notation "X̃" => smoothCenterBlowupVariety X I r hr hcodim

variable
    (ω : AmpleRealDivisorClass DeformationCenter[X.over,I].blowUp)
    (N : FiniteLocallyFreeSheaf.FixedRank Z.scheme r)
    (hN : Nonempty (N.1.obj ≅ SheafOfModules.dual
      (Scheme.Hom.conormal (eZ.hom.left ≫ I.subschemeι)).obj))
    (ℓX : ((oneCycleGroup X.over.left ⧸
      (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)) ×
        (Fin 3 → ℤ)) →+ ℝ)
    (hℓX : ∀ x ∈ (equivariantCurveLattice ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) (masterDegenerationGeometryStandard gKir)).2.1.2.1, x ≠ 0 → 0 < ℓX x)
    (hiX : ℓX ∈ @interior _
      (TopologicalSpace.induced (fun f : _ →+ ℝ => (f : _ → ℝ)) inferInstance)
      {f | ∀ c : (equivariantCurveLattice ℂ X.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) (masterDegenerationGeometryStandard gKir)).2.1.2.1, 0 ≤ f c.val})
    (ℓXt : ((oneCycleGroup X.over.left ⧸
      (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)) ×
        (Fin 3 → ℤ)) →+ ℝ)
    (hℓXt : ∀ x ∈ (equivariantCurveLattice ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) (masterDegenerationGeometryStandard gKir)).2.1.2.2, x ≠ 0 → 0 < ℓXt x)
    (hiXt : ℓXt ∈ @interior _
      (TopologicalSpace.induced (fun f : _ →+ ℝ => (f : _ → ℝ)) inferInstance)
      {f | ∀ c : (equivariantCurveLattice ℂ X.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) (masterDegenerationGeometryStandard gKir)).2.1.2.2, 0 ≤ f c.val})
    (db : {a : ℕ // 0 < a} → ℕ)
    (AX : InvertibleSheaf X.scheme) (hAX : IsAmple X.scheme AX)
    (AXt : InvertibleSheaf (smoothCenterBlowupVariety X I r hr hcodim).scheme)
    (hAXt : IsAmple (smoothCenterBlowupVariety X I r hr hcodim).scheme AXt)
    (LX : ℕ) (φX : Module.Basis (Fin (LX + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint X.over)) n)))
    (eX : Fin (LX + 1) → ℕ) (hφX : ∀ i, ∃ a, φX i = DirectSum.of _ (eX i) a)
    (hunitX : φX 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint X.over))))
    (jX : Fin (LX + 1) → {a : ℕ // 0 < a}) (hjX : StrictMono jX)
    (hdegreeX : ∀ i, db (jX i) = eX i)
    (LXt : ℕ) (φXt : Module.Basis (Fin (LXt + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint (smoothCenterBlowupVariety X I r hr hcodim).over)) n)))
    (eXt : Fin (LXt + 1) → ℕ) (hφXt : ∀ i, ∃ a, φXt i = DirectSum.of _ (eXt i) a)
    (hunitXt : φXt 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint (smoothCenterBlowupVariety X I r hr hcodim).over))))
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

local notation "𝔸" => (blowupCoefficientRings (K := ℂ) ℂ X.over I r hr hcodim
  (standardProjectiveLineScalingAction Base) (masterDegenerationGeometryStandard gKir) ω ℓX hℓX ℓXt hℓXt db).2.2.2.1

set_option cleanup.letToHave false in
/-- Divisor directions in Iritani's proof of Proposition `prop:xy`.
With the scaling action transported from the same degeneration throughout,
`[X]` restricts to `(-λ, 0, 0)` and `[D̂]` is the equivariant Chern class of
the deformation divisor. Their indicated combinations pair as `k` and `l + m`
on `Q^d x^k y^l S^m`, hence kill `𝔮 = y S⁻¹` and its ramified root.

We give the operator identities for every admissible pullback, including the
finite slice. The final clause reads the derivatives of its actual parameters
`τ = t ∘ V` and `ςⱼ = ηⱼ ∘ V` in the same coefficient algebra, with the
normalized series reindexed from `𝔮^(-1/(r-1))` to `a = 𝔮^(-1/𝔰)`.
The equations are independent of the choice of intertwiner `Ψ_H`.
Each operator stores `z∇`, so the product term has coefficient `+1`.

The four steps are the character identities of `divisor_directions_child1`
on the master lattice, the fixed-component calculations of
`divisorDirections_child2`, the bare source operator of
`divisorDirections_child3` and the two pulled-back target formulas of
`divisorDirections_child4` on those same directions. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions"]
theorem divisorDirections
    (grading : ℤ × ZMod 2 → Submodule ℂ 𝔸) [GradedRing grading]
    [SupercommutativeAlgebra 𝔸 grading]
    (𝒜 : ZMod 2 → Submodule ℂ 𝔸) [GradedAlgebra 𝒜]
    (F : ℕ → Ideal 𝔸) :
    let lat := equivariantCurveLattice ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) (masterDegenerationGeometryStandard gKir)
    let W := W[X.over,I]
    let Xt := Bl[X.over,I]
    let C := Z[X.over,I]
    letI : ModObj (Grp.X Ttor) W := gKir.action
    letI : MulAction (𝟙_ (Over Base) ⟶ Grp.X Ttor) (ComplexPoint W) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
    letI : MulAction ℂˣ (ComplexPoint W) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul W
    let Ξ : Type := borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W) 2
    letI : MulAction ℂˣ (ComplexPoint X.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
    letI := trivialTorusAction_continuousSMul (ComplexPoint X.over)
    letI : MulAction ℂˣ (ComplexPoint C) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint C))
    letI := trivialTorusAction_continuousSMul (ComplexPoint C)
    letI : MulAction ℂˣ (ComplexPoint Xt) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Xt))
    letI := trivialTorusAction_continuousSMul (ComplexPoint Xt)
    let Wbl : Over Base := Bl[X.over ⊗ Pline, DeformationCenter[X.over,I]]
    let actBl : ModObj (Grp.X Ttor) Wbl :=
      letI := gKir.action
      letI : IsMonHom (Iso.refl (Grp.X Ttor)).hom := show IsMonHom (𝟙 (Grp.X Ttor)) from inferInstance
      ModObj.ofIso (Iso.refl (Grp.X Ttor)) (masterBlowupIso X.over I)
    letI : ModObj (Grp.X Ttor) Wbl := actBl
    letI : MulAction (𝟙_ (Over Base) ⟶ Grp.X Ttor) (ComplexPoint Wbl) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
    letI : MulAction ℂˣ (ComplexPoint Wbl) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint Wbl) := complexPoint_continuousSMul Wbl
    let core := topologicalLineBundleOnPoints Wbl
      (gKir.deformationCartier.toInvertibleSheaf.dual).obj
      (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible
        (gKir.deformationCartier.toInvertibleSheaf.dual).obj)
    let classDBl : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Wbl) 2 :=
      equivariantFirstChernClass (ComplexPoint Wbl) core.Fiber
        hKir.analyticDivisor.lift hKir.analyticDivisor.lift_one hKir.analyticDivisor.lift_mul
        hKir.analyticDivisor.lift_continuous
    let heqIso : ∀ (t : ℂˣ) (w : ComplexPoint W),
        Point.continuousMap (masterBlowupIso X.over I).hom (t • w) =
          t • Point.continuousMap (masterBlowupIso X.over I).hom w := by
      intro t w
      change (lift (ClosedPointAction.pointsEquiv.symm t) w ≫ gKir.action.smul) ≫
          (masterBlowupIso X.over I).hom =
        lift (ClosedPointAction.pointsEquiv.symm t) (w ≫ (masterBlowupIso X.over I).hom) ≫
          ((𝟙 (Grp.X Ttor) ⊗ₘ (masterBlowupIso X.over I).inv) ≫ gKir.action.smul ≫ (masterBlowupIso X.over I).hom)
      rw [Category.assoc, ← Category.assoc (lift _ (w ≫ _))]
      congr 1
      rw [lift_map, Category.comp_id, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    let classD : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W) 2 :=
      ConcreteCategory.hom
        (borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap (masterBlowupIso X.over I).hom) heqIso 2)
        classDBl
    let lam : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W) 2 :=
      (borelLambda (ComplexPoint W) ℂ) 2
    let ρrest := masterBorelRestriction (R := ℂ) X.over I gKir
    let rX := (AddMonoidHom.fst _ _).comp ρrest.toRingHom.toAddMonoidHom
    let rZ := (AddMonoidHom.fst _ _).comp
      ((AddMonoidHom.snd _ _).comp ρrest.toRingHom.toAddMonoidHom)
    let rXt := (AddMonoidHom.snd _ _).comp
      ((AddMonoidHom.snd _ _).comp ρrest.toRingHom.toAddMonoidHom)
    let NX := oneCycleGroup X.over.left ⧸
      (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)
    let weights := divisorChild4Weights X I r hr hcodim (masterDegenerationGeometryStandard gKir) gKir
    let weight (ξ : Ξ) : (NX × (Fin 3 → ℤ)) →+ ℂ := weights.1 ξ
    let χ := weights.2.1
    let w := weights.2.2
    let κH := divisorChild4KappaZ X Z I eZ r hr gKir N
    ∃ ξX : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W) 2,
      rX (DirectSum.of (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W) k : Type)) 2 ξX) =
        -borelLambda (ComplexPoint X.over) ℂ ∧
      rZ (DirectSum.of (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W) k : Type)) 2 ξX) = 0 ∧
      rXt (DirectSum.of (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W) k : Type)) 2 ξX) = 0 ∧
      (∀ d, weight ξX d = (d.2 0 : ℂ)) ∧
      (∀ d, weight (lam - classD) d = ((d.2 1 + d.2 2 : ℤ) : ℂ)) ∧
      ∀ ξ : Ξ, ξ = ξX ∨ ξ = lam - classD →
        (∀ c : lat.2.1.1, χ ξ c = weight ξ c.val) ∧ w ξ = 0 ∧
        ConcreteCategory.hom (kirwanMapX gKir 2) ξ = 0 ∧
        ConcreteCategory.hom (kirwanMapXTilde hKir 2) ξ = 0 ∧
        ConcreteCategory.hom κH ξ = 0 ∧
        ∀ (τtop : TopologicalSpace 𝔸) (z a : 𝔸) (Q : lat.2.1.1 → 𝔸) (b : {k : ℕ // 0 < k} → 𝔸)
          (hpres : CenterLaurentOperatorsPresented X Z I eZ r hr hcodim
            (standardProjectiveLineScalingAction Base) (masterDegenerationGeometryStandard gKir) ω N hN AZ hAZ LZ φZ eC hφZ hunitZ
            db jZ hjZ.injective hdZ ℓX hℓX ℓXt hℓXt τtop z a Q b)
          (ops : @LaurentConeBulkOperators 𝔸 _ _ τtop lat.2.1.1 _ db z a Q b),
          letI : TopologicalSpace 𝔸 := τtop
          let D := ops.curveDerivation (χ ξ) (w ξ)
          let M := laurentQuantumModules X Z I eZ r hr hcodim (masterDegenerationGeometryStandard gKir) gKir hKir ω
            ℓX hℓX hiX ℓXt hℓXt hiXt db AX hAX AXt hAXt
            LX φX eX hφX hunitX jX hjX hdegreeX LXt φXt eXt hφXt hunitXt jXt hjXt hdegreeXt
            N hN AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ τtop z a Q b ops hpres
          D z = 0 ∧ D a = 0 ∧ (∀ i, D (b i) = 0) ∧
          (∀ c, D (Q c) = weight ξ c.val • Q c) ∧
          (∀ c : lat.2.1.1, c.val.2 = 0 → D (Q c) = 0) ∧
          (∀ f : Hℂ[X̃] ⊗[ℂ] 𝔸,
            M.2.1.2.2.2.1 ξ f = (LinearMap.lTensor Hℂ[X̃] (LinearMap.mulLeft ℂ z ∘ₗ D)) f) ∧
          ∀ (hbgrade : ∀ k, b k ∈ grading (2 - (db k : ℤ), (db k : ZMod 2)))
            (sX : ParameterSubstitutionData X Z I eZ r hr hcodim (masterDegenerationGeometryStandard gKir) ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db
              grading 𝒜 F
              (IsLaurentCoefficientMap.ofX AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
                LXt φXt eXt hφXt hunitXt jXt hjXt.injective hdegreeXt))
            (sZ : Fin (r - 1) → ParameterSubstitutionData X Z I eZ r hr hcodim (masterDegenerationGeometryStandard gKir) ω N hN ℓX hℓX hiX
              ℓXt hℓXt hiXt db grading 𝒜 F
              (IsLaurentCoefficientMap.ofCenter AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ.injective hdZ)),
            let pull := admissibleParameterPullback X Z I eZ r hr hcodim (masterDegenerationGeometryStandard gKir) ω N hN
              ℓX hℓX hiX ℓXt hℓXt hiXt db grading 𝒜 F gKir hKir AX hAX AXt hAXt
              LX φX eX hφX hunitX jX hjX.injective hdegreeX LXt φXt eXt hφXt hunitXt jXt hjXt.injective hdegreeXt
              AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ.injective hdZ τtop z a Q b hpres ops hbgrade
            let uX := ParameterSubstitutionData.coordinates X Z I eZ r hr hcodim (masterDegenerationGeometryStandard gKir) ω N hN
              ℓX hℓX hiX ℓXt hℓXt hiXt db grading 𝒜 F
                (IsLaurentCoefficientMap.ofX AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
                  LXt φXt eXt hφXt hunitXt jXt hjXt.injective hdegreeXt) sX
            let uZ (j : Fin (r - 1)) := ParameterSubstitutionData.coordinates
              X Z I eZ r hr hcodim (masterDegenerationGeometryStandard gKir) ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db grading 𝒜 F
                (IsLaurentCoefficientMap.ofCenter AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ.injective hdZ) (sZ j)
            let starX := ParameterSubstitutionData.evaluatedProduct X Z I eZ r hr hcodim (masterDegenerationGeometryStandard gKir) ω N hN
              ℓX hℓX hiX ℓXt hℓXt hiXt db grading 𝒜 F
                (IsLaurentCoefficientMap.ofX AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
                  LXt φXt eXt hφXt hunitXt jXt hjXt.injective hdegreeXt) sX
            let starZ (j : Fin (r - 1)) := ParameterSubstitutionData.evaluatedProduct
              X Z I eZ r hr hcodim (masterDegenerationGeometryStandard gKir) ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db grading 𝒜 F
                (IsLaurentCoefficientMap.ofCenter AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ.injective hdZ) (sZ j)
            let swapX := TensorProduct.comm ℂ Hℂ[X] 𝔸
            let swapZ := TensorProduct.comm ℂ Hℂ[Z] 𝔸
            let τvec : Hℂ[X] ⊗[ℂ] 𝔸 := ∑ l, (quantumPoincareBasis X φX).1 l ⊗ₜ[ℂ] uX l
            let ςvec (j : Fin (r - 1)) : Hℂ[Z] ⊗[ℂ] 𝔸 :=
              ∑ l, (quantumPoincareBasis Z φZ).1 l ⊗ₜ[ℂ] uZ j l
            (∀ f : Hℂ[X] ⊗[ℂ] 𝔸,
              (pull.1 sX).2 ξ f =
                (LinearMap.lTensor Hℂ[X] (LinearMap.mulLeft ℂ z ∘ₗ D)) f +
                swapX.symm (starX (swapX ((LinearMap.lTensor Hℂ[X] D) τvec)) (swapX f))) ∧
            (∀ j : Fin (r - 1), ∀ f : Hℂ[Z] ⊗[ℂ] 𝔸,
              (pull.2.2 (sZ j)).2 ξ f =
                (LinearMap.lTensor Hℂ[Z] (LinearMap.mulLeft ℂ z ∘ₗ D)) f +
                swapZ.symm (starZ j (swapZ ((LinearMap.lTensor Hℂ[Z] D) (ςvec j))) (swapZ f))) ∧
            let betti (T : TopCat) (n : ℕ) : HCat T n ≃ₗ[ℂ] Singular.Cohomology ℂ T n :=
              ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) n).mapIso
                (bettiHcCochainIso ℂ T)).toLinearEquiv
            let tc := blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim
              (standardProjectiveLineScalingAction Base) (masterDegenerationGeometryStandard gKir) ω db
            let toCompletion := (eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ X.over I r hr hcodim
              (standardProjectiveLineScalingAction Base) (masterDegenerationGeometryStandard gKir) ω ℓX hℓX ℓXt hℓXt db)).toAlgEquiv
            letI : CommRing (blowupLaurent ℂ (r : ℤ)).1 := (blowupLaurent ℂ (r : ℤ)).2.1
            letI : Algebra ℂ (blowupLaurent ℂ (r : ℤ)).1 := (blowupLaurent ℂ (r : ℤ)).2.2.1
            let laurCoeff := (blowupLaurent ℂ (r : ℤ)).2.2.2.2.1.2.2
            letI : IsProjective (W[X.over,I]).hom :=
              (masterBlowupStableMapTarget X I).2.2
            letI : IsProper ((masterBlowupCentre X.over I).blowUpπ ≫
                (X.over ⊗ Pline).hom) := masterBlowup_blowUpπ_comp_hom_isProper X.over I
            ∀ {ιX ιZ : ℕ → Type}
              (bX : ∀ q, Module.Basis (ιX q) ℂ (HCat (TopCat.of (ComplexPoint X.over)) q))
              (bZ : ∀ q, Module.Basis (ιZ q) ℂ (HCat (TopCat.of (ComplexPoint Z[X.over,I])) q))
              (hOneX : ∃ i, bX 0 i = TopCat.singularCohomologyZeroOne (k := ℂ)
                (TopCat.of (ComplexPoint X.over)))
              (hOneZ : ∃ i, bZ 0 i = TopCat.singularCohomologyZeroOne (k := ℂ)
                (TopCat.of (ComplexPoint Z[X.over,I])))
              (nW : ℕ),
            let K := (Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)
            let HW := BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ
            letI : Module (Polynomial ℂ) HW := Module.compHom HW
              (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W[X.over,I]) ℂ)).toRingHom
            ∀ [Fintype K] [LinearOrder K] [Fintype (Σ q, ιX q)] [Fintype (Σ q, ιZ q)]
              (frame : Module.Basis (Fin nW) (Polynomial ℂ) HW)
              (one : Fin nW) (deg : Fin nW → ℕ)
              (hOne : frame one = 1) (hDeg : ∀ i k, k ≠ deg i → (frame i) k = 0)
              (P : MasterFourierParameterSpace X I r hr hcodim gKir
                (fun (v : Fin nW ×ₗ ℕ) => 2 - (deg v.1 : ℤ) - 2 * (v.2 : ℤ)))
              (hP : GeometricFourierUnitFactorization X I r hr hcodim gKir nW frame one deg P)
              (bXt : Module.Basis K ℂ (OrdinaryCohomologyRing (ComplexPoint (X̃).over) ℂ))
              (hXt : ∀ i, bXt i = finiteSliceKirwanClasses X I r hr hcodim gKir hKir bX bZ hOneX hOneZ i)
              (iXt : K ≃ Fin (LXt + 1)),
            let compareXt := DirectSum.congrLinearEquiv (betti (TopCat.of (ComplexPoint (X̃).over)))
            StrictMono iXt →
            (∀ i, compareXt (bXt i) = (quantumPoincareBasis (X̃) φXt).1 (iXt i)) →
            let fourier := finiteSliceNormalizedSeries X I r hr hcodim gKir hKir bX bZ hOneX hOneZ
              nW frame one deg hOne hDeg P hP bXt ω
            let parity : K → ZMod 2 := Sum.elim (fun i => i.1) (fun i => i.1)
            let native := (equivariantCurveLattice ℂ X.over I r hr hcodim _ gKir).2.1.1
            let energy := masterEffectiveEnergy X.over I r hr hcodim gKir
              (masterOrdinaryCurveCoord_surjective X.over I r hr hcodim _ gKir) ω
            let R := TauCeti.NovikovSeries
              (TauCeti.SuperMvPowerSeries parity (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))) native energy
            ∀ (V : K → R) (τ : (Σ q, ιX q) → R) (ς : Fin (r - 1) → (Σ q, ιZ q) → R)
              (curveIndex : tc.1 ≃ native),
            (∀ c, (curveIndex c).val = c.val) →
            let gen (i : K) : R := TauCeti.NovikovSeries.single 0
              (TauCeti.SuperMvPowerSeries.X parity (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) i)
            (∀ i, ((V i).coeff 0).coeff 0 = 0) →
            (∀ i, NovikovSuperSubstitution parity energy V (fourier.1 i) (gen i) ∧
              NovikovSuperSubstitution parity energy fourier.1 (V i) (gen i)) →
            (∀ i, NovikovSuperSubstitution parity energy V (fourier.2.1 i) (τ i)) →
            (∀ j i, NovikovSuperSubstitution parity energy V (fourier.2.2 j i) (ς j i)) →
            let bulkIndex (i : K) := jXt (iXt i)
            let exponent
                (mb : ({k : {a : ℕ // 0 < a} // Even (db k)} →₀ ℕ) ×
                  Finset {k : {a : ℕ // 0 < a} // Odd (db k)})
                (k : {a : ℕ // 0 < a}) : ℕ :=
              if h : Even (db k) then mb.1 ⟨k, h⟩
              else if h' : Odd (db k) then if ⟨k, h'⟩ ∈ mb.2 then 1 else 0 else 0
            let mbInSlice mb := ∀ k, exponent mb k ≠ 0 → k ∈ Set.range bulkIndex
            let coordExponent mb : K →₀ ℕ :=
              Finsupp.onFinset Finset.univ (fun i => exponent mb (bulkIndex i)) (by simp)
            let ramification : ℤ := if Even (r : ℤ) then 1 else 2
            let nativeCoeff (f : R) (c : tc.1) mb (zDegree : ℕ) (aDegree : ℤ) : ℂ :=
              if mbInSlice mb ∧ zDegree = 0 ∧ ramification ∣ aDegree then
                (((f.coeff (curveIndex c)).coeff (coordExponent mb)).coeff (aDegree / ramification))
              else 0
            let sliceCoeff (f : 𝔸) (c : tc.1) mb (zDegree : ℕ) (aDegree : ℤ) : ℂ :=
              laurCoeff zDegree aDegree (coneBulkCoefficient tc.2.2.2 c mb (toCompletion f))
            let targetX (i : Σ q, ιX q) : Hℂ[X] :=
              DirectSum.of _ i.1 (betti (TopCat.of (ComplexPoint X.over)) i.1 (bX i.1 i.2))
            let targetZ (i : Σ q, ιZ q) : Hℂ[Z] :=
              DirectSum.of _ i.1 ((Singular.cohomologyMap ℂ i.1
                (TopCat.ofHom (Point.continuousMap eZ.hom)))
                (betti (TopCat.of (ComplexPoint Z[X.over,I])) i.1 (bZ i.1 i.2)))
            (∀ c mb m k,
              (∑ l, sliceCoeff (uX l) c mb m k • (quantumPoincareBasis X φX).1 l) =
                ∑ i, nativeCoeff (τ i) c mb m k • targetX i) →
            (∀ j c mb m k,
              (∑ l, sliceCoeff (uZ j l) c mb m k • (quantumPoincareBasis Z φZ).1 l) =
                ∑ i, nativeCoeff (ς j i) c mb m k • targetZ i) →
            (∀ c mb m k,
              (∑ l, sliceCoeff (D (uX l)) c mb m k • (quantumPoincareBasis X φX).1 l) =
                ∑ i, (weight ξ c.val * nativeCoeff (τ i) c mb m k) • targetX i) ∧
            (∀ j c mb m k,
              (∑ l, sliceCoeff (D (uZ j l)) c mb m k • (quantumPoincareBasis Z φZ).1 l) =
                ∑ i, (weight ξ c.val * nativeCoeff (ς j i) c mb m k) • targetZ i) := by
  intro lat W Xt C Ξ Wbl actBl core classDBl heqIso classD lam ρrest rX rZ rXt NX
    weights weight χ w κH
  letI : ModObj (Grp.X Ttor) W[X.over,I] := gKir.action
  letI : MulAction (𝟙_ (Over Base) ⟶ Grp.X Ttor) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) :=
    complexPoint_continuousSMul W[X.over,I]
  letI : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint X.over)
  letI : MulAction ℂˣ (ComplexPoint Z[X.over,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X.over,I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Z[X.over,I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Z[X.over,I])
  letI : MulAction ℂˣ (ComplexPoint Bl[X.over,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X.over,I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Bl[X.over,I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Bl[X.over,I])
  letI : ModObj (Grp.X Ttor) Bl[X.over ⊗ Pline, DeformationCenter[X.over,I]] := actBl
  letI : MulAction (𝟙_ (Over Base) ⟶ Grp.X Ttor)
      (ComplexPoint Bl[X.over ⊗ Pline, DeformationCenter[X.over,I]]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
  letI : MulAction ℂˣ (ComplexPoint Bl[X.over ⊗ Pline, DeformationCenter[X.over,I]]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint Bl[X.over ⊗ Pline, DeformationCenter[X.over,I]]) :=
    complexPoint_continuousSMul Bl[X.over ⊗ Pline, DeformationCenter[X.over,I]]
  haveI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
  haveI : Smooth X.over.hom := X.smooth
  haveI : IsProjective X.over.hom := X.projective
  apply Classical.byContradiction
  intro hgoal
  obtain ⟨ξX, hrX, hrZ, hrXt, hκXξ, hκXtξ, -, hκXD, hκXtD, -⟩ :=
    divisorDirections_child2 X.over I r hr hcodim gKir hKir 0
  have hinf := masterFixedInclusion_equivariant gKir (coprod.inl ≫ coprod.inl)
    (iF := gKir.infinityComponent) (by simp)
  have hcen : ∀ (t : ℂˣ) (z : ComplexPoint Z[X.over,I]),
      Point.continuousMap gKir.centerComponent (t • z) =
        t • Point.continuousMap gKir.centerComponent z := fun t z =>
    masterFixedInclusion_equivariant gKir coprod.inr
      (iF := gKir.centerComponent) (by simp) t z
  have hspe := masterFixedInclusion_equivariant gKir (coprod.inr ≫ coprod.inl)
    (iF := gKir.special) (by simp)
  have hρ := masterBorelRestriction_apply (R := ℂ) X.over I gKir
    (DirectSum.of (fun k => (borelCohomology (ModuleCat.of ℂ ℂ)
      (ComplexPoint W[X.over, I]) k : Type)) 2 ξX)
  have hX' : (borelRestriction (ModuleCat.of ℂ ℂ)
      (Point.continuousMap gKir.infinityComponent) hinf 2).hom ξX =
      (-1 : ℂ) • borelLambda (ComplexPoint X.over) ℂ 2 := by
    refine DirectSum.of_injective
      (β := fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint X.over) k : Type)) 2 ?_
    refine (borelCohomologyRingPullback_apply_of (R := ℂ) _ hinf 2 ξX).symm.trans
      ((congrArg Prod.fst hρ).symm.trans (hrX.trans ?_))
    rw [neg_one_smul, map_neg, of_borelLambda_two]
  have hZ'0 : DirectSum.of (fun k => (borelCohomology (ModuleCat.of ℂ ℂ)
        (ComplexPoint Z[X.over, I]) k : Type)) 2
        ((borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap gKir.centerComponent)
          hcen 2).hom ξX) = 0 :=
    (borelCohomologyRingPullback_apply_of (R := ℂ) _ hcen 2 ξX).symm.trans
      ((congrArg (fun q => q.2.1) hρ).symm.trans hrZ)
  have hZ'restr : (borelRestriction (ModuleCat.of ℂ ℂ)
      (Point.continuousMap gKir.centerComponent) hcen 2).hom ξX = 0 := by
    refine DirectSum.of_injective
      (β := fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ)
        (ComplexPoint Z[X.over, I]) k : Type)) 2 ?_
    rw [hZ'0]
    exact (map_zero (DirectSum.of _ 2)).symm
  have hXt'0 : DirectSum.of (fun k => (borelCohomology (ModuleCat.of ℂ ℂ)
        (ComplexPoint Bl[X.over, I]) k : Type)) 2
        ((borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap gKir.special)
          hspe 2).hom ξX) = 0 :=
    (borelCohomologyRingPullback_apply_of (R := ℂ) _ hspe 2 ξX).symm.trans
      ((congrArg (fun q => q.2.2) hρ).symm.trans hrXt)
  have hlam_pull : (borelRestriction (ModuleCat.of ℂ ℂ)
        (Point.continuousMap gKir.centerComponent) hcen 2).hom lam =
      DirectSum.component ℂ ℕ
        (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Z[X.over,I]) k : Type)) 2
        (borelLambda (ComplexPoint Z[X.over,I]) ℂ) := by
    exact (borelRestriction_borelLambda_two (Point.continuousMap gKir.centerComponent) hcen).trans rfl
  have hceneq : ∀ (t : ℂˣ) (z : ComplexPoint Z[X.over,I]),
      Point.continuousMap (gKir.centerComponent ≫ (masterBlowupIso X.over I).hom) (t • z) =
        t • Point.continuousMap (gKir.centerComponent ≫ (masterBlowupIso X.over I).hom) z := by
    intro t z
    have e1 : Point.continuousMap (gKir.centerComponent ≫ (masterBlowupIso X.over I).hom) (t • z) =
        Point.continuousMap (masterBlowupIso X.over I).hom
          (Point.continuousMap gKir.centerComponent (t • z)) :=
      AlgebraicGeometry.Point.map_comp_apply _ _ _
    have e2 : Point.continuousMap (gKir.centerComponent ≫ (masterBlowupIso X.over I).hom) z =
        Point.continuousMap (masterBlowupIso X.over I).hom
          (Point.continuousMap gKir.centerComponent z) :=
      AlgebraicGeometry.Point.map_comp_apply _ _ _
    rw [e1, e2, hcen, heqIso]
  obtain ⟨-, -, hHRZ⟩ := divisorRestrictionClassD_special_center X.over I r hr gKir hKir 0
  have hrestrD : (borelRestriction (ModuleCat.of ℂ ℂ)
        (Point.continuousMap gKir.centerComponent) hcen 2).hom classD =
      DirectSum.component ℂ ℕ
        (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Z[X.over,I]) k : Type)) 2
        (borelLambda (ComplexPoint Z[X.over,I]) ℂ) := by
    have hcomp : (borelRestriction (ModuleCat.of ℂ ℂ)
          (Point.continuousMap (gKir.centerComponent ≫ (masterBlowupIso X.over I).hom))
          hceneq 2).hom classDBl =
        DirectSum.component ℂ ℕ
          (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Z[X.over,I]) k : Type)) 2
          (borelLambda (ComplexPoint Z[X.over,I]) ℂ) := hHRZ
    have hmap : Point.continuousMap (gKir.centerComponent ≫ (masterBlowupIso X.over I).hom) =
        (Point.continuousMap (masterBlowupIso X.over I).hom).comp
          (Point.continuousMap gKir.centerComponent) :=
      ContinuousMap.ext fun y => AlgebraicGeometry.Point.map_comp_apply _ _ _
    have key : ∀ (f : C(ComplexPoint Z[X.over,I],
          ComplexPoint Bl[X.over ⊗ Pline, DeformationCenter[X.over,I]]))
        (hf : ∀ (t : ℂˣ) z, f (t • z) = t • f z),
        f = Point.continuousMap (gKir.centerComponent ≫ (masterBlowupIso X.over I).hom) →
        (borelRestriction (ModuleCat.of ℂ ℂ) f hf 2).hom classDBl =
          DirectSum.component ℂ ℕ
            (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Z[X.over,I]) k : Type)) 2
            (borelLambda (ComplexPoint Z[X.over,I]) ℂ) := by
      intro f hf h
      subst h
      exact hcomp
    have h3 := key ((Point.continuousMap (masterBlowupIso X.over I).hom).comp
        (Point.continuousMap gKir.centerComponent))
      (fun t y => (congrArg (Point.continuousMap (masterBlowupIso X.over I).hom) (hcen t y)).trans
        (heqIso t _)) hmap.symm
    rw [borelRestriction_comp (ModuleCat.of ℂ ℂ)
      (Point.continuousMap (masterBlowupIso X.over I).hom) heqIso
      (Point.continuousMap gKir.centerComponent) hcen 2] at h3
    exact h3
  have hrestrLamD : (borelRestriction (ModuleCat.of ℂ ℂ)
      (Point.continuousMap gKir.centerComponent) hcen 2).hom (lam - classD) = 0 := by
    rw [map_sub, hlam_pull, hrestrD, sub_self]
  have hfst := fun ξ => divisorChild4Weights_fst X I r hr hcodim
    (masterDegenerationGeometryStandard gKir) gKir ξ
  have hweightξX : ∀ d, weight ξX d = ((d.2 0 : ℤ) : ℂ) := by
    intro d
    show (divisorChild4Weights X I r hr hcodim
      (masterDegenerationGeometryStandard gKir) gKir).1 ξX d = _
    rw [hfst ξX]
    refine (masterNumericalCharacter_components X.over I r hr hcodim gKir hinf hcen hspe
      ξX (-1) 0 0 0 0 hX' (hZ'0.trans ?_) (hXt'0.trans ?_) d).trans ?_
    · rw [map_zero, map_zero, zero_smul, add_zero]
    · rw [map_zero, map_zero, zero_smul, add_zero]
    · ring
  have hweightLam : ∀ d, weight (lam - classD) d = (((d.2 1 + d.2 2 : ℤ)) : ℂ) := by
    intro d
    show (divisorChild4Weights X I r hr hcodim
      (masterDegenerationGeometryStandard gKir) gKir).1 (lam - classD) d = _
    rw [hfst (lam - classD)]
    exact HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions.divisorDirections_child1_lam_weight
      (X := X) (I := I) (r := r) (hr := hr) (hcodim := hcodim) (gKir := gKir) (hKir := hKir) d
  have hchiw := fun ξ => divisorChild4Weights_chi_w X I r hr hcodim
    (masterDegenerationGeometryStandard gKir) gKir ξ
  have hχdef : ∀ (ξ : Ξ) (c : lat.2.1.1), χ ξ c = weight ξ c.val := by
    intro ξ c
    show ((divisorChild4Weights X I r hr hcodim
      (masterDegenerationGeometryStandard gKir) gKir).2.1 ξ) c = _
    rw [(hchiw ξ).1, ← hfst ξ]
    rfl
  have hwξX : w ξX = 0 := by
    show ((divisorChild4Weights X I r hr hcodim
      (masterDegenerationGeometryStandard gKir) gKir).2.2 ξX) = 0
    rw [(hchiw ξX).2, ← hfst ξX]
    have h0 : weight ξX (0, ![0, -1, 1]) = 0 := by
      simpa using hweightξX (0, ![0, -1, 1])
    exact div_eq_zero_iff.mpr (Or.inl h0)
  have hwLam : w (lam - classD) = 0 := by
    show ((divisorChild4Weights X I r hr hcodim
      (masterDegenerationGeometryStandard gKir) gKir).2.2 (lam - classD)) = 0
    rw [(hchiw (lam - classD)).2, ← hfst (lam - classD)]
    have h0 : weight (lam - classD) (0, ![0, -1, 1]) = 0 := by
      simpa using hweightLam (0, ![0, -1, 1])
    exact div_eq_zero_iff.mpr (Or.inl h0)
  have hκHξX : ConcreteCategory.hom κH ξX = 0 :=
    divisorChild4KappaZ_hom_eq_zero_of_centerRestriction_eq_zero X Z I eZ r hr gKir N
      hcen ξX hZ'restr
  have hκHLam : ConcreteCategory.hom κH (lam - classD) = 0 :=
    divisorChild4KappaZ_hom_eq_zero_of_centerRestriction_eq_zero X Z I eZ r hr gKir N
      hcen (lam - classD) hrestrLamD
  refine hgoal ⟨ξX, hrX, hrZ, hrXt, hweightξX, hweightLam, ?_⟩
  intro ξ hξcase
  have hkill : ∀ c : lat.2.1.1, c.val.2 = 0 → weight ξ c.val = 0 := by
    intro c hc
    rcases hξcase with h | h <;> subst ξ
    · rw [hweightξX, hc]
      simp
    · rw [hweightLam, hc]
      simp
  have hwξ : w ξ = 0 := by
    rcases hξcase with h | h <;> subst ξ
    · exact hwξX
    · exact hwLam
  have hκXξ' : ConcreteCategory.hom (kirwanMapX gKir 2) ξ = 0 := by
    rcases hξcase with h | h <;> subst ξ
    · exact hκXξ
    · exact hκXD
  have hκXtξ' : ConcreteCategory.hom (kirwanMapXTilde hKir 2) ξ = 0 := by
    rcases hξcase with h | h <;> subst ξ
    · exact hκXtξ
    · exact hκXtD
  have hκHξ' : ConcreteCategory.hom κH ξ = 0 := by
    rcases hξcase with h | h <;> subst ξ
    · exact hκHξX
    · exact hκHLam
  refine ⟨fun c => hχdef ξ c, hwξ, hκXξ', hκXtξ', hκHξ', ?_⟩
  with_reducible
    exact divisorDirections_clauses
            (X := X) (Z := Z) (I := I) (eZ := eZ) (r := r) (hr := hr) (hcodim := hcodim) (gKir := gKir)
            (hKir := hKir) (ω := ω) (N := N) (hN := hN) (ℓX := ℓX) (hℓX := hℓX) (hiX := hiX) (ℓXt := ℓXt)
            (hℓXt := hℓXt) (hiXt := hiXt) (db := db) (AX := AX) (hAX := hAX) (AXt := AXt) (hAXt := hAXt)
            (LX := LX) (φX := φX) (eX := eX) (hφX := hφX) (hunitX := hunitX) (jX := jX) (hjX := hjX)
            (hdegreeX := hdegreeX) (LXt := LXt) (φXt := φXt) (eXt := eXt) (hφXt := hφXt)
            (hunitXt := hunitXt) (jXt := jXt) (hjXt := hjXt) (hdegreeXt := hdegreeXt) (AZ := AZ)
            (hAZ := hAZ) (LZ := LZ) (φZ := φZ) (eC := eC) (hφZ := hφZ) (hunitZ := hunitZ) (jZ := jZ)
            (hjZ := hjZ) (hdZ := hdZ)
            grading 𝒜 F ξ hwξ (hχdef ξ) hkill hκXξ' hκXtξ' hκHξ'

end HodgeAtoms
