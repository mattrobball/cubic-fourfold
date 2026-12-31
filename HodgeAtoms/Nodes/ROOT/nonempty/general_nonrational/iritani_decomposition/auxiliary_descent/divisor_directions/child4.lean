module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions.child4_weights
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions.child4_kappa_z
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.api
import HodgeAtoms.Blueprint.Attr

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry MonObj DirectSum TensorProduct BigOperators Classical

namespace HodgeAtoms

open BlowupCoefficientRings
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

attribute [local irreducible] blowupCoefficientRings actualZBulkSeriesRing
attribute [local irreducible] Scheme.IdealSheafData.blowUp
attribute [local irreducible] admissibleSubstitution quantumPoincareBasis
attribute [local irreducible] admissibleParameterPullback ParameterSubstitutionData

variable
    (X Z : SmoothProjectiveComplexVariety)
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
    (gKir : degenerationGeometry X.over I
      ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (hKir : DegenerationHyperplaneClasses gKir)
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
  (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db).2.2.2.1

set_option cleanup.letToHave false in
/-- Pulled-back divisor-direction formulas for every admissible degree-two parameter
substitution `sX` for `X` and `sZ : Fin (r - 1) → ParameterSubstitutionData ...` for `Z`
(covering every branch `0 ≤ j ≤ r - 2`, including `r = 2`), under the actual admissible
pullback `admissibleParameterPullback` of the Laurent quantum modules to `𝔸`. For every
divisor class `ξ ∈ H_T²(W; ℂ)` killed by both the actual degree-two Kirwan map
`kirwanMapX gKir 2` and the actual degree-two center Kirwan map `divisorChild4KappaZ`
(`kappaZ`, i.e. `(i_Z^* ξ)|_{λ = ρ/(r - 1)}` with `ρ = c₁(N)` along `i_Z : Z → W`), the stored divisor-direction operator
(representing `z · ∇` with the formal factor `z⁻¹` removed) on `H*(X; ℂ) ⊗_ℂ 𝔸` and on
each `Z`-branch `H*(Z; ℂ) ⊗_ℂ 𝔸` equals `z` times the curve derivation
`ops.curveDerivation (χ ξ) (w ξ)` (with the actual weights `χ, w` of
`divisorChild4Weights`) plus the evaluated quantum product applied to that derivation of
the parameter vector. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions.child4"]
theorem divisorDirections_child4
    (grading : ℤ × ZMod 2 → Submodule ℂ 𝔸) [GradedRing grading]
    [SupercommutativeAlgebra 𝔸 grading]
    (𝒜 : ZMod 2 → Submodule ℂ 𝔸) [GradedAlgebra 𝒜]
    (F : ℕ → Ideal 𝔸) :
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
    ∀ (τtop : TopologicalSpace 𝔸) (z a : 𝔸) (Q : lat.2.1.1 → 𝔸) (b : {k : ℕ // 0 < k} → 𝔸)
      (hpres : CenterLaurentOperatorsPresented X Z I eZ r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω N hN AZ hAZ LZ φZ eC hφZ hunitZ
        db jZ hjZ.injective hdZ ℓX hℓX ℓXt hℓXt τtop z a Q b)
      (ops : @LaurentConeBulkOperators 𝔸 _ _ τtop lat.2.1.1 _ db z a Q b)
      (hbgrade : ∀ k, b k ∈ grading (2 - (db k : ℤ), (db k : ZMod 2)))
      (sX : ParameterSubstitutionData X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db
        grading 𝒜 F
        (IsLaurentCoefficientMap.ofX AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
          LXt φXt eXt hφXt hunitXt jXt hjXt.injective hdegreeXt))
      (sZ : Fin (r - 1) → ParameterSubstitutionData X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX
        ℓXt hℓXt hiXt db grading 𝒜 F
        (IsLaurentCoefficientMap.ofCenter AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ.injective hdZ)),
      letI : TopologicalSpace 𝔸 := τtop
      let κH := divisorChild4KappaZ X Z I eZ r hr gKir N
      let weights := divisorChild4Weights X I r hr hcodim g gKir
      let χ := weights.2.1
      let w := weights.2.2
      let pull := admissibleParameterPullback X Z I eZ r hr hcodim g ω N hN
        ℓX hℓX hiX ℓXt hℓXt hiXt db grading 𝒜 F gKir hKir AX hAX AXt hAXt
        LX φX eX hφX hunitX jX hjX.injective hdegreeX LXt φXt eXt hφXt hunitXt jXt hjXt.injective hdegreeXt
        AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ.injective hdZ τtop z a Q b hpres ops hbgrade
      let uX := ParameterSubstitutionData.coordinates X Z I eZ r hr hcodim g ω N hN
        ℓX hℓX hiX ℓXt hℓXt hiXt db grading 𝒜 F
        (IsLaurentCoefficientMap.ofX AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
          LXt φXt eXt hφXt hunitXt jXt hjXt.injective hdegreeXt) sX
      let uZ (j : Fin (r - 1)) := ParameterSubstitutionData.coordinates
        X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db grading 𝒜 F
        (IsLaurentCoefficientMap.ofCenter AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ.injective hdZ) (sZ j)
      let starX := ParameterSubstitutionData.evaluatedProduct X Z I eZ r hr hcodim g ω N hN
        ℓX hℓX hiX ℓXt hℓXt hiXt db grading 𝒜 F
        (IsLaurentCoefficientMap.ofX AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
          LXt φXt eXt hφXt hunitXt jXt hjXt.injective hdegreeXt) sX
      let starZ (j : Fin (r - 1)) := ParameterSubstitutionData.evaluatedProduct
        X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db grading 𝒜 F
        (IsLaurentCoefficientMap.ofCenter AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ.injective hdZ) (sZ j)
      ∀ (ξ : Ξ),
        ConcreteCategory.hom (kirwanMapX gKir 2) ξ = 0 →
        ConcreteCategory.hom κH ξ = 0 →
        (∀ f : Hℂ[X] ⊗[ℂ] 𝔸,
          (pull.1 sX).2 ξ f =
          (LinearMap.lTensor Hℂ[X]
            (LinearMap.mulLeft ℂ z ∘ₗ ops.curveDerivation (χ ξ) (w ξ))) f +
          (TensorProduct.comm ℂ Hℂ[X] 𝔸).symm
            (starX
              ((TensorProduct.comm ℂ Hℂ[X] 𝔸)
                ((LinearMap.lTensor Hℂ[X] (ops.curveDerivation (χ ξ) (w ξ)))
                  (∑ l, (quantumPoincareBasis X φX).1 l ⊗ₜ[ℂ] uX l)))
              ((TensorProduct.comm ℂ Hℂ[X] 𝔸) f))) ∧
        (∀ (j : Fin (r - 1)) (f : Hℂ[Z] ⊗[ℂ] 𝔸),
          (pull.2.2 (sZ j)).2 ξ f =
          (LinearMap.lTensor Hℂ[Z]
            (LinearMap.mulLeft ℂ z ∘ₗ ops.curveDerivation (χ ξ) (w ξ))) f +
          (TensorProduct.comm ℂ Hℂ[Z] 𝔸).symm
            (starZ j
              ((TensorProduct.comm ℂ Hℂ[Z] 𝔸)
                ((LinearMap.lTensor Hℂ[Z] (ops.curveDerivation (χ ξ) (w ξ)))
                  (∑ l, (quantumPoincareBasis Z φZ).1 l ⊗ₜ[ℂ] uZ j l)))
              ((TensorProduct.comm ℂ Hℂ[Z] 𝔸) f))) := by
  intro lat Ξ τtop z a Q b hpres ops hbgrade sX sZ κH
  intro weights χ w pull uX uZ starX starZ ξ hκX hκZ
  have hAPI := admissibleParameterPullback_divisor_projections X Z I eZ r hr hcodim g ω N hN
    ℓX hℓX hiX ℓXt hℓXt hiXt db grading 𝒜 F gKir hKir AX hAX AXt hAXt
    LX φX eX hφX hunitX jX hjX.injective hdegreeX LXt φXt eXt hφXt hunitXt jXt hjXt.injective hdegreeXt
    AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ.injective hdZ τtop z a Q b hpres ops hbgrade sX sZ ξ
  have hpull : pull = admissibleParameterPullback X Z I eZ r hr hcodim g ω N hN
      ℓX hℓX hiX ℓXt hℓXt hiXt db grading 𝒜 F gKir hKir AX hAX AXt hAXt
      LX φX eX hφX hunitX jX hjX.injective hdegreeX LXt φXt eXt hφXt hunitXt jXt hjXt.injective hdegreeXt
      AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ.injective hdZ τtop z a Q b hpres ops hbgrade := rfl
  constructor
  · intro f
    have hκX0 : (DirectSum.of (fun n : ℕ => Singular.Cohomology ℂ (TopCat.of (ComplexPoint X.over)) n) 2
        ((cochainModelComparison ℂ (TopCat.of (ComplexPoint X.over)) 2).inv.hom
          (ConcreteCategory.hom (kirwanMapX gKir 2) ξ)) : Hℂ[X]) = 0 := by
      simp only [hκX]
      exact (congrArg (DirectSum.of (fun n : ℕ => Singular.Cohomology ℂ (TopCat.of (ComplexPoint X.over)) n) 2)
        (map_zero (cochainModelComparison ℂ (TopCat.of (ComplexPoint X.over)) 2).inv.hom)).trans
        (map_zero (DirectSum.of (fun n : ℕ => Singular.Cohomology ℂ (TopCat.of (ComplexPoint X.over)) n) 2))
    have h := hAPI.1 f
    simp only [hκX0, TensorProduct.zero_tmul, zero_add] at h
    rw [hpull]
    exact h
  · intro j f
    have hκZ0 : (DirectSum.of (fun n : ℕ => Singular.Cohomology ℂ (TopCat.of (ComplexPoint Z.over)) n) 2
        ((cochainModelComparison ℂ (TopCat.of (ComplexPoint Z.over)) 2).inv.hom
          (ConcreteCategory.hom (divisorChild4KappaZ X Z I eZ r hr gKir N) ξ)) : Hℂ[Z]) = 0 := by
      have hz : ConcreteCategory.hom (divisorChild4KappaZ X Z I eZ r hr gKir N) ξ = 0 := hκZ
      simp only [hz]
      exact (congrArg (DirectSum.of (fun n : ℕ => Singular.Cohomology ℂ (TopCat.of (ComplexPoint Z.over)) n) 2)
        (map_zero (cochainModelComparison ℂ (TopCat.of (ComplexPoint Z.over)) 2).inv.hom)).trans
        (map_zero (DirectSum.of (fun n : ℕ => Singular.Cohomology ℂ (TopCat.of (ComplexPoint Z.over)) n) 2))
    have h := hAPI.2 j f
    simp only [hκZ0, TensorProduct.zero_tmul, zero_add] at h
    rw [hpull]
    exact h


end HodgeAtoms
