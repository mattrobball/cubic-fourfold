module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterCenterNormalData
public import HodgeAtoms.Nodes.«def».iritani.master_blowup_ample_divisor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.actual_slice_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_generators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.decomposition_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.pullback_intertwining
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions.child4_weights
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterDegenerationGeometryStandard


public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj BigOperators Classical DirectSum TensorProduct
open HodgeAtoms.BlowupCoefficientRings
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration

namespace HodgeAtoms

set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false

universe u

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "W[" X "," I "]" => masterBlowup X I
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q

section

attribute [local irreducible] blowupCoefficientRings actualZBulkSeriesRing
attribute [local irreducible] Scheme.IdealSheafData.blowUp
attribute [local irreducible] admissibleSubstitution quantumPoincareBasis
attribute [local irreducible] admissibleParameterPullback

/-- A condition on one comparison block, imposed on the base and each center branch in every
presentation of the finite slice that is compatible with a member of the given family `comparison`
of identifications of the two coefficient algebras. -/
@[blueprint "finite_slice_presented_along"]
noncomputable def finiteSlicePresentedAlong
    {Index : AlgCat.{0} ℂ → AlgCat.{0} ℂ → Sort u}
    (comparison : ∀ A B : AlgCat.{0} ℂ, Index A B → (A ≃ₐ[ℂ] B))
    (test : ∀ {A H V K L J Ξ : Type} [Ring A] [Algebra ℂ A]
    [AddCommGroup H] [Module ℂ H] [AddCommGroup V] [Module ℂ V]
    [Fintype K] [Fintype L] [Fintype J]
    (_b : K → H) (_v : L → V) (_ψ : L → K → A)
    (_B : J → H ⊗[ℂ] A → H ⊗[ℂ] A) (_C : J → V ⊗[ℂ] A → V ⊗[ℂ] A)
    (_D : Ξ → H ⊗[ℂ] A → H ⊗[ℂ] A) (_E : Ξ → V ⊗[ℂ] A → V ⊗[ℂ] A)
    (_Z : H ⊗[ℂ] A → H ⊗[ℂ] A) (_Y : V ⊗[ℂ] A → V ⊗[ℂ] A), Prop)
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g)
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (Hℂ (TopCat.of (ComplexPoint X.over)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) q))
    [Fintype (Σ q, ιX q)] [Fintype (Σ q, ιZ q)]
    {K : Type} [Fintype K]
    (τIndex : K ↪ {n : ℕ // 0 < n}) (dτ : {n : ℕ // 0 < n} → ℕ)
    (ω : AmpleRealDivisorClass C[X.over,I].blowUp)
    (bXt : K → OrdinaryCohomologyRing
      (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over) ℂ)
    (Rτ : AlgCat.{0} ℂ) [TopologicalSpace Rτ]
    (zτ aτ : Rτ) (Qτ : (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1 → Rτ)
    (bτ : {k : ℕ // 0 < k} → Rτ)
    (opsτ : LaurentConeBulkOperators Rτ
      (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1 dτ zτ aτ Qτ bτ)
    (ψB : (Σ q, ιX q) → K → Rτ) (ψC : Fin (r - 1) → (Σ q, ιZ q) → K → Rτ)
    (tX : (Σ q, ιX q) → Rτ) (tZ : Fin (r - 1) → (Σ q, ιZ q) → Rτ) : Prop :=
  letI : ModObj (Torus).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  let NX := oneCycleGroup X.over.left ⧸
    (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)
  let Λ := NX × (Fin 3 → ℤ)
  let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
  let D := lat.2.1.1
  let IX := Σ q, ιX q
  let IZ := Σ q, ιZ q
  let Xt := smoothCenterBlowupVariety X I r hr codimension
  let cn := masterCenterNormalData X I r hr codimension
  let Ξ₀ : Type := borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X.over,I]) 2
  let basisX (i : IX) : ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint X.over)) n :=
    DirectSum.of (fun q => ↥(Singular.Cohomology ℂ (TopCat.of (ComplexPoint X.over)) q)) i.1
      ((cochainModelComparison ℂ (TopCat.of (ComplexPoint X.over)) i.1).inv.hom (bX i.1 i.2))
  let basisZ (i : IZ) : ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint cn.1.over)) n :=
    DirectSum.of (fun q => ↥(Singular.Cohomology ℂ (TopCat.of (ComplexPoint cn.1.over)) q)) i.1
      ((cochainModelComparison ℂ (TopCat.of (ComplexPoint cn.1.over)) i.1).inv.hom
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ)
          (TopCat.ofHom (Point.continuousMap cn.2.1.hom)) i.1).hom (bZ i.1 i.2)))
  let basisT (k : K) : ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Xt.over)) n :=
    DFinsupp.mapRange
      (fun q x => (cochainModelComparison ℂ (TopCat.of (ComplexPoint Xt.over)) q).inv.hom x)
      (fun _ => map_zero _) (bXt k)
  ∀ (g₀ : degenerationGeometry X.over I (standardProjectiveLineScalingAction S)),
    g₀ = masterDegenerationGeometryStandard g →
    let lat₀ := equivariantCurveLattice ℂ X.over I r hr codimension _ g₀
    ∀ (ℓX : Λ →+ ℝ) (hℓX : ∀ x ∈ lat₀.2.1.2.1, x ≠ 0 → 0 < ℓX x)
      (hiX : ℓX ∈ @interior _
        (TopologicalSpace.induced (fun f : Λ →+ ℝ => (f : Λ → ℝ)) inferInstance)
        {f | ∀ c : lat₀.2.1.2.1, 0 ≤ f c.val})
      (ℓXt : Λ →+ ℝ) (hℓXt : ∀ x ∈ lat₀.2.1.2.2, x ≠ 0 → 0 < ℓXt x)
      (hiXt : ℓXt ∈ @interior _
        (TopologicalSpace.induced (fun f : Λ →+ ℝ => (f : Λ → ℝ)) inferInstance)
        {f | ∀ c : lat₀.2.1.2.2, 0 ≤ f c.val}),
    let 𝔸 := (blowupCoefficientRings (K := ℂ) ℂ X.over I r hr codimension _ g₀ ω
      ℓX hℓX ℓXt hℓXt dτ).2.2.2.1
    ∀ (gr : ℤ × ZMod 2 → Submodule ℂ 𝔸) [GradedRing gr]
      [SupercommutativeAlgebra 𝔸 gr]
      (𝒜 : ZMod 2 → Submodule ℂ 𝔸) [GradedAlgebra 𝒜] (Fil : ℕ → Ideal 𝔸)
      (AX : InvertibleSheaf X.scheme) (hAX : IsAmple X.scheme AX)
      (AXt : InvertibleSheaf Xt.scheme) (hAXt : IsAmple Xt.scheme AXt)
      (LX : ℕ)
      (φXq : Module.Basis (Fin (LX + 1)) ℚ (DirectSum ℕ (fun n =>
        Singular.Cohomology ℚ (TopCat.of (ComplexPoint X.over)) n)))
      (eXq : Fin (LX + 1) → ℕ)
      (hφXq : ∀ i, ∃ a, φXq i = DirectSum.of _ (eXq i) a)
      (hunitXq : φXq 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
        (TopCat.of (ComplexPoint X.over))))
      (jX : Fin (LX + 1) → {a : ℕ // 0 < a}) (hjX : Function.Injective jX)
      (hdX : ∀ i, dτ (jX i) = eXq i)
      (LXt : ℕ)
      (φXtq : Module.Basis (Fin (LXt + 1)) ℚ (DirectSum ℕ (fun n =>
        Singular.Cohomology ℚ (TopCat.of (ComplexPoint Xt.over)) n)))
      (eXtq : Fin (LXt + 1) → ℕ)
      (hφXtq : ∀ i, ∃ a, φXtq i = DirectSum.of _ (eXtq i) a)
      (hunitXtq : φXtq 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
        (TopCat.of (ComplexPoint Xt.over))))
      (jXt : Fin (LXt + 1) → {a : ℕ // 0 < a}) (hjXt : Function.Injective jXt)
      (hdXt : ∀ i, dτ (jXt i) = eXtq i)
      (AZ : InvertibleSheaf cn.1.scheme) (hAZ : IsAmple cn.1.scheme AZ)
      (LZ : ℕ)
      (φZq : Module.Basis (Fin (LZ + 1)) ℚ (DirectSum ℕ (fun n =>
        Singular.Cohomology ℚ (TopCat.of (ComplexPoint cn.1.over)) n)))
      (eZq : Fin (LZ + 1) → ℕ)
      (hφZq : ∀ i, ∃ a, φZq i = DirectSum.of _ (eZq i) a)
      (hunitZq : φZq 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
        (TopCat.of (ComplexPoint cn.1.over))))
      (jZ : Fin (LZ + 1) → {a : ℕ // 0 < a}) (hjZ : Function.Injective jZ)
      (hdZ : ∀ i, dτ (jZ i) = eZq i)
      (τ𝔸 : TopologicalSpace 𝔸) (z𝔸 a𝔸 : 𝔸) (Q𝔸 : lat₀.2.1.1 → 𝔸)
      (b𝔸 : {k : ℕ // 0 < k} → 𝔸)
      (hpres : CenterLaurentOperatorsPresented X cn.1 I cn.2.1 r hr codimension
        _ g₀ ω cn.2.2.2.2.2.2.1 ⟨cn.2.2.2.2.2.2.2.1⟩ AZ hAZ LZ φZq eZq hφZq hunitZq
        dτ jZ hjZ hdZ ℓX hℓX ℓXt hℓXt τ𝔸 z𝔸 a𝔸 Q𝔸 b𝔸)
      (ops : @LaurentConeBulkOperators 𝔸 _ _ τ𝔸 lat₀.2.1.1 _ dτ z𝔸 a𝔸 Q𝔸 b𝔸)
      (hbgrade : ∀ k, b𝔸 k ∈ gr (2 - (dτ k : ℤ), (dτ k : ZMod 2)))
      (pXt : ParameterSubstitutionData X cn.1 I cn.2.1 r hr codimension g₀ ω
        cn.2.2.2.2.2.2.1 ⟨cn.2.2.2.2.2.2.2.1⟩ ℓX hℓX hiX ℓXt hℓXt hiXt dτ gr 𝒜 Fil
        (IsLaurentCoefficientMap.ofBlowup AX hAX AXt hAXt LX φXq eXq hφXq hunitXq
          jX hjX hdX LXt φXtq eXtq hφXtq hunitXtq jXt hjXt hdXt))
      (pX : ParameterSubstitutionData X cn.1 I cn.2.1 r hr codimension g₀ ω
        cn.2.2.2.2.2.2.1 ⟨cn.2.2.2.2.2.2.2.1⟩ ℓX hℓX hiX ℓXt hℓXt hiXt dτ gr 𝒜 Fil
        (IsLaurentCoefficientMap.ofX AX hAX AXt hAXt LX φXq eXq hφXq hunitXq
          jX hjX hdX LXt φXtq eXtq hφXtq hunitXtq jXt hjXt hdXt))
      (pZ : Fin (r - 1) → ParameterSubstitutionData X cn.1 I cn.2.1 r hr codimension g₀ ω
        cn.2.2.2.2.2.2.1 ⟨cn.2.2.2.2.2.2.2.1⟩ ℓX hℓX hiX ℓXt hℓXt hiXt dτ gr 𝒜 Fil
        (IsLaurentCoefficientMap.ofCenter AZ hAZ LZ φZq eZq hφZq hunitZq jZ hjZ hdZ))
      (m : Index 𝔸 Rτ),
    let w4 := divisorChild4Weights X I r hr codimension g₀ g
    let χ (ξ : Ξ₀) : D →+ ℂ := (w4.1 ξ).comp lat.2.1.1.subtype
    let wgt (ξ : Ξ₀) : ℂ := w4.2.2 ξ
    Continuous (comparison 𝔸 Rτ m) → (comparison 𝔸 Rτ m) z𝔸 = zτ → (comparison 𝔸 Rτ m) a𝔸 = aτ →
    (∀ (β₀ : lat₀.2.1.1) (β : D), (β₀ : Λ) = (β : Λ) → (comparison 𝔸 Rτ m) (Q𝔸 β₀) = Qτ β) →
    (∀ k, (comparison 𝔸 Rτ m) (b𝔸 k) = bτ k) →
    (∀ k x, (comparison 𝔸 Rτ m) (ops.bulkDerivative k x) = opsτ.bulkDerivative k ((comparison 𝔸 Rτ m) x)) →
    (∀ (ξ : Ξ₀) x, (comparison 𝔸 Rτ m) (ops.curveDerivation (w4.2.1 ξ) (w4.2.2 ξ) x) =
      opsτ.curveDerivation (χ ξ) (wgt ξ) ((comparison 𝔸 Rτ m) x)) →
    (∀ x, (comparison 𝔸 Rτ m) (ops.parity x) = opsτ.parity ((comparison 𝔸 Rτ m) x)) →
    (∀ x, (comparison 𝔸 Rτ m) (ops.reflect x) = opsτ.reflect ((comparison 𝔸 Rτ m) x)) →
    (∀ x, (comparison 𝔸 Rτ m) (ops.zEuler x) = opsτ.zEuler ((comparison 𝔸 Rτ m) x)) →
    ∑ l, (quantumPoincareBasis Xt φXtq).1 l ⊗ₜ[ℂ]
        ParameterSubstitutionData.coordinates X cn.1 I cn.2.1 r hr codimension g₀ ω
          cn.2.2.2.2.2.2.1 ⟨cn.2.2.2.2.2.2.2.1⟩ ℓX hℓX hiX ℓXt hℓXt hiXt dτ gr 𝒜 Fil _ pXt l =
      ∑ α : K, basisT α ⊗ₜ[ℂ] b𝔸 (τIndex α) →
    ∑ l, (quantumPoincareBasis X φXq).1 l ⊗ₜ[ℂ]
        ParameterSubstitutionData.coordinates X cn.1 I cn.2.1 r hr codimension g₀ ω
          cn.2.2.2.2.2.2.1 ⟨cn.2.2.2.2.2.2.2.1⟩ ℓX hℓX hiX ℓXt hℓXt hiXt dτ gr 𝒜 Fil _ pX l =
      ∑ i : IX, basisX i ⊗ₜ[ℂ] (comparison 𝔸 Rτ m).symm (tX i) →
    (∀ j, ∑ l, (quantumPoincareBasis cn.1 φZq).1 l ⊗ₜ[ℂ]
        ParameterSubstitutionData.coordinates X cn.1 I cn.2.1 r hr codimension g₀ ω
          cn.2.2.2.2.2.2.1 ⟨cn.2.2.2.2.2.2.2.1⟩ ℓX hℓX hiX ℓXt hℓXt hiXt dτ gr 𝒜 Fil _ (pZ j) l =
      ∑ i : IZ, basisZ i ⊗ₜ[ℂ] (comparison 𝔸 Rτ m).symm (tZ j i)) →
    let pull := admissibleParameterPullback X cn.1 I cn.2.1 r hr codimension
      g₀ ω cn.2.2.2.2.2.2.1 ⟨cn.2.2.2.2.2.2.2.1⟩ ℓX hℓX hiX ℓXt hℓXt hiXt dτ
      gr 𝒜 Fil g h AX hAX AXt hAXt LX φXq eXq hφXq hunitXq jX hjX hdX
      LXt φXtq eXtq hφXtq hunitXtq jXt hjXt hdXt
      AZ hAZ LZ φZq eZq hφZq hunitZq jZ hjZ hdZ
      τ𝔸 z𝔸 a𝔸 Q𝔸 b𝔸 hpres ops hbgrade
    letI : TopologicalSpace 𝔸 := τ𝔸
    test basisT basisX (fun i k => (comparison 𝔸 Rτ m).symm (ψB i k))
      (fun α => (pull.2.1 pXt).1 (τIndex α)) (fun α => (pull.1 pX).1 (τIndex α))
      (pull.2.1 pXt).2 (pull.1 pX).2
      (iritaniZConnection Xt φXtq eXtq 𝔸 dτ ops pXt.1.1 pXt.1.2)
      (iritaniZConnection X φXq eXq 𝔸 dτ ops pX.1.1 pX.1.2) ∧
    ∀ j, test basisT basisZ (fun i k => (comparison 𝔸 Rτ m).symm (ψC j i k))
      (fun α => (pull.2.1 pXt).1 (τIndex α)) (fun α => (pull.2.2 (pZ j)).1 (τIndex α))
      (pull.2.1 pXt).2 (pull.2.2 (pZ j)).2
      (iritaniZConnection Xt φXtq eXtq 𝔸 dτ ops pXt.1.1 pXt.1.2)
      (iritaniZConnection cn.1 φZq eZq 𝔸 dτ ops (pZ j).1.1 (pZ j).1.2)

end

end HodgeAtoms
