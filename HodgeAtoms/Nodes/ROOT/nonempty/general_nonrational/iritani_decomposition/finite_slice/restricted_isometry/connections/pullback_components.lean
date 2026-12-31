module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.presented_along
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.master_columns
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.center_transport.pullback_explicit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions.child4_weights.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.graded_inverse

/-!
The admissible pullback operators of the source, the blowup and the center, with the degree two
classes given by the equivariant restriction maps.
-/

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
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants

namespace HodgeAtoms

set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "W[" X "," I "]" => masterBlowup X I
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q
local notation "Cur[" Y "]" => effectiveNumericalCurveClasses (SmoothProjectiveComplexVariety.over Y).hom
local notation "Sing[" Y "]" => ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of
  (ComplexPoint (SmoothProjectiveComplexVariety.over Y))) n
local notation "betti[" Y "]" => DirectSum.congrLinearEquiv fun n =>
  (cochainModelComparison ℂ (TopCat.of (ComplexPoint (SmoothProjectiveComplexVariety.over Y)))
    n).toLinearEquiv


attribute [local irreducible] blowupCoefficientRings Scheme.IdealSheafData.blowUp

private theorem graded_symm_of {M M' : ℕ → Type}
    [∀ n, AddCommGroup (M n)] [∀ n, Module ℂ (M n)]
    [∀ n, AddCommGroup (M' n)] [∀ n, Module ℂ (M' n)] (c : ∀ q, M q ≃ₗ[ℂ] M' q) (k : ℕ) (x : M' k) :
    (DirectSum.congrLinearEquiv c).symm (DirectSum.of M' k x) = DirectSum.of M k ((c k).symm x) :=
  (finiteSlice_graded_symm c _).trans
    (DFinsupp.mapRange_single (f := fun q x => (c q).symm x) (hf := fun _ => map_zero _))

private theorem kappa_congr {Z W : Over S} [MulAction ℂˣ (ComplexPoint W)]
    [ContinuousSMul ℂˣ (ComplexPoint W)] {i i' : Z ⟶ W} (h : i = i')
    (hf : ∀ (t : ℂˣ) (z : ComplexPoint Z), t • Point.map i z = Point.map i z)
    (hf' : ∀ (t : ℂˣ) (z : ComplexPoint Z), t • Point.map i' z = Point.map i' z)
    {ρ ρ' : (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2).obj
      (Opposite.op (TopCat.of (ComplexPoint Z)))} (hρ : ρ = ρ') (r : ℕ) (hr : r ≥ 2)
    (ξ : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W) 2) :
    ConcreteCategory.hom (kappaZ Z W i hf ρ r hr) ξ =
      ConcreteCategory.hom (kappaZ Z W i' hf' ρ' r hr) ξ := by
  subst h hρ
  rfl

/-- The admissible pullback operators at a parameter are the parameter pullback operators with the
degree two restriction classes and the divisor weights of the master space. -/
theorem finiteSlice_pullback_components : ∀
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g) (dτ : {n : ℕ // 0 < n} → ℕ)
    (ω : AmpleRealDivisorClass C[X.over,I].blowUp),
    letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
    letI : Smooth X.over.hom := X.smooth
    letI : AlgebraicGeometry.IsProjective X.over.hom := X.projective
    letI : ModObj (Torus).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    let NX := oneCycleGroup X.over.left ⧸
      (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)
    let Λ := NX × (Fin 3 → ℤ)
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let cn := masterCenterNormalData X I r hr codimension
    let Ξ₀ : Type := borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X.over,I]) 2
    let kir := equivariantRestrictionMaps g h cn.2.2.2.2.2.2.2.2.2.2.2.2 r hr
    let κX (ξ : Ξ₀) : Sing[X] :=
      (betti[X]).symm (DirectSum.of _ 2 (ConcreteCategory.hom (kir.1 2) ξ))
    let κT (ξ : Ξ₀) : Sing[Xt] :=
      (betti[Xt]).symm (DirectSum.of _ 2 (ConcreteCategory.hom (kir.2.1 2) ξ))
    let κZ (ξ : Ξ₀) : Sing[cn.1] :=
      (betti[cn.1]).symm (DirectSum.of _ 2 (ConcreteCategory.hom kir.2.2 ξ))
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
        (IsLaurentCoefficientMap.ofCenter AZ hAZ LZ φZq eZq hφZq hunitZq jZ hjZ hdZ)),
    let w4 := divisorChild4Weights X I r hr codimension g₀ g
    let pull := admissibleParameterPullback X cn.1 I cn.2.1 r hr codimension
      g₀ ω cn.2.2.2.2.2.2.1 ⟨cn.2.2.2.2.2.2.2.1⟩ ℓX hℓX hiX ℓXt hℓXt hiXt dτ
      gr 𝒜 Fil g h AX hAX AXt hAXt LX φXq eXq hφXq hunitXq jX hjX hdX
      LXt φXtq eXtq hφXtq hunitXtq jXt hjXt hdXt
      AZ hAZ LZ φZq eZq hφZq hunitZq jZ hjZ hdZ
      τ𝔸 z𝔸 a𝔸 Q𝔸 b𝔸 hpres ops hbgrade
    pull.1 pX = parameterPullbackOperators 𝔸 dτ ops (quantumPoincareBasis X φXq).1
        pX.1.1 pX.1.2 κX w4.2.1 w4.2.2 ∧
      pull.2.1 pXt = parameterPullbackOperators 𝔸 dτ ops (quantumPoincareBasis Xt φXtq).1
        pXt.1.1 pXt.1.2 κT w4.2.1 w4.2.2 ∧
      ∀ j, pull.2.2 (pZ j) = parameterPullbackOperators 𝔸 dτ ops (quantumPoincareBasis cn.1 φZq).1
        (pZ j).1.1 (pZ j).1.2 κZ w4.2.1 w4.2.2 := by
  intro X I _ _ r hr codimension g h dτ ω NX Λ Xt cn Ξ₀ kir κX κT κZ g₀ hg₀ lat₀ ℓX hℓX hiX ℓXt hℓXt hiXt 𝔸 gr _ _ 𝒜 _ Fil
    AX hAX AXt hAXt LX φXq eXq hφXq hunitXq jX hjX hdX LXt φXtq eXtq hφXtq hunitXtq jXt hjXt hdXt
    AZ hAZ LZ φZq eZq hφZq hunitZq jZ hjZ hdZ τ𝔸 z𝔸 a𝔸 Q𝔸 b𝔸 hpres ops hbgrade pXt pX pZ w4 pull
  letI : ModObj (Torus).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  have hP := admissibleParameterPullback_component_eq_operators
    (gKir := g) (X := X) (Z := cn.1) (I := I) (eZ := cn.2.1) (r := r) (hr := hr)
    (hcodim := codimension) (g := g₀) (ω := ω)
    (N := cn.2.2.2.2.2.2.1) (hN := ⟨cn.2.2.2.2.2.2.2.1⟩)
    (ℓX := ℓX) (hℓX := hℓX) (hiX := hiX) (ℓXt := ℓXt) (hℓXt := hℓXt) (hiXt := hiXt) (db := dτ)
    (grading := gr) (hKir := h) (AX := AX) (hAX := hAX) (AXt := AXt) (hAXt := hAXt)
    (LX := LX) (φX := φXq) (eX := eXq) (hφX := hφXq) (hunitX := hunitXq)
    (jX := jX) (hjX := hjX) (hdegreeX := hdX)
    (LXt := LXt) (φXt := φXtq) (eXt := eXtq) (hφXt := hφXtq) (hunitXt := hunitXtq)
    (jXt := jXt) (hjXt := hjXt) (hdegreeXt := hdXt)
    (AZ := AZ) (hAZ := hAZ) (LZ := LZ) (φZ := φZq) (eC := eZq) (hφZ := hφZq) (hunitZ := hunitZq)
    (jZ := jZ) (hjZ := hjZ) (hdZ := hdZ) (𝒜 := 𝒜) (F := Fil)
    (τA := τ𝔸) (z := z𝔸) (a := a𝔸) (Q := Q𝔸) (b := b𝔸)
    (hpres := hpres) (ops := ops) (hb := hbgrade)
    κX κT κZ w4.2.1 w4.2.2
    (funext fun ξ => graded_symm_of _ 2 _) (funext fun ξ => graded_symm_of _ 2 _)
    (funext fun ξ => (graded_symm_of _ 2 _).trans
      (congrArg (fun y => DirectSum.of
          (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint cn.1.over)) n) 2
          ((cochainModelComparison ℂ (TopCat.of (ComplexPoint cn.1.over)) 2).inv.hom
            y))
        (kappa_congr (Category.id_comp _).symm _ _ rfl r hr ξ)))
    (funext fun ξ => (divisorChild4Weights_chi_w X I r hr codimension g₀ g ξ).1)
    (funext fun ξ => (divisorChild4Weights_chi_w X I r hr codimension g₀ g ξ).2)
  exact ⟨hP.1 pX, hP.2.1 pXt, fun j => hP.2.2 (pZ j)⟩

end HodgeAtoms
