module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions.child4_weights
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions.child4_kappa_z
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions.child4_weights
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions.child4_kappa_z
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.degree_two_center_specialization

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct Classical MonObj AlgebraicGeometry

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
local notation "W[" X "," I "]" => masterBlowup X I
local notation "DeformationCenter[" X "," I "]" => masterBlowupCentre X I
local notation "Hℂ[" Y "]" => ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint (Y).over)) n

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


/-- The quantum multiplication evaluated at the admissible parameter of `p`. -/
noncomputable def ParameterSubstitutionData.evaluatedProduct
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
      grading 𝒜 F hFc) :
    (𝔸 ⊗[ℂ] Hℂ[Y]) →+ (𝔸 ⊗[ℂ] Hℂ[Y]) →+ (𝔸 ⊗[ℂ] Hℂ[Y]) :=
  p.1.2

/-- The evaluated product is the multiplication paired with the coordinates of `p`. -/
theorem ParameterSubstitutionData.evaluatedProduct_def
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
      grading 𝒜 F hFc) :
    ParameterSubstitutionData.evaluatedProduct X Z I eZ r hr hcodim g ω N hN
      ℓX hℓX hiX ℓXt hℓXt hiXt db grading 𝒜 F hFc p = p.1.2 := by
  rfl

set_option cleanup.letToHave false in
/-- Divisor-direction projections of `admissibleParameterPullback`: the `X` component and
each `Z` component, expanded as `z` times the curve derivation plus the evaluated product
applied to the Kirwan term plus the derivation of the parameter vector, with the actual
weights `divisorChild4Weights` and the actual center Kirwan map `divisorChild4KappaZ`. -/
theorem admissibleParameterPullback_divisor_projections
    (grading : ℤ × ZMod 2 → Submodule ℂ 𝔸) [GradedRing grading]
    [SupercommutativeAlgebra 𝔸 grading]
    (𝒜 : ZMod 2 → Submodule ℂ 𝔸) [GradedAlgebra 𝒜]
    (F : ℕ → Ideal 𝔸)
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
    (jX : Fin (LX + 1) → {a : ℕ // 0 < a}) (hjX : Function.Injective jX)
    (hdegreeX : ∀ i, db (jX i) = eX i)
    (LXt : ℕ) (φXt : Module.Basis (Fin (LXt + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint (smoothCenterBlowupVariety X I r hr hcodim).over)) n)))
    (eXt : Fin (LXt + 1) → ℕ) (hφXt : ∀ i, ∃ a, φXt i = DirectSum.of _ (eXt i) a)
    (hunitXt : φXt 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint (smoothCenterBlowupVariety X I r hr hcodim).over))))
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
    ∀ (τ : TopologicalSpace 𝔸) (z a : 𝔸) (Q : lat.2.1.1 → 𝔸) (b : {k : ℕ // 0 < k} → 𝔸)
      (hpres : CenterLaurentOperatorsPresented X Z I eZ r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω N hN AZ hAZ LZ φZ eC hφZ hunitZ
        db jZ hjZ hdZ ℓX hℓX ℓXt hℓXt τ z a Q b)
      (ops : @LaurentConeBulkOperators 𝔸 _ _ τ lat.2.1.1 _ db z a Q b)
      (hbgrade : ∀ k, b k ∈ grading (2 - (db k : ℤ), (db k : ZMod 2)))
      (sX : ParameterSubstitutionData X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db
        grading 𝒜 F
        (IsLaurentCoefficientMap.ofX AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX hdegreeX
          LXt φXt eXt hφXt hunitXt jXt hjXt hdegreeXt))
      (sZ : Fin (r - 1) → ParameterSubstitutionData X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX
        ℓXt hℓXt hiXt db grading 𝒜 F
        (IsLaurentCoefficientMap.ofCenter AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ)),
      letI : TopologicalSpace 𝔸 := τ
      ∀ (ξ : Ξ), (∀ (f : Hℂ[X] ⊗[ℂ] 𝔸),
        ((admissibleParameterPullback X Z I eZ r hr hcodim g ω N hN
          ℓX hℓX hiX ℓXt hℓXt hiXt db grading 𝒜 F gKir hKir AX hAX AXt hAXt
          LX φX eX hφX hunitX jX hjX hdegreeX LXt φXt eXt hφXt hunitXt jXt hjXt hdegreeXt
          AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ τ z a Q b hpres ops hbgrade).1 sX).2 ξ f =
          (LinearMap.lTensor Hℂ[X]
            (LinearMap.mulLeft ℂ z ∘ₗ ops.curveDerivation
              ((divisorChild4Weights X I r hr hcodim g gKir).2.1 ξ)
              ((divisorChild4Weights X I r hr hcodim g gKir).2.2 ξ))) f +
          (TensorProduct.comm ℂ Hℂ[X] 𝔸).symm
            ((ParameterSubstitutionData.evaluatedProduct X Z I eZ r hr hcodim g ω N hN
              ℓX hℓX hiX ℓXt hℓXt hiXt db grading 𝒜 F
              (IsLaurentCoefficientMap.ofX AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX hdegreeX
                LXt φXt eXt hφXt hunitXt jXt hjXt hdegreeXt) sX)
              ((TensorProduct.comm ℂ Hℂ[X] 𝔸)
                ((DirectSum.of (fun n : ℕ => Singular.Cohomology ℂ (TopCat.of (ComplexPoint X.over)) n) 2
                    ((cochainModelComparison ℂ (TopCat.of (ComplexPoint X.over)) 2).inv.hom
                      (ConcreteCategory.hom (kirwanMapX gKir 2) ξ)) ⊗ₜ[ℂ] (1 : 𝔸)) +
                  (LinearMap.lTensor Hℂ[X]
                    (ops.curveDerivation
                      ((divisorChild4Weights X I r hr hcodim g gKir).2.1 ξ)
                      ((divisorChild4Weights X I r hr hcodim g gKir).2.2 ξ)))
                    (∑ l, (quantumPoincareBasis X φX).1 l ⊗ₜ[ℂ]
                      (ParameterSubstitutionData.coordinates X Z I eZ r hr hcodim g ω N hN
                        ℓX hℓX hiX ℓXt hℓXt hiXt db grading 𝒜 F
                        (IsLaurentCoefficientMap.ofX AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX hdegreeX
                          LXt φXt eXt hφXt hunitXt jXt hjXt hdegreeXt) sX) l)))
              ((TensorProduct.comm ℂ Hℂ[X] 𝔸) f))) ∧
      ∀ (j : Fin (r - 1)) (f : Hℂ[Z] ⊗[ℂ] 𝔸),
        ((admissibleParameterPullback X Z I eZ r hr hcodim g ω N hN
          ℓX hℓX hiX ℓXt hℓXt hiXt db grading 𝒜 F gKir hKir AX hAX AXt hAXt
          LX φX eX hφX hunitX jX hjX hdegreeX LXt φXt eXt hφXt hunitXt jXt hjXt hdegreeXt
          AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ τ z a Q b hpres ops hbgrade).2.2 (sZ j)).2 ξ f =
          (LinearMap.lTensor Hℂ[Z]
            (LinearMap.mulLeft ℂ z ∘ₗ ops.curveDerivation
              ((divisorChild4Weights X I r hr hcodim g gKir).2.1 ξ)
              ((divisorChild4Weights X I r hr hcodim g gKir).2.2 ξ))) f +
          (TensorProduct.comm ℂ Hℂ[Z] 𝔸).symm
            ((ParameterSubstitutionData.evaluatedProduct X Z I eZ r hr hcodim g ω N hN
              ℓX hℓX hiX ℓXt hℓXt hiXt db grading 𝒜 F
              (IsLaurentCoefficientMap.ofCenter AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ) (sZ j))
              ((TensorProduct.comm ℂ Hℂ[Z] 𝔸)
                ((DirectSum.of (fun n : ℕ => Singular.Cohomology ℂ (TopCat.of (ComplexPoint Z.over)) n) 2
                    ((cochainModelComparison ℂ (TopCat.of (ComplexPoint Z.over)) 2).inv.hom
                      (ConcreteCategory.hom (divisorChild4KappaZ X Z I eZ r hr gKir N) ξ)) ⊗ₜ[ℂ] (1 : 𝔸)) +
                  (LinearMap.lTensor Hℂ[Z]
                    (ops.curveDerivation
                      ((divisorChild4Weights X I r hr hcodim g gKir).2.1 ξ)
                      ((divisorChild4Weights X I r hr hcodim g gKir).2.2 ξ)))
                    (∑ l, (quantumPoincareBasis Z φZ).1 l ⊗ₜ[ℂ]
                      (ParameterSubstitutionData.coordinates X Z I eZ r hr hcodim g ω N hN
                        ℓX hℓX hiX ℓXt hℓXt hiXt db grading 𝒜 F
                        (IsLaurentCoefficientMap.ofCenter AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ) (sZ j)) l)))
              ((TensorProduct.comm ℂ Hℂ[Z] 𝔸) f)) := by
  intro lat Ξ τ z a Q b hpres ops hbgrade sX sZ ξ
  constructor
  · intro f
    unfold admissibleParameterPullback parameterPullbackOperators
    rfl
  · intro j f
    unfold admissibleParameterPullback parameterPullbackOperators divisorChild4KappaZ kappaZ
    rfl

end

open scoped BigOperators

/-- Specialize a single target's quantum covariant derivative. A lift of a tangent
direction is specified by its coefficient chain rule, which allows a variable
linear combination of the original coordinate derivatives. The quantum product is
the one evaluated after the parameter substitution. -/
theorem parameterPullbackOperators_specialize
    {H : Type} [AddCommGroup H] [Module ℂ H] {J : Type} [Fintype J]
    (A B : AlgCat.{0} ℂ) (φ : A →ₐ[ℂ] B) [TopologicalSpace B]
    {C : Type} [AddCommMonoid C] (d : {k : ℕ // 0 < k} → ℕ)
    (z : A) {zB a : B} (hz : φ z = zB) {Q : C → B} {b : {k : ℕ // 0 < k} → B}
    (ops : LaurentConeBulkOperators B C d zB a Q b)
    (basis : J → H) (u : J → A)
    (starA : (A ⊗[ℂ] H) →+ (A ⊗[ℂ] H) →+ (A ⊗[ℂ] H))
    (starB : (B ⊗[ℂ] H) →+ (B ⊗[ℂ] H) →+ (B ⊗[ℂ] H))
    (hstar : ∀ x y, φ.toLinearMap.rTensor H (starA x y) =
      starB (φ.toLinearMap.rTensor H x) (φ.toLinearMap.rTensor H y))
    {Ξ : Type} (κ : Ξ → H) (χ : Ξ → C →+ ℂ) (weight : Ξ → ℂ) :
    let pull := parameterPullbackOperators B d ops basis (φ ∘ u) starB κ χ weight
    let up (D : A →ₗ[ℂ] A) (c : H) (s : H ⊗[ℂ] A) :=
      ((LinearMap.mulLeft ℂ z) ∘ₗ D).lTensor H s +
        (TensorProduct.comm ℂ A H) (starA ((TensorProduct.comm ℂ H A)
          (c ⊗ₜ[ℂ] (1 : A) + D.lTensor H (∑ j, basis j ⊗ₜ[ℂ] u j)))
          ((TensorProduct.comm ℂ H A) s))
    (∀ k (D : A →ₗ[ℂ] A), (∀ t, φ (D t) = ops.bulkDerivative k (φ t)) →
      ∀ s, φ.toLinearMap.lTensor H (up D 0 s) =
        pull.1 k (φ.toLinearMap.lTensor H s)) ∧
    (∀ ξ (D : A →ₗ[ℂ] A), (∀ t, φ (D t) = ops.curveDerivation (χ ξ) (weight ξ) (φ t)) →
      ∀ s, φ.toLinearMap.lTensor H (up D (κ ξ) s) =
        pull.2 ξ (φ.toLinearMap.lTensor H s)) := by
  subst zB
  classical
  have commute (D : A →ₗ[ℂ] A) (D' : B →ₗ[ℂ] B) (hd : ∀ a, φ (D a) = D' (φ a))
      (s : H ⊗[ℂ] A) :
      φ.toLinearMap.lTensor H (D.lTensor H s) = D'.lTensor H (φ.toLinearMap.lTensor H s) := by
    have eq : φ.toLinearMap ∘ₗ D = D' ∘ₗ φ.toLinearMap := LinearMap.ext hd
    simpa only [LinearMap.lTensor_comp_apply] using congrArg (fun f => f.lTensor H s) eq
  have commuteZ (D : A →ₗ[ℂ] A) (D' : B →ₗ[ℂ] B) (hd : ∀ a, φ (D a) = D' (φ a))
      (s : H ⊗[ℂ] A) :
      φ.toLinearMap.lTensor H (((LinearMap.mulLeft ℂ z) ∘ₗ D).lTensor H s) =
        ((LinearMap.mulLeft ℂ (φ z)) ∘ₗ D').lTensor H (φ.toLinearMap.lTensor H s) :=
    commute _ _ (fun t => by change φ (z * D t) = φ z * D' (φ t); rw [map_mul, hd]) s
  dsimp only
  constructor
  · intro k D hd s
    simp [parameterPullbackOperators, LinearMap.lTensor_comm, hstar, LinearMap.rTensor_comm,
      commuteZ D _ hd, commute D _ hd, Function.comp_def, hd]
  · intro ξ D hd s
    simp [parameterPullbackOperators, LinearMap.lTensor_comm, hstar, LinearMap.rTensor_comm,
      commuteZ D _ hd, commute D _ hd, Function.comp_def, hd]

end HodgeAtoms
