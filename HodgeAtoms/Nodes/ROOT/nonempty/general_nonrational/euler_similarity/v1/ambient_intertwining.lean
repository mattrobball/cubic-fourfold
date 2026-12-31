module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.connection_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.xy_free_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.euler_intertwining.tensor_prod_pi
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.LinearAlgebra.TensorProduct.Basis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.v1.ambient_intertwining_abstract
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.v1.sub_z_independent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.euler_intertwining.regular_z_connection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.euler_intertwining.substitution_euler_a_linear
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.connection_clause.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.xy_free_clause.api

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct Classical MonObj AlgebraicGeometry BigOperators Matrix

namespace HodgeAtoms

open BlowupCoefficientRings
open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration

set_option quotPrecheck false

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "Ttor" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "DeformationCenter[" X "," I "]" => masterBlowupCentre X I
local notation "Hℂ[" Y "]" => ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint (Y).over)) n

section

attribute [local irreducible] blowupCoefficientRings actualZBulkSeriesRing
attribute [local irreducible] blowupTargetCompletion blowupLaurent
attribute [local irreducible] Scheme.IdealSheafData.blowUp
attribute [local irreducible] admissibleSubstitution quantumPoincareBasis
attribute [local irreducible] admissibleParameterPullback smoothCenterBlowupVariety
attribute [local irreducible] equivariantCurveLattice laurentQuantumModules

set_option cleanup.letToHave false in
/-- Concrete ambient Euler intertwining over any commutative `ℂ`-module ring `S`: given
the Iritani connection and `x, y`-freeness clauses and a `ℂ`-linear map `p : 𝔸 →ₗ[ℂ] S`
sending `1 ↦ 1`, absorbing `σ₀`, killing `z * _`, and multiplicative on `x, y`-free
elements, the projected comparison matrices `P.map p` and `Q.map p` have `x, y`-free
entries in `𝔸`, are mutually inverse over `S`, and intertwine the projected ambient Euler
matrix `M₀` of the blowup with the block-diagonal ambient Euler matrix `MW` built from
`M₁` and `M₂ k`, whose entries are the `p ∘ σ₀`-images of the evaluated Euler operators. -/
theorem ambientEulerIntertwining_over_S
    (Y Z : SmoothProjectiveComplexVariety)
    (I : Y.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ Y.over.hom)]
    (eZ : Z.over ≅ Over.mk (I.subschemeι ≫ Y.over.hom))
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry Y.over I)
    (ω : AmpleRealDivisorClass DeformationCenter[Y.over,I].blowUp)
    (NZ : FiniteLocallyFreeSheaf.FixedRank Z.scheme r)
    (hNZ : Nonempty (NZ.1.obj ≅ SheafOfModules.dual
      (Scheme.Hom.conormal (eZ.hom.left ≫ I.subschemeι)).obj))
    (ℓY : ((oneCycleGroup Y.over.left ⧸
      (⨅ L : InvertibleSheaf Y.over.left, (oneCyclePairing Y.over.hom L).ker)) ×
        (Fin 3 → ℤ)) →+ ℝ)
    (hℓY : ∀ x ∈ (equivariantCurveLattice ℂ Y.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g).2.1.2.1, x ≠ 0 → 0 < ℓY x)
    (hiY : ℓY ∈ @interior _
      (TopologicalSpace.induced (fun f : _ →+ ℝ => (f : _ → ℝ)) inferInstance)
      {f | ∀ c : (equivariantCurveLattice ℂ Y.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g).2.1.2.1, 0 ≤ f c.val})
    (ℓYt : ((oneCycleGroup Y.over.left ⧸
      (⨅ L : InvertibleSheaf Y.over.left, (oneCyclePairing Y.over.hom L).ker)) ×
        (Fin 3 → ℤ)) →+ ℝ)
    (hℓYt : ∀ x ∈ (equivariantCurveLattice ℂ Y.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g).2.1.2.2, x ≠ 0 → 0 < ℓYt x)
    (hiYt : ℓYt ∈ @interior _
      (TopologicalSpace.induced (fun f : _ →+ ℝ => (f : _ → ℝ)) inferInstance)
      {f | ∀ c : (equivariantCurveLattice ℂ Y.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g).2.1.2.2, 0 ≤ f c.val})
    (db : {a : ℕ // 0 < a} → ℕ)
    (grading : ℤ × ZMod 2 → Submodule ℂ (blowupCoefficientRings (K := ℂ) ℂ Y.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω ℓY hℓY ℓYt hℓYt db).2.2.2.1)
    [GradedRing grading]
    [SupercommutativeAlgebra (blowupCoefficientRings (K := ℂ) ℂ Y.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω ℓY hℓY ℓYt hℓYt db).2.2.2.1 grading]
    (𝒜 : ZMod 2 → Submodule ℂ (blowupCoefficientRings (K := ℂ) ℂ Y.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω ℓY hℓY ℓYt hℓYt db).2.2.2.1)
    [GradedAlgebra 𝒜]
    (F : ℕ → Ideal (blowupCoefficientRings (K := ℂ) ℂ Y.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω ℓY hℓY ℓYt hℓYt db).2.2.2.1)
    (hstruct : IsActualConeBulkStructure (blowupTargetCompletion (K := ℂ) ℂ Y.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω db).2.2.2
      (((fun {A B : AlgCat ℂ} (i : A ≅ B) => (i.toAlgEquiv : A ≃ₐ[ℂ] B))
        (eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ Y.over I r hr hcodim
          (standardProjectiveLineScalingAction Base) g ω ℓY hℓY ℓYt hℓYt db))))
      grading 𝒜 F)
    (gKir : degenerationGeometry Y.over I
      ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (hKir : DegenerationHyperplaneClasses gKir)
    (hg : g = masterDegenerationGeometryStandard gKir)
    (A0 : InvertibleSheaf (smoothCenterBlowupVariety Y I r hr hcodim).scheme)
    (hA0 : IsAmple (smoothCenterBlowupVariety Y I r hr hcodim).scheme A0)
    (A1 : InvertibleSheaf Y.scheme) (hA1 : IsAmple Y.scheme A1)
    (A2 : InvertibleSheaf Z.scheme) (hA2 : IsAmple Z.scheme A2)
    (L0 : ℕ) (φQ0 : Module.Basis (Fin (L0 + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint (smoothCenterBlowupVariety Y I r hr hcodim).over)) n)))
    (eQ0 : Fin (L0 + 1) → ℕ) (hQ0 : ∀ i, ∃ a, φQ0 i = DirectSum.of _ (eQ0 i) a)
    (hunitQ0 : φQ0 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint (smoothCenterBlowupVariety Y I r hr hcodim).over))))
    (jQ0 : Fin (L0 + 1) → {i : ℕ // 0 < i}) (hjQ0 : Function.Injective jQ0)
    (hjdeg0 : ∀ i, db (jQ0 i) = eQ0 i)
    (L1 : ℕ) (φQ1 : Module.Basis (Fin (L1 + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n)))
    (eQ1 : Fin (L1 + 1) → ℕ) (hQ1 : ∀ i, ∃ a, φQ1 i = DirectSum.of _ (eQ1 i) a)
    (hunitQ1 : φQ1 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint Y.over))))
    (jQ1 : Fin (L1 + 1) → {i : ℕ // 0 < i}) (hjQ1 : Function.Injective jQ1)
    (hjdeg1 : ∀ i, db (jQ1 i) = eQ1 i)
    (L2 : ℕ) (φQ2 : Module.Basis (Fin (L2 + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Z.over)) n)))
    (eQ2 : Fin (L2 + 1) → ℕ) (hQ2 : ∀ i, ∃ a, φQ2 i = DirectSum.of _ (eQ2 i) a)
    (hunitQ2 : φQ2 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint Z.over))))
    (jQ2 : Fin (L2 + 1) → {i : ℕ // 0 < i}) (hjQ2 : Function.Injective jQ2)
    (hjdeg2 : ∀ i, db (jQ2 i) = eQ2 i)
    (τA : TopologicalSpace (blowupCoefficientRings (K := ℂ) ℂ Y.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω ℓY hℓY ℓYt hℓYt db).2.2.2.1)
    (z a : (blowupCoefficientRings (K := ℂ) ℂ Y.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω ℓY hℓY ℓYt hℓYt db).2.2.2.1)
    (Q : (equivariantCurveLattice ℂ Y.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g).2.1.1 →
      (blowupCoefficientRings (K := ℂ) ℂ Y.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω ℓY hℓY ℓYt hℓYt db).2.2.2.1)
    (b : {i : ℕ // 0 < i} → (blowupCoefficientRings (K := ℂ) ℂ Y.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω ℓY hℓY ℓYt hℓYt db).2.2.2.1)
    (hpres : CenterLaurentOperatorsPresented Y Z I eZ r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω NZ hNZ A2 hA2
      L2 φQ2 eQ2 hQ2 hunitQ2 db jQ2 hjQ2 hjdeg2
      ℓY hℓY ℓYt hℓYt τA z a Q b)
    (ops : @LaurentConeBulkOperators
      (blowupCoefficientRings (K := ℂ) ℂ Y.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω ℓY hℓY ℓYt hℓYt db).2.2.2.1
      _ _ τA _ _ db z a Q b)
    (hb : ∀ i, b i ∈ grading (2 - (db i : ℤ), (db i : ZMod 2)))
    (sYt : ParameterSubstitutionData Y Z I eZ r hr hcodim g ω NZ hNZ
      ℓY hℓY hiY ℓYt hℓYt hiYt db grading 𝒜 F
      (IsLaurentCoefficientMap.ofBlowup
        (X := Y) (I := I) (r := r) (hr := hr) (hcodim := hcodim) (g := g) (ω := ω)
        (ℓX := ℓY) (hℓX := hℓY) (hiX := hiY) (ℓXt := ℓYt) (hℓXt := hℓYt) (hiXt := hiYt)
        (d := db) A1 hA1 A0 hA0
        L1 φQ1 eQ1 hQ1 hunitQ1 jQ1 hjQ1 hjdeg1
        L0 φQ0 eQ0 hQ0 hunitQ0 jQ0 hjQ0 hjdeg0))
    (hsYt : sYt.1.1 = fun i => b (jQ0 i))
    (D : IritaniDecompositionData Y Z I eZ r hr hcodim g ω NZ hNZ ℓY hℓY hiY ℓYt hℓYt hiYt db
      grading 𝒜 F gKir hKir A1 hA1 A0 hA0
      L1 φQ1 eQ1 hQ1 hunitQ1 jQ1 hjQ1 hjdeg1
      L0 φQ0 eQ0 hQ0 hunitQ0 jQ0 hjQ0 hjdeg0
      A2 hA2 L2 φQ2 eQ2 hQ2 hunitQ2 jQ2 hjQ2 hjdeg2 hg hstruct)
    (hConn : IritaniConnectionClause Y Z I eZ r hr hcodim g ω NZ hNZ ℓY hℓY hiY ℓYt hℓYt hiYt db
      grading 𝒜 F gKir hKir A1 hA1 A0 hA0
      L1 φQ1 eQ1 hQ1 hunitQ1 jQ1 hjQ1 hjdeg1
      L0 φQ0 eQ0 hQ0 hunitQ0 jQ0 hjQ0 hjdeg0
      A2 hA2 L2 φQ2 eQ2 hQ2 hunitQ2 jQ2 hjQ2 hjdeg2
      τA z a Q b hpres ops hb sYt hg hstruct D)
    (hXY : IritaniXYFreeClause Y Z I eZ r hr hcodim g ω NZ hNZ ℓY hℓY hiY ℓYt hℓYt hiYt db
      grading 𝒜 F gKir hKir A1 hA1 A0 hA0
      L1 φQ1 eQ1 hQ1 hunitQ1 jQ1 hjQ1 hjdeg1
      L0 φQ0 eQ0 hQ0 hunitQ0 jQ0 hjQ0 hjdeg0
      A2 hA2 L2 φQ2 eQ2 hQ2 hunitQ2 jQ2 hjQ2 hjdeg2
      τA z a Q b hpres ops hg hstruct D)
    (σ₀ : (blowupCoefficientRings (K := ℂ) ℂ Y.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω ℓY hℓY ℓYt hℓYt db).2.2.2.1 →ₐ[ℂ]
      (blowupCoefficientRings (K := ℂ) ℂ Y.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω ℓY hℓY ℓYt hℓYt db).2.2.2.1)
    {S : Type} [CommRing S] [Module ℂ S]
    (p : (blowupCoefficientRings (K := ℂ) ℂ Y.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω ℓY hℓY ℓYt hℓYt db).2.2.2.1 →ₗ[ℂ] S)
    (hp_one : p 1 = 1)
    (hp_σ : ∀ x, p (σ₀ x) = p x)
    (hp_z : ∀ x, p (z * x) = 0)
    (hp_mul :
      let QW := (equivariantCurveLattice ℂ Y.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g).2.1.1
      let χx : QW →+ ℂ := (Int.castAddHom ℂ).comp
        ((Pi.evalAddMonoidHom (fun _ : Fin 3 => ℤ) 0).comp ((AddMonoidHom.snd _ _).comp QW.subtype))
      let χy : QW →+ ℂ := (Int.castAddHom ℂ).comp
        (((Pi.evalAddMonoidHom (fun _ : Fin 3 => ℤ) 1) + (Pi.evalAddMonoidHom (fun _ : Fin 3 => ℤ) 2)).comp
          ((AddMonoidHom.snd _ _).comp QW.subtype))
      ∀ x y, (ops.curveDerivation χx 0 x = 0 ∧ ops.curveDerivation χy 0 x = 0) ∨
        (ops.curveDerivation χx 0 y = 0 ∧ ops.curveDerivation χy 0 y = 0) →
        p (x * y) = p x * p y) :
    let 𝔸 := (blowupCoefficientRings (K := ℂ) ℂ Y.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω ℓY hℓY ℓYt hℓYt db).2.2.2.1
    let QW := (equivariantCurveLattice ℂ Y.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g).2.1.1
    let χx : QW →+ ℂ := (Int.castAddHom ℂ).comp
      ((Pi.evalAddMonoidHom (fun _ : Fin 3 => ℤ) 0).comp ((AddMonoidHom.snd _ _).comp QW.subtype))
    let χy : QW →+ ℂ := (Int.castAddHom ℂ).comp
      (((Pi.evalAddMonoidHom (fun _ : Fin 3 => ℤ) 1) + (Pi.evalAddMonoidHom (fun _ : Fin 3 => ℤ) 2)).comp
        ((AddMonoidHom.snd _ _).comp QW.subtype))
    let Good (x : 𝔸) : Prop := ops.curveDerivation χx 0 x = 0 ∧ ops.curveDerivation χy 0 x = 0
    let W0 := smoothCenterBlowupVariety Y I r hr hcodim
    let e0 := (quantumPoincareBasis W0 φQ0).1
    let e1 := (quantumPoincareBasis Y φQ1).1
    let e2 := (quantumPoincareBasis Z φQ2).1
    let W' := Hℂ[Y] × (Fin (r - 1) → Hℂ[Z])
    let bW : Module.Basis (Fin (L1 + 1) ⊕ Σ _ : Fin (r - 1), Fin (L2 + 1)) ℂ W' :=
      e1.prod (Pi.basis fun _ : Fin (r - 1) => e2)
    let eCod : ((Hℂ[Y] ⊗[ℂ] 𝔸) × (Fin (r - 1) → (Hℂ[Z] ⊗[ℂ] 𝔸))) ≃ₗ[ℂ] (𝔸 ⊗[ℂ] W') :=
      ((LinearEquiv.prodCongr (TensorProduct.comm ℂ Hℂ[Y] 𝔸)
          (LinearEquiv.piCongrRight fun _ => TensorProduct.comm ℂ Hℂ[Z] 𝔸)).trans
        (LinearEquiv.prodCongr (LinearEquiv.refl ℂ _)
          (TensorProduct.piRight ℂ ℂ 𝔸 (fun _ : Fin (r - 1) => Hℂ[Z])).symm)).trans
        (TensorProduct.prodRight ℂ ℂ 𝔸 Hℂ[Y] (Fin (r - 1) → Hℂ[Z])).symm
    let ΨC : 𝔸 ⊗[ℂ] Hℂ[W0] ≃ₗ[ℂ] 𝔸 ⊗[ℂ] W' := ((TensorProduct.comm ℂ 𝔸 Hℂ[W0]).trans D.2.2.1).trans eCod
    let P : Matrix (Fin (L1 + 1) ⊕ Σ _ : Fin (r - 1), Fin (L2 + 1)) (Fin (L0 + 1)) 𝔸 :=
      fun i j => (bW.baseChange 𝔸).repr (ΨC (e0.baseChange 𝔸 j)) i
    let Qmat : Matrix (Fin (L0 + 1)) (Fin (L1 + 1) ⊕ Σ _ : Fin (r - 1), Fin (L2 + 1)) 𝔸 :=
      fun i j => (e0.baseChange 𝔸).repr (ΨC.symm (bW.baseChange 𝔸 j)) i
    ∃ (M₀ : Matrix (Fin (L0 + 1)) (Fin (L0 + 1)) S)
      (M₁ : Matrix (Fin (L1 + 1)) (Fin (L1 + 1)) S)
      (M₂ : Fin (r - 1) → Matrix (Fin (L2 + 1)) (Fin (L2 + 1)) S)
      (MW : Matrix (Fin (L1 + 1) ⊕ Σ _ : Fin (r - 1), Fin (L2 + 1))
                   (Fin (L1 + 1) ⊕ Σ _ : Fin (r - 1), Fin (L2 + 1)) S),
      (∀ l j, M₀ l j = p (σ₀ ((e0.baseChange 𝔸).repr
        (sYt.1.2 (TensorProduct.comm ℂ Hℂ[W0] 𝔸
          (pullbackEulerField 𝔸 (DirectSum.of _ 2 (complexifiedTangentChernClass W0)) e0 eQ0 sYt.1.1))
          ((1 : 𝔸) ⊗ₜ[ℂ] e0 j)) l))) ∧
      (∀ l j, M₁ l j = p (σ₀ ((e1.baseChange 𝔸).repr
        (D.1.1.2 (TensorProduct.comm ℂ Hℂ[Y] 𝔸
          (pullbackEulerField 𝔸 (DirectSum.of _ 2 (complexifiedTangentChernClass Y)) e1 eQ1 D.1.1.1))
          ((1 : 𝔸) ⊗ₜ[ℂ] e1 j)) l))) ∧
      (∀ k l j, M₂ k l j = p (σ₀ ((e2.baseChange 𝔸).repr
        ((D.2.1 k).1.2 (TensorProduct.comm ℂ Hℂ[Z] 𝔸
          (pullbackEulerField 𝔸 (DirectSum.of _ 2 (complexifiedTangentChernClass Z)) e2 eQ2 (D.2.1 k).1.1))
          ((1 : 𝔸) ⊗ₜ[ℂ] e2 j)) l))) ∧
      (∀ i j, Good (P i j)) ∧ (∀ i j, Good (Qmat i j)) ∧
      Qmat.map p * P.map p = 1 ∧ P.map p * Qmat.map p = 1 ∧
      P.map p * M₀ = MW * P.map p ∧
      (∀ i₁ j₁, MW (Sum.inl i₁) (Sum.inl j₁) = M₁ i₁ j₁) ∧
      (∀ i₁ j₂, MW (Sum.inl i₁) (Sum.inr j₂) = 0) ∧
      (∀ i₂ j₁, MW (Sum.inr i₂) (Sum.inl j₁) = 0) ∧
      (∀ k k' i₂ j₂, MW (Sum.inr ⟨k', i₂⟩) (Sum.inr ⟨k, j₂⟩) =
        if k' = k then M₂ k i₂ j₂ else 0) := by
  intro 𝔸 QW χx χy Good W0 e0 e1 e2 W' bW eCod ΨC P Qmat
  let _ : TopologicalSpace 𝔸 := τA
  have hu0 : ∀ l, ops.zEuler (sYt.1.1 l) = 0 := by
    intro l
    rw [hsYt]
    exact ops.zEuler_b (jQ0 l)
  have hu1 : ∀ l, ops.zEuler (D.1.1.1 l) = 0 :=
    parameterSubstitution_zEuler_eq_zero Y Z I eZ r hr hcodim g ω NZ hNZ
      ℓY hℓY hiY ℓYt hℓYt hiYt db grading 𝒜 F A2 hA2 L2 φQ2 eQ2 hQ2 hunitQ2 jQ2 hjQ2 hjdeg2
      τA z a Q b hpres ops D.1
  have hu2 : ∀ k l, ops.zEuler ((D.2.1 k).1.1 l) = 0 := fun k =>
    parameterSubstitution_zEuler_eq_zero Y Z I eZ r hr hcodim g ω NZ hNZ
      ℓY hℓY hiY ℓYt hℓYt hiYt db grading 𝒜 F A2 hA2 L2 φQ2 eQ2 hQ2 hunitQ2 jQ2 hjQ2 hjdeg2
      τA z a Q b hpres ops (D.2.1 k)
  obtain ⟨E₀, hE₀⟩ := substitutionEuler_aLinear Y Z I eZ r hr hcodim g ω NZ hNZ
    ℓY hℓY hiY ℓYt hℓYt hiYt db grading 𝒜 F sYt
  obtain ⟨E₁, hE₁⟩ := substitutionEuler_aLinear Y Z I eZ r hr hcodim g ω NZ hNZ
    ℓY hℓY hiY ℓYt hℓYt hiYt db grading 𝒜 F D.1
  have hE₂_ex : ∀ k : Fin (r - 1),
      ∃ E₂k : 𝔸 ⊗[ℂ] Hℂ[Z] →ₗ[𝔸] 𝔸 ⊗[ℂ] Hℂ[Z],
        ∀ x, E₂k x = (D.2.1 k).1.2 (TensorProduct.comm ℂ Hℂ[Z] 𝔸
          (pullbackEulerField 𝔸 (DirectSum.of _ 2 (complexifiedTangentChernClass Z))
            e2 eQ2 (D.2.1 k).1.1)) x :=
    fun k => substitutionEuler_aLinear Y Z I eZ r hr hcodim g ω NZ hNZ
      ℓY hℓY hiY ℓYt hℓYt hiYt db grading 𝒜 F (D.2.1 k)
  choose E₂ hE₂ using hE₂_ex
  have hD_one : ops.curveDerivation χx 0 1 = 0 ∧ ops.curveDerivation χy 0 1 = 0 := by
    constructor
    · have h1 := ops.curveDerivation_mul χx 0 1 1
      rw [mul_one, one_mul] at h1
      have h2 := congrArg (fun u => u - ops.curveDerivation χx 0 1) h1
      simpa using h2.symm
    · have h1 := ops.curveDerivation_mul χy 0 1 1
      rw [mul_one, one_mul] at h1
      have h2 := congrArg (fun u => u - ops.curveDerivation χy 0 1) h1
      simpa using h2.symm
  have hXY' := (IritaniXYFreeClause_iff Y Z I eZ r hr hcodim g ω NZ hNZ ℓY hℓY hiY ℓYt hℓYt hiYt db
    grading 𝒜 F gKir hKir A1 hA1 A0 hA0 L1 φQ1 eQ1 hQ1 hunitQ1 jQ1 hjQ1 hjdeg1
    L0 φQ0 eQ0 hQ0 hunitQ0 jQ0 hjQ0 hjdeg0 A2 hA2 L2 φQ2 eQ2 hQ2 hunitQ2 jQ2 hjQ2 hjdeg2
    τA z a Q b hpres ops hg hstruct D).mp hXY
  have hD_comm : ∀ D' ∈ ({ops.curveDerivation χx 0, ops.curveDerivation χy 0} : Set (𝔸 →ₗ[ℂ] 𝔸)),
      ∀ y : Hℂ[W0] ⊗[ℂ] 𝔸,
        D.2.2.1 (LinearMap.lTensor _ D' y) =
          (LinearMap.lTensor _ D' (D.2.2.1 y).1,
            fun k => LinearMap.lTensor _ D' ((D.2.2.1 y).2 k)) := by
    intro D' hD' y
    rcases hD' with rfl | rfl
    · exact (hXY' χx (Set.mem_insert _ _)).2.2 y
    · exact (hXY' χy (Set.mem_insert_of_mem _ rfl)).2.2 y
  have hconn := IritaniConnectionClause.zClause Y Z I eZ r hr hcodim g ω NZ hNZ
    ℓY hℓY hiY ℓYt hℓYt hiYt db grading 𝒜 F gKir hKir A1 hA1 A0 hA0
    L1 φQ1 eQ1 hQ1 hunitQ1 jQ1 hjQ1 hjdeg1 L0 φQ0 eQ0 hQ0 hunitQ0 jQ0 hjQ0 hjdeg0
    A2 hA2 L2 φQ2 eQ2 hQ2 hunitQ2 jQ2 hjQ2 hjdeg2 τA z a Q b hpres ops hb sYt hg hstruct D hConn
  have hreg0 : ∀ f : Hℂ[W0] ⊗[ℂ] 𝔸, ∃ a₀ c₀ : 𝔸 ⊗[ℂ] Hℂ[W0],
      TensorProduct.comm ℂ Hℂ[W0] 𝔸 (iritaniZConnection W0 φQ0 eQ0 𝔸 db ops sYt.1.1 sYt.1.2 f) =
        z • a₀ - E₀ (TensorProduct.comm ℂ Hℂ[W0] 𝔸 f) + z • c₀ := fun f =>
    ⟨_, _, by
      rw [iritaniZConnection_regularFormula W0 φQ0 eQ0 𝔸 db ops sYt.1.1 sYt.1.2 hu0 f, ← hE₀]⟩
  have hreg1 : ∀ f : Hℂ[Y] ⊗[ℂ] 𝔸, ∃ a₁ c₁ : 𝔸 ⊗[ℂ] Hℂ[Y],
      TensorProduct.comm ℂ Hℂ[Y] 𝔸 (iritaniZConnection Y φQ1 eQ1 𝔸 db ops D.1.1.1 D.1.1.2 f) =
        z • a₁ - E₁ (TensorProduct.comm ℂ Hℂ[Y] 𝔸 f) + z • c₁ := fun f =>
    ⟨_, _, by
      rw [iritaniZConnection_regularFormula Y φQ1 eQ1 𝔸 db ops D.1.1.1 D.1.1.2 hu1 f, ← hE₁]⟩
  have hreg2 : ∀ (k : Fin (r - 1)) (f : Hℂ[Z] ⊗[ℂ] 𝔸), ∃ a₂ c₂ : 𝔸 ⊗[ℂ] Hℂ[Z],
      TensorProduct.comm ℂ Hℂ[Z] 𝔸
          (iritaniZConnection Z φQ2 eQ2 𝔸 db ops (D.2.1 k).1.1 (D.2.1 k).1.2 f) =
        z • a₂ - E₂ k (TensorProduct.comm ℂ Hℂ[Z] 𝔸 f) + z • c₂ := fun k f =>
    ⟨_, _, by
      rw [iritaniZConnection_regularFormula Z φQ2 eQ2 𝔸 db ops
        (D.2.1 k).1.1 (D.2.1 k).1.2 (hu2 k) f, ← hE₂]⟩
  have finish : ∀ {T V₀ V₁ V₂ : Type} [Ring T] [Algebra ℂ T]
      [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
      (b₀ : Module.Basis (Fin (L0 + 1)) ℂ V₀)
      (b₁ : Module.Basis (Fin (L1 + 1)) ℂ V₁)
      (b₂ : Module.Basis (Fin (L2 + 1)) ℂ V₂)
      (Ψ : V₀ ⊗[ℂ] T ≃ₗ[ℂ] (V₁ ⊗[ℂ] T) × (Fin (r - 1) → V₂ ⊗[ℂ] T))
      (hΨ : ∀ (f : T) (y : V₀ ⊗[ℂ] T),
        Ψ (LinearMap.lTensor _ (LinearMap.mulLeft ℂ f) y) =
          (LinearMap.lTensor _ (LinearMap.mulLeft ℂ f) (Ψ y).1,
            fun j => LinearMap.lTensor _ (LinearMap.mulLeft ℂ f) ((Ψ y).2 j)))
      (E₀' : T ⊗[ℂ] V₀ →ₗ[T] T ⊗[ℂ] V₀)
      (E₁' : T ⊗[ℂ] V₁ →ₗ[T] T ⊗[ℂ] V₁)
      (E₂' : Fin (r - 1) → (T ⊗[ℂ] V₂ →ₗ[T] T ⊗[ℂ] V₂))
      (z' : T) (σ' : T →ₐ[ℂ] T) (p' : T →ₗ[ℂ] S)
      (hp_one' : p' 1 = 1) (hp_σ' : ∀ x, p' (σ' x) = p' x) (hp_z' : ∀ x, p' (z' * x) = 0)
      (Good' : T → Prop) (hp_mul' : ∀ x y, Good' x ∨ Good' y → p' (x * y) = p' x * p' y)
      (D₁' D₂' : T →ₗ[ℂ] T) (hD_one' : D₁' 1 = 0 ∧ D₂' 1 = 0)
      (hGood_iff' : ∀ x, Good' x ↔ D₁' x = 0 ∧ D₂' x = 0)
      (hD_comm' : ∀ D' ∈ ({D₁', D₂'} : Set (T →ₗ[ℂ] T)), ∀ y : V₀ ⊗[ℂ] T,
        Ψ (LinearMap.lTensor _ D' y) =
          (LinearMap.lTensor _ D' (Ψ y).1, fun k => LinearMap.lTensor _ D' ((Ψ y).2 k)))
      (zXt' : V₀ ⊗[ℂ] T → V₀ ⊗[ℂ] T)
      (zX' : V₁ ⊗[ℂ] T → V₁ ⊗[ℂ] T)
      (zZ' : Fin (r - 1) → V₂ ⊗[ℂ] T → V₂ ⊗[ℂ] T)
      (hconn' : ∀ f, Ψ (zXt' f) = (zX' (Ψ f).1, fun k => zZ' k ((Ψ f).2 k)))
      (hreg0' : ∀ f, ∃ a₀ c₀ : T ⊗[ℂ] V₀,
        TensorProduct.comm ℂ V₀ T (zXt' f) = z' • a₀ - E₀' (TensorProduct.comm ℂ V₀ T f) + z' • c₀)
      (hreg1' : ∀ f, ∃ a₁ c₁ : T ⊗[ℂ] V₁,
        TensorProduct.comm ℂ V₁ T (zX' f) = z' • a₁ - E₁' (TensorProduct.comm ℂ V₁ T f) + z' • c₁)
      (hreg2' : ∀ k f, ∃ a₂ c₂ : T ⊗[ℂ] V₂,
        TensorProduct.comm ℂ V₂ T (zZ' k f) = z' • a₂ - E₂' k (TensorProduct.comm ℂ V₂ T f) + z' • c₂)
      (act₀ : T ⊗[ℂ] V₀ → T ⊗[ℂ] V₀) (hE₀' : ∀ x, E₀' x = act₀ x)
      (act₁ : T ⊗[ℂ] V₁ → T ⊗[ℂ] V₁) (hE₁' : ∀ x, E₁' x = act₁ x)
      (act₂ : Fin (r - 1) → T ⊗[ℂ] V₂ → T ⊗[ℂ] V₂) (hE₂' : ∀ k x, E₂' k x = act₂ k x),
      let W'' := V₁ × (Fin (r - 1) → V₂)
      let bW' : Module.Basis (Fin (L1 + 1) ⊕ Σ _ : Fin (r - 1), Fin (L2 + 1)) ℂ W'' :=
        b₁.prod (Pi.basis fun _ : Fin (r - 1) => b₂)
      let eCod' : ((V₁ ⊗[ℂ] T) × (Fin (r - 1) → (V₂ ⊗[ℂ] T))) ≃ₗ[ℂ] (T ⊗[ℂ] W'') :=
        ((LinearEquiv.prodCongr (TensorProduct.comm ℂ V₁ T)
            (LinearEquiv.piCongrRight fun _ => TensorProduct.comm ℂ V₂ T)).trans
          (LinearEquiv.prodCongr (LinearEquiv.refl ℂ _)
            (TensorProduct.piRight ℂ ℂ T (fun _ : Fin (r - 1) => V₂)).symm)).trans
          (TensorProduct.prodRight ℂ ℂ T V₁ (Fin (r - 1) → V₂)).symm
      let ΨC' : T ⊗[ℂ] V₀ ≃ₗ[ℂ] T ⊗[ℂ] W'' := ((TensorProduct.comm ℂ T V₀).trans Ψ).trans eCod'
      let P' : Matrix (Fin (L1 + 1) ⊕ Σ _ : Fin (r - 1), Fin (L2 + 1)) (Fin (L0 + 1)) T :=
        fun i j => (bW'.baseChange T).repr (ΨC' (b₀.baseChange T j)) i
      let Q' : Matrix (Fin (L0 + 1)) (Fin (L1 + 1) ⊕ Σ _ : Fin (r - 1), Fin (L2 + 1)) T :=
        fun i j => (b₀.baseChange T).repr (ΨC'.symm (bW'.baseChange T j)) i
      ∃ (M₀ : Matrix (Fin (L0 + 1)) (Fin (L0 + 1)) S)
        (M₁ : Matrix (Fin (L1 + 1)) (Fin (L1 + 1)) S)
        (M₂ : Fin (r - 1) → Matrix (Fin (L2 + 1)) (Fin (L2 + 1)) S)
        (MW : Matrix (Fin (L1 + 1) ⊕ Σ _ : Fin (r - 1), Fin (L2 + 1))
                     (Fin (L1 + 1) ⊕ Σ _ : Fin (r - 1), Fin (L2 + 1)) S),
        (∀ l j, M₀ l j = p' (σ' ((b₀.baseChange T).repr (act₀ ((1 : T) ⊗ₜ[ℂ] b₀ j)) l))) ∧
        (∀ l j, M₁ l j = p' (σ' ((b₁.baseChange T).repr (act₁ ((1 : T) ⊗ₜ[ℂ] b₁ j)) l))) ∧
        (∀ k l j, M₂ k l j = p' (σ' ((b₂.baseChange T).repr (act₂ k ((1 : T) ⊗ₜ[ℂ] b₂ j)) l))) ∧
        (∀ i j, Good' (P' i j)) ∧ (∀ i j, Good' (Q' i j)) ∧
        Q'.map p' * P'.map p' = 1 ∧ P'.map p' * Q'.map p' = 1 ∧
        P'.map p' * M₀ = MW * P'.map p' ∧
        (∀ i₁ j₁, MW (Sum.inl i₁) (Sum.inl j₁) = M₁ i₁ j₁) ∧
        (∀ i₁ j₂, MW (Sum.inl i₁) (Sum.inr j₂) = 0) ∧
        (∀ i₂ j₁, MW (Sum.inr i₂) (Sum.inl j₁) = 0) ∧
        (∀ k k' i₂ j₂, MW (Sum.inr ⟨k', i₂⟩) (Sum.inr ⟨k, j₂⟩) =
          if k' = k then M₂ k i₂ j₂ else 0) := by
    intro T V₀ V₁ V₂ _ _ _ _ _ _ _ _ b₀ b₁ b₂ Ψ hΨ E₀' E₁' E₂' z' σ' p' hp_one' hp_σ' hp_z'
      Good' hp_mul' D₁' D₂' hD_one' hGood_iff' hD_comm' zXt' zX' zZ' hconn' hreg0' hreg1' hreg2'
      act₀ hE₀' act₁ hE₁' act₂ hE₂' W'' bW' eCod' ΨC' P' Q'
    have hInter' : ∀ j : Fin (L0 + 1),
        ∃ (r₀ : T ⊗[ℂ] V₀) (r₁ : T ⊗[ℂ] V₁) (r₂ : Fin (r - 1) → T ⊗[ℂ] V₂),
          (TensorProduct.comm ℂ V₁ T
              (Ψ (TensorProduct.comm ℂ T V₀ (z' • r₀ - E₀' (b₀.baseChange T j)))).1,
            fun k => TensorProduct.comm ℂ V₂ T
              ((Ψ (TensorProduct.comm ℂ T V₀ (z' • r₀ - E₀' (b₀.baseChange T j)))).2 k)) =
          (z' • r₁ - E₁' (TensorProduct.comm ℂ V₁ T (Ψ (b₀ j ⊗ₜ[ℂ] 1)).1),
            fun k => z' • r₂ k - E₂' k (TensorProduct.comm ℂ V₂ T ((Ψ (b₀ j ⊗ₜ[ℂ] 1)).2 k))) := by
      intro j
      let f0 : V₀ ⊗[ℂ] T := b₀ j ⊗ₜ[ℂ] (1 : T)
      obtain ⟨a₀, c₀, ha0⟩ := hreg0' f0
      obtain ⟨a₁, c₁, ha1⟩ := hreg1' (Ψ f0).1
      choose a₂ c₂ ha2 using fun k => hreg2' k ((Ψ f0).2 k)
      refine ⟨a₀ + c₀, a₁ + c₁, fun k => a₂ k + c₂ k, ?_⟩
      have hcomm_f0 : TensorProduct.comm ℂ V₀ T f0 = b₀.baseChange T j := by
        rw [Module.Basis.baseChange_apply]; rfl
      have hcancel : ∀ x : T ⊗[ℂ] V₀,
          TensorProduct.comm ℂ V₀ T (TensorProduct.comm ℂ T V₀ x) = x := by
        intro x
        induction x using TensorProduct.inductionOn with
        | tmul t v => rfl
        | add x y hx hy => rw [map_add, map_add, hx, hy]
      have hz0 : zXt' f0 = TensorProduct.comm ℂ T V₀ (z' • (a₀ + c₀) - E₀' (b₀.baseChange T j)) := by
        apply (TensorProduct.comm ℂ V₀ T).injective
        rw [hcancel, ha0, hcomm_f0, smul_add]
        abel
      have hc0 := hconn' f0
      rw [hz0] at hc0
      apply Prod.ext
      · dsimp only
        rw [congrArg Prod.fst hc0, ha1, smul_add]
        abel
      · funext k
        dsimp only
        rw [congrFun (congrArg Prod.snd hc0) k, ha2 k, smul_add]
        abel
    have habs := ambientEulerIntertwining_abstract b₀ b₁ b₂ Ψ hΨ E₀' E₁' E₂' z' p'
      hp_one' hp_z' Good' hp_mul' D₁' D₂' hD_one' hGood_iff' hD_comm' hInter'
    rcases habs with ⟨hGoodP, hGoodQ, hQP, hPQ, hPK, hKW₁₁, hKW₁₂, hKW₂₁, hKW₂₂⟩
    refine ⟨_, _, _, _, ?_, ?_, ?_, hGoodP, hGoodQ, hQP, hPQ, hPK, hKW₁₁, hKW₁₂, hKW₂₁, hKW₂₂⟩
    · intro l j
      change p' ((b₀.baseChange T).repr (E₀' (b₀.baseChange T j)) l) = _
      rw [Module.Basis.baseChange_apply, hE₀', hp_σ']
    · intro l j
      change p' ((b₁.baseChange T).repr (E₁' (b₁.baseChange T j)) l) = _
      rw [Module.Basis.baseChange_apply, hE₁', hp_σ']
    · intro k l j
      change p' ((b₂.baseChange T).repr (E₂' k (b₂.baseChange T j)) l) = _
      rw [Module.Basis.baseChange_apply, hE₂', hp_σ']
  have hres := finish e0 e1 e2 D.2.2.1 D.2.2.2 E₀ E₁ E₂ z σ₀ p hp_one hp_σ hp_z Good hp_mul
    (ops.curveDerivation χx 0) (ops.curveDerivation χy 0) hD_one (fun _ => Iff.rfl)
    hD_comm _ _ _ hconn hreg0 hreg1 hreg2 _ hE₀ _ hE₁ _ hE₂
  exact hres

end

end HodgeAtoms
