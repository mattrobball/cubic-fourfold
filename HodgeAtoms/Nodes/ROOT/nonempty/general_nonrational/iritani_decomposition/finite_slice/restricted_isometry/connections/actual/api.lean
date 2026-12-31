module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.presented
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.presented
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.presented_along
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.presented_along
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.actual_pullback_intertwining
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.actual_pullback_intertwining
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.actual_pullback_intertwining_along
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.actual_pullback_intertwining_along
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.three_blocks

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

/-- The horizontal equations and the Euler combinations in every presentation along the given
family of identifications imply all three connection equations for the actual finite slice. -/
theorem finiteSliceActualAlong_of_presentedAlong
    {Index : AlgCat.{0} ℂ → AlgCat.{0} ℂ → Sort u}
    (comparison : ∀ A B : AlgCat.{0} ℂ, Index A B → (A ≃ₐ[ℂ] B))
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
    (tX : (Σ q, ιX q) → Rτ) (tZ : Fin (r - 1) → (Σ q, ιZ q) → Rτ)
    (hh : finiteSlicePresentedAlong comparison (fun b v ψ B C D E _ _ => finiteSliceHorizontal b v ψ B C D E)
      X I r hr codimension g h bX bZ τIndex dτ ω bXt Rτ zτ aτ Qτ bτ opsτ ψB ψC tX tZ)
    (he : finiteSlicePresentedAlong comparison finiteSliceEulerColumns
      X I r hr codimension g h bX bZ τIndex dτ ω bXt Rτ zτ aτ Qτ bτ opsτ ψB ψC tX tZ) :
    finiteSliceActualPullbackIntertwiningAlong comparison X I r hr codimension g h bX bZ τIndex dτ ω bXt Rτ zτ aτ Qτ bτ opsτ ψB ψC tX tZ := by
  delta finiteSliceActualPullbackIntertwiningAlong
  delta finiteSlicePresentedAlong at hh he
  intro NX Λ lat D IX IZ Xt cn Ξ₀ basisX basisZ basisT g₀ hg₀ lat₀
    ℓX hℓX hiX ℓXt hℓXt hiXt 𝔸 gr instG instS 𝒜 instA Fil AX hAX AXt hAXt
    LX φXq eXq hφXq hunitXq jX hjX hdX LXt φXtq eXtq hφXtq hunitXtq jXt hjXt hdXt
    AZ hAZ LZ φZq eZq hφZq hunitZq jZ hjZ hdZ τ𝔸 z𝔸 a𝔸 Q𝔸 b𝔸 hpres ops hbgrade
    pXt pX pZ ε w4 χ wgt hcont hz ha hQ hb hbulk hdiv hpar href heul hT hX hZ pull
  with_reducible_and_instances
    extract_lets -descend at hh
    have h₁ := @hh g₀ hg₀ ℓX hℓX hiX ℓXt hℓXt hiXt gr instG instS 𝒜 instA Fil AX hAX AXt hAXt
      LX φXq eXq hφXq hunitXq jX hjX hdX LXt φXtq eXtq hφXtq hunitXtq jXt hjXt hdXt
      AZ hAZ LZ φZq eZq hφZq hunitZq jZ hjZ hdZ τ𝔸 z𝔸 a𝔸 Q𝔸 b𝔸 hpres ops hbgrade
      pXt pX pZ ε hcont hz ha hQ hb hbulk hdiv hpar href heul hT hX hZ
    extract_lets -descend at h₁
    extract_lets -descend at he
    have e₁ := @he g₀ hg₀ ℓX hℓX hiX ℓXt hℓXt hiXt gr instG instS 𝒜 instA Fil AX hAX AXt hAXt
      LX φXq eXq hφXq hunitXq jX hjX hdX LXt φXtq eXtq hφXtq hunitXtq jXt hjXt hdXt
      AZ hAZ LZ φZq eZq hφZq hunitZq jZ hjZ hdZ τ𝔸 z𝔸 a𝔸 Q𝔸 b𝔸 hpres ops hbgrade
      pXt pX pZ ε hcont hz ha hQ hb hbulk hdiv hpar href heul hT hX hZ
    extract_lets -descend at e₁
    apply finiteSlice_three_blocks
    · exact h₁
    · exact e₁

/-- The horizontal equations and the Euler combinations in every presentation
imply all three connection equations for the actual finite slice. -/
theorem finiteSliceActual_of_presented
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
    (tX : (Σ q, ιX q) → Rτ) (tZ : Fin (r - 1) → (Σ q, ιZ q) → Rτ)
    (hh : finiteSlicePresented (fun b v ψ B C D E _ _ => finiteSliceHorizontal b v ψ B C D E)
      X I r hr codimension g h bX bZ τIndex dτ ω bXt Rτ zτ aτ Qτ bτ opsτ ψB ψC tX tZ)
    (he : finiteSlicePresented finiteSliceEulerColumns
      X I r hr codimension g h bX bZ τIndex dτ ω bXt Rτ zτ aτ Qτ bτ opsτ ψB ψC tX tZ) :
    finiteSliceActualPullbackIntertwining X I r hr codimension g h bX bZ τIndex dτ ω bXt Rτ zτ aτ Qτ bτ opsτ ψB ψC tX tZ := by
  delta finiteSliceActualPullbackIntertwining
  delta finiteSlicePresented at hh he
  exact finiteSliceActualAlong_of_presentedAlong _ X I r hr codimension g h bX bZ τIndex dτ ω bXt
    Rτ zτ aτ Qτ bτ opsτ ψB ψC tX tZ hh he

end

end HodgeAtoms
