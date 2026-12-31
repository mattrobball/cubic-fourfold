module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Complex
public import TauCeti.Geometry.Symplectic.Manifold.Kahler
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hodge_decomposition.native_dolbeault
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.comparison_bijective.child1
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.api

@[expose] public section

open scoped Manifold ContDiff
open TauCeti

namespace HodgeAtoms


private theorem equivMapOfInjective_symm_trans_apply
    {M N D : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    [AddCommGroup D] [Module ℂ D]
    (f : M →ₗ[ℂ] N) (hf : Function.Injective f) (P : Submodule ℂ M)
    (eD : P ≃ₗ[ℂ] D) (x : M) (hx : x ∈ P) (hy : f x ∈ P.map f) :
    ((Submodule.equivMapOfInjective f hf P).symm.trans eD) ⟨f x, hy⟩ = eD ⟨x, hx⟩ := by
  have h : Submodule.equivMapOfInjective f hf P ⟨x, hx⟩ = ⟨f x, hy⟩ := Subtype.ext rfl
  exact congrArg eD ((Submodule.equivMapOfInjective f hf P).symm_apply_eq.mpr h.symm)

/-- The Dolbeault clause of the Hodge decomposition on a compact Kähler manifold: each singular
Hodge piece `H^{p,q}(Y)` is complex-linearly equivalent to Dolbeault cohomology, sending the
integrated de Rham class of every closed `(p,q)`-form to its Dolbeault class. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hodge_component.hodge_decomposition.dolbeault_clause"]
theorem hodgeDecompositionDolbeaultClause
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [FiniteDimensional ℝ E]
    (Y : Type) [TopologicalSpace Y] [T2Space Y] [ChartedSpace E Y]
    [IsManifold 𝓘(ℂ, E) ω Y] [instR : IsManifold 𝓘(ℝ, E) ∞ Y] [CompactSpace Y]
    (σ : SmoothTwoForm 𝓘(ℝ, E) Y)
    (hσ : σ.IsKahler (SmoothAlmostComplexStructure.ofComplexManifold E Y)) (p q : ℕ) :
    ∃ e : (HodgeAtoms.deRhamClass (E := E) Y).2 p q ≃ₗ[ℂ]
        TauCeti.dolbeaultCohomology E Y ℂ p q,
      ∀ (φ : complexClosedForms 𝓘(ℝ, E) Y (p + q))
        (hφ : φ.val ∈ (SmoothAlmostComplexStructure.ofComplexManifold E Y).typeForms (F := ℂ) p q),
        ∃ (hDolbeault : (⟨φ.val, hφ⟩ :
              (SmoothAlmostComplexStructure.ofComplexManifold E Y).typeForms (F := ℂ) p q) ∈
            Dolbeault.closedForms E Y ℂ p q)
          (hHodge : complexDeRhamComparison 𝓘(ℝ, E) Y (p + q)
              (complexDeRhamCohomology.mk 𝓘(ℝ, E) (p + q) φ) ∈
            (HodgeAtoms.deRhamClass (E := E) Y).2 p q),
          e ⟨complexDeRhamComparison 𝓘(ℝ, E) Y (p + q)
              (complexDeRhamCohomology.mk 𝓘(ℝ, E) (p + q) φ), hHodge⟩ =
            TauCeti.dolbeaultCohomology.mk p q ⟨⟨φ.val, hφ⟩, hDolbeault⟩ := by
  have hR : instR = TauCeti.ComplexManifold.isManifold_real (n := ∞) (E := E) (X := Y) :=
    Subsingleton.elim _ _
  subst hR
  have : IsManifold 𝓘(ℝ, E) ∞ Y :=
    TauCeti.ComplexManifold.isManifold_real (n := ∞) (E := E) (X := Y)
  have : SecondCountableTopology Y :=
    ChartedSpace.secondCountable_of_sigmaCompact (H := E) (M := Y)
  obtain ⟨eD, heD⟩ := hodgePieceDolbeaultEquiv σ hσ p q
  let J := SmoothAlmostComplexStructure.ofComplexManifold E Y
  let P := complexDeRhamCohomology.hodgePiece J (p + q) p q
  let intMap := complexDeRhamComparison 𝓘(ℝ, E) Y (p + q)
  have hinj : Function.Injective intMap :=
    (integrationComparison_bijective_degrees (E := E) Y (p + q)).1
  rw [HodgeAtoms.deRhamClass_snd_eq_map_hodgePiece]
  refine ⟨(Submodule.equivMapOfInjective intMap hinj P).symm.trans eD, fun φ hφ => ?_⟩
  obtain ⟨hD, hEq⟩ := heD φ hφ
  have hmem : complexDeRhamCohomology.mk 𝓘(ℝ, E) (p + q) φ ∈ P :=
    complexDeRhamCohomology.mk_mem_hodgePiece J ((J.mem_typeForms p q φ.val).1 hφ)
  have hHodge : intMap (complexDeRhamCohomology.mk 𝓘(ℝ, E) (p + q) φ) ∈ P.map intMap :=
    ⟨complexDeRhamCohomology.mk 𝓘(ℝ, E) (p + q) φ, hmem, rfl⟩
  refine ⟨hD, hHodge, ?_⟩
  exact (equivMapOfInjective_symm_trans_apply intMap hinj P eD _ hmem hHodge).trans hEq

end HodgeAtoms
