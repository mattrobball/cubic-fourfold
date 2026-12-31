module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.dolbeault_sheaf_complex
public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.LineBundle.Basic
import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.local_dolbeault_exactness.holomorphic_augmentation.evaluation_map
import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.local_dolbeault_exactness.holomorphic_augmentation.kernel_to_holomorphic
import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.local_dolbeault_exactness.holomorphic_augmentation.holomorphic_to_kernel
public import HodgeAtoms.Nodes.«def».«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.holomorphic_exterior_bundle.concept_holomorphic_exterior_cotangent_bundle_public.normedAddCommGroup
public import Mathlib.CategoryTheory.FintypeCat


@[expose] public section

open CategoryTheory TopologicalSpace Opposite
open scoped Manifold ContDiff HodgeAtoms.ExteriorPower

/-- Alternating evaluation of holomorphic sections of the exterior cotangent bundle is an
injective map of sheaves of complex vector spaces into smooth `(p,0)`-forms, and on every open
its image is exactly the kernel of `∂̄`. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.local_dolbeault_exactness.holomorphic_augmentation"]
theorem HodgeAtoms.dolbeaultHolomorphicAugmentation
    (n p : ℕ) (Y : Type) [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace (Fin n → ℂ) Y] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω Y] :
    let B := HodgeAtoms.holomorphicExteriorCotangentBundle n p
      (E := Fin n → ℂ) (by simp) Y
    let Z := B.1
    letI : Z.IsContMDiff (modelWithCornersSelf ℂ (Fin n → ℂ)) ω := ⟨B.2.1⟩
    let G := TauCeti.holomorphicSectionSheaf 𝓘(ℂ, Fin n → ℂ)
      (⋀[ℂ]^p ((Fin n → ℂ) →L[ℂ] ℂ)) Z.Fiber
    let D := HodgeAtoms.dolbeaultSheafComplex (E := Fin n → ℂ) Y p
    ∃ eᵥ : G ⟶ D.X 0,
      (∀ (U : Opens Y) (s : G.obj.obj (op U)) (x : U) (v : Fin p → (Fin n → ℂ)),
        ((eᵥ.hom.app (op U) s).val.val x v) =
          (HodgeAtoms.exteriorCotangentToAlternating (E := Fin n → ℂ) p
            (TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin n → ℂ)
              (⋀[ℂ]^p ((Fin n → ℂ) →L[ℂ] ℂ)) Z.Fiber s x)) v) ∧
      (∀ U : Opens Y, Function.Injective (eᵥ.hom.app (op U))) ∧
      (∀ (U : Opens Y) (α : (D.X 0).obj.obj (op U)),
        (D.d 0 1).hom.app (op U) α = 0 ↔ ∃ s, eᵥ.hom.app (op U) s = α) := by
  obtain ⟨eᵥ, h_eval, h_inj⟩ :=
    HodgeAtoms.dolbeaultHolomorphicAugmentationEvaluationMap n p Y
  refine ⟨eᵥ, h_eval, h_inj, ?_⟩
  intro U α
  constructor
  · intro h
    exact HodgeAtoms.dolbeaultHolomorphicAugmentationKernelToHolomorphic
      n p Y eᵥ h_eval U α h
  · rintro ⟨s, hs⟩
    rw [← hs]
    exact HodgeAtoms.dolbeaultHolomorphicAugmentationHolomorphicToKernel
      n p Y eᵥ h_eval U s

end
