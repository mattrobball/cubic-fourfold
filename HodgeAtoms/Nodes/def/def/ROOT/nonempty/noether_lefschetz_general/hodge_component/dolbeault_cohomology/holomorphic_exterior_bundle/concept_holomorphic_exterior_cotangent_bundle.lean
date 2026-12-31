module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Geometry.Manifold.Complex
public import TauCeti.Analysis.Normed.Module.Alternating.Dual
public import TauCeti.LinearAlgebra.ExteriorPower.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.FiniteRank.ExteriorPower
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.holomorphic_exterior_bundle.holomorphic_transition_regularity.operator_valued_regularity
public import HodgeAtoms.Nodes.«def».«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.holomorphic_exterior_bundle.concept_holomorphic_exterior_cotangent_bundle_public.normedAddCommGroup

@[expose] public section

open Bundle Set
open scoped Bundle Manifold

universe u v

namespace HodgeAtoms.ExteriorPower



end HodgeAtoms.ExteriorPower

open scoped HodgeAtoms.ExteriorPower



@[blueprint "def.def.ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.holomorphic_exterior_bundle.concept_holomorphic_exterior_cotangent_bundle.exterior_transition_precomposition_compatibility"]
theorem HodgeAtoms.exteriorPairingTransitionPrecomposition
    (p : ℕ) {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (D : E →L[ℂ] E)
    (g : (E →L[ℂ] ℂ) →L[ℂ] (E →L[ℂ] ℂ))
    (hg : ∀ φ, g φ = φ.comp D)
    (e : (⋀[ℂ]^p (E →L[ℂ] ℂ)) ≃ₗ[ℂ] (E [⋀^Fin p]→L[ℂ] ℂ))
    (he : ∀ (φ : Fin p → E →L[ℂ] ℂ) (v : Fin p → E),
      e (exteriorPower.ιMulti ℂ p φ) v =
        exteriorPower.pairingDual ℂ E p
          (exteriorPower.ιMulti ℂ p (fun i => (φ i).toLinearMap))
          (exteriorPower.ιMulti ℂ p v)) :
    ∀ w : ⋀[ℂ]^p (E →L[ℂ] ℂ),
      e (exteriorPower.map p g.toLinearMap w) =
        (e w).compContinuousLinearMap D := by
  intro w
  have hw : w ∈ Submodule.span ℂ (Set.range (exteriorPower.ιMulti ℂ p)) := by
    rw [exteriorPower.ιMulti_span]
    trivial
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨φ, rfl⟩ := hx
    ext v
    simp only [exteriorPower.map_apply_ιMulti, he,
      ContinuousAlternatingMap.compContinuousLinearMap_apply,
      exteriorPower.pairingDual_ιMulti_ιMulti]
    congr 1
    ext i j
    simp [hg]
  | zero =>
    ext v
    simp [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  | add x y _ _ ihx ihy =>
    ext v
    simpa only [map_add, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.compContinuousLinearMap_apply] using
      congrArg₂ (· + ·) (congrArg (fun f => f v) ihx) (congrArg (fun f => f v) ihy)
  | smul a x _ ihx =>
    ext v
    simpa only [map_smul, ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.compContinuousLinearMap_apply] using
      congrArg (fun z => a • z) (congrArg (fun f => f v) ihx)


@[blueprint "def.def.ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.holomorphic_exterior_bundle.concept_holomorphic_exterior_cotangent_bundle.cotangent_exterior_transition_smoothness"]
theorem HodgeAtoms.cotangentExteriorTransitionSmoothness
    (p : ℕ) {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E]
    (Y : Type v) [TopologicalSpace Y] [ChartedSpace E Y]
    [IsManifold (modelWithCornersSelf ℂ E) ⊤ Y] :
    let I : ModelWithCorners ℂ E E := modelWithCornersSelf ℂ E
    let C : Y → Type _ := fun _ => ℂ
    let P := Bundle.ContinuousLinearMap.vectorPrebundle (RingHom.id ℂ) E
      (TangentSpace I : Y → Type _) ℂ C
    let F := E →L[ℂ] ℂ
    let W := ⋀[ℂ]^p F
    let ι := {e : Pretrivialization F
      (π F (fun y : Y => TangentSpace I y →L[ℂ] ℂ)) //
        e ∈ P.pretrivializationAtlas}
    let G : ι → ι → Y → W →ₗ[ℂ] W := fun i j y =>
      exteriorPower.map p (P.coordChange i.2 j.2 y).toLinearMap
    ∀ (i j : ι),
      ContMDiffOn I (𝓘(ℂ, W →L[ℂ] W)) ⊤
        (fun y => (G i j y).toContinuousLinearMap) (i.1.baseSet ∩ j.1.baseSet) :=
  HodgeAtoms.operatorValuedTransitionRegularity (Module.finrank ℂ E) p rfl Y
    (Module.finBasis ℂ _)






end
