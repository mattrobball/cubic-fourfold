module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.concept.smooth_exponential_sequence_and_transition_class.smooth_line_bundle_transition_class
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import HodgeAtoms.Nodes.def.concept.smooth_exponential_sequence_and_transition_class.child4
import HodgeAtoms.Nodes.def.concept.smooth_exponential_sequence_and_transition_class.smooth_line_bundle_transition_class.transition_cocycle
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.zero_locus_class.exponential_sequence_c1_singular_comparison.smooth_exponential_boundary_is_euler_class.classifying_transfer_boundary_naturality.frame_change
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.zero_locus_class.exponential_sequence_c1_singular_comparison.smooth_exponential_boundary_is_euler_class.classifying_transfer_boundary_naturality.smooth_frame_change
import TauCeti.Geometry.Manifold.VectorBundle.MaximalAtlas
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import SymplecticGeometry.Geometry.Manifold.Algebra.Inv

public section

open CategoryTheory TopologicalSpace Opposite Bundle
open TopCat.Presheaf
open scoped ContDiff Manifold

attribute [local instance 10000] NormedSpace.complexToReal

namespace HodgeAtoms

/-- Pointwise gauge relation for two line bundles related by a fibrewise isomorphism:
sections whose values are the frame-change coefficients gauge the second bundle's
coordinate-change sections to the first bundle's, on the common refinement. -/
theorem gaugeRelation_eq_of_frameChange
    (d : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (Fin d → ℝ) M]
    [IsManifold 𝓘(ℝ, Fin d → ℝ) ∞ M]
    (E : M → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E]
    [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ, Fin d → ℝ)]
    (E' : M → Type) [∀ x, AddCommGroup (E' x)] [∀ x, Module ℂ (E' x)]
    [∀ x, TopologicalSpace (E' x)] [TopologicalSpace (TotalSpace ℂ E')]
    [FiberBundle ℂ E'] [VectorBundle ℂ ℂ E'] [VectorBundle ℝ ℂ E']
    [ContMDiffVectorBundle ∞ ℂ E' 𝓘(ℝ, Fin d → ℝ)]
    (φ : ∀ x, E x ≃ₗ[ℂ] E' x) :
    let S := smoothSheafCommRing 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, ℂ) M ℂ
    let F := (CategoryTheory.Sheaf.additiveUnitsFunctor
      (Opens.grothendieckTopology (TopCat.of M))).obj S
    let UE : M → Opens M := fun x =>
      ⟨(trivializationAt ℂ E x).baseSet, (trivializationAt ℂ E x).open_baseSet⟩
    let UE' : M → Opens M := fun x =>
      ⟨(trivializationAt ℂ E' x).baseSet, (trivializationAt ℂ E' x).open_baseSet⟩
    let V : M → Opens M := fun i => UE i ⊓ UE' i
    ∀ (s : ∀ i : M, F.obj.obj (op (V i)))
      (p₁ p₂ : ∀ v w : M, F.obj.obj (op (V v ⊓ V w))),
      (∀ (i : M) (y : ↥(V i)), ((Additive.toMul (s i)).val).1 y =
        (trivializationAt ℂ E' i).linearEquivAt ℂ y.1 y.2.2
          (φ y.1 (((trivializationAt ℂ E i).linearEquivAt ℂ y.1 y.2.1).symm 1))) →
      (∀ (v w : M) (x : ↥(V v ⊓ V w)), ((Additive.toMul (p₁ v w)).val).1 x =
        (trivializationAt ℂ E' v).coordChangeL ℂ (trivializationAt ℂ E' w) x.1 1) →
      (∀ (v w : M) (x : ↥(V v ⊓ V w)), ((Additive.toMul (p₂ v w)).val).1 x =
        (trivializationAt ℂ E v).coordChangeL ℂ (trivializationAt ℂ E w) x.1 1) →
      ∀ v w : M,
        F.obj.map (homOfLE (show V v ⊓ V w ≤ V v from inf_le_left)).op (s v) + p₁ v w -
          F.obj.map (homOfLE (show V v ⊓ V w ≤ V w from inf_le_right)).op (s w) =
          p₂ v w := by
  intro S F UE UE' V s p₁ p₂ hsChar hp₁Char hp₂Char v w
  refine Units.ext (ContMDiffMap.ext fun x => ?_)
  have hfc := (classifyingTransferBoundaryNaturalityFrameChange φ
    (ei := trivializationAt ℂ E v) (ej := trivializationAt ℂ E w)
    (ki := trivializationAt ℂ E' v) (kj := trivializationAt ℂ E' w)
    x.2.1.1 x.2.2.1 x.2.1.2 x.2.2.2).2
  have hfne := (classifyingTransferBoundaryNaturalityFrameChange φ
    (ei := trivializationAt ℂ E w) (ej := trivializationAt ℂ E w)
    (ki := trivializationAt ℂ E' w) (kj := trivializationAt ℂ E' w)
    x.2.2.1 x.2.2.1 x.2.2.2 x.2.2.2).1
  have hmapv : (F.obj.map (homOfLE (show V v ⊓ V w ≤ V v from inf_le_left)).op).hom
        (s v) =
      Additive.ofMul (Units.map
        ((S.obj.map (homOfLE (show V v ⊓ V w ≤ V v from inf_le_left)).op).hom.toMonoidHom)
        (Additive.toMul (s v))) :=
    CategoryTheory.Sheaf.additiveUnitsFunctor_obj_map_apply
      (Opens.grothendieckTopology (TopCat.of M)) S _ _
  have hmapw : (F.obj.map (homOfLE (show V v ⊓ V w ≤ V w from inf_le_right)).op).hom
        (s w) =
      Additive.ofMul (Units.map
        ((S.obj.map (homOfLE (show V v ⊓ V w ≤ V w from inf_le_right)).op).hom.toMonoidHom)
        (Additive.toMul (s w))) :=
    CategoryTheory.Sheaf.additiveUnitsFunctor_obj_map_apply
      (Opens.grothendieckTopology (TopCat.of M)) S _ _
  change ((Additive.toMul ((F.obj.map (homOfLE (show V v ⊓ V w ≤ V v from
        inf_le_left)).op).hom (s v) + p₁ v w -
      (F.obj.map (homOfLE (show V v ⊓ V w ≤ V w from inf_le_right)).op).hom
        (s w))).val).1 x =
    ((Additive.toMul (p₂ v w)).val).1 x
  rw [hmapv, hmapw]
  change ((Additive.toMul (s v)).val).1 ⟨x.1, x.2.1⟩ *
      ((Additive.toMul (p₁ v w)).val).1 x *
      ((Additive.toMul (s w)).inv).1 ⟨x.1, x.2.2⟩ =
    ((Additive.toMul (p₂ v w)).val).1 x
  have hinv : ((Additive.toMul (s w)).inv).1 ⟨x.1, x.2.2⟩ =
      (((Additive.toMul (s w)).val).1 ⟨x.1, x.2.2⟩)⁻¹ := by
    have hx : (((Additive.toMul (s w)).inv).1 ⟨x.1, x.2.2⟩) *
        (((Additive.toMul (s w)).val).1 ⟨x.1, x.2.2⟩) = 1 :=
      congrArg (fun u : S.obj.obj (op (V w)) => u.1 ⟨x.1, x.2.2⟩)
        (Additive.toMul (s w)).inv_val
    exact eq_inv_of_mul_eq_one_left hx
  rw [hsChar v ⟨x.1, x.2.1⟩, hp₁Char v w x, hp₂Char v w x, hinv,
    hsChar w ⟨x.1, x.2.2⟩]
  calc (trivializationAt ℂ E' v).linearEquivAt ℂ x.1 x.2.1.2
        (φ x.1 (((trivializationAt ℂ E v).linearEquivAt ℂ x.1 x.2.1.1).symm 1)) *
        (trivializationAt ℂ E' v).coordChangeL ℂ (trivializationAt ℂ E' w) x.1 1 *
        ((trivializationAt ℂ E' w).linearEquivAt ℂ x.1 x.2.2.2
          (φ x.1 (((trivializationAt ℂ E w).linearEquivAt ℂ x.1 x.2.2.1).symm 1)))⁻¹
      = ((trivializationAt ℂ E' v).coordChangeL ℂ (trivializationAt ℂ E' w) x.1 1) *
          ((trivializationAt ℂ E' v).linearEquivAt ℂ x.1 x.2.1.2
            (φ x.1 (((trivializationAt ℂ E v).linearEquivAt ℂ x.1 x.2.1.1).symm 1))) *
          ((trivializationAt ℂ E' w).linearEquivAt ℂ x.1 x.2.2.2
            (φ x.1 (((trivializationAt ℂ E w).linearEquivAt ℂ x.1 x.2.2.1).symm 1)))⁻¹ := by
        ring
    _ = ((trivializationAt ℂ E' w).linearEquivAt ℂ x.1 x.2.2.2
            (φ x.1 (((trivializationAt ℂ E w).linearEquivAt ℂ x.1 x.2.2.1).symm 1)) *
          (trivializationAt ℂ E v).coordChangeL ℂ (trivializationAt ℂ E w) x.1 1) *
          ((trivializationAt ℂ E' w).linearEquivAt ℂ x.1 x.2.2.2
            (φ x.1 (((trivializationAt ℂ E w).linearEquivAt ℂ x.1 x.2.2.1).symm 1)))⁻¹ := by
        rw [← hfc]
    _ = (trivializationAt ℂ E v).coordChangeL ℂ (trivializationAt ℂ E w) x.1 1 *
          ((trivializationAt ℂ E' w).linearEquivAt ℂ x.1 x.2.2.2
            (φ x.1 (((trivializationAt ℂ E w).linearEquivAt ℂ x.1 x.2.2.1).symm 1))) *
          ((trivializationAt ℂ E' w).linearEquivAt ℂ x.1 x.2.2.2
            (φ x.1 (((trivializationAt ℂ E w).linearEquivAt ℂ x.1 x.2.2.1).symm 1)))⁻¹ := by
        ring
    _ = (trivializationAt ℂ E v).coordChangeL ℂ (trivializationAt ℂ E w) x.1 1 :=
        mul_inv_cancel_right₀ hfne _

end HodgeAtoms
