module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_composite.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.tensor_site
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.two_term_index_complex.assembly
public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "D[" X "]" =>
  DerivedCategory (DifferentialStackModules X)

open Pretriangulated

private theorem distinguished_of_rotated_iso
    {C : Type*} [Category* C] [Preadditive C] [Limits.HasZeroObject C]
    [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    {X Y Z K : C} {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ X⟦(1 : ℤ)⟧}
    (ht : Triangle.mk f g h ∈ distTriang C) (e : Z ⟶ K⟦(1 : ℤ)⟧) [IsIso e] :
    ∃ a : K ⟶ X, Triangle.mk a f (g ≫ e) ∈ distTriang C := by
  let a := (shiftFunctor C (1 : ℤ)).preimage (-(inv e ≫ h))
  refine ⟨a, (rotate_distinguished_triangle _).mpr
    (isomorphic_distinguished _ ht _ ?_)⟩
  refine Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (asIso e).symm ?_ ?_ ?_
  · simp
  · simp
  · simp [a]

/-- Integrate the rotated coefficient triangle against the dualizing complex.
The second arrow is induced by the coefficient map, and the boundary is
the actual cotangent composite with the given trace. -/
theorem relativeObstructionTriangle_of_rotated
    {U M : StackInGroupoids.{0}} (π : StackInGroupoids.Hom U M)
    (hU : IsDeligneMumford U) (hM : IsDeligneMumford M)
    (A B H J : D[U]) (K : D[M])
    (f : A ⟶ B) (g : B ⟶ J) (h : J ⟶ A⟦(1 : ℤ)⟧)
    (ht : Triangle.mk f g h ∈ distTriang (D[U]))
    (c : (dmStackDerivedPullback π hM hU).obj (K⟦(1 : ℤ)⟧) ⟶ J) [IsIso c]
    (trace : (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π hM hU)).obj H ⟶
      𝟙_ D[M]) [IsIso trace]
    [hγ : IsIso ((canonicalProjectionMorphism (Ret[M]) (Ret[U])
      (inducedEtaleRingedToposMorphism π hM hU)).1 H (K⟦(1 : ℤ)⟧))] :
    let R := unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π hM hU)
    ∃ a : K ⟶ R.obj (A ⊗ H),
      Triangle.mk (C := D[M]) a (R.map (f ▷ H))
        (universalCotangentMorphismComposite π hU hM B H J (K⟦(1 : ℤ)⟧) g c trace) ∈
        distTriang (D[M]) := by
  intro R
  have aU : ∀ n : ℤ, (shiftFunctor (D[U]) n).Additive := fun n => by infer_instance
  have aM : ∀ n : ℤ, (shiftFunctor (D[M]) n).Additive := fun n => by infer_instance
  let φ := inducedEtaleRingedToposMorphism π hM hU
  let e : R.obj (J ⊗ H) ⟶ K⟦(1 : ℤ)⟧ :=
    R.map ((β_ J H).hom ≫ H ◁ inv c) ≫ @inv _ _ _ _ _ hγ ≫
      (trace ▷ K⟦(1 : ℤ)⟧) ≫ (λ_ (K⟦(1 : ℤ)⟧)).hom
  have : IsIso e := by
    have h₁ : IsIso (H ◁ inv c) := by infer_instance
    have h₂ : IsIso ((β_ J H).hom ≫ H ◁ inv c) := by infer_instance
    have h₃ : IsIso (R.map ((β_ J H).hom ≫ H ◁ inv c)) := by infer_instance
    have h₄ : IsIso (trace ▷ K⟦(1 : ℤ)⟧) := by infer_instance
    have h₅ : IsIso ((trace ▷ K⟦(1 : ℤ)⟧) ≫ (λ_ (K⟦(1 : ℤ)⟧)).hom) := by infer_instance
    let i := asIso (R.map ((β_ J H).hom ≫ H ◁ inv c)) ≪≫ ((@asIso _ _ _ _ _ hγ).symm ≪≫
      asIso ((trace ▷ K⟦(1 : ℤ)⟧) ≫ (λ_ (K⟦(1 : ℤ)⟧)).hom))
    exact i.isIso_hom
  have eq : universalCotangentMorphismComposite π hU hM B H J (K⟦(1 : ℤ)⟧) g c trace =
      R.map (g ▷ H) ≫ e := by
    rw [universalCotangentMorphismComposite_def]
    unfold e
    rw [← Functor.map_comp_assoc, BraidedCategory.braiding_naturality_left_assoc,
      ← MonoidalCategory.whiskerLeft_comp]
  rw [eq]
  obtain ⟨sH, tH⟩ := derivedSheafTensorRight_triangulated (Ret[U]) H
  obtain ⟨sR, tR⟩ := unboundedTotalDirectImage_commShift_isTriangulated φ
  have hd := R.map_distinguished _ ((tensorRight H).map_distinguished _ ht)
  exact distinguished_of_rotated_iso hd e

end HodgeAtoms.Stack
