module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_coordinate_data
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.associated_local_data
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits

import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.proper_direct_image_upper_bound.etale_object_quasi_compact_of_compact_points
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_tensor_coproduct

public noncomputable section
open CategoryTheory.Limits CategoryTheory.MonoidalCategory
open Opposite CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans TensorProduct
namespace HodgeAtoms

attribute [local instance] FrameChartAlgebraData.cr FrameChartAlgebraData.alg

set_option backward.isDefEq.respectTransparency false in
/-- Restrict a tensor family on a dense affine atlas to regular charts, preserving any property of the coalgebra, functor and coaction. Each tensor is a coproduct of atlas modules. -/
theorem frameAtlasRegularRestriction
    {M : StackOver (Spec (CommRingCat.of ℂ))} (hM : IsDeligneMumford M.X)
    (P : ∀ (H : CommHopfAlgCat.{0} ℂ)
      (N : ModuleCat.{0} ℂ ⥤ DifferentialStackModules M.X),
      (N ⟶ tensorRight (ModuleCat.of ℂ H) ⋙ N) → Prop)
    (p : SmoothAtlas M.X.toSchPseudofunctor)
    {I : Type*} (U : I → Scheme.{0}) [∀ i, IsAffine (U i)]
    (w : ∀ i, StackInGroupoids.Hom (schemeStack (U i)) M.X)
    (hw : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (w i))
    {J : Type} (A : J → Scheme.{0}) [∀ j, IsAffine (A j)]
    (v : ∀ j, StackInGroupoids.Hom (schemeStack (A j)) M.X)
    (hv : ∀ j, IsRepresentableWith (HoldsViaSome @Etale) (v j)) :
    let V (j : J) : AlgebraicSpaceEtaleObject M.X.toSchPseudofunctor :=
      ⟨TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj (A j), v j, hv j⟩
    let O := structureSheafCommRing M.X.toSchPseudofunctor
    let X : SheafOfModules.{1} (ringCatSheaf O) := (Sheaf.moduleDirectImage
      (inducedEtaleRingedToposMorphism p.map hM (schemeStack_isDeligneMumford p.U))).obj
      (𝟙_ (DifferentialStackModules (schemeStack p.U)))
    let W (i : I) : AlgebraicSpaceEtaleObject M.X.toSchPseudofunctor :=
      ⟨TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj (U i), w i, hw i⟩
    (∀ (B : Scheme.{0}) [IsAffine B] (u : StackInGroupoids.Hom (schemeStack B) M.X)
      (hu : IsRepresentableWith (HoldsViaSome @Etale) u),
        ∃ i, W i = ⟨TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj B, u, hu⟩) →
    ∀ (f : J → I) (_ : W ∘ f = V)
      (D : FrameChartAlgebraData (R := ringCatSheaf O) ℂ W X) (n : FrameChartTensorData D),
      (∀ j, (∃ (_ : Algebra ℂ Γ(A j, ⊤)) (r : O.obj.obj (op (W (f j))) ≃+* Γ(A j, ⊤))
        (b : D.B (f j) ≃ₐ[ℂ] D.H ⊗[ℂ] Γ(A j, ⊤)),
        (∀ c, b (D.scalar (f j) c) = 1 ⊗ₜ[ℂ] r c) ∧
        ∀ x, Algebra.TensorProduct.map (AlgHom.id ℂ D.H) b.toAlgHom (D.θ (f j) x) =
          (TensorProduct.assoc ℂ D.H D.H Γ(A j, ⊤)) (Algebra.TensorProduct.map
            (Bialgebra.comulAlgHom ℂ D.H) (AlgHom.id ℂ _) (b x)))) →
      P D.H n.N n.δ →
    ∃ (D : FrameChartAlgebraData (R := ringCatSheaf O) ℂ V X) (n : FrameChartTensorData D),
      (∀ Z, ∃ B : Type, Nonempty ((∐ fun _ : B => X) ≅ n.N.obj Z)) ∧
      (∀ j, (∃ (_ : Algebra ℂ Γ(A j, ⊤)) (r : O.obj.obj (op (V j)) ≃+* Γ(A j, ⊤))
        (b : D.B j ≃ₐ[ℂ] D.H ⊗[ℂ] Γ(A j, ⊤)),
        (∀ c, b (D.scalar j c) = 1 ⊗ₜ[ℂ] r c) ∧
        ∀ x, Algebra.TensorProduct.map (AlgHom.id ℂ D.H) b.toAlgHom (D.θ j x) =
          (TensorProduct.assoc ℂ D.H D.H Γ(A j, ⊤)) (Algebra.TensorProduct.map
            (Bialgebra.comulAlgHom ℂ D.H) (AlgHom.id ℂ _) (b x)))) ∧
      P D.H n.N n.δ := by
  intro V O X W hcov f hV D n hreg hlin
  have : (inducedFunctor W).IsCoverDense (etaleTopology M.X.toSchPseudofunctor) :=
    frameAffineCoverDense (M := M.X) W hcov
  have hu (i : I) := etaleObject_isQuasiCompactObject_of_compactScheme
    M.X hM (W i) (U i) inferInstance (Iso.refl _)
  rw [← hV]
  let D' : FrameChartAlgebraData (R := ringCatSheaf O) ℂ (W ∘ f) X :=
    { H := D.H
      B := fun j => D.B (f j)
      cr := fun j => D.cr (f j)
      alg := fun j => D.alg (f j)
      θ := fun j => D.θ (f j)
      E := fun j => D.E (f j)
      scalar := fun j => D.scalar (f j)
      smul := fun j => D.smul (f j)
      invariant := fun j => D.invariant (f j)
      change := fun i j => D.change (f i) (f j) }
  let n' : FrameChartTensorData D' :=
    { N := n.N
      e := fun Z j => n.e Z (f j)
      map := fun Z Z' g j => n.map Z Z' g (f j)
      restrict := fun i j => n.restrict (f i) (f j)
      smul := fun j => n.smul (f j)
      coact := n.coact
      δ := n.δ
      coact_app := fun j => n.coact_app (f j)
      δ_app := fun Z j => n.δ_app Z (f j) }
  refine ⟨D',n',fun Z => ?_,hreg,hlin⟩
  obtain ⟨B,l,_⟩ := frameTensorCoproductIso hu D n Z
  exact ⟨B,⟨l⟩⟩

end HodgeAtoms
