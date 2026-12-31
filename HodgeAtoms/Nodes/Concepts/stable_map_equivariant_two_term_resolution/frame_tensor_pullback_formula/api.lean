module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_coordinate_data
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.associated_local_data
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Choose
import TauCeti.LinearAlgebra.TensorProduct.Basis

public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_coordinate_laws.api
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_tensor_pullback

import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_transport_qc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
import all HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
import all HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_pull_sections.api

public noncomputable section
open CategoryTheory.Limits CategoryTheory.MonoidalCategory
open Opposite CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans TensorProduct
namespace HodgeAtoms

set_option allowUnsafeReducibility true in
attribute [local reducible] HodgeAtoms.dmModulePullback

attribute [local instance] FrameChartAlgebraData.cr FrameChartAlgebraData.alg

set_option backward.isDefEq.respectTransparency false in
/-- Two additive tensor coordinate formulas respecting multiplication on the right factor agree if they agree on pulled sections of the quasi-coherent module. -/
theorem frameTensorCoordinateExt
    {K : Type} [Field K] {X Y : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (i : StackInGroupoids.Hom Y X)
    {F : DifferentialStackModules X} (hF : F.IsQuasicoherent)
    (V : FrameSchemeChart X) (W : FrameSchemeChart Y)
    (s : (sectionPairPresheaf i V.obj hX hY).obj (op W.obj))
    {A : Type} [CommRing A] [Algebra K A] (σ : globalFunctions W.obj.V.obj →+* A)
    {Z : Type} [AddCommGroup Z] [Module K Z]
    (f g : ((dmModulePullback i hX hY).obj F).val.obj (op W.obj) → Z ⊗[K] A)
    (fa : ∀ x y, f (x + y) = f x + f y) (ga : ∀ x y, g (x + y) = g x + g y)
    (hf : ∀ c x, f (chartRingSection Y W.obj c • x) =
      (LinearMap.mulLeft K (σ c)).lTensor Z (f x))
    (hg : ∀ c x, g (chartRingSection Y W.obj c • x) =
      (LinearMap.mulLeft K (σ c)).lTensor Z (g x))
    (he : ∀ x, f (framePullSection hX hY i F V W s x) =
      g (framePullSection hX hY i F V W s x)) : ∀ y, f y = g y := by
  classical
  let b := Module.Free.chooseBasis K Z
  intro y
  apply (TensorProduct.equivFinsuppOfBasisLeft (N := A) b).injective
  ext k
  exact frameSectionCoordinateExt hX hY i F hF V W s σ
    (fun x => TensorProduct.equivFinsuppOfBasisLeft b (f x) k)
    (fun x => TensorProduct.equivFinsuppOfBasisLeft b (g x) k)
    (by intros; rw [fa,map_add,Finsupp.add_apply])
    (by intros; rw [ga,map_add,Finsupp.add_apply])
    (by intros; rw [hf,Module.Basis.equivFinsuppOfBasisLeft_lTensor_apply]; rfl)
    (by intros; rw [hg,Module.Basis.equivFinsuppOfBasisLeft_lTensor_apply]; rfl)
    (by intros; rw [he]) y

/-- The coordinate coaction with invariant scalars commutes with multiplication on the last tensor factor. -/
theorem frameTensorCoactScalar {K A H Z : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing H] [Algebra K H] [AddCommGroup Z] [Module K Z]
    (θ : A →ₐ[K] H ⊗[K] A) (c : A) (hc : θ c = 1 ⊗ₜ[K] c) (x : Z ⊗[K] A) :
    (TensorProduct.assoc K Z H A).symm (θ.toLinearMap.lTensor Z
      ((LinearMap.mulLeft K c).lTensor Z x)) =
    (LinearMap.mulLeft K c).lTensor (Z ⊗[K] H)
      ((TensorProduct.assoc K Z H A).symm (θ.toLinearMap.lTensor Z x)) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul z a =>
    simp only [LinearMap.lTensor_tmul,LinearMap.mulLeft_apply,AlgHom.toLinearMap_apply,map_mul,hc]
    induction θ a using TensorProduct.inductionOn with
    | add x y hx hy => simp only [mul_add,TensorProduct.tmul_add,map_add,hx,hy]
    | tmul h u => simp

/-- Equivariance of an algebra map implies equivariance after tensoring with an arbitrary vector space. -/
theorem frameTensorCoactChange {K A B H Z : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing H] [Algebra K H] [AddCommGroup Z] [Module K Z]
    (θ : A →ₐ[K] H ⊗[K] A) (δ : B →ₐ[K] H ⊗[K] B) (r : B →ₐ[K] A)
    (hc : ∀ x, θ (r x) = Algebra.TensorProduct.map (AlgHom.id K H) r (δ x))
    (x : Z ⊗[K] B) :
    r.toLinearMap.lTensor (Z ⊗[K] H)
      ((TensorProduct.assoc K Z H B).symm (δ.toLinearMap.lTensor Z x)) =
    (TensorProduct.assoc K Z H A).symm (θ.toLinearMap.lTensor Z (r.toLinearMap.lTensor Z x)) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul z a =>
    simp only [LinearMap.lTensor_tmul,AlgHom.toLinearMap_apply,hc]
    induction δ a using TensorProduct.inductionOn with
    | add x y hx hy => simp only [TensorProduct.tmul_add,map_add,hx,hy]
    | tmul h u => simp

set_option backward.isDefEq.respectTransparency false in
/-- On an affine chart with coordinates for pulled atlas sections, tensor sections have coordinates respecting basis inclusions, scalars, vector space maps and the coaction. -/
theorem frameTensorPullbackFormula
    {K : Type} [Field K] {X Y : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (i : StackInGroupoids.Hom Y X)
    {F : DifferentialStackModules X} (hF : F.IsQuasicoherent)
    (D : FrameChartAlgebraData K (FrameSchemeChart.obj (X := X)) F)
    (n : FrameChartTensorData D)
    (B : ModuleCat.{0} K → Type) (b : ∀ Z, Module.Basis (B Z) K Z)
    (l : ∀ Z, (∐ fun _ : B Z => F) ≅ n.N.obj Z)
    (hl : ∀ Z V k x, n.e Z V ((l Z).hom.val.app (op V.obj)
      ((Sigma.ι (fun _ : B Z => F) k).val.app (op V.obj) x)) = b Z k ⊗ₜ[K] D.E V x)
    (W : FrameSchemeChart Y)
    (hw : Stacks.CategoryTheory.GrothendieckTopology.IsQuasiCompactObject
      (etaleTopology Y.toSchPseudofunctor) W.obj)
    (V : FrameSchemeChart X) (s : (sectionPairPresheaf i V.obj hX hY).obj (op W.obj))
    {A : Type} [CommRing A] [Algebra K A]
    (a : ((dmModulePullback i hX hY).obj F).val.obj (op W.obj) ≃+ A)
    (σ : globalFunctions W.obj.V.obj →+* A)
    (ha : ∀ c x, a (chartRingSection Y W.obj c • x) = σ c * a x)
    (θ : A →ₐ[K] D.H ⊗[K] A) (hθ : ∀ c, θ (σ c) = 1 ⊗ₜ[K] σ c)
    (r : D.B V →ₐ[K] A)
    (hr : ∀ x, a (framePullSection hX hY i F V W s x) = r (D.E V x))
    (hc : ∀ x, θ (r x) = Algebra.TensorProduct.map (AlgHom.id K D.H) r (D.θ V x)) :
    let L := dmModulePullback i hX hY
    ∃ e : ∀ Z, (L.obj (n.N.obj Z)).val.obj (op W.obj) ≃+ (Z ⊗[K] A),
      (∀ Z k x, e Z ((L.map (Sigma.ι (fun _ : B Z => F) k ≫ (l Z).hom)).val.app
        (op W.obj) x) = b Z k ⊗ₜ[K] a x) ∧
      (∀ Z c x, e Z (chartRingSection Y W.obj c • x) =
        (LinearMap.mulLeft K (σ c)).lTensor Z (e Z x)) ∧
      (∀ Z Z' (f : Z ⟶ Z') x, e Z' ((L.map (n.N.map f)).val.app (op W.obj) x) =
        f.hom.rTensor A (e Z x)) ∧
      ∀ Z x, e ((tensorRight (ModuleCat.of K D.H)).obj Z)
        ((L.map (n.δ.app Z)).val.app (op W.obj) x) =
        (TensorProduct.assoc K Z D.H A).symm (θ.toLinearMap.lTensor Z (e Z x)) := by
  classical
  let L := dmModulePullback i hX hY
  have hadj : L.IsLeftAdjoint := by
    unfold L dmModulePullback
    exact (Sheaf.modulePullbackDirectImageAdjunction _ _
      (inducedEtaleRingedToposMorphism i hX hY)).isLeftAdjoint
  choose e he using fun Z => frameTensorPullbackSections L (l Z) W.obj hw (b Z) a
  have hs (Z : ModuleCat.{0} K) (c : globalFunctions W.obj.V.obj) :
      ∀ x, e Z (chartRingSection Y W.obj c • x) =
        (LinearMap.mulLeft K (σ c)).lTensor Z (e Z x) := by
    refine frameTensorBasisExt (b Z) a (e Z) _ (he Z) _ ?_ ?_ ?_
    · simp
    · intro x y hx hy
      rw [smul_add,map_add,hx,hy,map_add,map_add]
    · intro k x
      rw [← map_smul,he,he,ha,LinearMap.lTensor_tmul]
      rfl
  have hp (Z : ModuleCat.{0} K) :
      ∀ x, e Z (framePullSection hX hY i (n.N.obj Z) V W s x) =
        r.toLinearMap.lTensor Z (n.e Z V x) := by
    let j (k : B Z) := Sigma.ι (fun _ : B Z => F) k ≫ (l Z).hom
    let u := AddMonoidHom.mk' (framePullSection hX hY i (n.N.obj Z) V W s)
      (by intro x y; dsimp [framePullSection]; rw [etaleSectionPullbackPub_add])
    change ∀ x, e Z (u x) = _
    refine frameTensorBasisExt (b Z) (D.E V) (n.e Z V)
      (fun k => fun x => (j k).val.app (op V.obj) x) (hl Z V) _ ?_ ?_ ?_
    · simp
    · intro x y hx hy
      rw [map_add,map_add,hx,hy,map_add,map_add]
    · intro k x
      change e Z (framePullSection hX hY i (n.N.obj Z) V W s
        ((j k).val.app (op V.obj) x)) = _
      rw [framePullSectionNaturality]
      exact (he Z k _).trans (by
        rw [hr,show n.e Z V ((j k).val.app (op V.obj) x) = _ from hl Z V k x,
          LinearMap.lTensor_tmul]; rfl)
  have hq (Z : ModuleCat.{0} K) := frameCoproductQuasicoherent hF (B Z) (l Z)
  refine ⟨e,he,hs,?_,?_⟩
  · intro Z Z' f
    refine frameTensorCoordinateExt hX hY i (hq Z) V W s σ
      (fun x => e Z' ((L.map (n.N.map f)).val.app (op W.obj) x))
      (fun x => f.hom.rTensor A (e Z x)) ?_ ?_ ?_ ?_ ?_
    · intros; rw [map_add,map_add]
    · intros; rw [map_add,map_add]
    · intros; rw [map_smul,hs]
    · intro c x
      rw [hs]
      induction e Z x using TensorProduct.inductionOn with
      | add x y hx hy => simp only [map_add,hx,hy]
      | tmul z a => simp
    · intro x
      rw [← framePullSectionNaturality,hp,n.map,hp]
      induction n.e Z V x using TensorProduct.inductionOn with
      | add x y hx hy => simp only [map_add,hx,hy]
      | tmul z a => simp
  · intro Z
    refine frameTensorCoordinateExt hX hY i (hq Z) V W s σ
      (fun x => e ((tensorRight (ModuleCat.of K D.H)).obj Z)
        ((L.map (n.δ.app Z)).val.app (op W.obj) x))
      (fun x => (TensorProduct.assoc K Z D.H A).symm (θ.toLinearMap.lTensor Z (e Z x)))
      ?_ ?_ ?_ ?_ ?_
    · intros; rw [map_add,map_add]
    · intros; rw [map_add,map_add,map_add]
    · intros; rw [map_smul,hs]
    · intro c x
      rw [hs]
      exact frameTensorCoactScalar θ (σ c) (hθ c) (e Z x)
    · intro x
      rw [← framePullSectionNaturality,hp Z]
      refine (hp ((tensorRight (ModuleCat.of K D.H)).obj Z)
        ((n.δ.app Z).val.app (op V.obj) x)).trans ?_
      rw [n.δ_app]
      exact frameTensorCoactChange θ (D.θ V) r hc (n.e Z V x)

end HodgeAtoms
