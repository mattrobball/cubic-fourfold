module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_coordinate_data
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.associated_local_data
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Choose

public noncomputable section
open CategoryTheory.Limits CategoryTheory.MonoidalCategory
open Opposite CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans TensorProduct
namespace HodgeAtoms

attribute [local instance] FrameChartAlgebraData.cr FrameChartAlgebraData.alg

set_option backward.isDefEq.respectTransparency false in
/-- A basis identifies each tensor sheaf with a coproduct of atlas modules, with the specified formula on every chart. -/
theorem frameTensorCoproductIso {K : Type} [Field K]
    {C : Type 1} [SmallCategory C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{1}} {I : Type*} {V : I → C} {X : SheafOfModules.{1} R}
    [(inducedFunctor V).IsCoverDense J] [HasCoproducts.{0} (SheafOfModules.{1} R)]
    (hu : ∀ i, Stacks.CategoryTheory.GrothendieckTopology.IsQuasiCompactObject J (V i))
    (D : FrameChartAlgebraData K V X) (n : FrameChartTensorData D) (Z : ModuleCat.{0} K) :
    ∃ (B : Type) (l : (∐ fun _ : B => X) ≅ n.N.obj Z) (b : Module.Basis B K Z),
      ∀ i k x, n.e Z i (l.hom.val.app (op (V i))
        ((Sigma.ι (fun _ : B => X) k).val.app (op (V i)) x)) = b k ⊗ₜ[K] D.E i x := by
  classical
  let b := Module.Free.chooseBasis K Z
  let Y := ∐ fun _ : Module.Free.ChooseBasisIndex K Z => X
  choose e he using fun i => frameTensorSections X (V i) (hu i) b (D.E i)
  have hr (i j : I) (f : V i ⟶ V j) :
      ∃ g : D.B j →ₗ[K] D.B i,
        (∀ x, e i (Y.val.map f.op x) = g.lTensor Z (e j x)) ∧
        ∀ x, n.e Z i ((n.N.obj Z).val.map f.op x) = g.lTensor Z (n.e Z j x) := by
    obtain ⟨g,hg,_⟩ := D.change i j f
    exact ⟨g.toLinearMap,frameTensorSectionMap X (V j) (hu j) b (D.E j) (e j) (he j)
      f (D.E i) (e i) (he i) g.toLinearMap hg,n.restrict i j f g.toLinearMap hg Z⟩
  have hs (i : I) (c : R.obj.obj (op (V i))) :
      ∃ g : D.B i →ₗ[K] D.B i,
        (∀ x, e i (c • x) = g.lTensor Z (e i x)) ∧
        ∀ x, n.e Z i (c • x) = g.lTensor Z (n.e Z i x) := by
    let g := LinearMap.mulLeft K (D.scalar i c)
    exact ⟨g,frameTensorSectionScalar X (V i) (hu i) b (D.E i) (e i) (he i) c g
      (D.smul i c),n.smul i c g (D.smul i c) Z⟩
  obtain ⟨f,hf⟩ := frameGlueSectionMap V (M := Y) (N := n.N.obj Z) e (n.e Z)
    (fun _ => AddMonoidHom.id _) (by
      intro i j t x
      obtain ⟨g,r,s⟩ := hr i j t
      rw [AddMonoidHom.id_apply,AddMonoidHom.id_apply,r,s,AddEquiv.apply_symm_apply]) (by
      intro i c x
      obtain ⟨g,r,s⟩ := hs i c
      rw [AddMonoidHom.id_apply,AddMonoidHom.id_apply,r,s,AddEquiv.apply_symm_apply])
  obtain ⟨g,hg⟩ := frameGlueSectionMap V (M := n.N.obj Z) (N := Y) (n.e Z) e
    (fun _ => AddMonoidHom.id _) (by
      intro i j t x
      obtain ⟨g,r,s⟩ := hr i j t
      rw [AddMonoidHom.id_apply,AddMonoidHom.id_apply,r,s,AddEquiv.apply_symm_apply]) (by
      intro i c x
      obtain ⟨g,r,s⟩ := hs i c
      rw [AddMonoidHom.id_apply,AddMonoidHom.id_apply,r,s,AddEquiv.apply_symm_apply])
  have h₁ : f ≫ g = 𝟙 _ := by
    apply frameDenseSectionExt V
    intro i x
    apply (e i).injective
    change e i (g.val.app _ (f.val.app _ x)) = e i x
    rw [hg, AddMonoidHom.id_apply, hf, AddMonoidHom.id_apply]
  have h₂ : g ≫ f = 𝟙 _ := by
    apply frameDenseSectionExt V
    intro i x
    apply (n.e Z i).injective
    change n.e Z i (f.val.app _ (g.val.app _ x)) = n.e Z i x
    rw [hf, AddMonoidHom.id_apply, hg, AddMonoidHom.id_apply]
  refine ⟨_,⟨f,g,h₁,h₂⟩,b,fun i k x => ?_⟩
  exact (hf i _).trans (he i k x)

end HodgeAtoms
