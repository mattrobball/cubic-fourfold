module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.flat_sections.moduleMap_of_coverDense
import Mathlib.Tactic.Choose

public noncomputable section
open CategoryTheory Opposite HodgeAtoms.Stack
open scoped TensorProduct

namespace HodgeAtoms

variable {C : Type 1} [SmallCategory C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{1}} {I : Type*} (U : I → C)
    [(inducedFunctor U).IsCoverDense J]

set_option backward.isDefEq.respectTransparency false in
/-- Maps of module sheaves agreeing on sections over every object in a covering family are equal. -/
theorem frameDenseSectionExt
    {M N : SheafOfModules.{1} R} (f g : M ⟶ N)
    (h : ∀ i x, f.val.app (op (U i)) x = g.val.app (op (U i)) x) : f = g :=
  SheafOfModules.hom_ext (moduleMap_ext_of_coverDense (inducedFunctor U) N.isSheaf f.val g.val h)

set_option backward.isDefEq.respectTransparency false in
/-- Linear maps in additive coordinates on a covering family glue when they commute with restrictions and scalars. -/
theorem frameGlueSectionMap
    {M N : SheafOfModules.{1} R} {A B : I → Type}
    [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (B i)]
    (e : ∀ i, M.val.obj (op (U i)) ≃+ A i) (e' : ∀ i, N.val.obj (op (U i)) ≃+ B i)
    (m : ∀ i, A i →+ B i)
    (hn : ∀ i j (f : U i ⟶ U j) x,
      m i (e i (M.val.map f.op x)) =
        e' i (N.val.map f.op ((e' j).symm (m j (e j x)))))
    (hs : ∀ i (c : R.obj.obj (op (U i))) x,
      m i (e i (c • x)) = e' i (c • (e' i).symm (m i (e i x)))) :
    ∃ f : M ⟶ N, ∀ i x, e' i (f.val.app (op (U i)) x) = m i (e i x) := by
  let l i := (e' i).symm.toAddMonoidHom.comp ((m i).comp (e i).toAddMonoidHom)
  obtain ⟨g,hg⟩ := exists_moduleMap_of_coverDense (inducedFunctor U) M.val N.val N.isSheaf l
    (fun {j i} f x => (e' i).symm_apply_eq.mpr (hn i j f.hom x))
    (fun i c x => (e' i).symm_apply_eq.mpr (hs i c x))
  refine ⟨⟨g⟩,fun i x => ?_⟩
  exact (congrArg (e' i) (hg i x)).trans ((e' i).apply_symm_apply _)

set_option backward.isDefEq.respectTransparency false in
/-- A family of sheaves whose chart sections are tensor products, with restrictions and scalars acting in the second variable, extends functorially by tensoring in the first variable. -/
theorem frameTensorFunctor
    {K : Type} [Field K] (A : I → Type) [∀ i, AddCommGroup (A i)] [∀ i, Module K (A i)]
    (M : ModuleCat.{0} K → SheafOfModules.{1} R)
    (e : ∀ V i, (M V).val.obj (op (U i)) ≃+ (V ⊗[K] A i))
    (hn : ∀ i j (f : U i ⟶ U j), ∃ g : A j →ₗ[K] A i, ∀ V x,
      e V i ((M V).val.map f.op x) = g.lTensor V (e V j x))
    (hs : ∀ i (c : R.obj.obj (op (U i))), ∃ g : A i →ₗ[K] A i, ∀ V x,
      e V i (c • x) = g.lTensor V (e V i x)) :
    ∃ (N : ModuleCat.{0} K ⥤ SheafOfModules.{1} R)
      (b : ∀ V i, (N.obj V).val.obj (op (U i)) ≃+ (V ⊗[K] A i)),
      (∀ V W (f : V ⟶ W) i x, b W i ((N.map f).val.app (op (U i)) x) =
        f.hom.rTensor (A i) (b V i x)) ∧
      ∀ V, ∃ j : M V ≅ N.obj V, ∀ i x, b V i (j.hom.val.app (op (U i)) x) = e V i x := by
  have h (V W : ModuleCat.{0} K) (f : V ⟶ W) :
      ∃ m : M V ⟶ M W, ∀ i x, e W i (m.val.app (op (U i)) x) =
        f.hom.rTensor (A i) (e V i x) := by
    apply frameGlueSectionMap U (e V) (e W) (fun i => (f.hom.rTensor (A i)).toAddMonoidHom)
    · intro i j d x
      obtain ⟨g,hg⟩ := hn i j d
      rw [hg,hg,AddEquiv.apply_symm_apply]
      exact DFunLike.congr_fun ((LinearMap.rTensor_comp_lTensor V f.hom g).trans
        (LinearMap.lTensor_comp_rTensor V f.hom g).symm) _
    · intro i c x
      obtain ⟨g,hg⟩ := hs i c
      rw [hg,hg,AddEquiv.apply_symm_apply]
      exact DFunLike.congr_fun ((LinearMap.rTensor_comp_lTensor V f.hom g).trans
        (LinearMap.lTensor_comp_rTensor V f.hom g).symm) _
  choose m hm using h
  let N : ModuleCat.{0} K ⥤ SheafOfModules.{1} R :=
    { obj := M
      map := fun f => m _ _ f
      map_id := by
        intro V
        apply frameDenseSectionExt U
        intro i x
        apply (e V i).injective
        rw [hm]
        change (LinearMap.id : V →ₗ[K] V).rTensor (A i) (e V i x) = e V i x
        rw [LinearMap.rTensor_id]
        rfl
      map_comp := by
        intro V W Z f g
        apply frameDenseSectionExt U
        intro i x
        apply (e Z i).injective
        change _ = e Z i ((m W Z g).val.app _ ((m V W f).val.app _ x))
        rw [hm,hm,hm]
        exact LinearMap.rTensor_comp_apply _ _ _ _ }
  exact ⟨N,e,hm,fun V => ⟨Iso.refl _,fun _ _ => rfl⟩⟩

end HodgeAtoms
