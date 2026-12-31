module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_glue_coaction
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_section_laws
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Choose

public noncomputable section
open CategoryTheory Limits Opposite MonoidalCategory
open scoped TensorProduct

namespace HodgeAtoms

variable {K : Type} [Field K] {C : Type 1} [SmallCategory C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{1}} {I : Type*} (U : I → C) [(inducedFunctor U).IsCoverDense J]
    [HasCoproducts.{0} (SheafOfModules.{1} R)]
    (hu : ∀ i, Stacks.CategoryTheory.GrothendieckTopology.IsQuasiCompactObject J (U i))
    (A : I → Type) [∀ i, AddCommGroup (A i)] [∀ i, Module K (A i)]
    (X : SheafOfModules.{1} R) (a : ∀ i, X.val.obj (op (U i)) ≃+ A i)

include hu
set_option backward.isDefEq.respectTransparency false in
/-- A module sheaf described on a covering family of quasi-compact objects by vector spaces with linear restriction and scalar operators admits functorial vector space tensors with the corresponding section formulas. -/
theorem frameTensorFromSections
    (hn : ∀ i j (f : U i ⟶ U j), ∃ g : A j →ₗ[K] A i,
      ∀ x, a i (X.val.map f.op x) = g (a j x))
    (hs : ∀ i (c : R.obj.obj (op (U i))), ∃ g : A i →ₗ[K] A i,
      ∀ x, a i (c • x) = g (a i x)) :
    ∃ (N : ModuleCat.{0} K ⥤ SheafOfModules.{1} R)
      (e : ∀ V i, (N.obj V).val.obj (op (U i)) ≃+ (V ⊗[K] A i)),
      (∀ V W (f : V ⟶ W) i x, e W i ((N.map f).val.app (op (U i)) x) =
        f.hom.rTensor (A i) (e V i x)) ∧
      (∀ i j (f : U i ⟶ U j) (g : A j →ₗ[K] A i),
        (∀ x, a i (X.val.map f.op x) = g (a j x)) →
        ∀ V x, e V i ((N.obj V).val.map f.op x) = g.lTensor V (e V j x)) ∧
      (∀ i (c : R.obj.obj (op (U i))) (g : A i →ₗ[K] A i),
        (∀ x, a i (c • x) = g (a i x)) →
        ∀ V x, e V i (c • x) = g.lTensor V (e V i x)) := by
  classical
  let B (V : ModuleCat.{0} K) := Module.Free.chooseBasis K V
  let M (V : ModuleCat.{0} K) := ∐ fun _ : Module.Free.ChooseBasisIndex K V => X
  choose e he using fun V i => frameTensorSections X (U i) (hu i) (B V) (a i)
  have nat (i j : I) (f : U i ⟶ U j) (g : A j →ₗ[K] A i)
      (hg : ∀ x, a i (X.val.map f.op x) = g (a j x)) (V : ModuleCat.{0} K) :
      ∀ x, e V i ((M V).val.map f.op x) = g.lTensor V (e V j x) :=
    frameTensorSectionMap X (U j) (hu j) (B V) (a j) (e V j) (he V j)
      f (a i) (e V i) (he V i) g hg
  have sc (i : I) (c : R.obj.obj (op (U i))) (g : A i →ₗ[K] A i)
      (hg : ∀ x, a i (c • x) = g (a i x)) (V : ModuleCat.{0} K) :
      ∀ x, e V i (c • x) = g.lTensor V (e V i x) :=
    frameTensorSectionScalar X (U i) (hu i) (B V) (a i) (e V i) (he V i) c g hg
  obtain ⟨N,b,hb,hj⟩ := frameTensorFunctor U A M e
    (fun i j f => (hn i j f).imp (fun g hg => nat i j f g hg))
    (fun i c => (hs i c).imp (fun g hg => sc i c g hg))
  refine ⟨N,b,hb,?_,?_⟩
  · intro i j f g hg V x
    obtain ⟨l,hl⟩ := hj V
    let y := l.inv.val.app (op (U j)) x
    have hy : l.hom.val.app (op (U j)) y = x :=
      ConcreteCategory.congr_hom (congrArg (fun k => (SheafOfModules.Hom.val k).app (op (U j)))
        l.inv_hom_id) x
    rw [← hy,← PresheafOfModules.naturality_apply,hl,hl,nat i j f g hg]
  · intro i c g hg V x
    obtain ⟨l,hl⟩ := hj V
    let y := l.inv.val.app (op (U i)) x
    have hy : l.hom.val.app (op (U i)) y = x :=
      ConcreteCategory.congr_hom (congrArg (fun k => (SheafOfModules.Hom.val k).app (op (U i)))
        l.inv_hom_id) x
    rw [← hy,← map_smul,hl,hl,sc i c g hg]

set_option backward.isDefEq.respectTransparency false in
/-- Compatible linear coactions on a quasi-compact covering family produce the tensor functor, the sheaf map into the coalgebra tensor and the natural transformation, with their values on sections. -/
theorem frameTensorFromCoactions
    {H : Type} [AddCommGroup H] [Module K H] (d : ∀ i, A i →ₗ[K] H ⊗[K] A i)
    (hn : ∀ i j (f : U i ⟶ U j), ∃ g : A j →ₗ[K] A i,
      (∀ x, a i (X.val.map f.op x) = g (a j x)) ∧ ∀ x, d i (g x) = g.lTensor H (d j x))
    (hs : ∀ i (c : R.obj.obj (op (U i))), ∃ g : A i →ₗ[K] A i,
      (∀ x, a i (c • x) = g (a i x)) ∧ ∀ x, d i (g x) = g.lTensor H (d i x)) :
    ∃ (N : ModuleCat.{0} K ⥤ SheafOfModules.{1} R)
      (e : ∀ V i, (N.obj V).val.obj (op (U i)) ≃+ (V ⊗[K] A i)),
      (∀ V W (f : V ⟶ W) i x, e W i ((N.map f).val.app (op (U i)) x) =
        f.hom.rTensor (A i) (e V i x)) ∧
      (∀ i j (f : U i ⟶ U j) (g : A j →ₗ[K] A i),
        (∀ x, a i (X.val.map f.op x) = g (a j x)) →
        ∀ V x, e V i ((N.obj V).val.map f.op x) = g.lTensor V (e V j x)) ∧
      (∀ i (c : R.obj.obj (op (U i))) (g : A i →ₗ[K] A i),
        (∀ x, a i (c • x) = g (a i x)) →
        ∀ V x, e V i (c • x) = g.lTensor V (e V i x)) ∧
      ∃ (ι : X ⟶ N.obj (ModuleCat.of K H)) (δ : N ⟶ tensorRight (ModuleCat.of K H) ⋙ N),
        (∀ i x, e (ModuleCat.of K H) i (ι.val.app (op (U i)) x) = d i (a i x)) ∧
        ∀ V i x, e ((tensorRight (ModuleCat.of K H)).obj V) i ((δ.app V).val.app (op (U i)) x) =
          (TensorProduct.assoc K V H (A i)).symm ((d i).lTensor V (e V i x)) := by
  obtain ⟨N,e,he,hr,hc⟩ := frameTensorFromSections U hu A X a
    (fun i j f => (hn i j f).imp (fun _ h => h.1))
    (fun i c => (hs i c).imp (fun _ h => h.1))
  exact ⟨N,e,he,hr,hc,frameGlueCoaction U A d X a N e he
    (fun i j f => (hn i j f).imp (fun g h => ⟨h.1,hr i j f g h.1,h.2⟩))
    (fun i c => (hs i c).imp (fun g h => ⟨h.1,hc i c g h.1,h.2⟩))⟩

end HodgeAtoms
