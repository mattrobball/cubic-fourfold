module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.spanning
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
public import TauCeti.CategoryTheory.FiberedCategory.CoGrothendieck.Map
import StacksFrontier.CategoryTheory.FiberedCategory.GrothendieckArrowAttachment
public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "obj(" X "," T ")" => (StackInGroupoids.toSchPseudofunctor X).obj ⟨op T⟩
local notation "at(" f "," T ")" => (Pseudofunctor.StrongTrans.app f ⟨op T⟩).toFunctor
local notation "π(" f ")" => Pseudofunctor.CoGrothendieck.map f
local notation "sec(" E "," x ")" => (StackFiniteLocallyFreeModule.carrier E).val.obj (op x)
local notation "res(" E "," g "," s ")" => ((StackFiniteLocallyFreeModule.carrier E).val.map (Quiver.Hom.op g)).hom s

variable {B X X₁ X₂ : StackInGroupoids.{0}} (E : StackFiniteLocallyFreeModule B)
    (f : X.toSchPseudofunctor ⟶ B.toSchPseudofunctor)

/-- Sections spanning away from a closed locus pull back along a commuting triangle of stacks. -/
theorem qrrSpanPull (p₁ : X.toSchPseudofunctor ⟶ X₁.toSchPseudofunctor) (f₁ : X₁.toSchPseudofunctor ⟶ B.toSchPseudofunctor)
    (Z₁ : ClosedSubstack X₁) (c₁ : p₁ ≫ f₁ ≅ f) (h₁ : QrrSpanning E f₁ Z₁) :
  ∀ x : X.toSchPseudofunctor.CoGrothendieck,
    ∃ (I : Type) (_ : Finite I) (s : I → sec(E,π(f).obj x)),
      ∀ (K : Type) [Field K] (y : obj(X,Spec (.of K)))
        (a : (⟨Spec (.of K),y⟩ : X.toSchPseudofunctor.CoGrothendieck) ⟶ x),
      (Z₁.openComplementObjects X₁).prop _ (at(p₁,Spec (.of K)).obj y) →
      ∀ (z : obj(B,Spec (.of K)))
        (b : (⟨Spec (.of K),z⟩ : B.toSchPseudofunctor.CoGrothendieck) ⟶ π(f).obj x),
        b.base = a.base → Submodule.span Γ(Spec (.of K), ⊤)
          (Set.range fun i => (show sec(E,⟨Spec (.of K),z⟩) from res(E,b,s i))) = ⊤ := by
  intro x
  obtain ⟨I,hI,s,hs⟩ := (qrrSpanning_iff E f₁ Z₁).mp h₁ (π(p₁).obj x)
  let l : π(f).obj x ⟶ π(f₁).obj (π(p₁).obj x) :=
    (Pseudofunctor.CoGrothendieck.ι B.toSchPseudofunctor x.base).map
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp c₁ ⟨op x.base⟩)).app x.fiber).inv
  refine ⟨I,hI,fun i => res(E,l,s i),?_⟩
  intro K _ y a hy z b hb
  have H := hs K _ (π(p₁).map a) hy z (b ≫ l) (by
    change b.base ≫ 𝟙 _ = a.base
    rw [Category.comp_id,hb])
  have he : (fun i => (show sec(E,⟨Spec (.of K),z⟩) from res(E,b,res(E,l,s i)))) =
      fun i => (show sec(E,⟨Spec (.of K),z⟩) from res(E,b ≫ l,s i)) := by
    funext i
    change _ = E.carrier.val.presheaf.map (Quiver.Hom.op (b ≫ l)) (s i)
    rw [op_comp, CategoryTheory.Functor.map_comp]
    rfl
  rw [he]
  exact H

/-- The union of two spanning loci admits the concatenation of the two finite tuples. -/
theorem qrrSpanSum (Z : ClosedSubstack X)
    (p₁ : X.toSchPseudofunctor ⟶ X₁.toSchPseudofunctor) (f₁ : X₁.toSchPseudofunctor ⟶ B.toSchPseudofunctor)
    (Z₁ : ClosedSubstack X₁) (c₁ : p₁ ≫ f₁ ≅ f) (h₁ : QrrSpanning E f₁ Z₁)
    (p₂ : X.toSchPseudofunctor ⟶ X₂.toSchPseudofunctor) (f₂ : X₂.toSchPseudofunctor ⟶ B.toSchPseudofunctor)
    (Z₂ : ClosedSubstack X₂) (c₂ : p₂ ≫ f₂ ≅ f) (h₂ : QrrSpanning E f₂ Z₂)
    (cover : ∀ (K : Type) [Field K] (y : obj(X,Spec (.of K))),
      (Z.openComplementObjects X).prop _ y →
      (Z₁.openComplementObjects X₁).prop _ (at(p₁,Spec (.of K)).obj y) ∨
      (Z₂.openComplementObjects X₂).prop _ (at(p₂,Spec (.of K)).obj y)) :
    QrrSpanning E f Z := by
  apply (qrrSpanning_iff E f Z).mpr
  intro x
  obtain ⟨I,hI,s,hs⟩ := qrrSpanPull E f p₁ f₁ Z₁ c₁ h₁ x
  obtain ⟨J,hJ,t,ht⟩ := qrrSpanPull E f p₂ f₂ Z₂ c₂ h₂ x
  refine ⟨I ⊕ J,inferInstance,Sum.elim s t,?_⟩
  intro K _ y a hy z b hb
  apply top_unique
  rcases cover K y hy with h|h
  · rw [← hs K y a h z b hb]
    exact Submodule.span_mono (by rintro _ ⟨i,rfl⟩; exact ⟨Sum.inl i,rfl⟩)
  · rw [← ht K y a h z b hb]
    exact Submodule.span_mono (by rintro _ ⟨i,rfl⟩; exact ⟨Sum.inr i,rfl⟩)

end HodgeAtoms
