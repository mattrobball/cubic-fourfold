module
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber
import StacksFrontier.CategoryTheory.FiberedInGroupoids.TwoFibreProduct
public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.CategoryTheory.Sites.Stackification.UniversalPropertyUniqueness
import StacksFrontier.CategoryTheory.Sites.Stack.Functoriality.PullbackStackEquivalence
import StacksFrontier.CategoryTheory.Sites.Gerbe.Equivalence
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_group_presheaf_action

public section
open CategoryTheory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u v w
set_option backward.isDefEq.respectTransparency false

/-- A fully faithful labelled chart over a category fibred in groupoids
is itself fibred in groupoids. Lift a base change with the unit label. -/
theorem labelledChart_fibered {C : Type u} [Category.{v} C]
    {G : Cᵒᵖ ⥤ GrpCat.{w}} {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat}
    (A : CoherentGroupPresheafAction G F)
    {Y : Type*} [Category* Y] (p : Y ⥤ C)
    (hp : Stacks.CategoryTheory.Functor.IsFiberedInGroupoids p)
    (I : A.action.Grothendieckᵒᵖ ⥤ Y) [I.Full] [I.Faithful]
    (hi : I ⋙ p = (Pseudofunctor.Grothendieck.forget A.action ⋙
      Grothendieck.forget (deloopedPresheaf G)).op ⋙ unopUnop C) :
    Stacks.CategoryTheory.Functor.IsFiberedInGroupoids (I ⋙ p) where
  exists_lift := by
    rw [hi]
    rintro V U f x rfl
    let b : Grothendieck (deloopedPresheaf G) := G.singleObjSection.toFunctor.obj (op V)
    let g : x.unop.base ⟶ b := ⟨f.op, 𝟙 _⟩
    let y : A.action.Grothendieck := ⟨b, (A.action.map g.toLoc).toFunctor.obj x.unop.fiber⟩
    let m : x.unop ⟶ y := ⟨g, 𝟙 _⟩
    exact ⟨op y, m.op, IsHomLift.map _ m.op⟩
  unique_lift := by
    intro x y z φ ψ f hf
    obtain ⟨m, ⟨hm, hn⟩, hu⟩ := hp.unique_lift (I.map φ) (I.map ψ) f hf
    refine ⟨I.preimage m, ⟨?_, ?_⟩, ?_⟩
    · rw [Functor.comp_map, I.map_preimage, hm]
    · apply I.map_injective
      rw [I.map_comp, I.map_preimage, hn]
    · rintro a ⟨ha, hb⟩
      apply I.map_injective
      rw [I.map_preimage]
      exact hu _ ⟨ha, by rw [← I.map_comp, hb]⟩

open Stacks.CategoryTheory.Functor in
/-- Extend a prescribed comparison on a fully faithful chart along a covering
sieve of lifts. The extension has exactly the given components on the chart. -/
theorem extend_vertical_chart {C : Type*} [Category* C]
    {A B D : Type*} [Category.{v} A] [Category.{v} B] [Category.{v} D]
    (J : GrothendieckTopology C) (p : B ⥤ C) (q : D ⥤ C)
    (hp : Stacks.CategoryTheory.Functor.IsFiberedInGroupoids p)
    (hq : Stacks.CategoryTheory.Functor.IsFiberedInGroupoids q)
    (hs : Stacks.CategoryTheory.Functor.IsStack q J)
    (I : A ⥤ B) [I.Full] [I.Faithful]
    (hI : Stacks.CategoryTheory.Functor.IsFiberedInGroupoids (I ⋙ p))
    (cover : ∀ (U : C) (b : p.Fiber U), ∃ R ∈ J U, ∀ ⦃V : C⦄ ⦃f : V ⟶ U⦄, R f →
      ∃ (a : A) (m : I.obj a ⟶ b.val), p.IsHomLift f m)
    (F H : B ⥤ D) (hf : F ⋙ q = p) (hh : H ⋙ q = p)
    (i : I ⋙ F ≅ I ⋙ H)
    (hi : ∀ a, q.IsHomLift (𝟙 (p.obj (I.obj a))) (i.hom.app a)) :
    ∃ t : F ≅ H, (∀ b, q.IsHomLift (𝟙 (p.obj b)) (t.hom.app b)) ∧
      ∀ a, t.hom.app (I.obj a) = i.hom.app a := by
  have := hp.isFibered
  have := hq.isFibered
  have := hI.isFibered
  have h := hp.isFibredOneMorphism (F := I) (p𝒳 := I ⋙ p) rfl
  have hm (U : C) (x y : (I ⋙ p).Fiber U) :
      Presheaf.IsLocallyInjective (J.over U) (h.morPresheafMap x y) ∧
      Presheaf.IsLocallySurjective (J.over U) (h.morPresheafMap x y) := by
    have := Stacks.CategoryTheory.Comma.isIso_morPresheafMap_of_fullyFaithful h x y
    exact ⟨inferInstance, inferInstance⟩
  have ho (U : C) (b : p.Fiber U) : ∃ R ∈ J U, ∀ ⦃V : C⦄ ⦃f : V ⟶ U⦄, R f →
      (fiberFunctorOfCompEq h.comp_eq V).essImage (pullbackFiber p b f) := by
    obtain ⟨R, hR, hl⟩ := cover U b
    refine ⟨R, hR, ?_⟩
    intro V f hRf
    obtain ⟨a, m, hm⟩ := hl hRf
    let a' : (I ⋙ p).Fiber V := ⟨a, IsHomLift.domain_eq p f m⟩
    let r := Functor.IsPreFibered.pullbackMap b.property f
    have := hp.fiber_isGroupoid V
    let u : (fiberFunctorOfCompEq h.comp_eq V).obj a' ⟶ pullbackFiber p b f :=
      ⟨Functor.IsCartesian.map p f r m, inferInstance⟩
    exact ⟨a', ⟨asIso u⟩⟩
  let l := Stackification.extendTrans h hm hs.isMorSheaf ho
    (hq.isFibredOneMorphism hf) (hq.isFibredOneMorphism hh) i.hom hi
  have hv (b : B) : q.IsHomLift (𝟙 (p.obj b)) (l.app b) :=
    Stackification.isHomLift_extendTrans_app h hm hs.isMorSheaf ho
      (hq.isFibredOneMorphism hf) (hq.isFibredOneMorphism hh) i.hom hi b
  have hv' (b : B) : IsIso (l.app b) := hq.isIso_of_isHomLift_id _ (hv b)
  refine ⟨NatIso.ofComponents (fun b => asIso (l.app b)) (fun f => l.naturality f), hv, ?_⟩
  intro a
  exact congrArg (fun t => t.app a) (Stackification.whiskerLeft_extendTrans h hm hs.isMorSheaf ho
    (hq.isFibredOneMorphism hf) (hq.isFibredOneMorphism hh) i.hom hi)
end HodgeAtoms.Stack
