module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.strict_fiber_hom_bijection
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat.api
import StacksFrontier.AlgebraicGeometry.Stacks.FibreEssentialSmallness
import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.ContainingSet

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Limits

namespace HodgeAtoms.Stack

universe u

/-- An algebraic stack has a small set of isomorphism classes over each scheme. -/
theorem small_isoClasses_of_isAlgebraicStack {F : StackInGroupoids.{u}}
    (hFalg : IsAlgebraicStack F) (b : Scheme.{u}ᵒᵖ) :
    Small.{u} (_root_.Quotient (isIsomorphicSetoid (F.toSchPseudofunctor.obj (.mk b)))) := by
  classical
  obtain ⟨A⟩ := hFalg.nonempty_smoothAtlas
  obtain ⟨R, π, _⟩ := A.isSmooth.2.2 A.U A.map
  let S₀ : Scheme.{u} := Spec (.of (ULift.{u} ℤ))
  have hobj : ∀ (c : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (x y : (schemeStack S₀).toSchPseudofunctor.obj c), x = y := by
    intro c x y
    apply ULift.ext
    apply Discrete.ext
    exact AlgebraicGeometry.specULiftZIsTerminal.hom_ext _ _
  have hhom : ∀ (c : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (x y : (schemeStack S₀).toSchPseudofunctor.obj c) (α β : x ⟶ y), α = β := by
    intro c x y α β
    change (show Discrete (c.as.unop ⟶ S₀) from x.down) ⟶ y.down at α β
    exact Subsingleton.elim α β
  let toBaseApp : ∀ a : LocallyDiscrete Scheme.{u}ᵒᵖ,
      F.toSchPseudofunctor.obj a ⟶ (schemeStack S₀).toSchPseudofunctor.obj a := fun a =>
    Cat.Hom.ofFunctor
      { obj := fun _ =>
          (⟨⟨AlgebraicGeometry.specULiftZIsTerminal.from a.as.unop⟩⟩ :
            ULift.{u + 1} (Discrete (a.as.unop ⟶ S₀)))
        map := fun _ => 𝟙 _
        map_id := fun _ => rfl
        map_comp := fun _ _ => (Category.comp_id _).symm }
  let toBase : StackInGroupoids.Hom F (schemeStack S₀) :=
    { app := toBaseApp
      naturality := fun {a c} u =>
        { hom := Cat.Hom₂.ofNatTrans
            { app := fun _ => eqToHom (hobj c _ _)
              naturality := fun _ _ _ => hhom c _ _ _ _ }
          inv := Cat.Hom₂.ofNatTrans
            { app := fun _ => eqToHom (hobj c _ _)
              naturality := fun _ _ _ => hhom c _ _ _ _ }
          hom_inv_id := Cat.Hom₂.ext (NatTrans.ext (funext fun _ => hhom c _ _ _ _))
          inv_hom_id := Cat.Hom₂.ext (NatTrans.ext (funext fun _ => hhom c _ _ _ _)) }
      naturality_naturality := fun {a c} {_ _} _ =>
        Cat.Hom₂.ext (NatTrans.ext (funext fun _ => hhom c _ _ _ _))
      naturality_id := fun a =>
        Cat.Hom₂.ext (NatTrans.ext (funext fun _ => hhom a _ _ _ _))
      naturality_comp := fun {a _ c} _ _ =>
        Cat.Hom₂.ext (NatTrans.ext (funext fun _ => hhom c _ _ _ _)) }
  let Fover : StackOver S₀ := ⟨F, toBase⟩
  have : Small.{u} ↥({S₀, b.unop, A.U, π.U} : Set Scheme.{u}) := by
    have : Fintype ↥({S₀, b.unop, A.U, π.U} : Set Scheme.{u}) :=
      ((Set.finite_insert).mpr ((Set.finite_insert).mpr ((Set.finite_insert).mpr
        (Set.finite_singleton _)))).fintype
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ↥({S₀, b.unop, A.U, π.U} : Set Scheme.{u})
    exact Small.mk' (e.trans Equiv.ulift.symm)
  obtain ⟨B, hB⟩ := Stacks.AlgebraicGeometry.BigFppfSite.exists_containing ({S₀, b.unop, A.U, π.U} : Set Scheme.{u})
  have hS : B.Contains S₀ := hB _ (by simp)
  have hb : B.Contains b.unop := hB _ (by simp)
  have hAU : B.Contains A.U := hB _ (by simp)
  have hπU : B.Contains π.U := hB _ (by simp)
  let bB : Stacks.AlgebraicGeometry.BigFppfOver B S₀ hS :=
    Stacks.AlgebraicGeometry.siteObject B S₀ hS hb (AlgebraicGeometry.specULiftZIsTerminal.from b.unop)
  let 𝒳 := StacksBridge.toAlgebraicStack.{u, u} B S₀ hS Fover hFalg ⟨A, R, π, hAU, hπU⟩
  have hess : EssentiallySmall.{u} (𝒳.val.val.p.Fiber bB) :=
    Stacks.AlgebraicGeometry.Stack.essentiallySmall_fiber_algebraicStack B S₀ hS 𝒳 bB
  have hskel : Small.{u}
      (_root_.Quotient (isIsomorphicSetoid ((StacksBridge.toBigFppfProj B S₀ hS Fover).Fiber bB))) := by
    have hval : 𝒳.val.val =
        { obj := StacksBridge.ToBigFppfObj B S₀ hS Fover
          p := StacksBridge.toBigFppfProj B S₀ hS Fover } := by
      rw [StacksBridge.toAlgebraicStack_val, StacksBridge.toCatFiberedInGroupoids_val]
    rw [hval] at hess
    exact ((essentiallySmall_iff _).mp hess).1
  let Φ : F.toSchPseudofunctor.obj (.mk b) →
      (StacksBridge.toBigFppfProj B S₀ hS Fover).Fiber bB := fun x =>
    Functor.Fiber.mk (StacksBridge.toBigFppfProj_obj B S₀ hS Fover
      (⟨⟨bB, x⟩, AlgebraicGeometry.specULiftZIsTerminal.hom_ext _ _⟩ :
        StacksBridge.ToBigFppfObj B S₀ hS Fover))
  have hFsmall : Small.{u} (_root_.Quotient (isIsomorphicSetoid (F.toSchPseudofunctor.obj (.mk b)))) := by
    refine small_of_injective
      (f := fun q : _root_.Quotient (isIsomorphicSetoid (F.toSchPseudofunctor.obj (.mk b))) =>
        Quotient.mk (isIsomorphicSetoid _) (Φ q.out)) ?_
    intro q₁ q₂ hq
    obtain ⟨e⟩ : Nonempty (Φ q₁.out ≅ Φ q₂.out) := Quotient.exact hq
    have m : q₁.out ⟶ q₂.out :=
      StacksBridge.strictFiberHomEquiv B S₀ hS Fover bB q₁.out q₂.out
        (AlgebraicGeometry.specULiftZIsTerminal.hom_ext _ _)
        (AlgebraicGeometry.specULiftZIsTerminal.hom_ext _ _) e.hom
    have : IsGroupoid (F.toSchPseudofunctor.obj (.mk b)) := F.isGroupoid b.unop
    have : IsIso m := IsGroupoid.all_isIso m
    rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]
    exact Quotient.sound ⟨asIso m⟩
  exact hFsmall

/-- The isomorphism classes in each fibre of the 2-fibre product of a morphism of
Deligne--Mumford stacks with a scheme point form a `u`-small set: essential smallness of the
fibres of an algebraic stack, via fibre codes over the small étale site (the étale atlas of
the source lifts every object over an étale cover, and the morphism presheaves are sheaves). -/
@[blueprint "def.stack_layer.users.dm_stacks.small_iso_classes_of_algebraic_stack"]
theorem small_isoClasses_of_isDeligneMumford {F G : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom F G) (hF : IsDeligneMumford F) (hG : IsDeligneMumford G)
    {T : Scheme.{u}} (t : StackInGroupoids.Hom (schemeStack T) G) (b : Scheme.{u}ᵒᵖ) :
    Small.{u} (_root_.Quotient (isIsomorphicSetoid
      (CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor))) := by
  classical
  have hFsmall := small_isoClasses_of_isAlgebraicStack hF.isAlgebraicStack b
  let Code := Σ (q : _root_.Quotient (isIsomorphicSetoid (F.toSchPseudofunctor.obj (.mk b))))
    (τ : b.unop ⟶ T),
    (f.app ⟨b⟩).toFunctor.obj q.out ≅
      (t.app ⟨b⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (b.unop ⟶ T)) from ⟨⟨τ⟩⟩)
  let g : Code → _root_.Quotient (isIsomorphicSetoid
      (CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor)) := fun c =>
    Quotient.mk (isIsomorphicSetoid _)
      ⟨c.1.out, (show ULift.{u + 1} (Discrete (b.unop ⟶ T)) from ⟨⟨c.2.1⟩⟩), c.2.2⟩
  refine small_of_surjective (f := g) (fun p => ?_)
  refine Quotient.inductionOn p (fun x => ?_)
  let q : _root_.Quotient (isIsomorphicSetoid (F.toSchPseudofunctor.obj (.mk b))) :=
    Quotient.mk (isIsomorphicSetoid _) x.fst
  obtain ⟨e⟩ : Nonempty (q.out ≅ x.fst) := Quotient.exact (Quotient.out_eq q)
  refine ⟨⟨q, x.snd.down.as, (f.app ⟨b⟩).toFunctor.mapIso e ≪≫ x.iso⟩, ?_⟩
  exact Quotient.sound ⟨CategoricalPullback.mkIso e (Iso.refl x.snd) (by
    change (f.app ⟨b⟩).toFunctor.map e.hom ≫ x.iso.hom =
      ((f.app ⟨b⟩).toFunctor.map e.hom ≫ x.iso.hom) ≫ (t.app ⟨b⟩).toFunctor.map (𝟙 x.snd)
    rw [(t.app ⟨b⟩).toFunctor.map_id x.snd, Category.comp_id])⟩

end HodgeAtoms.Stack
