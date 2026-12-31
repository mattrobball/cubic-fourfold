module

public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison
import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory

public section

set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans MonObj
namespace HodgeAtoms.Stack

open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

set_option quotPrecheck false
local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "ap(" f "," V ")" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f ⟨op V⟩)
local notation "cm(" x ")" => Pseudofunctor.CoGrothendieck.map x
local notation "OnBase" Y:max => StackOver.ofSlice (Y).val (Y).property.1 (Y).property.2
local infixr:80 " ≫ₛ " => Pseudofunctor.StrongTrans.vcomp

set_option backward.isDefEq.respectTransparency false in
/-- A map `t` from a stack `W` over `S` to a group scheme `T` over `S` gives, for a map `τ` over
`S` from `W` to the stack of a stack on the slice, a group parameter on the objects of the slice
that `τ` attaches to the points of `W`: it is natural in the points, it is the unit on the points
coming from a map `w` along which `t` is the unit, and it computes `t` on every restriction. -/
theorem bigJFixed_loop_parameter {S : Scheme.{0}} (T : Grp (Over S)) {W Q : StackOver S}
    (t : StackOver.Hom W ⟨schemeStack T.X.left, schemeStackMap T.X.hom⟩)
    (w : St Q.X ⟶ St W.X)
    (hw : ∀ (V : Scheme.{0}) (x : (St Q.X).obj ⟨op V⟩),
      ((ap(t.left,V)).obj ((ap(w,V)).obj x)).down.as =
        (1 : Over.mk (((ap(W.toBase,V)).obj ((ap(w,V)).obj x)).down.as) ⟶ T.X).left)
    (F : FppfSliceStack S) (τ : StackOver.Hom W (OnBase F)) :
    let D := cm(τ.left) ⋙ sliceExtensionTotalComparison F.val
    ∃ g : ∀ x, (D.obj x).base ⟶ T.X,
      (∀ {x y} (f : x ⟶ y), (D.map f).base ≫ g y = g x) ∧
      (∀ z, g (cm(w).obj z) = 1) ∧
      ∀ (V : Scheme.{0}) (x : (St W.X).obj ⟨op V⟩) (U : Scheme.{0}) (k : U ⟶ V),
        ((ap(t.left,U)).obj (((St W.X).map k.op.toLoc).toFunctor.obj x)).down.as =
          k ≫ eqToHom ((ap(τ.left,V)).obj x).2.symm ≫ (g ⟨V,x⟩).left := by
  intro D
  have ht : (t.left : StackInGroupoids.Hom W.X (schemeStack T.X.left)) ≫ₛ
      schemeStackMap T.X.hom = W.toBase := Over.w t
  have hτ : (τ.left : StackInGroupoids.Hom W.X (OnBase F).X) ≫ₛ (OnBase F).toBase = W.toBase :=
    Over.w τ
  have aux : ∀ {X Z : Scheme.{0}} (f : X ⟶ Z) (V : Scheme.{0})
      (a : (St (schemeStack X)).obj ⟨op V⟩),
      ((ap(schemeStackMap f,V)).obj a).down.as = a.down.as ≫ f := by
    intro X Z f V a
    rw [schemeStackMap_def]
    rfl
  let a : ∀ (V : Scheme.{0}) (_ : (St W.X).obj ⟨op V⟩), (totalProj F.val).Fiber V :=
    fun V x => (ap(τ.left,V)).obj x
  let c : ∀ (V : Scheme.{0}) (_ : (St W.X).obj ⟨op V⟩), V ⟶ T.X.left :=
    fun V x => ((ap(t.left,V)).obj x).down.as
  have hA : ∀ (V : Scheme.{0}) (x : (St W.X).obj ⟨op V⟩),
      c V x ≫ T.X.hom = ((ap(W.toBase,V)).obj x).down.as :=
    fun V x => (aux T.X.hom V _).symm.trans
      (congrArg (fun k : StackInGroupoids.Hom W.X (schemeStack S) => ((ap(k,V)).obj x).down.as) ht)
  have hB : ∀ (V : Scheme.{0}) (x : (St W.X).obj ⟨op V⟩),
      ((ap(W.toBase,V)).obj x).down.as = SliceExtension.g (a V x) := by
    intro V x
    have h1 := congrArg
      (fun k : StackInGroupoids.Hom W.X (schemeStack S) => ((ap(k,V)).obj x).down.as) hτ
    have h2 := SliceExtension.mk_eta (a V x)
    have h3 := StackOver.ofSlice_toBase_mk F.property.1 F.property.2 (SliceExtension.g (a V x))
      ((SliceExtension.base_eq (a V x)).symm ▸ (a V x).1.fiber)
    exact h1.symm.trans ((congrArg (fun y : (St (OnBase F).X).obj ⟨op V⟩ =>
      ((ap((OnBase F).toBase,V)).obj y).down.as) h2.symm).trans
        (congrArg (fun y : (St (schemeStack S)).obj ⟨op V⟩ => y.down.as) h3))
  have hc : ∀ (V : Scheme.{0}) (x : (St W.X).obj ⟨op V⟩),
      c V x ≫ T.X.hom = SliceExtension.g (a V x) := fun V x => (hA V x).trans (hB V x)
  have nat : ∀ (V : Scheme.{0}) (x : (St W.X).obj ⟨op V⟩) (U : Scheme.{0}) (k : U ⟶ V),
      c U (((St W.X).map k.op.toLoc).toFunctor.obj x) = k ≫ c V x := by
    intro V x U k
    have n := (Pseudofunctor.StrongTrans.naturality t.left k.op.toLoc).hom.toNatTrans.app x
    exact Pseudofunctor.ofPresheaf.eq_of_hom n
  have homeq : ∀ (V : Scheme.{0}) {x y : (St W.X).obj ⟨op V⟩} (_ : x ⟶ y), c V x = c V y := by
    intro V x y f
    exact Pseudofunctor.ofPresheaf.eq_of_hom ((ap(t.left,V)).map f)
  have key : ∀ {A B C E Z : Scheme.{0}} (p : A = B) (fb : B ⟶ C) (q : C = E) (q' : E = C)
      (cy : C ⟶ Z), (eqToHom p ≫ fb ≫ eqToHom q) ≫ eqToHom q' ≫ cy = eqToHom p ≫ fb ≫ cy := by
    intro A B C E Z p fb q q' cy
    subst q
    simp
  have key1 : ∀ {U U' : Over S} (k : U ⟶ T.X) (e : U = U')
      (_ : k.left = eqToHom (congrArg Over.left e) ≫ (1 : U' ⟶ T.X).left), k = 1 := by
    intro U U' k e h
    subst e
    exact Over.OverMorphism.ext
      (h.trans ((congrArg (· ≫ _) (eqToHom_refl _ _)).trans (Category.id_comp _)))
  have key2 : ∀ {A B Z : Scheme.{0}} (p : A = B) (q : B = A) (m : A ⟶ Z),
      m = eqToHom p ≫ eqToHom q ≫ m := by
    intro A B Z p q m
    subst p
    simp
  obtain ⟨g, gl⟩ : ∃ g : ∀ x, (D.obj x).base ⟶ T.X, ∀ x : (St W.X).CoGrothendieck,
      (g x).left = eqToHom (congrArg Over.left (SliceExtension.base_eq (a x.base x.fiber))) ≫
        c x.base x.fiber :=
    ⟨fun x => eqToHom (SliceExtension.base_eq (a x.base x.fiber)) ≫
        Over.homMk (c x.base x.fiber) (hc x.base x.fiber),
      fun x => (Over.comp_left _ _).trans
        (congrArg (· ≫ c x.base x.fiber) (over_eqToHom_left_congr _))⟩
  refine ⟨g, ?_, ?_, ?_⟩
  · intro x y f
    have h1 := sliceExtensionTotalComparison_map_base_left_map (F := F.val) (P := St W.X)
      (show St W.X ⟶ sliceExtension F.val from τ.left) f
    have h2 : c x.base x.fiber = f.base ≫ c y.base y.fiber :=
      (homeq x.base f.fiber).trans (nat y.base y.fiber x.base f.base)
    refine Over.OverMorphism.ext ((Over.comp_left _ _).trans ?_)
    refine (congrArg (· ≫ (g y).left) h1).trans ?_
    refine (congrArg (_ ≫ ·) (gl y)).trans ?_
    refine Eq.trans ?_ ((gl x).trans (congrArg (_ ≫ ·) h2)).symm
    exact key _ _ _ _ _
  · intro z
    refine key1 _ ((SliceExtension.base_eq (a z.base ((ap(w,z.base)).obj z.fiber))).trans
      (congrArg Over.mk (hB z.base ((ap(w,z.base)).obj z.fiber)).symm)) ?_
    exact (gl (cm(w).obj z)).trans (congrArg (_ ≫ ·) (hw z.base z.fiber))
  · intro V x U k
    refine (nat V x U k).trans (congrArg (k ≫ ·) ?_)
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (gl ⟨V,x⟩)).symm
    exact key2 _ _ _

end HodgeAtoms.Stack
