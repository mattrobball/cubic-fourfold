module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_map_iso

/-!
# Arrows between test points of a stack

Arrows of test points are determined by their base after composition with an arrow, arrows over an
identity come from the fibre, and arrows of test points of a scheme stack are morphisms of schemes.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- Arrows of test points with the same base and the same composite with an arrow are equal. -/
theorem eq_of_comp_eq_of_base_eq (X : SchPseudofunctor.{u}) (hX : IsGroupoidValued X)
    {a b c : X.CoGrothendieck} (f g : a ⟶ b) (k : b ⟶ c) (hb : f.base = g.base)
    (h : f ≫ k = g ≫ k) : f = g := by
  obtain ⟨f₀, f₁⟩ := f
  obtain ⟨g₀, g₁⟩ := g
  obtain rfl : f₀ = g₀ := hb
  let := hX a.base
  let r := (X.map f₀.op.toLoc).toFunctor.map k.fiber ≫
    (X.mapComp k.base.op.toLoc f₀.op.toLoc).inv.toNatTrans.app c.fiber
  have h' : f₁ ≫ r = g₁ ≫ r :=
    (Pseudofunctor.CoGrothendieck.Hom.congr h).trans (Category.comp_id _)
  have hr : IsIso r := inferInstance
  obtain rfl : f₁ = g₁ := (cancel_mono r).1 h'
  rfl

/-- An arrow of test points over an identity comes from an arrow of the fibre. -/
theorem exists_ι_map_of_base_eq_id {X : SchPseudofunctor.{u}} {V : Scheme.{u}}
    {x y : X.obj ⟨op V⟩} (m : (⟨V, x⟩ : X.CoGrothendieck) ⟶ ⟨V, y⟩) (hm : m.base = 𝟙 V) :
    ∃ φ : x ⟶ y, (Pseudofunctor.CoGrothendieck.ι X V).map φ = m := by
  obtain ⟨b, f⟩ := m
  obtain rfl : b = 𝟙 V := hm
  refine ⟨f ≫ (X.mapId ⟨op V⟩).hom.toNatTrans.app y, ?_⟩
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
  refine Eq.trans ?_ (Category.comp_id _).symm
  refine (Category.assoc _ _ _).trans ?_
  exact (congrArg (f ≫ ·) (Cat.Hom.hom_inv_id_toNatTrans_app (X.mapId ⟨op V⟩) y)).trans
    (Category.comp_id _)

/-- Arrows of a discrete category are equal. -/
private theorem discrete_hom_ext {α : Type u} {a b : Discrete α} (f g : a ⟶ b) : f = g :=
  Subsingleton.elim f g

/-- Arrows between test points of a scheme stack are determined by their base. -/
theorem schemeStack_arrow_ext {P : Scheme.{u}}
    {x y : (schemeStack P).toSchPseudofunctor.CoGrothendieck} (f g : x ⟶ y)
    (h : f.base = g.base) : f = g := by
  obtain ⟨f₀, f₁⟩ := f
  obtain ⟨g₀, g₁⟩ := g
  obtain rfl : f₀ = g₀ := h
  have : f₁ = g₁ := discrete_hom_ext (a := ULift.down.{u + 1} (α := Discrete (x.base ⟶ P)) x.fiber)
    (b := ULift.down.{u + 1} (α := Discrete (x.base ⟶ P))
      (((schemeStack P).toSchPseudofunctor.map f₀.op.toLoc).toFunctor.obj y.fiber)) f₁ g₁
  rw [this]

/-- A morphism of schemes over `P` is the base of an arrow of test points of the stack of `P`. -/
theorem exists_schemeStack_arrow {P V W : Scheme.{u}} (p : V ⟶ P) (w : W ⟶ P) (f : V ⟶ W)
    (h : f ≫ w = p) :
    ∃ k : (⟨V, show ULift.{u + 1} (Discrete (V ⟶ P)) from ⟨⟨p⟩⟩⟩ :
        (schemeStack P).toSchPseudofunctor.CoGrothendieck) ⟶
      ⟨W, show ULift.{u + 1} (Discrete (W ⟶ P)) from ⟨⟨w⟩⟩⟩, k.base = f :=
  ⟨⟨f, eqToHom (congrArg (fun k => (⟨⟨k⟩⟩ : ULift.{u + 1} (Discrete (V ⟶ P)))) h.symm)⟩, rfl⟩

/-- The base of an arrow of test points of the stack of `P` is a morphism over `P`. -/
theorem schemeStack_arrow_base {P V W : Scheme.{u}} {p : V ⟶ P} {w : W ⟶ P}
    (k : (⟨V, show ULift.{u + 1} (Discrete (V ⟶ P)) from ⟨⟨p⟩⟩⟩ :
        (schemeStack P).toSchPseudofunctor.CoGrothendieck) ⟶
      ⟨W, show ULift.{u + 1} (Discrete (W ⟶ P)) from ⟨⟨w⟩⟩⟩) : k.base ≫ w = p :=
  (Discrete.eq_of_hom k.fiber).symm

/-- The functor on test points of a composite is the composite of the functors. -/
theorem map_vcomp_map {X Y Z : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X Y)
    (g : StackInGroupoids.Hom Y Z) {x y : X.toSchPseudofunctor.CoGrothendieck} (k : x ⟶ y) :
    (Pseudofunctor.CoGrothendieck.map (f.vcomp g)).map k =
      (Pseudofunctor.CoGrothendieck.map g).map ((Pseudofunctor.CoGrothendieck.map f).map k) := by
  have h := Functor.congr_hom (Pseudofunctor.CoGrothendieck.map_comp_eq
    (F := X.toSchPseudofunctor) (G := Y.toSchPseudofunctor) (H := Z.toSchPseudofunctor) f g) k
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h
  exact h

/-- A 2-cell filling a square of stacks gives an isomorphism of the composite functors on test points,
whose components come from the components of the cell. -/
theorem exists_iso_map_comp {W X Y Z : StackInGroupoids.{u}} (f : StackInGroupoids.Hom W X)
    (g : StackInGroupoids.Hom X Z) (f' : StackInGroupoids.Hom W Y) (g' : StackInGroupoids.Hom Y Z)
    (i : @Iso (W.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (f.vcomp g) (f'.vcomp g')) :
    ∃ N : Pseudofunctor.CoGrothendieck.map f ⋙ Pseudofunctor.CoGrothendieck.map g ≅
        Pseudofunctor.CoGrothendieck.map f' ⋙ Pseudofunctor.CoGrothendieck.map g',
      ∀ x, N.hom.app x = (Pseudofunctor.CoGrothendieck.ι Z.toSchPseudofunctor x.base).map
        ((i.hom.as.app ⟨op x.base⟩).toNatTrans.app x.fiber) := by
  let M := coGrothendieckMapIso i
  let n : ∀ x, (Pseudofunctor.CoGrothendieck.map g).obj ((Pseudofunctor.CoGrothendieck.map f).obj x) ≅
      (Pseudofunctor.CoGrothendieck.map g').obj ((Pseudofunctor.CoGrothendieck.map f').obj x) :=
    fun x => M.app x
  refine ⟨NatIso.ofComponents n fun {x y} k => ?_, fun x => coGrothendieckMapIso_hom_app i x⟩
  exact (congrArg (· ≫ (n y).hom) (map_vcomp_map f g k)).symm.trans ((M.hom.naturality k).trans
    (congrArg ((n x).hom ≫ ·) (map_vcomp_map f' g' k)))

end HodgeAtoms.Stack
