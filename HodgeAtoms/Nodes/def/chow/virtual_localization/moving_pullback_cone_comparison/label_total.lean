module

public import HodgeAtoms.Nodes.«def».stack_finite_locally_free_module
import StacksFrontier.CategoryTheory.Sites.Simplicial.TotalContinuousMorphism

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v

set_option backward.isDefEq.respectTransparency false

/-- Unique factorization by labels in the fibres implies unique factorization
on the total category, including arrows over nonidentity scheme maps. -/
theorem label_bijective_total {F Q : StackInGroupoids.{u}} (t : StackInGroupoids.Hom F Q)
    (G : ∀ (S : Scheme.{u}), F.toSchPseudofunctor.obj ⟨op S⟩ → Type v)
    (d : ∀ S x, G S x → ((t.app ⟨op S⟩).toFunctor.obj x ⟶
      (t.app ⟨op S⟩).toFunctor.obj x))
    (bij : ∀ S (x y : F.toSchPseudofunctor.obj ⟨op S⟩), Function.Bijective
      (fun v : G S x × (x ⟶ y) => d S x v.1 ≫ (t.app ⟨op S⟩).toFunctor.map v.2))
    (x y : F.toSchPseudofunctor.CoGrothendieck) :
    Function.Bijective (fun v : G x.base x.fiber × (x ⟶ y) =>
      (ι Q.toSchPseudofunctor x.base).map (d x.base x.fiber v.1) ≫ (map t).map v.2) := by
  let T := (t.app ⟨op x.base⟩).toFunctor
  let Y (a : x.base ⟶ y.base) := (F.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj y.fiber
  let e (a : x.base ⟶ y.base) := (Cat.Hom.toNatIso (t.naturality a.op.toLoc)).app y.fiber
  have formula (g : G x.base x.fiber) (a : x.base ⟶ y.base) (b : x.fiber ⟶ Y a) :
      (ι Q.toSchPseudofunctor x.base).map (d x.base x.fiber g) ≫
        (map t).map (⟨a, b⟩ : x ⟶ y) =
      (⟨a, (d x.base x.fiber g ≫ T.map b) ≫ (e a).hom⟩ :
        (map t).obj x ⟶ (map t).obj y) := by
    rw [Category.assoc]
    exact Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.ι_map_comp_mk
      (F := Q.toSchPseudofunctor) x.base (d x.base x.fiber g) (Y := (map t).obj y)
        a (T.map b ≫ (e a).hom)
  constructor
  · rintro ⟨g, ⟨a, b⟩⟩ ⟨h, ⟨a', b'⟩⟩ eq
    dsimp only at eq
    rw [formula, formula] at eq
    obtain rfl : a = a' := congrArg (fun k => k.base) eq
    have hf := Pseudofunctor.CoGrothendieck.Hom.congr eq
    simp only [eqToHom_refl, Category.comp_id] at hf
    have pair : (g, b) = (h, b') :=
      (bij x.base x.fiber (Y a)).injective ((cancel_mono (e a).hom).mp hf)
    cases pair
    rfl
  · rintro ⟨a, b⟩
    obtain ⟨⟨g, f⟩, hf⟩ := (bij x.base x.fiber (Y a)).surjective (b ≫ (e a).inv)
    refine ⟨(g, ⟨a, f⟩), ?_⟩
    dsimp only
    rw [formula]
    have he : (d x.base x.fiber g ≫ T.map f) ≫ (e a).hom = b :=
      (congrArg (fun k => k ≫ (e a).hom) hf).trans (by rw [Category.assoc,
        Iso.inv_hom_id, Category.comp_id])
    rw [he]

end HodgeAtoms.Stack

