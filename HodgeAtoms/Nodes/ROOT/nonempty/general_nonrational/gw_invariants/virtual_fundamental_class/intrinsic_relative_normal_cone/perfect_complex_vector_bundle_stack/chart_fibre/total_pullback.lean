module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import TauCeti.AlgebraicGeometry.Stack.TwoFiberProduct
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_fibre.categorical_pullback_square
import HodgeAtoms.Nodes.«def».stack_layer.stack_vector_bundle_projection_base_change

/-!
# Total category of a 2-fibre product of stacks

For morphisms `q : Q ⟶ H` and `wW : schemeStack W ⟶ H` of stacks in groupoids, the total
category of their 2-fibre product is equivalent to the categorical pullback of the total
functors of `q` and `wW`, compatibly with the second projections.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open HodgeAtoms

universe u

/-- The total pullback equivalence preserves the gluing isomorphism of each
fibre point via vertical inclusion, over the specified second projection. -/
theorem exists_isEquivalence_categoricalPullback_twoFiberProduct_marked
    {W : Scheme.{u}} {Q H : StackInGroupoids.{u}}
    (q : StackInGroupoids.Hom Q H) (wW : StackInGroupoids.Hom (schemeStack W) H) :
    ∃ Xp : (StackInGroupoids.twoFiberProduct q wW).toSchPseudofunctor.CoGrothendieck ⥤
        CategoricalPullback (Pseudofunctor.CoGrothendieck.map q)
          (Pseudofunctor.CoGrothendieck.map wW),
      Xp.IsEquivalence ∧
        ∃ p : Xp ⋙ CategoricalPullback.π₂ _ _ ≅
          Pseudofunctor.CoGrothendieck.map
            (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q wW),
        ∀ x, ∃ i : Xp.obj x ≅
          ⟨⟨x.base, x.fiber.fst⟩, ⟨x.base, x.fiber.snd⟩,
            (Pseudofunctor.CoGrothendieck.ι H.toSchPseudofunctor x.base).mapIso x.fiber.iso⟩,
          i.hom.snd = p.hom.app x := by
  obtain ⟨γ, hγ, hinj, hfull, hess⟩ :=
    coGrothendieck_twoFiberProduct_marked.{u, u + 1, u, u + 1}
      (F := Q.toSchPseudofunctor) (G := (schemeStack W).toSchPseudofunctor)
      (H := H.toSchPseudofunctor) q wW
  let l : (StackInGroupoids.twoFiberProduct q wW).toSchPseudofunctor.CoGrothendieck ⥤
      Q.toSchPseudofunctor.CoGrothendieck :=
    Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q wW)
  let r : (StackInGroupoids.twoFiberProduct q wW).toSchPseudofunctor.CoGrothendieck ⥤
      (schemeStack W).toSchPseudofunctor.CoGrothendieck :=
    Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q wW)
  have hfull' : ∀ (x y : (StackInGroupoids.twoFiberProduct q wW).toSchPseudofunctor.CoGrothendieck)
      (n : l.obj x ⟶ l.obj y) (s : r.obj x ⟶ r.obj y),
      (Pseudofunctor.CoGrothendieck.map q).map n ≫ γ.hom.app y =
        γ.hom.app x ≫ (Pseudofunctor.CoGrothendieck.map wW).map s →
      ∃! h : x ⟶ y, l.map h = n ∧ r.map h = s := by
    intro x y n s hcond
    obtain ⟨h, hfst, hsnd⟩ := hfull x y n s hcond
    exact ⟨h, ⟨hfst, hsnd⟩, fun h' ⟨hfst', hsnd'⟩ =>
      hinj h' h (hfst'.trans hfst.symm) (hsnd'.trans hsnd.symm)⟩
  have hess' : ∀ (a : Q.toSchPseudofunctor.CoGrothendieck)
      (d : (schemeStack W).toSchPseudofunctor.CoGrothendieck)
      (ζ : (Pseudofunctor.CoGrothendieck.map q).obj a ≅
        (Pseudofunctor.CoGrothendieck.map wW).obj d),
      ∃ (x : (StackInGroupoids.twoFiberProduct q wW).toSchPseudofunctor.CoGrothendieck)
        (i : l.obj x ≅ a) (k : r.obj x ≅ d),
        (Pseudofunctor.CoGrothendieck.map q).map i.hom ≫ ζ.hom =
          γ.hom.app x ≫ (Pseudofunctor.CoGrothendieck.map wW).map k.hom := by
    intro a d ζ
    obtain ⟨x, i, k, hx⟩ := hess a d ζ.symm
    refine ⟨x, i, k, ?_⟩
    have h2 := congrArg (· ≫ ζ.hom) hx
    simp only [Category.assoc, Iso.symm_hom, Iso.inv_hom_id, Category.comp_id] at h2
    exact h2.symm
  obtain ⟨H', hHeq, pIso, hmark⟩ :=
    exists_equivalence_categoricalPullback_marked l r γ hfull' hess'
  refine ⟨H', hHeq, pIso, ?_⟩
  intro x
  have hx := hmark x
  have hcomp : γ.app x =
      (Pseudofunctor.CoGrothendieck.ι H.toSchPseudofunctor x.base).mapIso x.fiber.iso :=
    Iso.ext (hγ x)
  exact (congrArg (fun e => ∃ i : H'.obj x ≅ ⟨l.obj x, r.obj x, e⟩,
    i.hom.snd = pIso.hom.app x) hcomp).mp hx

/-- The total category of the 2-fibre product of a morphism of stacks in groupoids with the
stack of a scheme is the categorical pullback of the total categories, compatibly with the
second projections. -/
theorem exists_isEquivalence_categoricalPullback_twoFiberProduct
    {W : Scheme.{u}} {Q H : StackInGroupoids.{u}}
    (q : StackInGroupoids.Hom Q H) (wW : StackInGroupoids.Hom (schemeStack W) H) :
    ∃ Xp : (StackInGroupoids.twoFiberProduct q wW).toSchPseudofunctor.CoGrothendieck ⥤
        CategoricalPullback (Pseudofunctor.CoGrothendieck.map q)
          (Pseudofunctor.CoGrothendieck.map wW),
      Xp.IsEquivalence ∧
        Nonempty (Xp ⋙ CategoricalPullback.π₂ _ _ ≅
          Pseudofunctor.CoGrothendieck.map
            (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q wW)) := by
  obtain ⟨H', hHeq, pIso, _⟩ := exists_isEquivalence_categoricalPullback_twoFiberProduct_marked q wW
  exact ⟨H', hHeq, ⟨pIso⟩⟩

end HodgeAtoms.Stack
