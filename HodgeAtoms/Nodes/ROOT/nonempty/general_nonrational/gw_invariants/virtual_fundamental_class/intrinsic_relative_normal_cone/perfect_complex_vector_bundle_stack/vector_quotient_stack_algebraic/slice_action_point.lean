module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_product_projection
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_projection
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_operators
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_domain_lift_snd.api
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

public section

open CategoryTheory Opposite Limits
open scoped Pseudofunctor.StrongTrans
open CategoryTheory.Pseudofunctor.CoGrothendieck (ι forget)

universe vc uc w

namespace HodgeAtoms.Stack

variable {C : Type uc} [Category.{vc} C] {R : Cᵒᵖ ⥤ CommRingCat.{w}}
  {X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w, w + 1}}
  {P : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{w, w + 1}}

set_option quotPrecheck false

set_option hygiene false in
local notation "D" =>
  TauCeti.Stack.twoFiberProduct.{w+1, w, vc, uc} (scalarProdSnd R X) (totalStackProj P)

set_option hygiene false in
local notation "prE" =>
  TauCeti.Stack.twoFiberProduct.snd.{w+1, w, vc, uc} (scalarProdSnd R X) (totalStackProj P)

set_option backward.isDefEq.respectTransparency false in
/-- Inserting a scalar is a map on total categories: every arrow of the total stack whose
underlying map carries one scalar to another lifts, uniquely over the total stack, to the action
domain. The lifts preserve identities and composites. -/
theorem exists_scalarPointMaps :
    (CategoryTheory.Pseudofunctor.CoGrothendieck.map prE).Faithful ∧
    ∃ pm : ∀ {x' x : (totalStack P).CoGrothendieck} (k : x' ⟶ x) (s : R.obj (op x.base))
        (s' : R.obj (op x'.base)), R.map k.base.op s = s' →
        ((⟨x'.base, CategoricalPullback.mk (Discrete.mk s', x'.fiber.base) x'.fiber
            (Iso.refl _)⟩ : (D).CoGrothendieck) ⟶
          ⟨x.base, CategoricalPullback.mk (Discrete.mk s, x.fiber.base) x.fiber (Iso.refl _)⟩),
      (∀ {x' x : (totalStack P).CoGrothendieck} (k : x' ⟶ x) (s s') (h),
        (CategoryTheory.Pseudofunctor.CoGrothendieck.map prE).map (pm k s s' h) = k) ∧
      (∀ (x : (totalStack P).CoGrothendieck) (s) (h), pm (𝟙 x) s s h = 𝟙 _) ∧
      (∀ {x'' x' x : (totalStack P).CoGrothendieck} (k : x'' ⟶ x') (l : x' ⟶ x) (s s' s'')
        (h1 : R.map k.base.op s' = s'') (h2 : R.map l.base.op s = s')
        (h3 : R.map (k ≫ l).base.op s = s''),
        pm (k ≫ l) s s'' h3 = pm k s' s'' h1 ≫ pm l s s' h2) ∧
      (∀ {x' x : (totalStack P).CoGrothendieck} (k : x' ⟶ x) (s s') (h),
        (pm k s s' h).base = k.base) ∧
      (∀ {x' x : (totalStack P).CoGrothendieck} (k : x' ⟶ x) (hs : R.map k.base.op 1 = 1),
        HEq ((CategoryTheory.Pseudofunctor.CoGrothendieck.map
          (scalarSection (R := R) (X := X) (P := P) true)).map k) (pm k 1 1 hs)) := by
  have faithful : (CategoryTheory.Pseudofunctor.CoGrothendieck.map prE).Faithful := by
    refine ⟨fun {a b} f g e => ?_⟩
    obtain ⟨fb, ff⟩ := f
    obtain ⟨gb, gf⟩ := g
    obtain rfl : fb = gb := congrArg (·.base) e
    have esnd : ff.snd = gf.snd := by
      simpa [TauCeti.Stack.twoFiberProduct.snd] using
        CategoryTheory.Pseudofunctor.CoGrothendieck.Hom.congr e
    refine congrArg (CategoryTheory.Pseudofunctor.CoGrothendieck.Hom.mk fb) ?_
    refine CategoricalPullback.hom_ext (Prod.ext (Subsingleton.elim _ _) ?_) esnd
    have wf := ff.w
    rw [esnd] at wf
    exact (cancel_mono _).1 (wf.trans gf.w.symm)
  let pm : ∀ {x' x : (totalStack P).CoGrothendieck} (k : x' ⟶ x) (s : R.obj (op x.base))
      (s' : R.obj (op x'.base)), R.map k.base.op s = s' →
      ((⟨x'.base, CategoricalPullback.mk (Discrete.mk s', x'.fiber.base) x'.fiber
          (Iso.refl _)⟩ : (D).CoGrothendieck) ⟶
        ⟨x.base, CategoricalPullback.mk (Discrete.mk s, x.fiber.base) x.fiber (Iso.refl _)⟩) :=
    fun k s s' h =>
      { base := k.base
        fiber :=
          { fst := (eqToHom (congrArg Discrete.mk h.symm), k.fiber.base)
            snd := k.fiber
            w := by
              rw [TauCeti.Stack.twoFiberProduct.map_obj_iso']
              simp [TauCeti.Stack.twoFiberProduct.mapIso, scalarProdSnd, totalStackProj]
              exact (congrArg (fun q => _ ≫ q) (Category.comp_id _)).trans (Category.comp_id _) } }
  have over : ∀ {x' x : (totalStack P).CoGrothendieck} (k : x' ⟶ x) (s s') (h),
      (CategoryTheory.Pseudofunctor.CoGrothendieck.map prE).map (pm k s s' h) = k :=
    fun k s s' h => CategoryTheory.Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl
      (by simp [pm, TauCeti.Stack.twoFiberProduct.snd])
  refine ⟨faithful, pm, over, fun x s h => ?_, fun k l s s' s'' h1 h2 h3 => ?_,
    fun k s s' h => rfl, fun k hs => heq_of_eq (faithful.map_injective
      ((scalarSection_snd_map true k).trans (over k 1 1 hs).symm))⟩
  · refine faithful.map_injective ?_
    rw [over (𝟙 x) s s h, CategoryTheory.Functor.map_id]
    rfl
  · refine faithful.map_injective ?_
    rw [CategoryTheory.Functor.map_comp, over (k ≫ l) s s'' h3, over k s' s'' h1,
      over l s s' h2]

end HodgeAtoms.Stack
