module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.factor_proper_separated.cancel_ff.fiberwise_postcomposition_functor
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.factor_proper_separated.cancel_ff.fiberwise_postcomposition_functor.api
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

public section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Limits
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Each postcomposition functor on a categorical pullback has an inverse preserving the
scheme-stack coordinate. -/
@[blueprint "reduced_image.factor_proper_separated.cancel_ff.fiberwise_postcomposition_equivalence"]
theorem twoFibreProduct_cancel_fullyFaithful_postcomposition_fiber_equivalence_data
    {F G H : SchPseudofunctor.{u}} (δ : F ⟶ G) (g : G ⟶ H)
    (hg : ∀ T : Scheme.{u}, (g.app (.mk (op T))).toFunctor.Full ∧
      (g.app (.mk (op T))).toFunctor.Faithful)
    (T : Scheme.{u}) (t : (schemeStack T).toSchPseudofunctor.StrongTrans G)
    (η : TauCeti.Stack.twoFiberProduct.{u + 1, u} δ t ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} (δ ≫ g) (t ≫ g))
    (hη : ∀ b : LocallyDiscrete Scheme.{u}ᵒᵖ,
      η.app b = (twoFibreProductPostcompositionFunctor δ g t b).toCatHom) :
    ∀ b : LocallyDiscrete Scheme.{u}ᵒᵖ,
      ∃ (inv : (TauCeti.Stack.twoFiberProduct.{u + 1, u} (δ ≫ g) (t ≫ g)).obj b ⟶
          (TauCeti.Stack.twoFiberProduct.{u + 1, u} δ t).obj b)
        (unit : 𝟙 ((TauCeti.Stack.twoFiberProduct.{u + 1, u} δ t).obj b) ≅ η.app b ≫ inv)
        (counit : inv ≫ η.app b ≅
          𝟙 ((TauCeti.Stack.twoFiberProduct.{u + 1, u} (δ ≫ g) (t ≫ g)).obj b)),
        (leftZigzagIso unit counit =
          λ_ (η.app b) ≪≫ (ρ_ (η.app b)).symm) ∧
          ∀ x : (TauCeti.Stack.twoFiberProduct.{u + 1, u} (δ ≫ g) (t ≫ g)).obj b,
            (inv.toFunctor.obj x).snd = x.snd := by
  intro b
  cases b with
  | mk b =>
    rw [hη]
    let gb := (g.app (.mk b)).toFunctor
    let δb := (δ.app (.mk b)).toFunctor
    let tb := (t.app (.mk b)).toFunctor
    let : gb.Full := (hg b.unop).1
    let : gb.Faithful := (hg b.unop).2
    let P := CategoricalPullback δb tb
    let Q := CategoricalPullback ((δ ≫ g).app (.mk b)).toFunctor ((t ≫ g).app (.mk b)).toFunctor
    let q := twoFibreProductPostcompositionFunctor δ g t (.mk b)
    let fwd : P ⥤ Q :=
      { obj := fun x => ⟨x.fst, x.snd, gb.mapIso x.iso⟩
        map := fun {x y} f => ⟨f.fst, f.snd, by
          change gb.map (δb.map f.fst) ≫ gb.map y.iso.hom =
            gb.map x.iso.hom ≫ gb.map (tb.map f.snd)
          rw [← Functor.map_comp, ← Functor.map_comp]
          exact congrArg gb.map f.w⟩ }
    let inv : Q ⥤ P :=
      { obj := fun x => ⟨x.fst, x.snd, gb.preimageIso x.iso⟩
        map := fun {x y} f => ⟨f.fst, f.snd, by
          apply gb.map_injective
          set_option backward.isDefEq.respectTransparency false in
          simpa [Functor.map_comp] using f.w⟩
        map_id := fun _ => by
          apply CategoricalPullback.hom_ext <;> rfl
        map_comp := fun _ _ => by
          apply CategoricalPullback.hom_ext <;> rfl }
    let unitNat : 𝟭 P ≅ fwd ⋙ inv :=
      NatIso.ofComponents
        (fun x => CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
          erw [Iso.refl_hom, Iso.refl_hom]
          erw [CategoryTheory.Functor.map_id δb, CategoryTheory.Functor.map_id tb]
          erw [Category.id_comp, Category.comp_id]
          exact (Functor.preimage_map (F := gb) x.iso.hom)))
        (fun {x y} f => by
          apply CategoricalPullback.hom_ext
          · erw [CategoricalPullback.comp_fst, CategoricalPullback.comp_fst]
            erw [Category.comp_id, Category.id_comp]
            rfl
          · erw [CategoricalPullback.comp_snd, CategoricalPullback.comp_snd]
            erw [Category.comp_id, Category.id_comp]
            rfl)
    let counitNat : inv ⋙ fwd ≅ 𝟭 Q :=
      NatIso.ofComponents
        (fun x => CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
          erw [Iso.refl_hom, Iso.refl_hom]
          erw [CategoryTheory.Functor.map_id ((δ ≫ g).app (.mk b)).toFunctor,
            CategoryTheory.Functor.map_id ((t ≫ g).app (.mk b)).toFunctor]
          erw [Category.id_comp, Category.comp_id]
          change x.iso.hom = gb.map (gb.preimageIso x.iso).hom
          set_option backward.isDefEq.respectTransparency false in
          simp only [Functor.preimageIso_hom, Functor.map_preimage]))
        (fun {x y} f => by
          apply CategoricalPullback.hom_ext
          · erw [CategoricalPullback.comp_fst, CategoricalPullback.comp_fst]
            erw [Category.comp_id, Category.id_comp]
            rfl
          · erw [CategoricalPullback.comp_snd, CategoricalPullback.comp_snd]
            erw [Category.comp_id, Category.id_comp]
            rfl)
    have hobj (x : P) : q.obj x = fwd.obj x := by
      simpa [fwd] using twoFibreProductPostcompositionFunctor_obj δ g t (.mk b) x
    have hEqFst {A B : Q} (h : A = B) :
        (eqToHom h).fst = eqToHom (congrArg CategoricalPullback.fst h) := by
      cases h
      rfl
    have hEqSnd {A B : Q} (h : A = B) :
        (eqToHom h).snd = eqToHom (congrArg CategoricalPullback.snd h) := by
      cases h
      rfl
    have hq : q = fwd := by
      refine CategoryTheory.Functor.ext hobj ?_
      intro x y f
      apply CategoricalPullback.hom_ext
      · rw [CategoricalPullback.comp_fst, CategoricalPullback.comp_fst]
        rw [twoFibreProductPostcompositionFunctor_map_fst δ g t (.mk b) f]
        rw [hEqFst (hobj x), hEqFst (hobj y).symm]
      · rw [CategoricalPullback.comp_snd, CategoricalPullback.comp_snd]
        rw [twoFibreProductPostcompositionFunctor_map_snd δ g t (.mk b) f]
        rw [hEqSnd (hobj x), hEqSnd (hobj y).symm]
    let fHom : (TauCeti.Stack.twoFiberProduct.{u + 1, u} δ t).obj (.mk b) ⟶
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} (δ ≫ g) (t ≫ g)).obj (.mk b) :=
      q.toCatHom
    let gHom : (TauCeti.Stack.twoFiberProduct.{u + 1, u} (δ ≫ g) (t ≫ g)).obj (.mk b) ⟶
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} δ t).obj (.mk b) :=
      inv.toCatHom
    let unit₂ : 𝟙 _ ≅ fHom ≫ gHom :=
      Cat.Hom.isoMk (unitNat ≪≫ eqToIso (congrArg (fun F : P ⥤ Q => F ⋙ inv) hq.symm))
    let counitFun : inv ⋙ q ≅ 𝟭 Q :=
      (eqToIso (congrArg (fun F : P ⥤ Q => inv ⋙ F) hq.symm)).symm ≪≫ counitNat
    let counit₂ : gHom ≫ fHom ≅ 𝟙 _ :=
      Cat.Hom.isoMk counitFun
    let E := Bicategory.Equivalence.mkOfAdjointifyCounit (f := fHom) (g := gHom) unit₂ counit₂
    refine ⟨E.inv, E.unit, E.counit, E.left_triangle, ?_⟩
    intro x
    rfl

end HodgeAtoms.Stack
