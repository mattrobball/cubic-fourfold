module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Sheafification
import Mathlib.CategoryTheory.Sites.LocallyBijective

public section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite

universe u v w w'

/-- A unit is invertible at a sheaf if applying the left adjoint to sections
is injective and every map on the images of sheafified representables comes
locally from a section. -/
@[blueprint "sheaf_unit_iso_of_local_section_descent"]
theorem sheafUnitIsoOfLocalSectionDescent
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [HasWeakSheafify J (Type v)] {D : Type w} [Category.{w'} D]
    {L : Sheaf J (Type v) ⥤ D} {R : D ⥤ Sheaf J (Type v)}
    (A : L ⊣ R) (F : Sheaf J (Type v)) :
    let Y := yoneda ⋙ presheafToSheaf J (Type v)
    (∀ V, Function.Injective (fun a : Y.obj V ⟶ F => L.map a)) →
    (∀ V (b : L.obj (Y.obj V) ⟶ L.obj F), ∃ S : Sieve V, S ∈ J V ∧
      ∀ ⦃W⦄ (j : W ⟶ V), S j → ∃ t : Y.obj W ⟶ F, L.map t = L.map (Y.map j) ≫ b) →
    IsIso (A.unit.app F) := by
  intro Y hinj hloc
  let e (V : C) (G : Sheaf J (Type v)) : (Y.obj V ⟶ G) ≃ G.obj.obj (op V) :=
    ((sheafificationAdjunction J (Type v)).homEquiv (yoneda.obj V) G).trans yonedaEquiv
  let G := R.obj (L.obj F)
  let k (V : C) : (L.obj (Y.obj V) ⟶ L.obj F) ≃ G.obj.obj (op V) :=
    (A.homEquiv _ _).trans (e V G)
  have hu (V : C) (t : Y.obj V ⟶ F) :
      k V (L.map t) = (A.unit.app F).hom.app (op V) (e V F t) := by
    dsimp only [k, Equiv.trans_apply]
    have h : A.unit.app (Y.obj V) ≫ R.map (L.map t) = t ≫ A.unit.app F :=
      (A.unit.naturality t).symm
    rw [Adjunction.homEquiv_unit, h]
    exact congrArg (fun g : yoneda.obj V ⟶ G.obj => yonedaEquiv g)
      ((sheafificationAdjunction J (Type v)).homEquiv_naturality_right
        (X := yoneda.obj V) t (A.unit.app F))
  have hk {W V : C} (j : W ⟶ V) (b : L.obj (Y.obj V) ⟶ L.obj F) :
      k W (L.map (Y.map j) ≫ b) = G.obj.map j.op (k V b) := by
    dsimp only [k, Equiv.trans_apply]
    rw [Adjunction.homEquiv_naturality_left]
    dsimp only [e, Y, Equiv.trans_apply, Functor.comp_map]
    rw [Adjunction.homEquiv_naturality_left, yonedaEquiv_naturality]
  refine (Sheaf.isLocallyBijective_iff_isIso _).mp ⟨?_, ?_⟩
  · rw [Sheaf.isLocallyInjective_iff_injective]
    intro V x y h
    obtain ⟨s, rfl⟩ := (e V.unop F).surjective x
    obtain ⟨t, rfl⟩ := (e V.unop F).surjective y
    exact congrArg (e V.unop F) (hinj V.unop ((k V.unop).injective
      ((hu V.unop s).trans (h.trans (hu V.unop t).symm))))
  · change Presheaf.IsLocallySurjective J (A.unit.app F).hom
    constructor
    intro V z
    obtain ⟨b, rfl⟩ := (k V).surjective z
    obtain ⟨S, hS, hs⟩ := hloc V b
    refine J.superset_covering ?_ hS
    intro W j hj
    obtain ⟨t, ht⟩ := hs j hj
    exact ⟨e W F t, (hu W t).symm.trans ((congrArg (k W) ht).trans (hk j b))⟩

end HodgeAtoms.Stack
