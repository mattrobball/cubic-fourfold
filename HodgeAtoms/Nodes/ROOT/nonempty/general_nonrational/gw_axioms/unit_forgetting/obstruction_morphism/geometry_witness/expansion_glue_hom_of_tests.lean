module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Sites.Fpqc

public section

open CategoryTheory Limits AlgebraicGeometry Opposite

namespace HodgeAtoms.Stack

universe u

/-- Unique gluing for each test of the source gives a unique morphism
whose restrictions agree with the prescribed local contractions. -/
@[blueprint "HodgeAtoms.Stack.expansion_glue_hom_of_tests"]
theorem expansion_glue_hom_of_tests {S : Scheme.{u}} {ι : Type*} {U : ι → Scheme.{u}}
    (f : ∀ i, U i ⟶ S) {X W : Scheme.{u}ᵒᵖ ⥤ Type u} (p : X ⟶ yoneda.obj S)
    (r : ∀ i, pullback p (yoneda.map (f i)) ⟶ W)
    (h : ∀ (T : Scheme.{u}) (x : yoneda.obj T ⟶ X), ∃! y : yoneda.obj T ⟶ W,
      ∀ (V : Scheme.{u}) (g : V ⟶ T) (i : ι)
        (a : yoneda.obj V ⟶ pullback p (yoneda.map (f i))),
        a ≫ pullback.fst _ _ = yoneda.map g ≫ x → yoneda.map g ≫ y = a ≫ r i) :
    ∃! c : X ⟶ W, ∀ i, pullback.fst p (yoneda.map (f i)) ≫ c = r i := by
  choose y hy using fun T x => (h T x).exists
  have nat {T V : Scheme.{u}} (x : yoneda.obj T ⟶ X) (g : V ⟶ T) :
      yoneda.map g ≫ y T x = y V (yoneda.map g ≫ x) := by
    refine (h _ _).unique ?_ (hy _ _)
    intro Z k i a ha
    rw [← yoneda.map_comp_assoc]
    exact hy T x Z (k ≫ g) i a (by rw [yoneda.map_comp_assoc]; exact ha)
  let c : X ⟶ W :=
    { app := fun T => ↾fun x => yonedaEquiv (y T.unop (yonedaEquiv.symm x))
      naturality := by
        intro T V g
        ext x
        change yonedaEquiv (y V.unop (yonedaEquiv.symm (X.map g x))) =
          W.map g (yonedaEquiv (y T.unop (yonedaEquiv.symm x)))
        rw [yonedaEquiv_naturality', nat, yonedaEquiv_symm_naturality_left]; rfl }
  have cy (T : Scheme.{u}) (x : yoneda.obj T ⟶ X) : x ≫ c = y T x := by
    apply yonedaEquiv.injective
    change yonedaEquiv (y T (yonedaEquiv.symm (yonedaEquiv x))) = _
    rw [Equiv.symm_apply_apply]
  refine ⟨c, ?_, ?_⟩
  · intro i
    ext T x
    let a : yoneda.obj T.unop ⟶ pullback p (yoneda.map (f i)) := yonedaEquiv.symm x
    have e := hy _ (a ≫ pullback.fst _ _) _ (𝟙 _) i a (by simp)
    rw [yoneda.map_id, Category.id_comp, ← cy, Category.assoc] at e
    have hEq := congrArg yonedaEquiv e
    simp only [yonedaEquiv_comp, a, Equiv.apply_symm_apply] at hEq
    exact hEq
  · intro b hb
    ext T x
    let a : yoneda.obj T.unop ⟶ X := yonedaEquiv.symm x
    have e : a ≫ b = a ≫ c := by
      rw [cy]
      refine (h _ _).unique ?_ (hy _ _)
      intro V g i z hz
      rw [← Category.assoc, ← hz, Category.assoc, hb]
    have hEq := congrArg yonedaEquiv e
    simp only [yonedaEquiv_comp, a, Equiv.apply_symm_apply] at hEq
    exact hEq

end HodgeAtoms.Stack
