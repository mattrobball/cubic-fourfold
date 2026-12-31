module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.split_cover
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicGeometry.Geometrically.Connected

public section

open CategoryTheory Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u
set_option backward.isDefEq.respectTransparency false

/-- A natural vertical endomorphism on the triple overlap of a connected
flat cover is determined by its values on the diagonal. The last lift
is kept in the source stack and the other two vary independently. -/
theorem totalVerticalOfDiagonal {K : Type u} [Field K]
    {Z : StackOver (Spec (CommRingCat.of K))} (hDM : IsDeligneMumford Z.X)
    (hSep : dmFiniteTypeProperStacks.IsSeparatedStack Z)
    {P : StackInGroupoids.{u}} (p : P.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor)
    {E B : Scheme.{u}} (π : E ⟶ B)
    [GeometricallyConnected π] [Flat π] [LocallyOfFinitePresentation π]
    (v : ∀ x : P.toSchPseudofunctor.CoGrothendieck, x.base ⟶ E)
    (hv : ∀ {x y : P.toSchPseudofunctor.CoGrothendieck} (k : x ⟶ y), k.base ≫ v y = v x) :
    let F := Pseudofunctor.CoGrothendieck.map p
    ∀ a : ∀ (x : P.toSchPseudofunctor.CoGrothendieck) (f g : x.base ⟶ E),
      f ≫ π = v x ≫ π → g ≫ π = v x ≫ π → (F.obj x ⟶ F.obj x),
    (∀ x f g h i, (a x f g h i).base = 𝟙 x.base) →
    (∀ {x y : P.toSchPseudofunctor.CoGrothendieck} (k : x ⟶ y) f g h i h' i',
      F.map k ≫ a y f g h i = a x (k.base ≫ f) (k.base ≫ g) h' i' ≫ F.map k) →
    (∀ x, a x (v x) (v x) rfl rfl = 𝟙 (F.obj x)) →
    ∀ x f g h i, a x f g h i = 𝟙 (F.obj x) := by
  intro F a ha hn hd x f g h i
  let b := v x ≫ π
  let e := pullback.fst π π ≫ π
  let q := pullback.fst b e
  let r := pullback.snd b e
  let y : P.toSchPseudofunctor.CoGrothendieck :=
    ⟨pullback b e, (P.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x.fiber⟩
  let k : y ⟶ x := ⟨q, 𝟙 _⟩
  let m := r ≫ pullback.fst π π
  let n := r ≫ pullback.snd π π
  have hm : m ≫ π = v y ≫ π := by
    rw [← hv k, Category.assoc]
    exact (Category.assoc r (pullback.fst π π) π).trans (pullback.condition (f := b) (g := e)).symm
  have hn' : n ≫ π = v y ≫ π := by
    rw [← hm, show n = r ≫ pullback.snd π π from rfl, show m = r ≫ pullback.fst π π from rfl,
      Category.assoc, Category.assoc, pullback.condition]
  have lift (u w : x.base ⟶ E) (hu : u ≫ π = b) (hw : w ≫ π = b) :
      ∃ s : x ⟶ y, s ≫ k = 𝟙 x ∧ s.base ≫ m = u ∧ s.base ≫ n = w := by
    let l := pullback.lift u w (hu.trans hw.symm)
    let j := pullback.lift (𝟙 x.base) l (show 𝟙 x.base ≫ b = l ≫ e by
      simp only [e, l, Category.id_comp, pullback.lift_fst_assoc, hu])
    obtain ⟨s, ⟨hs, hs'⟩, _⟩ := total_arrow_factor_right (M := P) k j (𝟙 x)
      (show 𝟙 x.base = j ≫ q from (pullback.lift_fst _ _ _).symm)
    exact ⟨s, hs', by rw [hs]; simp [m, j, r, l], by rw [hs]; simp [n, j, r, l]⟩
  have nat (s : x ⟶ y) (u w : x.base ⟶ E) (hu : u ≫ π = b) (hw : w ≫ π = b)
      (su : s.base ≫ m = u) (sw : s.base ≫ n = w) :
      F.map s ≫ a y m n hm hn' = a x u w hu hw ≫ F.map s := by
    subst u w
    exact hn s m n hm hn' hu hw
  obtain ⟨s, sk, sm, sn⟩ := lift (v x) (v x) rfl rfl
  have se := nat s (v x) (v x) rfl rfl sm sn
  rw [hd, Category.id_comp] at se
  have : GeometricallyConnected e := GeometricallyConnected.comp (pullback.fst π π) π
  have : GeometricallyConnected (F.map k).base := show GeometricallyConnected q by unfold q; infer_instance
  have : Flat (F.map k).base := show Flat q by unfold q e; infer_instance
  have : LocallyOfFinitePresentation (F.map k).base :=
    show LocallyOfFinitePresentation q by unfold q e; infer_instance
  have he := total_vertical_eq_id_of_section hDM hSep (F.map k) (F.map s)
    (by rw [← F.map_comp, sk, F.map_id]) _ (ha y m n hm hn') se
  obtain ⟨t, tk, tm, tn⟩ := lift f g h i
  have ht := nat t f g h i tm tn
  rw [he, Category.comp_id] at ht
  have ht' := congrArg (fun l => l ≫ F.map k) ht
  rw [Category.assoc, ← F.map_comp, tk, F.map_id, Category.comp_id] at ht'
  exact ht'.symm

end HodgeAtoms.Stack
