module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Equivalence

/-!
# An equivalence of categories from a correspondence

Suppose the objects of two categories can be compared, each object of either category is compared
with some object of the other, and along two comparisons the maps correspond one to one, compatibly
with identities and composition. Then there is an equivalence of the categories which sends each
object to one compared with it and each map to the corresponding one.
-/

public section

universe r v u v' u'

open CategoryTheory

namespace HodgeAtoms.Stack

/-- A correspondence between objects and maps of two categories, one to one on maps, is an
equivalence of the categories. -/
theorem exists_equivalence_of_correspondence {𝒜 : Type u} [Category.{v} 𝒜] {ℬ : Type u'}
    [Category.{v'} ℬ] (R : 𝒜 → ℬ → Type r)
    (S : ∀ {y z : 𝒜} {y' z' : ℬ}, R y y' → R z z' → (y ⟶ z) → (y' ⟶ z') → Prop)
    (hid : ∀ {y : 𝒜} {y' : ℬ} (a : R y y'), S a a (𝟙 y) (𝟙 y'))
    (hcomp : ∀ {x y z : 𝒜} {x' y' z' : ℬ} {a : R x x'} {b : R y y'} {c : R z z'}
      {m : x ⟶ y} {n : y ⟶ z} {m' : x' ⟶ y'} {n' : y' ⟶ z'},
      S a b m m' → S b c n n' → S a c (m ≫ n) (m' ≫ n'))
    (hto : ∀ {y z : 𝒜} {y' z' : ℬ} (a : R y y') (b : R z z') (m : y ⟶ z), ∃! n, S a b m n)
    (hfrom : ∀ {y z : 𝒜} {y' z' : ℬ} (a : R y y') (b : R z z') (n : y' ⟶ z'), ∃! m, S a b m n)
    (hl : ∀ y : 𝒜, ∃ y' : ℬ, Nonempty (R y y')) (hr : ∀ y' : ℬ, ∃ y : 𝒜, Nonempty (R y y')) :
    ∃ (Φ : 𝒜 ⥤ ℬ) (a : ∀ y, R y (Φ.obj y)), Φ.IsEquivalence ∧
      ∀ {y z : 𝒜} (m : y ⟶ z), S (a y) (a z) m (Φ.map m) := by
  choose o ho using hl
  let a (y : 𝒜) : R y (o y) := (ho y).some
  let μ {y z : 𝒜} (m : y ⟶ z) : o y ⟶ o z := (hto (a y) (a z) m).choose
  have hμ {y z : 𝒜} (m : y ⟶ z) : S (a y) (a z) m (μ m) := (hto (a y) (a z) m).choose_spec.1
  let Φ : 𝒜 ⥤ ℬ :=
    { obj := o
      map := μ
      map_id := fun y => (hto (a y) (a y) (𝟙 y)).unique (hμ _) (hid (a y))
      map_comp := fun {x y z} m n =>
        (hto (a x) (a z) (m ≫ n)).unique (hμ _) (hcomp (hμ m) (hμ n)) }
  have hfaithful : Φ.Faithful := ⟨fun {y z} m m' h => by
    have h' : μ m = μ m' := h
    exact (hfrom (a y) (a z) (μ m)).unique (hμ m) (h'.symm ▸ hμ m')⟩
  have hfull : Φ.Full := ⟨fun {y z} n => by
    obtain ⟨m, hm, -⟩ := hfrom (a y) (a z) n
    exact ⟨m, (hto (a y) (a z) m).unique (hμ m) hm⟩⟩
  have hsurj : Φ.EssSurj := ⟨fun y' => by
    obtain ⟨y, ⟨b⟩⟩ := hr y'
    obtain ⟨i, hi, -⟩ := hto (a y) b (𝟙 y)
    obtain ⟨j, hj, -⟩ := hto b (a y) (𝟙 y)
    refine ⟨y, ⟨⟨i, j, ?_, ?_⟩⟩⟩
    · exact (hto (a y) (a y) (𝟙 y ≫ 𝟙 y)).unique (hcomp hi hj)
        ((Category.comp_id (𝟙 y)).symm ▸ hid (a y))
    · exact (hto b b (𝟙 y ≫ 𝟙 y)).unique (hcomp hj hi) ((Category.comp_id (𝟙 y)).symm ▸ hid b)⟩
  exact ⟨Φ, a, ⟨hfaithful, hfull, hsurj⟩, hμ⟩

end HodgeAtoms.Stack
