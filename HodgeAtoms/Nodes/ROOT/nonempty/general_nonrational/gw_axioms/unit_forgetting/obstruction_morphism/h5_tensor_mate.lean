module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Monoidal.Functor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h5_mate

public section

open CategoryTheory MonoidalCategory Functor.OplaxMonoidal

namespace HodgeAtoms.Stack

/-- The mate of the pullback triangle followed by the line morphism
agrees with pushing its adjoint forward. This also holds after tensoring
with a variable coefficient and inserting the projection morphism. -/
theorem contractionTensor_eq_mate
    {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [MonoidalCategory D] [MonoidalCategory E]
    {L₁ : C ⥤ D} {F : D ⥤ E} {L : C ⥤ E} [F.Monoidal]
    {q : D ⥤ C} {R : E ⥤ D} {p : E ⥤ C}
    (aq : L₁ ⊣ q) (a : F ⊣ R) (ap : L ⊣ p)
    (m : L₁ ⋙ F ≅ L) {H : D} {K : E} (b : H ⟶ R.obj K) :
    let c := Adjunction.rightAdjointUniq ((aq.comp a).ofNatIsoLeft m) ap
    let φ : 𝟭 C ⋙ L ⟶ L₁ ⋙ F := (Functor.leftUnitor L).hom ≫ m.inv
    let t := mateEquiv aq ap φ
    let l := (a.homEquiv H K).symm b
    let π := fun (Z : D) => a.homEquiv (R.obj K ⊗ Z) (K ⊗ F.obj Z)
      (δ F (R.obj K) Z ≫ (a.counit.app K ⊗ₘ 𝟙 (F.obj Z)))
    (t.app H ≫ p.map l = q.map b ≫ c.hom.app K) ∧
      ∀ Z : D, t.app (H ⊗ Z) ≫ p.map (δ F H Z ≫ l ▷ F.obj Z) =
        q.map (b ▷ Z) ≫ q.map (π Z) ≫ c.hom.app (K ⊗ F.obj Z) := by
  intro c φ t l π
  have aux {X : D} {Y : E} (f : F.obj X ⟶ Y) :
      t.app X ≫ p.map f = q.map (a.homEquiv X Y f) ≫ c.hom.app Y := by
    have ht : t.app X = q.map (a.unit.app X) ≫ c.hom.app (F.obj X) :=
      contractionMate_eq_unit aq a ap m X
    rw [ht, Category.assoc, ← c.hom.naturality, Functor.comp_map, a.homEquiv_unit,
      q.map_comp, Category.assoc]
  constructor
  · rw [aux, Equiv.apply_symm_apply]
  intro Z
  have h : a.homEquiv (H ⊗ Z) (K ⊗ F.obj Z) (δ F H Z ≫ l ▷ F.obj Z) =
      (b ▷ Z) ≫ π Z := by
    dsimp only [π, l]
    rw [← a.homEquiv_naturality_left, a.homEquiv_counit, tensorHom_id,
      ← δ_natural_left_assoc, comp_whiskerRight]
  rw [aux, h, q.map_comp, Category.assoc]

end HodgeAtoms.Stack
