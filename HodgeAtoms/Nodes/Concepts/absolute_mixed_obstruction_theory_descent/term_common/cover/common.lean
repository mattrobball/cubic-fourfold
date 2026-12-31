module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.term_stage.api
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.term_common.cover.square
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.term_common.cover.projection
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.term_common.cover.thin

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "St" Z:max => StackInGroupoids.toSchPseudofunctor Z

/-- A map factoring through a stage, composed with the comparison of the stage
with a further map, factors through the target of the stage. -/
theorem nonempty_stageFactor {Z Z₁ D D₁ C : SchPseudofunctor.{0}} {g : Z ⟶ Z₁} {z : Z₁ ⟶ C}
    {f : Z₁ ⟶ D₁} {s : D₁ ⟶ C} {t : Z ⟶ D} {i : D ⟶ D₁} (e : z ≅ f ≫ s) (φ : g ≫ f ≅ t ≫ i) :
    Nonempty (g ≫ z ≅ t ≫ (i ≫ s)) :=
  ⟨Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) g e ≪≫
    (Bicategory.associator (B := SchPseudofunctor.{0}) g f s).symm ≪≫
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) φ s ≪≫
    Bicategory.associator (B := SchPseudofunctor.{0}) t i s⟩

/-- Two marked charts over one neutral square, whose parameter maps factor
through a base with a cover carrying both torsors compatibly, have a common
cover over that cover with one projection to the atlas. -/
theorem exists_commonCoverData {X Q BT Z Z₁ Z₂ P₁ P₂ U₁ U₂ D V W : StackInGroupoids.{0}}
    {S C₁ C₂ : Scheme.{0}}
    {i : St X ⟶ St Q} {q : St Q ⟶ St BT} {l : St X ⟶ St (schemeStack S)}
    {n : St (schemeStack S) ⟶ St BT} {neutral : i ≫ q ≅ l ≫ n}
    (hn : IsTwoCartesianWithCell (F := Q) (X := BT) (F' := X) (X' := schemeStack S)
      q n i l neutral)
    {f₁ : St Z₁ ⟶ St Q} {cov₁ : St P₁ ⟶ St Z₁} {p₁ : St P₁ ⟶ St X} {w₁ : St P₁ ⟶ St U₁}
    {s₁ : St U₁ ⟶ St (schemeStack S)} {π₁ : St U₁ ⟶ St (schemeStack C₁)}
    {c₁ : St (schemeStack C₁) ⟶ St BT} {z₁ : St Z₁ ⟶ St (schemeStack C₁)}
    {f₂ : St Z₂ ⟶ St Q} {cov₂ : St P₂ ⟶ St Z₂} {p₂ : St P₂ ⟶ St X} {w₂ : St P₂ ⟶ St U₂}
    {s₂ : St U₂ ⟶ St (schemeStack S)} {π₂ : St U₂ ⟶ St (schemeStack C₂)}
    {c₂ : St (schemeStack C₂) ⟶ St BT} {z₂ : St Z₂ ⟶ St (schemeStack C₂)}
    {sq₁ : cov₁ ≫ f₁ ≅ p₁ ≫ i} {e₁ : p₁ ≫ l ≅ w₁ ≫ s₁} {triv₁ : s₁ ≫ n ≅ π₁ ≫ c₁}
    {cc₁ : cov₁ ≫ z₁ ≅ w₁ ≫ π₁} {mc₁ : f₁ ≫ q ≅ z₁ ≫ c₁}
    {sq₂ : cov₂ ≫ f₂ ≅ p₂ ≫ i} {e₂ : p₂ ≫ l ≅ w₂ ≫ s₂} {triv₂ : s₂ ≫ n ≅ π₂ ≫ c₂}
    {cc₂ : cov₂ ≫ z₂ ≅ w₂ ≫ π₂} {mc₂ : f₂ ≫ q ≅ z₂ ≫ c₂}
    (hm₁ : IsAtlasMarkedByTorsor sq₁ neutral e₁ triv₁ cc₁ mc₁)
    (hm₂ : IsAtlasMarkedByTorsor sq₂ neutral e₂ triv₂ cc₂ mc₂)
    (hc₁ : IsTwoCartesianWithCell (F := Z₁) (X := schemeStack C₁) (F' := P₁) (X' := U₁)
      z₁ π₁ cov₁ w₁ cc₁)
    (hc₂ : IsTwoCartesianWithCell (F := Z₂) (X := schemeStack C₂) (F' := P₂) (X' := U₂)
      z₂ π₂ cov₂ w₂ cc₂)
    {g₁ : St Z ⟶ St Z₁} {g₂ : St Z ⟶ St Z₂} (χ : g₁ ≫ f₁ ≅ g₂ ≫ f₂)
    {π : St W ⟶ St Z} {u : St W ⟶ St P₁} (σ₁ : π ≫ g₁ ≅ u ≫ cov₁)
    (hW : IsTwoCartesianWithCell (F := Z) (X := Z₁) (F' := W) (X' := P₁) g₁ cov₁ π u σ₁)
    {t : St Z ⟶ St D} {d₁ : St D ⟶ St (schemeStack C₁)} {d₂ : St D ⟶ St (schemeStack C₂)}
    (E₁ : g₁ ≫ z₁ ≅ t ≫ d₁) (E₂ : g₂ ≫ z₂ ≅ t ≫ d₂) (cD : d₁ ≫ c₁ ≅ d₂ ≫ c₂)
    (hE : ∀ R x, (c₁.app R).toFunctor.map (cellAt E₁.hom R x) ≫
        cellAt cD.hom R ((t.app R).toFunctor.obj x) =
      (cellAt mc₁.inv R ((g₁.app R).toFunctor.obj x) ≫
        (q.app R).toFunctor.map (cellAt χ.hom R x) ≫
        cellAt mc₂.hom R ((g₂.app R).toFunctor.obj x)) ≫
        (c₂.app R).toFunctor.map (cellAt E₂.hom R x))
    {b' : St V ⟶ St D} {ρ₁ : St V ⟶ St U₁} {ρ₂ : St V ⟶ St U₂}
    (y₁ : b' ≫ d₁ ≅ ρ₁ ≫ π₁) (y₂ : b' ≫ d₂ ≅ ρ₂ ≫ π₂) (ζ : ρ₂ ≫ s₂ ≅ ρ₁ ≫ s₁)
    (hV : IsTwoCartesianWithCell (F := D) (X := schemeStack C₁) (F' := V) (X' := U₁)
      d₁ π₁ b' ρ₁ y₁)
    (hζ : ∀ R x, (n.app R).toFunctor.map (cellAt ζ.hom R x) ≫
        cellAt triv₁.hom R ((ρ₁.app R).toFunctor.obj x) ≫
        (c₁.app R).toFunctor.map (cellAt y₁.inv R x) ≫
        cellAt cD.hom R ((b'.app R).toFunctor.obj x) =
      cellAt triv₂.hom R ((ρ₂.app R).toFunctor.obj x) ≫
        (c₂.app R).toFunctor.map (cellAt y₂.inv R x)) :
    ∃ (v : St W ⟶ St P₂) (σ₂ : π ≫ g₂ ≅ v ≫ cov₂) (κ : v ≫ p₂ ≅ u ≫ p₁)
      (h : St W ⟶ St V) (cell : π ≫ t ≅ h ≫ b'),
      (∀ R x, (i.app R).toFunctor.map (cellAt κ.hom R x) =
        cellAt sq₂.inv R ((v.app R).toFunctor.obj x) ≫
          (f₂.app R).toFunctor.map (cellAt σ₂.inv R x) ≫
          cellAt χ.inv R ((π.app R).toFunctor.obj x) ≫
          (f₁.app R).toFunctor.map (cellAt σ₁.hom R x) ≫
          cellAt sq₁.hom R ((u.app R).toFunctor.obj x)) ∧
      IsTwoCartesianWithCell (F := Z) (X := D) (F' := W) (X' := V) t b' π h cell ∧
      Nonempty (u ≫ w₁ ≅ h ≫ ρ₁) ∧ Nonempty (v ≫ w₂ ≅ h ≫ ρ₂) := by
  obtain ⟨h, cell, hcart, ⟨x₁⟩⟩ := exists_commonCoverSquare hW hc₁ hV E₁
  let θ : (π ≫ g₂) ≫ z₂ ≅ (h ≫ ρ₂) ≫ π₂ :=
    Bicategory.associator (B := SchPseudofunctor.{0}) π g₂ z₂ ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) π E₂ ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) π t d₂).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) cell d₂ ≪≫
      Bicategory.associator (B := SchPseudofunctor.{0}) h b' d₂ ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) h y₂ ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) h ρ₂ π₂).symm
  obtain ⟨v, α, x₂, _⟩ := exists_lift_of_withCell hc₂ (π ≫ g₂) (h ≫ ρ₂) θ
  let ζW : (v ≫ w₂) ≫ s₂ ≅ (u ≫ w₁) ≫ s₁ :=
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) x₂ s₂ ≪≫
      Bicategory.associator (B := SchPseudofunctor.{0}) h ρ₂ s₂ ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) h ζ ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) h ρ₁ s₁).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) x₁.symm s₁
  have thin {B : Scheme.{0}} (R : LocallyDiscrete Scheme.{0}ᵒᵖ)
      {x y : (schemeStack B).toSchPseudofunctor.obj R} (f g : x ⟶ y) : f = g :=
    Discrete.hom_eq (X := x.down) (Y := y.down)
  obtain ⟨κ, hκ⟩ := exists_commonProjection hn hm₁ hm₂ χ σ₁ α.symm ζW (by
    intro R x
    have hy := hζ R ((h.app R).toFunctor.obj x)
    have hi := hE R ((π.app R).toFunctor.obj x)
    have hc := (cD.hom.as.app R).toNatTrans.naturality (cellAt cell.hom R x)
    have := (schemeStack C₂).isGroupoid
    refine trivialization_transport (n.app R).toFunctor (c₁.app R).toFunctor
      (c₂.app R).toFunctor (thin R) (thin R) (thin R)
      ((s₁.app R).toFunctor.map (cellAt x₁.hom R x))
      ((π₁.app R).toFunctor.map (cellAt x₁.hom R x))
      ((triv₁.hom.as.app R).toNatTrans.naturality (cellAt x₁.hom R x))
      ((s₂.app R).toFunctor.map (cellAt x₂.hom R x))
      ((π₂.app R).toFunctor.map (cellAt x₂.hom R x))
      ((triv₂.hom.as.app R).toNatTrans.naturality (cellAt x₂.hom R x))
      (cellAt E₁.hom R ((π.app R).toFunctor.obj x) ≫
        (d₁.app R).toFunctor.map (cellAt cell.hom R x))
      (cellAt E₂.hom R ((π.app R).toFunctor.obj x) ≫
        (d₂.app R).toFunctor.map (cellAt cell.hom R x)) ?_
      _ (cellAt ζ.hom R ((h.app R).toFunctor.obj x)) _ _ _ _ hy
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, Category.assoc]
    exact (congrArg (_ ≫ ·) hc).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) hi).trans (Category.assoc _ _ _))))
  exact ⟨v, α.symm, κ, h, cell, hκ, hcart, ⟨x₁⟩, ⟨x₂⟩⟩

end HodgeAtoms
