module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Monoidal.Rigid.Functor

/-!
# Currying a morphism twisted by a lax monoidal tensorator

For a lax monoidal functor `F : C ⥤ D` between closed monoidal categories, currying the pairing
`F A ⊗ F B ⟶ F (A ⊗ B) ⟶ F X` factors through `F.map (curry g)` followed by the internal Hom
comparison `(F.ihomComparison A).app X`. When `F` is strong monoidal and `A` admits a left dual,
the internal Hom comparison is invertible, so `curry (μ F A B ≫ F.map g)` is an isomorphism
whenever `curry g` is.
-/

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory MonoidalCategory MonoidalClosed

universe v₀ v₁ v₂ v₃ u₀ u₁ u₂ u₃

/-- Currying a morphism `g : A ⊗ B ⟶ X` transported along a lax monoidal functor `F` factors as
`F.map (curry g)` followed by the internal Hom comparison `(F.ihomComparison A).app X`. -/
theorem curry_μ_comp_map
    {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [MonoidalClosed C]
    {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [MonoidalClosed D]
    (F : C ⥤ D) [F.LaxMonoidal] (A B X : C) (g : A ⊗ B ⟶ X) :
    MonoidalClosed.curry (Functor.LaxMonoidal.μ F A B ≫ F.map g) =
      F.map (MonoidalClosed.curry g) ≫ (F.ihomComparison A).app X := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_eq,
    MonoidalCategory.whiskerLeft_comp, Category.assoc,
    Functor.ihomComparison_ev, Functor.LaxMonoidal.μ_natural_right_assoc,
    ← F.map_comp, MonoidalClosed.whiskerLeft_curry_ihom_ev_app]

/-- A strong monoidal functor preserves invertibility of the curried form of a pairing
`g : A ⊗ B ⟶ X` whenever `A` has a left dual `DA`. -/
theorem isIso_curry_μ_comp_map_of_exactPairing
    {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [MonoidalClosed C]
    {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [MonoidalClosed D]
    (F : C ⥤ D) [F.Monoidal] (DA A B X : C) [ExactPairing DA A]
    (g : A ⊗ B ⟶ X) [IsIso (MonoidalClosed.curry g)] :
    IsIso (MonoidalClosed.curry (Functor.LaxMonoidal.μ F A B ≫ F.map g)) := by
  rw [curry_μ_comp_map]
  have : IsIso (F.ihomComparison A) := F.ihomComparison_isIso_of_exactPairing DA A
  infer_instance

/-- Given three strong monoidal functors `F₁`, `F₂`, `F₃` between closed monoidal categories (with
`F₃` presented via a lax monoidal structure whose unit and tensor comparisons are invertible) and
an object `Ω` whose dual-tensor comparison at `Ω` is invertible, the curried evaluation pairing
obtained by transporting `(ihom.ev Ω).app (𝟙_ C₀)` across `F₁`, tensoring with `πJ`, and
transporting across `F₂` and `F₃` is an isomorphism. -/
theorem isIso_curry_three_step_evaluation
    {C₀ : Type u₀} [Category.{v₀} C₀] [MonoidalCategory C₀] [MonoidalClosed C₀]
    {C₁ : Type u₁} [Category.{v₁} C₁] [MonoidalCategory C₁] [MonoidalClosed C₁]
    {C₂ : Type u₂} [Category.{v₂} C₂] [MonoidalCategory C₂] [MonoidalClosed C₂]
    {C₃ : Type u₃} [Category.{v₃} C₃] [MonoidalCategory C₃] [MonoidalClosed C₃]
    {F₁ : C₀ ⥤ C₁} {hM₁ : F₁.Monoidal}
    {F₂ : C₁ ⥤ C₂} {hM₂ : F₂.Monoidal}
    {F₃ : C₂ ⥤ C₃} {hL₃ : F₃.LaxMonoidal}
    {Ω : C₀} {πJ : C₁}
    (hΩ : IsIso ((TauCeti.dualTensorIhom Ω).app Ω))
    (hε : IsIso (@Functor.LaxMonoidal.ε _ _ _ _ _ _ F₃ hL₃))
    (hμ : ∀ A B, IsIso (@Functor.LaxMonoidal.μ _ _ _ _ _ _ F₃ hL₃ A B)) :
    IsIso (MonoidalClosed.curry
      (@Functor.LaxMonoidal.μ _ _ _ _ _ _ F₃ hL₃ (F₂.obj (F₁.obj Ω))
          (F₂.obj (F₁.obj ((ihom Ω).obj (𝟙_ C₀)) ⊗ πJ)) ≫
        F₃.map (@Functor.LaxMonoidal.μ _ _ _ _ _ _ F₂ hM₂.toLaxMonoidal
            (F₁.obj Ω) (F₁.obj ((ihom Ω).obj (𝟙_ C₀)) ⊗ πJ) ≫
          F₂.map ((α_ (F₁.obj Ω) (F₁.obj ((ihom Ω).obj (𝟙_ C₀))) πJ).inv ≫
            ((@Functor.LaxMonoidal.μ _ _ _ _ _ _ F₁ hM₁.toLaxMonoidal Ω ((ihom Ω).obj (𝟙_ C₀)) ≫
              F₁.map ((ihom.ev Ω).app (𝟙_ C₀)) ≫
              @Functor.OplaxMonoidal.η _ _ _ _ _ _ F₁ hM₁.toOplaxMonoidal) ▷ πJ) ≫
            (λ_ πJ).hom)))) := by
  let _ : F₁.Monoidal := hM₁
  let _ : F₂.Monoidal := hM₂
  let _ : F₃.LaxMonoidal := hL₃
  let TY := (ihom Ω).obj (𝟙_ C₀)
  let evY : Ω ⊗ TY ⟶ 𝟙_ C₀ := (ihom.ev Ω).app (𝟙_ _)
  let evP : F₁.obj Ω ⊗ (F₁.obj TY ⊗ πJ) ⟶ πJ :=
    (α_ (F₁.obj Ω) (F₁.obj TY) πJ).inv ≫
      ((Functor.LaxMonoidal.μ F₁ Ω TY ≫ F₁.map evY ≫ Functor.OplaxMonoidal.η F₁) ▷ πJ) ≫
      (λ_ πJ).hom
  let evX : F₂.obj (F₁.obj Ω) ⊗ F₂.obj (F₁.obj TY ⊗ πJ) ⟶ F₂.obj πJ :=
    Functor.LaxMonoidal.μ F₂ (F₁.obj Ω) (F₁.obj TY ⊗ πJ) ≫ F₂.map evP
  let _ : ExactPairing TY Ω := TauCeti.exactPairingOfIsIsoDualTensorIhom
  let _ : ExactPairing (F₁.obj TY) (F₁.obj Ω) := F₁.mapExactPairing TY Ω
  have hev : Functor.LaxMonoidal.μ F₁ Ω TY ≫ F₁.map evY ≫ Functor.OplaxMonoidal.η F₁ =
      ε_ (F₁.obj TY) (F₁.obj Ω) := by
    rw [Functor.mapExactPairing_evaluation, TauCeti.exactPairingOfIsIsoDualTensorIhom_evaluation]
  have hcurP : MonoidalClosed.curry evP =
      (TauCeti.ihomIsoTensorLeft (F₁.obj TY) (F₁.obj Ω)).inv.app πJ := by
    dsimp only [evP]
    rw [hev, TauCeti.ihomIsoTensorLeft_inv_app]
  have : IsIso (MonoidalClosed.curry evP) := by
    rw [hcurP]
    infer_instance
  have : IsIso (MonoidalClosed.curry evX) :=
    isIso_curry_μ_comp_map_of_exactPairing F₂ (F₁.obj TY) (F₁.obj Ω) (F₁.obj TY ⊗ πJ) πJ evP
  let _ : ExactPairing (F₂.obj (F₁.obj TY)) (F₂.obj (F₁.obj Ω)) :=
    F₂.mapExactPairing (F₁.obj TY) (F₁.obj Ω)
  let hM₃ : F₃.Monoidal := Functor.Monoidal.ofLaxMonoidal F₃
  have hcur : MonoidalClosed.curry
      (Functor.LaxMonoidal.μ F₃ (F₂.obj (F₁.obj Ω)) (F₂.obj (F₁.obj TY ⊗ πJ)) ≫ F₃.map evX) =
      F₃.map (MonoidalClosed.curry evX) ≫ (F₃.ihomComparison (F₂.obj (F₁.obj Ω))).app (F₂.obj πJ) :=
    curry_μ_comp_map F₃ (F₂.obj (F₁.obj Ω)) (F₂.obj (F₁.obj TY ⊗ πJ)) (F₂.obj πJ) evX
  change IsIso (MonoidalClosed.curry
    (Functor.LaxMonoidal.μ F₃ (F₂.obj (F₁.obj Ω)) (F₂.obj (F₁.obj TY ⊗ πJ)) ≫ F₃.map evX))
  rw [hcur]
  have hIhom : @IsIso _ _ _ _ (@Functor.ihomComparison _ _ _ _ _ _ F₃ hM₃.toLaxMonoidal
      (F₂.obj (F₁.obj Ω)) _ _) :=
    @Functor.ihomComparison_isIso_of_exactPairing _ _ _ _ _ _ F₃ hM₃
      (F₂.obj (F₁.obj TY)) (F₂.obj (F₁.obj Ω)) _ _ _
  have hEqLax : hM₃.toLaxMonoidal = hL₃ := by
    ext
    · rfl
    · rfl
  have : IsIso (F₃.ihomComparison (F₂.obj (F₁.obj Ω))) := by
    rwa [hEqLax] at hIhom
  infer_instance

end HodgeAtoms.Stack
