module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.coinduced_module.pull_to
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.coinduced_module.translation_equation
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.evaluation_law
public import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.module_pullback_square
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.coinduced_module.transpose
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.evaluation_law.api

/-!
# The evaluation law of a coinduced module from the equation with named composites
-/

public section

open CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms

local infixr:80 " ≫ₛ " => Pseudofunctor.StrongTrans.vcomp
local notation "Mod(" X ")" =>
  SheafOfModules (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)))

set_option backward.isDefEq.respectTransparency false

/-- Cancel the comparisons at the two ends of a composite. -/
private theorem middle_eq {C : Type*} [Category* C] {A₀ A₁ A₂ B₀ B₁ B₂ : C} (i : A₀ ⟶ A₁)
    (α : A₁ ⟶ A₂) (β : B₀ ⟶ B₁) (j : B₁ ⟶ B₂) [IsIso i] [IsIso α] [IsIso β] [IsIso j]
    {s t : A₂ ⟶ B₀} (h : (i ≫ α) ≫ s ≫ β ≫ j = (i ≫ α) ≫ t ≫ β ≫ j) : s = t :=
  (cancel_mono (β ≫ j)).mp ((cancel_epi (i ≫ α)).mp h)

variable {X U T : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hU : IsDeligneMumford U)
  (hT : IsDeligneMumford T) {p a : StackInGroupoids.Hom U X} {q b m : StackInGroupoids.Hom T U}
  (hmp : m ≫ₛ p = q ≫ₛ p) (hbp : b ≫ₛ p = q ≫ₛ a) (hma : m ≫ₛ a = b ≫ₛ a)

/-- The pull-back of `ev` along `m`, read through the squares of `m`. -/
private theorem homTo_eq_squares {Y Z : Mod(X)}
    (ev : (dmModulePullback p hX hU).obj Z ⟶ (dmModulePullback a hX hU).obj Y) :
    dmModulePullbackHomTo hT hU hX m hmp hma ev =
      (eqToHom rfl ≫ (dmModulePullbackComp q p hT hU hX).inv.app Z) ≫
        ((dmModulePullbackSquare hT hU hU hX m p q p hmp).symm.hom.app Z ≫
          (dmModulePullback m hU hT).map ev ≫
            (dmModulePullbackSquare hT hU hU hX m a b a hma).hom.app Y) ≫
          (dmModulePullbackComp b a hT hU hX).hom.app Y ≫ eqToHom rfl := by
  have h₁ : (dmModulePullbackSquare hT hU hU hX m p q p hmp).symm.hom.app Z =
      (dmModulePullbackSquare hT hU hU hX q p m p hmp.symm).hom.app Z :=
    dmModulePullbackSquare_inv_app hX hU hU hT hmp.symm Z
  rw [h₁, dmModulePullbackSquare_app_of_comm hX hU hU hT hmp.symm,
    dmModulePullbackSquare_app_of_comm hX hU hU hT hma, dmModulePullbackHomTo_def,
    dmModulePullbackHom_def]
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id, Category.assoc,
    Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app]

/-- A map `ev` satisfying the translation equation and detecting maps, both stated for the
pull-backs with named composites, is an evaluation for the comparisons around the squares of the
action. -/
theorem isCoinductionEvaluation_of_homTo {Y Z : Mod(X)}
    (y : (dmModulePullback p hX hU).obj Y ≅ (dmModulePullback a hX hU).obj Y)
    (x : (dmModulePullback p hX hU).obj Z ≅ (dmModulePullback a hX hU).obj Z) (h : Y ⟶ Z)
    (ev : (dmModulePullback p hX hU).obj Z ⟶ (dmModulePullback a hX hU).obj Y)
    (h₁ : (dmModulePullback p hX hU).map h ≫ ev = y.hom)
    (h₂ : IsTranslationEquation hX hU hT rfl rfl hbp rfl hmp hma x.hom ev)
    (h₃ : Function.Injective fun f : (dmModulePullback p hX hU).obj Y ⟶
        (dmModulePullback a hX hU).obj Z => dmModulePullbackHomTo hT hU hX q rfl rfl f ≫
      dmModulePullbackHomTo hT hU hX b hbp rfl ev) :
    IsCoinductionEvaluation (P := dmModulePullback p hX hU) (A := dmModulePullback a hX hU)
      (M := dmModulePullback m hU hT) (Q := dmModulePullback q hU hT)
      (B := dmModulePullback b hU hT)
      (dmModulePullbackSquare hT hU hU hX m p q p hmp).symm
      (dmModulePullbackSquare hT hU hU hX b p q a hbp).symm
      (dmModulePullbackSquare hT hU hU hX m a b a hma) y x h := by
  have hw : (dmModulePullbackSquare hT hU hU hX b p q a hbp).symm.hom.app Z =
      (dmModulePullbackSquare hT hU hU hX q a b p hbp.symm).hom.app Z :=
    dmModulePullbackSquare_inv_app hX hU hU hT hbp.symm Z
  rw [isTranslationEquation_iff] at h₂
  refine (isCoinductionEvaluation_iff _ _ _ y x h).mpr ⟨ev, h₁, ?_, fun f g hfg => h₃ ?_⟩
  · rw [hw]
    rw [dmModulePullbackHomTo_comp_eq_square hX hU hU hT rfl rfl hbp rfl hbp.symm,
      homTo_eq_squares hX hU hT hmp hma ev] at h₂
    exact (middle_eq _ _ _ _ h₂).symm
  · rw [hw] at hfg
    dsimp only
    rw [dmModulePullbackHomTo_comp_eq_square hX hU hU hT rfl rfl hbp rfl hbp.symm,
      dmModulePullbackHomTo_comp_eq_square hX hU hU hT rfl rfl hbp rfl hbp.symm, hfg]

end HodgeAtoms
