module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points.api

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

/-- An equivariant morphism over the base commutes, on points, with translation by a unit. -/
theorem left_translation_apply_of_isModHom {K : Type} [Field K] {V P : Scheme}
    (v : V ⟶ Spec (CommRingCat.of K)) (p : P ⟶ Spec (CommRingCat.of K))
    [ModObj (Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))) (Over.mk v)]
    [ModObj (Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))) (Over.mk p)]
    (f : Over.mk v ⟶ Over.mk p)
    [IsModHom (Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))) f] (u : Kˣ) (z : V) :
    f.left ((ClosedPointAction.translation v u).hom.left z) =
      (ClosedPointAction.translation p u).hom.left (f.left z) := by
  have hcomm : f ≫ (ClosedPointAction.translation p u).hom =
      (ClosedPointAction.translation v u).hom ≫ f := by
    have hg : ∀ {W : Scheme} {w : W ⟶ Spec (CommRingCat.of K)}
          [ModObj (Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))) (Over.mk w)]
          (g : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶
            Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))),
        (TauCeti.translation (Over.mk w) g).hom =
          CartesianMonoidalCategory.lift
            (CartesianMonoidalCategory.toUnit (Over.mk w) ≫ g) (𝟙 (Over.mk w)) ≫
            ModObj.smul (M := Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1)))
              (X := Over.mk w) := by
      intro W w _ g
      have h := TauCeti.comp_translation_hom (𝟙 (Over.mk w)) g
      rwa [Hom.smul_def, Category.id_comp] at h
    have hsmul : ModObj.smul (M := Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1)))
          (X := Over.mk v) ≫ f =
        (Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1)) ◁ f) ≫
          ModObj.smul (M := Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))) (X := Over.mk p) :=
      IsModHom.smul_hom
    rw [ClosedPointAction.translation_eq, ClosedPointAction.translation_eq,
      TauCeti.comp_translation_hom, Hom.smul_def, hg, Category.assoc,
      hsmul, ← Category.assoc, CartesianMonoidalCategory.lift_whiskerLeft,
      Category.id_comp]
  have h2 := congrArg (fun g => g.left z) hcomm
  simp only [Over.comp_left, Scheme.Hom.comp_apply] at h2
  exact h2.symm

end HodgeAtoms
