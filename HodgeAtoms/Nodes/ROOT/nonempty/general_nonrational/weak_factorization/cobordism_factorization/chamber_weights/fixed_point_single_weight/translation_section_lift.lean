module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Action

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

/-- If `P` over `X` carries an action given by an action map `A` on the pullback of `P` along the
projection, then translation by a global point `g` is the section `x ↦ (g, x)` followed by `A`. -/
@[blueprint "fixed_point_translation_section_lift"]
theorem translation_left_eq_sectionLift_comp_action
    {S : Scheme} {G : Over S} [GrpObj G] {X P : Scheme} (p : X ⟶ S) (π : P ⟶ X)
    [ModObj G (Over.mk (π ≫ p))]
    (A : pullback π ((Over.forget S).map (snd G (Over.mk p))) ⟶ P)
    (hpb : (Over.forget S).map (snd G (Over.mk (π ≫ p))) ≫ π =
      (Over.forget S).map (G ◁ (Over.homMk π rfl : Over.mk (π ≫ p) ⟶ Over.mk p)) ≫
        (Over.forget S).map (snd G (Over.mk p)))
    (hact : (Over.forget S).map (ModObj.smul (M := G) (X := Over.mk (π ≫ p))) =
      pullback.lift ((Over.forget S).map (snd G (Over.mk (π ≫ p))))
        ((Over.forget S).map (G ◁ (Over.homMk π rfl : Over.mk (π ≫ p) ⟶ Over.mk p))) hpb ≫ A)
    (g : 𝟙_ (Over S) ⟶ G)
    (h : 𝟙 P ≫ π = (π ≫ (lift (toUnit (Over.mk p) ≫ g) (𝟙 (Over.mk p))).left) ≫
      (Over.forget S).map (snd G (Over.mk p))) :
    (TauCeti.translation (Over.mk (π ≫ p)) g).hom.left =
      pullback.lift (𝟙 P) (π ≫ (lift (toUnit (Over.mk p) ≫ g) (𝟙 (Over.mk p))).left) h ≫ A := by
  have hg : (TauCeti.translation (Over.mk (π ≫ p)) g).hom =
      lift (toUnit (Over.mk (π ≫ p)) ≫ g) (𝟙 (Over.mk (π ≫ p))) ≫
        ModObj.smul (M := G) (X := Over.mk (π ≫ p)) := by
    have h' := TauCeti.comp_translation_hom (𝟙 (Over.mk (π ≫ p))) g
    rwa [Hom.smul_def, Category.id_comp] at h'
  have hsec : lift (toUnit (Over.mk (π ≫ p)) ≫ g) (𝟙 (Over.mk (π ≫ p))) ≫
      G ◁ (Over.homMk π rfl : Over.mk (π ≫ p) ⟶ Over.mk p) =
      (Over.homMk π rfl : Over.mk (π ≫ p) ⟶ Over.mk p) ≫
        lift (toUnit (Over.mk p) ≫ g) (𝟙 (Over.mk p)) := by
    rw [lift_whiskerLeft, comp_lift, Category.id_comp, Category.comp_id, comp_toUnit_assoc]
  have hΛ : (lift (toUnit (Over.mk (π ≫ p)) ≫ g) (𝟙 (Over.mk (π ≫ p)))).left ≫
      pullback.lift ((Over.forget S).map (snd G (Over.mk (π ≫ p))))
        ((Over.forget S).map (G ◁ (Over.homMk π rfl : Over.mk (π ≫ p) ⟶ Over.mk p))) hpb =
      pullback.lift (𝟙 P) (π ≫ (lift (toUnit (Over.mk p) ≫ g) (𝟙 (Over.mk p))).left) h := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst]
      exact congrArg CommaMorphism.left
        (lift_snd (toUnit (Over.mk (π ≫ p)) ≫ g) (𝟙 (Over.mk (π ≫ p))))
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]
      exact congrArg CommaMorphism.left hsec
  rw [hg, Over.comp_left, ← hΛ, Category.assoc]
  exact congrArg (_ ≫ ·) hact

end HodgeAtoms
