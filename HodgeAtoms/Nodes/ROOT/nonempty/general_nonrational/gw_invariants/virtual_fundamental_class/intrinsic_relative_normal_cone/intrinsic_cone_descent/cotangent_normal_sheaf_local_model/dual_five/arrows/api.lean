module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_five.splits
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_five.arrows
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
import StacksFrontier.AlgebraicGeometry.Duality.KoszulOrthogonality.Vanishing
import TauCeti.Algebra.Homology.Disk

public section
open CategoryTheory CategoryTheory.Limits Opposite Pretriangulated
open scoped ZeroObject
namespace HodgeAtoms.Stack

universe w

set_option backward.isDefEq.respectTransparency false in
/-- Test a natural pairing on a two-term complex by testing the four
single-term complexes. Only injectivity is needed for the source in degree zero. -/
theorem derivedArrowHom_five
    {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory.{w} A]
    (D : (CochainComplex A ℤ)ᵒᵖ ⥤ CochainComplex A ℤ)
    (hD : ∀ (L : ShortComplex (CochainComplex A ℤ)),
      (∀ i : ℤ, Nonempty ((L.map (HomologicalComplex.eval A (ComplexShape.up ℤ) i)).Splitting)) →
      ∃ h : D.map L.g.op ≫ D.map L.f.op = 0, (ShortComplex.mk _ _ h).ShortExact)
    (T : DerivedCategory A ⥤ DerivedCategory A) [T.CommShift ℤ] [T.IsTriangulated]
    (Z U : DerivedCategory A) {M N : A} (d : M ⟶ N) :
    let P := cochainDoubleFunctor A (-1)
    let Q := DerivedCategory.Q (C := A)
    (D.obj (op (P.obj (Arrow.mk (𝟙 N))))).Acyclic →
    ∀ e : ∀ X : Arrow A, (Z ⟶ Q.obj (D.obj (op (P.obj X)))) →+ (T.obj (Q.obj (P.obj X)) ⟶ U),
      (∀ {X Y : Arrow A} (f : X ⟶ Y) (x : Z ⟶ Q.obj (D.obj (op (P.obj Y)))),
        e X (x ≫ Q.map (D.map (P.map f).op)) = T.map (Q.map (P.map f)) ≫ e Y x) →
      Function.Surjective (e (Arrow.mk (0 : N ⟶ 0))) →
      Function.Bijective (e (Arrow.mk (0 : M ⟶ 0))) →
      Function.Bijective (e (Arrow.mk (0 : 0 ⟶ N))) →
      Function.Injective (e (Arrow.mk (0 : 0 ⟶ M))) →
      Function.Bijective (e (Arrow.mk d)) := by
  intro P Q ac e nat h₁ h₂ h₄ h₅
  have : P.Additive := cochainDoubleFunctor_additive A
  let F := P.op ⋙ D ⋙ Q ⋙ preadditiveCoyoneda.obj (op Z)
  let G := (P ⋙ Q ⋙ T).op ⋙ preadditiveYoneda.obj U
  have hF : arrowSplitExact F := by
    intro L l r x hx
    obtain ⟨w, hw⟩ := hD (L.map P) (cochainDouble_degreewiseSplit L l r)
    obtain ⟨a, ha⟩ := Triangle.coyoneda_exact₂ _ (DerivedCategory.triangleOfSES_distinguished hw)
      (show Z ⟶ Q.obj (D.obj (op (P.obj L.X₂))) from x) hx
    exact ⟨a, ha.symm⟩
  have hG : arrowSplitExact G := by
    intro L l r x hx
    have h : (L.map P).ShortExact := by
      apply HomologicalComplex.shortExact_of_degreewise_shortExact
      intro i
      exact (cochainDouble_degreewiseSplit L l r i).some.shortExact
    have hT := T.map_distinguished _ (DerivedCategory.triangleOfSES_distinguished h)
    obtain ⟨a, ha⟩ := Triangle.yoneda_exact₂ _ hT
      (show T.obj (Q.obj (P.obj L.X₂)) ⟶ U from x) hx
    exact ⟨a, ha.symm⟩
  refine arrowDualFive F G hF hG d ?_ ?_ e nat h₁ h₂ h₄ h₅
  · have h := Stacks.CategoryTheory.DerivedCategory.isZero_Q_obj_of_acyclic _ ac
    exact (preadditiveCoyoneda.obj (op Z)).map_isZero h
  · have ha : (P.obj (Arrow.mk (𝟙 M))).Acyclic :=
      CochainComplex.acyclic_double_id M (i₀ := -1) (i₁ := -1 + 1) rfl
    have h := Stacks.CategoryTheory.DerivedCategory.isZero_Q_obj_of_acyclic _ ha
    exact (preadditiveYoneda.obj U).map_isZero (T.map_isZero h).op

end HodgeAtoms.Stack
