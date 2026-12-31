module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_map
public section
namespace HodgeAtoms.Stack.CotangentLocal
open AlgebraicGeometry CategoryTheory Bicategory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
universe u
attribute [local instance] CategoryTheory.uliftCategory
local notation "SM" k:arg => HodgeAtoms.Stack.ofPresheafHom (yoneda.map k)
set_option quotPrecheck false in
local notation "ev" W:arg F:arg => Cat.Hom.toFunctor ((F).app ⟨W⟩)
local notation "cell" W:arg e:arg => Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e ⟨W⟩)
/-- Complete the base atlas cells around a square with a specified isomorphism
between the two composites. -/
theorem coneSpecialization_chartBaseLift {A B C D S T : SchPseudofunctor.{u}}
    (a : A ⟶ S) (b : B ⟶ S) (c : C ⟶ T) (d : D ⟶ T) (k : T ⟶ S)
    (i : B ⟶ A) (j : D ⟶ C) (g : C ⟶ A) (h : D ⟶ B)
    (ei : i ≫ a ≅ b ≫ 𝟙 S) (ej : j ≫ c ≅ d ≫ 𝟙 T)
    (eg : g ≫ a ≅ c ≫ k) (r : h ≫ i ≅ j ≫ g) :
    ∃ e : h ≫ b ≅ d ≫ k, ∀ (W : Scheme.{u}ᵒᵖ) (n : D.obj ⟨W⟩),
      (cell W e).inv.app n ≫ (cell W ei).inv.app ((ev W h).obj n) ≫
        (ev W a).map ((cell W r).hom.app n) =
      (ev W k).map ((cell W ej).inv.app n) ≫ (cell W eg).inv.app ((ev W j).obj n) := by
  let e := whiskerLeftIso h ((ρ_ b).symm ≪≫ ei.symm) ≪≫
    (α_ h i a).symm ≪≫ whiskerRightIso r a ≪≫ (α_ j g a) ≪≫
    whiskerLeftIso j eg ≪≫ (α_ j c k).symm ≪≫ whiskerRightIso (ej ≪≫ ρ_ d) k
  refine ⟨e, ?_⟩
  intro W n
  let x := (cell W ei).app ((ev W h).obj n)
  let y := (ev W a).mapIso ((cell W r).app n)
  let z := (cell W eg).app ((ev W j).obj n)
  let w := (ev W k).mapIso ((cell W ej).app n)
  have hx : (cell W e).inv.app n =
      ((((((ev W k).map (𝟙 _ ≫ (cell W ej).inv.app n) ≫ 𝟙 _) ≫ z.inv) ≫ 𝟙 _) ≫ y.inv) ≫ 𝟙 _) ≫ (x.hom ≫ 𝟙 _) := by
    simp only [e, x, y, z, Iso.app_inv, Iso.app_hom, Functor.mapIso_inv,
      Cat.Hom.toNatIso_inv, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_inv,
      Pseudofunctor.StrongTrans.isoApp_hom]
    rfl
  erw [hx, Category.id_comp]
  change _ ≫ x.inv ≫ y.hom = w.inv ≫ z.inv
  change ((((((w.inv ≫ 𝟙 _) ≫ z.inv) ≫ 𝟙 _) ≫ y.inv) ≫ 𝟙 _) ≫ (x.hom ≫ 𝟙 _)) ≫ x.inv ≫ y.hom = _
  simp
  erw [Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id]
end HodgeAtoms.Stack.CotangentLocal
