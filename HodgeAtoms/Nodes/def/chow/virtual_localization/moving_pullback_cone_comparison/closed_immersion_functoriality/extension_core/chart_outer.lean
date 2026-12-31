module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_map
public section
namespace HodgeAtoms.Stack
open AlgebraicGeometry CategoryTheory Bicategory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] CategoryTheory.uliftCategory
set_option quotPrecheck false in
local notation "ev" W:arg F:arg => Cat.Hom.toFunctor ((F).app ⟨W⟩)
local notation "cell" W:arg e:arg => Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e ⟨W⟩)

/-- The fourth outer cell is the paste of the other three. -/
theorem coneSpecialization_chartOuterCell
    {X U Y V S T : SchPseudofunctor.{0}}
    {f : X ⟶ S} {u₀ : U ⟶ S} {y : Y ⟶ T} {v : V ⟶ T}
    {i : U ⟶ X} {j : V ⟶ Y} {k : T ⟶ S} {g : Y ⟶ X} {h : V ⟶ U}
    (ei : i ≫ f ≅ u₀ ≫ 𝟙 S) (rx : h ≫ i ≅ j ≫ g)
    (eg : g ≫ f ≅ y ≫ k) (ej : j ≫ y ≅ v ≫ 𝟙 T) :
    ∃ eh : h ≫ u₀ ≅ v ≫ k, ∀ (W : Scheme.{0}ᵒᵖ) (t : V.obj ⟨W⟩),
      (cell W ei).hom.app ((ev W h).obj t) ≫ (cell W eh).hom.app t =
        (ev W f).map ((cell W rx).hom.app t) ≫
        (cell W eg).hom.app ((ev W j).obj t) ≫ (ev W k).map ((cell W ej).hom.app t) := by
  let eh := whiskerLeftIso h ((ρ_ u₀).symm ≪≫ ei.symm) ≪≫ (α_ h i f).symm ≪≫
      whiskerRightIso rx f ≪≫ (α_ j g f) ≪≫ whiskerLeftIso j eg ≪≫
      (α_ j y k).symm ≪≫ whiskerRightIso (ej ≪≫ ρ_ v) k
  refine ⟨eh, ?_⟩
  have hp : ∀ (W : Scheme.{0}ᵒᵖ) (t : V.obj ⟨W⟩),
      (cell W ei).hom.app ((ev W h).obj t) ≫ (cell W eh).hom.app t =
        (ev W f).map ((cell W rx).hom.app t) ≫
        (cell W eg).hom.app ((ev W j).obj t) ≫ (ev W k).map ((cell W ej).hom.app t) := by
    intro W t
    let a := (cell W ei).app ((ev W h).obj t)
    let b := (ev W f).map ((cell W rx).hom.app t)
    let c := (cell W eg).hom.app ((ev W j).obj t)
    let d := (cell W ej).hom.app t
    have h' : (cell W eh).hom.app t =
        (𝟙 _ ≫ a.inv) ≫ 𝟙 _ ≫ b ≫ 𝟙 _ ≫ c ≫ 𝟙 _ ≫ (ev W k).map (d ≫ 𝟙 _) := by
      simp only [a,b,c,d,Iso.app_inv,Cat.Hom.toNatIso_inv,Cat.Hom.toNatIso_hom,
        Pseudofunctor.StrongTrans.isoApp_inv,Pseudofunctor.StrongTrans.isoApp_hom]
      rfl
    erw [h', Category.id_comp, Category.id_comp, Category.id_comp, Category.id_comp,
      Category.comp_id]
    change a.hom ≫ a.inv ≫ b ≫ c ≫ (ev W k).map d = _
    erw [Iso.hom_inv_id_assoc]
    rfl
  exact hp

end HodgeAtoms.Stack
