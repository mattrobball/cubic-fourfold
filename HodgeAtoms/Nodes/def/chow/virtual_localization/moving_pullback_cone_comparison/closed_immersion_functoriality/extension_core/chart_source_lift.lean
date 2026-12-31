module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.atlasPull
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.absolute_truncated.lifted_cell_whisker
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.closed_immersion_fibrewise_fully_faithful
public section
namespace HodgeAtoms.Stack.CotangentLocal
open AlgebraicGeometry CategoryTheory Bicategory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
universe u
attribute [local instance] CategoryTheory.uliftCategory
set_option quotPrecheck false in
local notation "ev" W:arg F:arg => Cat.Hom.toFunctor ((F).app ⟨W⟩)
local notation "cell" W:arg e:arg => Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e ⟨W⟩)

/-- A fully faithful horizontal arrow lets us fill the fourth side of an atlas
square with the prescribed comparison after whiskering. -/
theorem coneSpecialization_chartSourceLift {A B C D X U Y V : SchPseudofunctor.{u}}
    (a : A ⟶ X) (b : B ⟶ U) (c : C ⟶ Y) (d : D ⟶ V)
    (i : U ⟶ X) (j : V ⟶ Y) (g : Y ⟶ X) (h : V ⟶ U)
    (I : B ⟶ A) (J : D ⟶ C) (G : C ⟶ A) (H : D ⟶ B)
    (ei : I ≫ a ≅ b ≫ i) (ej : J ≫ c ≅ d ≫ j)
    (eg : G ≫ a ≅ c ≫ g) (r : h ≫ i ≅ j ≫ g) (w : H ≫ I ≅ J ≫ G)
    (hf : ∀ n, (i.app n).toFunctor.Full) (hf' : ∀ n, (i.app n).toFunctor.Faithful) :
    ∃ e : H ≫ b ≅ d ≫ h, ∀ (W : Scheme.{u}ᵒᵖ) (x : D.obj ⟨W⟩),
      (cell W ei).hom.app ((ev W H).obj x) ≫ (ev W i).map ((cell W e).hom.app x) ≫
        (cell W r).hom.app ((ev W d).obj x) =
      (ev W a).map ((cell W w).hom.app x) ≫ (cell W eg).hom.app ((ev W J).obj x) ≫
        (ev W g).map ((cell W ej).hom.app x) := by
  let Δ := (α_ H b i) ≪≫ whiskerLeftIso H ei.symm ≪≫ (α_ H I a).symm ≪≫
    whiskerRightIso w a ≪≫ (α_ J G a) ≪≫ whiskerLeftIso J eg ≪≫
    (α_ J c g).symm ≪≫ whiskerRightIso ej g ≪≫ (α_ d j g) ≪≫
    whiskerLeftIso d r.symm ≪≫ (α_ d h i).symm
  obtain ⟨e, he⟩ := exists_whiskerRightIso_eq_of_fullyFaithful hf hf' Δ
  refine ⟨e, ?_⟩
  intro W x
  let l := (cell W ei).app ((ev W H).obj x)
  let t := (cell W r).app ((ev W d).obj x)
  let m := (ev W a).map ((cell W w).hom.app x)
  let n := (cell W eg).hom.app ((ev W J).obj x)
  let p := (ev W g).map ((cell W ej).hom.app x)
  have hh : (ev W i).map ((cell W e).hom.app x) =
      𝟙 _ ≫ l.inv ≫ 𝟙 _ ≫ m ≫ 𝟙 _ ≫ n ≫ 𝟙 _ ≫ p ≫ 𝟙 _ ≫ t.inv ≫ 𝟙 _ := by
    simp only [l,t,m,n,p,Iso.app_inv,Cat.Hom.toNatIso_inv,Cat.Hom.toNatIso_hom,Pseudofunctor.StrongTrans.isoApp_inv,Pseudofunctor.StrongTrans.isoApp_hom]
    exact congrArg (fun z => (z.hom.as.app ⟨W⟩).toNatTrans.app x) he
  change l.hom ≫ _ ≫ t.hom = m ≫ n ≫ p
  erw [hh]
  simp
  erw [Iso.hom_inv_id_assoc, Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end HodgeAtoms.Stack.CotangentLocal
