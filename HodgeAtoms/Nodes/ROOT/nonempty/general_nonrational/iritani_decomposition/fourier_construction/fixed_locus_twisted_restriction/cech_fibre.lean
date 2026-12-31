module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic

public section
open CategoryTheory CategoryTheory.Limits
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

/-- Applying a functor to the common source of the lifts gives the
base change of the first projection. Used on each Čech degree. -/
theorem bigJFixed_cech_fibre {A B C D : Type*} [Category* A] [Category* B]
    [Category* C] [Category* D] (f : A ⥤ C) (p : C ⥤ D) (t : B ⥤ D) :
    let J : CategoricalPullback (f ⋙ p) t ⥤
        CategoricalPullback (CategoricalPullback.π₁ p t) f :=
      { obj := fun x => ⟨⟨f.obj x.fst,x.snd,x.iso⟩,x.fst,Iso.refl _⟩
        map := fun u => ⟨⟨f.map u.fst,u.snd,u.w⟩,u.fst,by
          exact (Category.comp_id _).trans (Category.id_comp _).symm⟩
        map_id := by
          intro x
          apply CategoricalPullback.hom_ext
          · exact CategoricalPullback.hom_ext (f.map_id _) rfl
          · rfl
        map_comp := by
          intro x y z u v
          apply CategoricalPullback.hom_ext
          · exact CategoricalPullback.hom_ext (f.map_comp _ _) rfl
          · rfl }
    J.IsEquivalence := by
  intro J
  have : J.Faithful := by
    constructor
    intro x y u v e
    exact CategoricalPullback.hom_ext (congrArg (fun a => a.snd) e)
      (congrArg (fun a => a.fst.snd) e)
  have : J.Full := by
    constructor
    intro x y u
    have e : u.fst.fst = f.map u.snd := by
      have w : u.fst.fst ≫ 𝟙 _ = 𝟙 _ ≫ f.map u.snd := u.w
      simpa using w
    refine ⟨⟨u.snd,u.fst.snd,?_⟩,CategoricalPullback.hom_ext
      (CategoricalPullback.hom_ext e.symm rfl) rfl⟩
    change p.map (f.map u.snd) ≫ y.iso.hom = _
    rw [← e]
    exact u.fst.w
  have : J.EssSurj := by
    constructor
    intro x
    let y : CategoricalPullback (f ⋙ p) t :=
      ⟨x.snd,x.fst.snd,p.mapIso x.iso.symm ≪≫ x.fst.iso⟩
    refine ⟨y,⟨CategoricalPullback.mkIso (CategoricalPullback.mkIso x.iso.symm (Iso.refl _) ?_)
      (Iso.refl _) ?_⟩⟩
    · change p.map x.iso.inv ≫ x.fst.iso.hom = (p.mapIso x.iso.symm ≪≫ x.fst.iso).hom ≫ t.map (𝟙 _)
      rw [t.map_id, Category.comp_id]
      rfl
    · change x.iso.inv ≫ x.iso.hom = 𝟙 _ ≫ f.map (𝟙 _)
      simp
  constructor <;> infer_instance

end HodgeAtoms.Stack
