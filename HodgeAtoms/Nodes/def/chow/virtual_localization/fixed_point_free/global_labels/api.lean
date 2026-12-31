module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber
import all HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber
public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.fixed_object

public section

open CategoryTheory Opposite
open scoped Bicategory

namespace HodgeAtoms.HomotopyFixedFiber

universe u v w z r

/-- Compatible automorphisms with prescribed labels of a family over the slice of a test
object give a homotopy fixed object whose value is the member of the family at that object. -/
theorem exists_evaluate_of_labelled_aut
    {C : Type u} [Category.{v} C] {G H : Cᵒᵖ ⥤ GrpCat.{r}}
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}}
    (ρ : H ⟶ G) (A : CoherentGroupPresheafAction G F) (U : C)
    (B : (Over U)ᵒᵖ ⥤ A.action.Grothendieck)
    (hB : B ⋙ Pseudofunctor.Grothendieck.forget A.action =
      (Over.forget U).op ⋙ G.singleObjSection.toFunctor)
    (σ : ∀ d : (Over U)ᵒᵖ, H.obj ((Over.forget U).op.obj d) →* Aut (B.obj d))
    (hσ : ∀ {d e : (Over U)ᵒᵖ} (f : d ⟶ e) (g : H.obj ((Over.forget U).op.obj d)),
      (σ d g).asIso.hom ≫ B.map f =
        B.map f ≫ (σ e (H.map ((Over.forget U).op.map f) g)).asIso.hom)
    (hlabel : ∀ (d : (Over U)ᵒᵖ) (g : H.obj ((Over.forget U).op.obj d)),
      (Pseudofunctor.Grothendieck.forget A.action).map (σ d g).asIso.hom =
        eqToHom (Functor.congr_obj hB d) ≫
          Stack.singleObjSectionLabel (P := G) ((Over.forget U).op.obj d) (ρ.app _ g) ≫
          eqToHom (Functor.congr_obj hB d).symm) :
    ∃ y : HomotopyFixedFiber ρ A U,
      (evaluate ρ A U).obj y = B.obj (op (Over.mk (𝟙 U))) := by
  let J := (Over.forget U).op
  have hf {x y : FixedLabels H U} (f : x ⟶ y) :
      G.singleObjFiber ((fixedLabelsToAction ρ U).map f) =
        ρ.app (J.obj y.base) ((J ⋙ H).singleObjFiber f) := by
    unfold fixedLabelsToAction
    exact (Functor.singleObjFiber_map_whiskerRight (F := H) (𝟭 _) ρ
      ((Grothendieck.pre (deloopedPresheaf H) J).map f)).trans
        (congrArg (fun g => ρ.app (J.obj y.base) g) (Functor.singleObjFiber_pre (F := H) J f))
  have hb : B ⋙ Pseudofunctor.Grothendieck.forget A.action =
      (J ⋙ H).singleObjSection.toFunctor ⋙ fixedLabelsToAction ρ U := by
    unfold fixedLabelsToAction
    refine CategoryTheory.Functor.ext (fun d : (Over U)ᵒᵖ => Functor.congr_obj hB d) ?_
    intro d e f
    have h := Functor.congr_hom hB f
    refine h.trans ?_
    apply congrArg (fun m => eqToHom (Functor.congr_obj hB d) ≫ m ≫
      eqToHom (Functor.congr_obj hB e).symm)
    refine Grothendieck.ext _ _ rfl ?_
    refine (Category.id_comp _).trans ?_
    have h1 := hf ((J ⋙ H).singleObjSection.toFunctor.map f)
    have h2 := ((J ⋙ H).singleObjFiber_def ((J ⋙ H).singleObjSection.toFunctor.map f)).trans
      ((J ⋙ H).singleObjSection_map f)
    rw [h2, map_one] at h1
    exact (G.singleObjSection_map (J.map f)).trans
      (h1.symm.trans (G.singleObjFiber_def _))
  refine exists_evaluate_of_slice_labelled_aut ρ A U B hb σ hσ ?_
  intro d g
  let l := (Grothendieck.ι (J ⋙ deloopedPresheaf H) d).map
    (X := SingleObj.star ((J ⋙ H).obj d)) (Y := SingleObj.star ((J ⋙ H).obj d)) g
  have hl : (J ⋙ H).singleObjFiber l = g := by
    refine ((J ⋙ H).singleObjFiber_def l).trans ?_
    exact Category.id_comp _
  have h := hf l
  rw [hl] at h
  unfold fixedLabelsToAction at hb ⊢
  refine (hlabel d g).trans ?_
  apply congrArg (fun m => eqToHom (Functor.congr_obj hB d) ≫ m ≫
    eqToHom (Functor.congr_obj hB d).symm)
  refine Grothendieck.ext _ _ rfl ?_
  exact (Category.id_comp _).trans (h.symm.trans (G.singleObjFiber_def _))

/-- A global family of compatible automorphisms with prescribed labels
restricts to a homotopy fixed object over every test object. -/
theorem nonempty_of_global_labelled_aut
    {C : Type u} [Category.{v} C] {G H : Cᵒᵖ ⥤ GrpCat.{r}}
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}}
    (ρ : H ⟶ G) (A : CoherentGroupPresheafAction G F) (U : C)
    (B : Cᵒᵖ ⥤ A.action.Grothendieck)
    (hB : B ⋙ Pseudofunctor.Grothendieck.forget A.action = G.singleObjSection.toFunctor)
    (σ : ∀ d, H.obj d →* Aut (B.obj d))
    (hσ : ∀ {d e} (f : d ⟶ e) (g : H.obj d),
      (σ d g).asIso.hom ≫ B.map f = B.map f ≫ (σ e (H.map f g)).asIso.hom)
    (hlabel : ∀ d (g : H.obj d),
      (Pseudofunctor.Grothendieck.forget A.action).map (σ d g).asIso.hom =
        eqToHom (Functor.congr_obj hB d) ≫ Stack.singleObjSectionLabel (P := G) d (ρ.app d g) ≫
          eqToHom (Functor.congr_obj hB d).symm) :
    Nonempty (HomotopyFixedFiber ρ A U) := by
  let J := (Over.forget U).op
  obtain ⟨y, -⟩ := exists_evaluate_of_labelled_aut ρ A U (J ⋙ B)
    (congrArg (J ⋙ ·) hB) (fun d => σ (J.obj d)) (fun f g => hσ (J.map f) g)
    (fun d g => hlabel (J.obj d) g)
  exact ⟨y⟩

end HodgeAtoms.HomotopyFixedFiber
