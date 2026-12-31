module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_group_presheaf_action
public import HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_cancel
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.terminal_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.initial_transport

public section

open CategoryTheory Opposite
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u v w z r

/-- To lift a family over the entire base to a labelled chart it suffices
that its value at the terminal object belong to the essential image. -/
theorem exists_lift_labelled_chart
    {C : Type u} [Category.{v} C] {G : Cᵒᵖ ⥤ GrpCat.{r}}
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}} (A : CoherentGroupPresheafAction G F)
    (hF : ∀ V : Cᵒᵖ, IsGroupoid (F.obj ⟨V⟩))
    {D : Type*} [Category* D] (P : D ⥤ C) [P.IsFiberedInGroupoids]
    (J : A.action.Grothendieckᵒᵖ ⥤ D)
    (hJ : J ⋙ P = (Pseudofunctor.Grothendieck.forget A.action ⋙
      Grothendieck.forget (deloopedPresheaf G)).op ⋙ unopUnop C)
    {M : Type*} [Category* M] (R : M ⥤ C) (Y : M ⥤ D) (hY : Y ⋙ P = R)
    {o : M} (ho : Limits.IsTerminal o)
    (hy : ∃ a, Nonempty (Y.obj o ≅ J.obj a)) :
    ∃ (B : Mᵒᵖ ⥤ A.action.Grothendieck)
      (_hB : B ⋙ Pseudofunctor.Grothendieck.forget A.action = R.op ⋙ G.singleObjSection.toFunctor)
      (e : B.rightOp ⋙ J ≅ Y), ∀ d, P.IsHomLift (𝟙 (R.obj d)) (e.hom.app d) := by
  obtain ⟨a, ⟨i⟩⟩ := hy
  let K := R.op ⋙ G.singleObjSection.toFunctor
  let f : a.unop.base.base ⟶ op (R.obj o) := (eqToHom (Functor.congr_obj hY o).symm ≫
    P.map i.hom ≫ eqToHom (Functor.congr_obj hJ a)).op
  let l : a.unop.base ⟶ K.obj (op o) := ⟨f, (1 : G.obj (op (R.obj o)))⟩
  let x := (A.action.map l.toLoc).toFunctor.obj a.unop.fiber
  let g : a.unop ⟶ (⟨K.obj (op o), x⟩ : A.action.Grothendieck) := ⟨l, 𝟙 _⟩
  have : ∀ d, IsGroupoid (A.action.obj d) := fun d => action_fiber_isGroupoid A hF d.as
  obtain ⟨B, hB, t, ht, _⟩ := exists_grothendieck_transport_from_initial A.action K ho.op x
  have h : (B.rightOp ⋙ J) ⋙ P = R := by
    refine (congrArg (B.rightOp ⋙ ·) hJ).trans ?_
    exact congrArg (fun L : Mᵒᵖ ⥤ Grothendieck (deloopedPresheaf G) => (L ⋙ Grothendieck.forget (deloopedPresheaf G)).rightOp ⋙
      unopUnop C) hB
  let δ : (B.rightOp ⋙ J).obj o ⟶ Y.obj o := J.map (g ≫ t (op o)).op ≫ i.inv
  have ht₀ : (t (op o)).base = eqToHom (Functor.congr_obj hB (op o)).symm := by
    apply (cancel_mono (eqToHom (Functor.congr_obj hB (op o)))).mp
    refine (ht (op o)).trans ?_
    rw [ho.op.hom_ext (ho.op.to (op o)) (𝟙 _), K.map_id]
    exact (eqToHom_trans (Functor.congr_obj hB (op o)).symm (Functor.congr_obj hB (op o))).symm
  let U := Grothendieck.forget (deloopedPresheaf G)
  have hu : (U.map (t (op o)).base).unop =
      eqToHom (congrArg (fun z => (U.obj z).unop) (Functor.congr_obj hB (op o))) := by
    erw [ht₀, eqToHom_map, eqToHom_unop]
    exact rfl
  have hδ : P.IsHomLift (𝟙 (R.obj o)) δ := by
    refine IsHomLift.of_fac' P _ _ (Functor.congr_obj h o) (Functor.congr_obj hY o) ?_
    have hj := Functor.congr_hom hJ (g ≫ t (op o)).op
    change P.map (J.map (g ≫ t (op o)).op) =
      eqToHom (Functor.congr_obj hJ (op (B.obj (op o)))) ≫
        ((U.map (t (op o)).base).unop ≫ f.unop) ≫ eqToHom (Functor.congr_obj hJ a).symm at hj
    unfold δ
    rw [P.map_comp, hj, hu]
    have hc {x y z w v u : C} (h₁ : x = y) (h₂ : y = z) (h₃ : w = z)
        (h₄ : v = u) (m : w ⟶ v) (n : v ⟶ w) (hm : m ≫ n = 𝟙 w) :
        (eqToHom h₁ ≫ (eqToHom h₂ ≫ (eqToHom h₃.symm ≫ m ≫ eqToHom h₄)) ≫
          eqToHom h₄.symm) ≫ n = eqToHom (h₁.trans h₂) ≫ 𝟙 z ≫ eqToHom h₃.symm := by
      subst y z w u
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id, hm]
    exact hc (Functor.congr_obj hJ (op (B.obj (op o))))
      (congrArg (fun z => (U.obj z).unop) (Functor.congr_obj hB (op o)))
      (Functor.congr_obj hY o) (Functor.congr_obj hJ a) (P.map i.hom) (P.map i.inv)
      (i.hom_inv_id_map P)
  obtain ⟨e, he, -⟩ := exists_vertical_iso_of_terminal P R _ Y h hY ho δ hδ
  exact ⟨B, hB, e, he⟩

end HodgeAtoms.Stack
