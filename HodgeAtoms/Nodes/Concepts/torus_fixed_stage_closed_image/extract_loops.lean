module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.api

public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_vertical_fill
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_section_functor

public section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe u v r

variable {C : Type u} [Category.{v} C] {P : Cᵒᵖ ⥤ GrpCat.{r}}

/-- Moving a group label past a restriction replaces it by its restriction. -/
theorem singleObjSectionLabel_naturality {a b : Cᵒᵖ} (h : a ⟶ b) (s : P.obj a) :
    singleObjSectionLabel (P := P) a s ≫ P.singleObjSection.toFunctor.map h =
      P.singleObjSection.toFunctor.map h ≫ singleObjSectionLabel (P := P) b (P.map h s) := by
  refine Grothendieck.ext _ _ ((Category.id_comp h).trans (Category.comp_id h).symm) ?_
  refine (Category.id_comp _).trans ?_
  change (1 : P.obj b) * P.map h s * 1 = P.map h s * P.map (𝟙 b) 1 * 1
  rw [map_one, one_mul, mul_one, mul_one]

/-- Restrict a functor on labelled arrows to its identity-labelled part, transported
along a natural isomorphism. The group labels induce a natural multiplicative family
of loops on this restriction. -/
theorem exists_loops_of_labelled_functor {E : Type*} [Category* E]
    (M : Grothendieck (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat) ⥤ E)
    (Z : Cᵒᵖ ⥤ E) (e : Z ≅ P.singleObjSection.toFunctor ⋙ M) :
    ∃ m : ∀ a : Cᵒᵖ, P.obj a → (Z.obj a ⟶ Z.obj a),
      (∀ a s, m a s = e.hom.app a ≫ M.map (singleObjSectionLabel (P := P) a s) ≫ e.inv.app a) ∧
      (∀ a, m a 1 = 𝟙 _) ∧
      (∀ a s t, m a s ≫ m a t = m a (t * s)) ∧
      ∀ ⦃a b⦄ (h : a ⟶ b) (s : P.obj a), m a s ≫ Z.map h = Z.map h ≫ m b (P.map h s) := by
  refine ⟨fun a s => e.hom.app a ≫ M.map (singleObjSectionLabel (P := P) a s) ≫ e.inv.app a,
    fun _ _ => rfl, ?_, ?_, ?_⟩
  · intro a
    simp only [singleObjSectionLabel_one, M.map_id]
    exact (congrArg (e.hom.app a ≫ ·) (Category.id_comp (e.inv.app a))).trans
      (e.hom_inv_id_app a)
  · intro a s t
    simp only [Category.assoc, e.inv_hom_id_app_assoc, ← singleObjSectionLabel_comp, M.map_comp]
  · intro a b h s
    rw [Category.assoc, Category.assoc, ← e.inv.naturality, ← Category.assoc (Z.map h),
      e.hom.naturality, Category.assoc]
    simp only [Functor.comp_map]
    rw [← Category.assoc (M.map (singleObjSectionLabel (P := P) a s)),
      ← Category.assoc (M.map (P.singleObjSection.toFunctor.map h)),
      ← M.map_comp, ← M.map_comp, singleObjSectionLabel_naturality]

open scoped Bicategory

/-- A vertical identification at an initial index extends to a vertical natural
isomorphism of diagrams, with explicit base maps in both directions. -/
theorem groth_vertical_comparison {B : Type*} [Category* B]
    {P : LocallyDiscrete B ⥤ᵖ Cat.{v, u}} [∀ b, IsGroupoid (P.obj b)]
    {L : Type*} [Category* L] {o : L} (ho : Limits.IsInitial o)
    (Z M : L ⥤ Pseudofunctor.Grothendieck P)
    (h : Z ⋙ Pseudofunctor.Grothendieck.forget P = M ⋙ Pseudofunctor.Grothendieck.forget P)
    (δ : Z.obj o ⟶ M.obj o) (hδ : δ.base = eqToHom (Functor.congr_obj h o)) :
    ∃ e : Z ≅ M, e.hom.app o = δ ∧
      ∀ l, (e.hom.app l).base = eqToHom (Functor.congr_obj h l) ∧
        (e.inv.app l).base = eqToHom (Functor.congr_obj h l).symm := by
  obtain ⟨η, ⟨hη, hoη⟩, _⟩ := groth_existsUnique_vertical_natTrans ho Z M h δ hδ
  have : ∀ l, IsIso (η.app l) := fun l => groth_isIso_of_vertical P (η.app l) _ (hη l)
  have := NatIso.isIso_of_isIso_app η
  let e := asIso η
  refine ⟨e, hoη, fun l => ⟨hη l, ?_⟩⟩
  have he : (e.hom.app l).base = eqToHom (Functor.congr_obj h l) := hη l
  have hinv : (e.hom.app l).base ≫ (e.inv.app l).base = 𝟙 (Z.obj l).base :=
    congrArg Pseudofunctor.Grothendieck.Hom.base (e.hom_inv_id_app l)
  rw [he] at hinv
  apply (cancel_epi (eqToHom (Functor.congr_obj h l))).mp
  have p : (Z.obj l).base = (M.obj l).base := Functor.congr_obj h l
  exact hinv.trans ((eqToHom_trans p p.symm).trans (eqToHom_refl _ _)).symm

end HodgeAtoms.Stack
