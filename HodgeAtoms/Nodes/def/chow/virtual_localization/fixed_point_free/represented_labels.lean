module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber
public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.api
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import TauCeti.CategoryTheory.Monoidal.Cartesian.Mon
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.action_cancel
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.represented_aut
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.global_labels.api

public section

open CategoryTheory Opposite
open scoped Bicategory MonObj

namespace HodgeAtoms.HomotopyFixedFiber

universe u v w z

/-- Represent vertical automorphisms on a second test category, with labels
identified multiplicatively on each test object. -/
theorem exists_group_of_geometric_labels
    {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] {T : Grp C}
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) F)
    (hF : ∀ V : Cᵒᵖ, IsGroupoid (F.obj ⟨V⟩))
    {D : Type*} [Category* D] [CartesianMonoidalCategory D] {L' : Grp D}
    (J : D ⥤ C) (e' : ∀ W : D, (W ⟶ L'.X) ≃* (J.obj W ⟶ T.X))
    (B : Dᵒᵖ ⥤ A.action.Grothendieck)
    (hB : ∀ W, (B.obj (op W)).base =
      (yonedaGrp.obj T).singleObjSection.toFunctor.obj (op (J.obj W)))
    {E : D} (p : E ⟶ L'.X)
    (a : ∀ W : D, (W ⟶ E) → Aut (B.obj (op W)))
    (ha : ∀ W, Function.Injective (a W))
    (hv : ∀ W t, (∃ x, a W x = t) ↔ (t.asIso.hom).base.base = 𝟙 _)
    (hn : ∀ {W V : D} (f : V ⟶ W) (x : W ⟶ E),
      (a W x).asIso.hom ≫ B.map f.op = B.map f.op ≫ (a V (f ≫ x)).asIso.hom)
    (hl : ∀ W x, (a W x).asIso.hom.base =
      eqToHom (hB W) ≫
      Stack.singleObjSectionLabel (P := yonedaGrp.obj T) (op (J.obj W)) (e' W (x ≫ p)) ≫
      eqToHom (hB W).symm) :
    ∃ (_g : GrpObj E) (_h : IsMonHom p), (∀ W, a W 1 = 1) ∧
      ∀ W x y, a W (x * y) = a W x * a W y := by
  let P := Pseudofunctor.Grothendieck.forget A.action
  let G := yonedaGrp.obj T
  have hc {W V : D} (f : V ⟶ W) (x y : V ⟶ E)
      (e : B.map f.op ≫ (a V x).asIso.hom = B.map f.op ≫ (a V y).asIso.hom) : x = y := by
    apply ha V
    apply Aut.ext
    apply Iso.ext
    exact action_groth_cancel_vertical A hF _ _ _
      (((hv V (a V x)).mp ⟨x, rfl⟩).trans ((hv V (a V y)).mp ⟨y, rfl⟩).symm) e
  obtain ⟨g, h1, hm⟩ := exists_grpObj_of_represented_aut B
    (P ⋙ Grothendieck.forget (deloopedPresheaf G)) E a ha hv hn hc
  have hp : IsMonHom p := by
    apply (isMonHom_iff_forall_one_comp_mul_comp p).mpr
    intro W
    let e := hB W
    let L (t : J.obj W ⟶ T.X) := Stack.singleObjSectionLabel (P := G) (op (J.obj W)) t
    have inj : Function.Injective L := by
      intro x y h
      exact (G.singleObjFiber_def (L x)).symm.trans
        ((congrArg (fun m => G.singleObjFiber m) h).trans (G.singleObjFiber_def (L y)))
    have lab (x : W ⟶ E) : P.map (a W x).asIso.hom =
        eqToHom e ≫ L (e' W (x ≫ p)) ≫ eqToHom e.symm := hl W x
    constructor
    · apply (e' W).injective
      apply inj
      apply (cancel_mono (eqToHom e.symm)).mp
      apply (cancel_epi (eqToHom e)).mp
      have el : L 1 = 𝟙 _ := Stack.singleObjSectionLabel_one (P := G) (op (J.obj W))
      rw [map_one, ← lab, h1, Aut.one_asIso, Iso.refl_hom, P.map_id, el, Category.id_comp,
        eqToHom_trans, eqToHom_refl]
      rfl
    · intro x y
      apply (e' W).injective
      apply inj
      apply (cancel_mono (eqToHom e.symm)).mp
      apply (cancel_epi (eqToHom e)).mp
      have em : L (e' W (x ≫ p) * e' W (y ≫ p)) = L (e' W (y ≫ p)) ≫ L (e' W (x ≫ p)) :=
        (Stack.singleObjSectionLabel_comp (P := G) (op (J.obj W)) (e' W (x ≫ p)) (e' W (y ≫ p))).symm
      rw [map_mul, ← lab, hm, Aut.mul_asIso, Iso.trans_hom, P.map_comp, lab, lab, em]
      have hcj {Z : Type u} [Category.{v} Z] {X Y : Z} (h : X = Y) (f g : Y ⟶ Y) :
          (eqToHom h ≫ f ≫ eqToHom h.symm) ≫ (eqToHom h ≫ g ≫ eqToHom h.symm) =
            eqToHom h ≫ (f ≫ g) ≫ eqToHom h.symm := by
        subst Y
        simp
      exact hcj e (L (e' W (y ≫ p))) (L (e' W (x ≫ p)))
  exact ⟨g, hp, h1, hm⟩

/-- A scheme of labelled automorphisms carries a group law over the label
group and gives a fixed lift for the resulting homomorphism. -/
theorem exists_group_of_represented_labels
    {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] {T : Grp C}
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) F)
    (hF : ∀ V : Cᵒᵖ, IsGroupoid (F.obj ⟨V⟩))
    (B : Cᵒᵖ ⥤ A.action.Grothendieck)
    (hB : B ⋙ Pseudofunctor.Grothendieck.forget A.action =
      (yonedaGrp.obj T).singleObjSection.toFunctor)
    {E : C} (p : E ⟶ T.X)
    (a : ∀ W : C, (W ⟶ E) → Aut (B.obj (op W)))
    (ha : ∀ W, Function.Injective (a W))
    (hv : ∀ W t, (∃ x, a W x = t) ↔ (t.asIso.hom).base.base = 𝟙 _)
    (hn : ∀ {W V : C} (f : V ⟶ W) (x : W ⟶ E),
      (a W x).asIso.hom ≫ B.map f.op = B.map f.op ≫ (a V (f ≫ x)).asIso.hom)
    (hl : ∀ W x, (a W x).asIso.hom.base =
      eqToHom (Functor.congr_obj hB (op W)) ≫
      Stack.singleObjSectionLabel (P := yonedaGrp.obj T) (op W) (x ≫ p) ≫
      eqToHom (Functor.congr_obj hB (op W)).symm) :
    ∃ (_g : GrpObj E) (_h : IsMonHom p), ∀ U : C,
      Nonempty (HomotopyFixedFiber (yonedaGrp.map (Grp.ofHom p)) A U) := by
  obtain ⟨g, hp, h1, hm⟩ := exists_group_of_geometric_labels (L' := T) A hF
    (𝟭 C) (fun _ => MulEquiv.refl _) B (fun W => Functor.congr_obj hB (op W)) p a ha hv hn hl
  let σ (d : Cᵒᵖ) : (yonedaGrp.obj (Grp.mk E)).obj d →* Aut (B.obj d) :=
    { toFun := a d.unop
      map_one' := h1 _
      map_mul' := hm _ }
  exact ⟨g, hp, fun U => nonempty_of_global_labelled_aut (yonedaGrp.map (Grp.ofHom p))
    A U B hB σ (fun f x => hn f.unop x) (fun d x => hl d.unop x)⟩

end HodgeAtoms.HomotopyFixedFiber
