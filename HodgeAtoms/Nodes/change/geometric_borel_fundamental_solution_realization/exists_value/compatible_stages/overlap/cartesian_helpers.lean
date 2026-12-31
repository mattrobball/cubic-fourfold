module

public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.overlap.data
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.overlap.data.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.property_transfer
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

universe u

/-- Replacing the bottom-left corner of a 2-Cartesian square along a fibrewise equivalence
compatible with the bottom arrow preserves 2-Cartesianness. -/
theorem isTwoCartesian_postcomp_left_of_equiv {A B C C' D : StackInGroupoids.{u}}
    {top : StackInGroupoids.Hom A B} {left : StackInGroupoids.Hom A C}
    {right : StackInGroupoids.Hom B D} {bot : StackInGroupoids.Hom C D}
    {e : StackInGroupoids.Hom C C'} {bot' : StackInGroupoids.Hom C' D}
    (h : IsTwoCartesian top left right bot)
    (he : ∀ V, ((e.app V).toFunctor).IsEquivalence)
    (hbot : e.vcomp bot' = bot) :
    IsTwoCartesian top (left.vcomp e) right bot' := by
  let eL : C.toSchPseudofunctor ⟶ C'.toSchPseudofunctor := e
  let leftL : A.toSchPseudofunctor ⟶ C.toSchPseudofunctor := left
  let topL : A.toSchPseudofunctor ⟶ B.toSchPseudofunctor := top
  let bot'L : C'.toSchPseudofunctor ⟶ D.toSchPseudofunctor := bot'
  have : ∀ V, (eL.app V).toFunctor.IsEquivalence := he
  let E := eL.equivalenceOfIsEquivalence
  have hEinv : StackInGroupoids.Hom.IsFiberwiseEquiv (X := C') (Y := C) E.inv :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).2 fun U =>
      Bicategory.Equivalence.isEquivalence_inv_app E _
  let idA : A.toSchPseudofunctor ⟶ A.toSchPseudofunctor := 𝟙 A.toSchPseudofunctor
  let w : Iso (C := (A.toSchPseudofunctor ⟶ C.toSchPseudofunctor))
      (idA ≫ leftL) ((leftL ≫ eL) ≫ E.inv) :=
    Bicategory.leftUnitor (B := SchPseudofunctor.{u}) leftL ≪≫
      (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) leftL).symm ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) leftL E.unit ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{u}) leftL eL E.inv).symm
  have hapex : IsTwoCartesian (A := A) (B := A) (C := C') (D := C)
      idA (left.vcomp e) left E.inv := by
    refine isTwoCartesian_of_isFiberwiseEquiv
      (StackInGroupoids.Hom.isFiberwiseEquiv_id A) hEinv w.hom.as ?_
    intro V
    rw [← Pseudofunctor.StrongTrans.isoApp_hom]
    infer_instance
  have hpaste : IsTwoCartesian (idA.vcomp top) (left.vcomp e) right (E.inv.vcomp bot) :=
    isTwoCartesian_paste_left h hapex rfl rfl
  subst hbot
  let eBot : Iso (C := (C'.toSchPseudofunctor ⟶ D.toSchPseudofunctor))
      (E.inv ≫ (eL ≫ bot'L)) bot'L :=
    (Bicategory.associator (B := SchPseudofunctor.{u}) E.inv eL bot'L).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) E.counit bot'L ≪≫
      Bicategory.leftUnitor (B := SchPseudofunctor.{u}) bot'L
  exact isTwoCartesian_of_iso_top_bot
    (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) topL) eBot hpaste

/-- On categories, the canonical comparison functor from the iterated categorical pullback
`(Q₀ ×_{D₀} A₀) ×_{Q₀} (Q₀ ×_{D₀} C₀)` to `(Q₀ ×_{D₀} A₀) ×_{A₀} (A₀ ×_{D₀} C₀)` is an
equivalence. -/
theorem categoricalPullback_commonFst_equiv {Q₀ D₀ A₀ C₀ : Type (u + 1)}
    [Category.{u} Q₀] [Category.{u} D₀] [Category.{u} A₀] [Category.{u} C₀]
    (qF : Q₀ ⥤ D₀) (aF : A₀ ⥤ D₀) (cF : C₀ ⥤ D₀) :
    ∃ F₀ : CategoricalPullback (CategoricalPullback.π₁ qF aF) (CategoricalPullback.π₁ qF cF) ⥤
      CategoricalPullback (CategoricalPullback.π₂ qF aF) (CategoricalPullback.π₁ aF cF),
      F₀.IsEquivalence ∧
      (∀ k, F₀.obj k = ⟨k.fst, ⟨k.fst.snd, k.snd.snd, k.fst.iso.symm ≪≫ qF.mapIso k.iso ≪≫ k.snd.iso⟩,
        Iso.refl k.fst.snd⟩) ∧
      (∀ {X Y} (f : X ⟶ Y), HEq (F₀.map f).fst f.fst ∧ HEq (F₀.map f).snd.fst f.fst.snd ∧
        HEq (F₀.map f).snd.snd f.snd.snd) := by
  let F₀ : CategoricalPullback (CategoricalPullback.π₁ qF aF) (CategoricalPullback.π₁ qF cF) ⥤
      CategoricalPullback (CategoricalPullback.π₂ qF aF) (CategoricalPullback.π₁ aF cF) :=
    { obj := fun k => ⟨k.fst, ⟨k.fst.snd, k.snd.snd, k.fst.iso.symm ≪≫ qF.mapIso k.iso ≪≫ k.snd.iso⟩,
        Iso.refl k.fst.snd⟩
      map := fun {X Y} f => ⟨f.fst, ⟨f.fst.snd, f.snd.snd, by
        change aF.map f.fst.snd ≫ (Y.fst.iso.inv ≫ qF.map Y.iso.hom ≫ Y.snd.iso.hom) =
          (X.fst.iso.inv ≫ qF.map X.iso.hom ≫ X.snd.iso.hom) ≫ cF.map f.snd.snd
        have h1 : aF.map f.fst.snd ≫ Y.fst.iso.inv = X.fst.iso.inv ≫ qF.map f.fst.fst := by
          have h0 : qF.map f.fst.fst ≫ Y.fst.iso.hom = X.fst.iso.hom ≫ aF.map f.fst.snd := f.fst.w
          calc aF.map f.fst.snd ≫ Y.fst.iso.inv
              = X.fst.iso.inv ≫ (X.fst.iso.hom ≫ aF.map f.fst.snd) ≫ Y.fst.iso.inv := by
                  simp [Category.assoc]
            _ = X.fst.iso.inv ≫ (qF.map f.fst.fst ≫ Y.fst.iso.hom) ≫ Y.fst.iso.inv := by rw [h0]
            _ = X.fst.iso.inv ≫ qF.map f.fst.fst := by simp [Category.assoc]
        have hfw : f.fst.fst ≫ Y.iso.hom = X.iso.hom ≫ f.snd.fst := f.w
        rw [← Category.assoc, h1, Category.assoc, ← Category.assoc (qF.map f.fst.fst),
          ← qF.map_comp, hfw, qF.map_comp, Category.assoc, Category.assoc, f.snd.w,
          Category.assoc]⟩,
        by change f.fst.snd ≫ 𝟙 Y.fst.snd = 𝟙 X.fst.snd ≫ f.fst.snd; simp⟩
      map_id := fun _ => by apply CategoricalPullback.hom_ext <;> apply CategoricalPullback.hom_ext <;> rfl
      map_comp := fun _ _ => by apply CategoricalPullback.hom_ext <;> apply CategoricalPullback.hom_ext <;> rfl }
  let G : CategoricalPullback (CategoricalPullback.π₂ qF aF) (CategoricalPullback.π₁ aF cF) ⥤
      CategoricalPullback (CategoricalPullback.π₁ qF aF) (CategoricalPullback.π₁ qF cF) :=
    { obj := fun z =>
        ⟨z.fst, ⟨z.fst.fst, z.snd.snd, z.fst.iso ≪≫ aF.mapIso z.iso ≪≫ z.snd.iso⟩, Iso.refl z.fst.fst⟩
      map := fun {X Y} f =>
        ⟨f.fst, ⟨f.fst.fst, f.snd.snd, by
          change qF.map f.fst.fst ≫ (Y.fst.iso.hom ≫ aF.map Y.iso.hom ≫ Y.snd.iso.hom) =
            (X.fst.iso.hom ≫ aF.map X.iso.hom ≫ X.snd.iso.hom) ≫ cF.map f.snd.snd
          have hfw : f.fst.snd ≫ Y.iso.hom = X.iso.hom ≫ f.snd.fst := f.w
          rw [← Category.assoc, f.fst.w, Category.assoc, ← Category.assoc (aF.map f.fst.snd),
            ← aF.map_comp, hfw, aF.map_comp, Category.assoc, Category.assoc, f.snd.w,
            Category.assoc]⟩,
          by change f.fst.fst ≫ 𝟙 Y.fst.fst = 𝟙 X.fst.fst ≫ f.fst.fst; simp⟩
      map_id := fun _ => by apply CategoricalPullback.hom_ext <;> apply CategoricalPullback.hom_ext <;> rfl
      map_comp := fun _ _ => by apply CategoricalPullback.hom_ext <;> apply CategoricalPullback.hom_ext <;> rfl }
  let unitIso : 𝟭 _ ≅ F₀ ⋙ G :=
    NatIso.ofComponents
      (fun k => CategoricalPullback.mkIso (Iso.refl k.fst)
        (CategoricalPullback.mkIso k.iso.symm (Iso.refl k.snd.snd) (by
          change qF.map k.iso.inv ≫ (k.fst.iso.hom ≫ aF.map (𝟙 _) ≫
              (k.fst.iso.inv ≫ qF.map k.iso.hom ≫ k.snd.iso.hom)) =
            k.snd.iso.hom ≫ cF.map (𝟙 _)
          simp only [aF.map_id, cF.map_id, Category.id_comp, Category.comp_id,
            Iso.hom_inv_id_assoc]
          rw [← qF.map_comp_assoc, k.iso.inv_hom_id, qF.map_id, Category.id_comp]))
        (by change 𝟙 k.fst.fst ≫ 𝟙 k.fst.fst = k.iso.hom ≫ k.iso.inv
            exact (Category.id_comp _).trans k.iso.hom_inv_id.symm))
      (fun {k₁ k₂} f => by
        apply CategoricalPullback.hom_ext
        · apply CategoricalPullback.hom_ext <;> simp [F₀, G]
        · apply CategoricalPullback.hom_ext
          · change f.snd.fst ≫ k₂.iso.inv = k₁.iso.inv ≫ f.fst.fst
            have hw : f.fst.fst ≫ k₂.iso.hom = k₁.iso.hom ≫ f.snd.fst := f.w
            calc f.snd.fst ≫ k₂.iso.inv
                = k₁.iso.inv ≫ (k₁.iso.hom ≫ f.snd.fst) ≫ k₂.iso.inv := by simp [Category.assoc]
              _ = k₁.iso.inv ≫ (f.fst.fst ≫ k₂.iso.hom) ≫ k₂.iso.inv := by rw [hw]
              _ = k₁.iso.inv ≫ f.fst.fst := by simp [Category.assoc]
          · simp [F₀, G])
  let counitIso : G ⋙ F₀ ≅ 𝟭 _ :=
    NatIso.ofComponents
      (fun z => CategoricalPullback.mkIso (Iso.refl z.fst)
        (CategoricalPullback.mkIso z.iso (Iso.refl z.snd.snd) (by
          change aF.map z.iso.hom ≫ z.snd.iso.hom =
            (z.fst.iso.inv ≫ qF.map (𝟙 z.fst.fst) ≫
              (z.fst.iso.hom ≫ aF.map z.iso.hom ≫ z.snd.iso.hom)) ≫ cF.map (𝟙 _)
          simp))
        (by change 𝟙 z.fst.snd ≫ z.iso.hom = 𝟙 z.fst.snd ≫ z.iso.hom; rfl))
      (fun {z₁ z₂} f => by
        apply CategoricalPullback.hom_ext
        · apply CategoricalPullback.hom_ext <;> simp [F₀, G]
        · apply CategoricalPullback.hom_ext
          · exact f.w
          · simp [F₀, G])
  exact ⟨F₀, (CategoryTheory.Equivalence.mk F₀ G unitIso counitIso).isEquivalence_functor,
    fun _ => rfl, fun _ => ⟨HEq.rfl, HEq.rfl, HEq.rfl⟩⟩

/-- On categories, the canonical comparison functor from the iterated categorical pullback
`(Q₀ ×_{D₀} A₀) ×_{Q₀} (Q₀ ×_{D₀} C₀)` to `(Q₀ ×_{D₀} C₀) ×_{C₀} (A₀ ×_{D₀} C₀)` is an
equivalence. -/
theorem categoricalPullback_commonSnd_equiv {Q₀ D₀ A₀ C₀ : Type (u + 1)}
    [Category.{u} Q₀] [Category.{u} D₀] [Category.{u} A₀] [Category.{u} C₀]
    (qF : Q₀ ⥤ D₀) (aF : A₀ ⥤ D₀) (cF : C₀ ⥤ D₀) :
    ∃ F₀ : CategoricalPullback (CategoricalPullback.π₁ qF aF) (CategoricalPullback.π₁ qF cF) ⥤
      CategoricalPullback (CategoricalPullback.π₂ qF cF) (CategoricalPullback.π₂ aF cF),
      F₀.IsEquivalence ∧
      (∀ k, F₀.obj k = ⟨k.snd, ⟨k.fst.snd, k.snd.snd, k.fst.iso.symm ≪≫ qF.mapIso k.iso ≪≫ k.snd.iso⟩,
        Iso.refl k.snd.snd⟩) ∧
      (∀ {X Y} (f : X ⟶ Y), HEq (F₀.map f).fst f.snd ∧ HEq (F₀.map f).snd.fst f.fst.snd ∧
        HEq (F₀.map f).snd.snd f.snd.snd) := by
  let F₀ : CategoricalPullback (CategoricalPullback.π₁ qF aF) (CategoricalPullback.π₁ qF cF) ⥤
      CategoricalPullback (CategoricalPullback.π₂ qF cF) (CategoricalPullback.π₂ aF cF) :=
    { obj := fun k => ⟨k.snd, ⟨k.fst.snd, k.snd.snd, k.fst.iso.symm ≪≫ qF.mapIso k.iso ≪≫ k.snd.iso⟩,
        Iso.refl k.snd.snd⟩
      map := fun {X Y} f => ⟨f.snd, ⟨f.fst.snd, f.snd.snd, by
        change aF.map f.fst.snd ≫ (Y.fst.iso.inv ≫ qF.map Y.iso.hom ≫ Y.snd.iso.hom) =
          (X.fst.iso.inv ≫ qF.map X.iso.hom ≫ X.snd.iso.hom) ≫ cF.map f.snd.snd
        have h1 : aF.map f.fst.snd ≫ Y.fst.iso.inv = X.fst.iso.inv ≫ qF.map f.fst.fst := by
          have h0 : qF.map f.fst.fst ≫ Y.fst.iso.hom = X.fst.iso.hom ≫ aF.map f.fst.snd := f.fst.w
          calc aF.map f.fst.snd ≫ Y.fst.iso.inv
              = X.fst.iso.inv ≫ (X.fst.iso.hom ≫ aF.map f.fst.snd) ≫ Y.fst.iso.inv := by
                  simp [Category.assoc]
            _ = X.fst.iso.inv ≫ (qF.map f.fst.fst ≫ Y.fst.iso.hom) ≫ Y.fst.iso.inv := by rw [h0]
            _ = X.fst.iso.inv ≫ qF.map f.fst.fst := by simp [Category.assoc]
        have hfw : f.fst.fst ≫ Y.iso.hom = X.iso.hom ≫ f.snd.fst := f.w
        rw [← Category.assoc, h1, Category.assoc, ← Category.assoc (qF.map f.fst.fst),
          ← qF.map_comp, hfw, qF.map_comp, Category.assoc, Category.assoc, f.snd.w,
          Category.assoc]⟩,
        by change f.snd.snd ≫ 𝟙 Y.snd.snd = 𝟙 X.snd.snd ≫ f.snd.snd; simp⟩
      map_id := fun _ => by apply CategoricalPullback.hom_ext <;> apply CategoricalPullback.hom_ext <;> rfl
      map_comp := fun _ _ => by apply CategoricalPullback.hom_ext <;> apply CategoricalPullback.hom_ext <;> rfl }
  let G : CategoricalPullback (CategoricalPullback.π₂ qF cF) (CategoricalPullback.π₂ aF cF) ⥤
      CategoricalPullback (CategoricalPullback.π₁ qF aF) (CategoricalPullback.π₁ qF cF) :=
    { obj := fun z =>
        ⟨⟨z.fst.fst, z.snd.fst, z.fst.iso ≪≫ cF.mapIso z.iso ≪≫ z.snd.iso.symm⟩, z.fst, Iso.refl z.fst.fst⟩
      map := fun {X Y} f =>
        ⟨⟨f.fst.fst, f.snd.fst, by
          change qF.map f.fst.fst ≫ (Y.fst.iso.hom ≫ cF.map Y.iso.hom ≫ Y.snd.iso.inv) =
            (X.fst.iso.hom ≫ cF.map X.iso.hom ≫ X.snd.iso.inv) ≫ aF.map f.snd.fst
          have hfw : f.fst.snd ≫ Y.iso.hom = X.iso.hom ≫ f.snd.snd := f.w
          have hsw : cF.map f.snd.snd ≫ Y.snd.iso.inv = X.snd.iso.inv ≫ aF.map f.snd.fst := by
            have h0 : aF.map f.snd.fst ≫ Y.snd.iso.hom = X.snd.iso.hom ≫ cF.map f.snd.snd := f.snd.w
            calc cF.map f.snd.snd ≫ Y.snd.iso.inv
                = X.snd.iso.inv ≫ (X.snd.iso.hom ≫ cF.map f.snd.snd) ≫ Y.snd.iso.inv := by
                    simp [Category.assoc]
              _ = X.snd.iso.inv ≫ (aF.map f.snd.fst ≫ Y.snd.iso.hom) ≫ Y.snd.iso.inv := by rw [← h0]
              _ = X.snd.iso.inv ≫ aF.map f.snd.fst := by simp [Category.assoc]
          rw [← Category.assoc, f.fst.w, Category.assoc, ← Category.assoc (cF.map f.fst.snd),
            ← cF.map_comp, hfw, cF.map_comp, Category.assoc, Category.assoc, hsw,
            Category.assoc]⟩,
          f.fst, by change f.fst.fst ≫ 𝟙 Y.fst.fst = 𝟙 X.fst.fst ≫ f.fst.fst; simp⟩
      map_id := fun _ => by apply CategoricalPullback.hom_ext <;> apply CategoricalPullback.hom_ext <;> rfl
      map_comp := fun _ _ => by apply CategoricalPullback.hom_ext <;> apply CategoricalPullback.hom_ext <;> rfl }
  let unitIso : 𝟭 _ ≅ F₀ ⋙ G :=
    NatIso.ofComponents
      (fun k => CategoricalPullback.mkIso
        (CategoricalPullback.mkIso k.iso (Iso.refl k.fst.snd) (by
          change qF.map k.iso.hom ≫ (k.snd.iso.hom ≫ cF.map (𝟙 _) ≫
              (k.fst.iso.symm ≪≫ qF.mapIso k.iso ≪≫ k.snd.iso).inv) =
            k.fst.iso.hom ≫ aF.map (𝟙 _)
          simp only [cF.map_id, aF.map_id, Category.id_comp, Category.comp_id,
            Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv, Category.assoc,
            Iso.hom_inv_id_assoc]
          rw [← qF.map_comp_assoc, k.iso.hom_inv_id, qF.map_id, Category.id_comp]))
        (Iso.refl k.snd)
        (by change k.iso.hom ≫ 𝟙 k.snd.fst = k.iso.hom ≫ 𝟙 k.snd.fst; rfl))
      (fun {k₁ k₂} f => by
        apply CategoricalPullback.hom_ext
        · apply CategoricalPullback.hom_ext
          · exact f.w
          · simp [F₀, G]
        · apply CategoricalPullback.hom_ext <;> simp [F₀, G])
  let counitIso : G ⋙ F₀ ≅ 𝟭 _ :=
    NatIso.ofComponents
      (fun z => CategoricalPullback.mkIso (Iso.refl z.fst)
        (CategoricalPullback.mkIso (Iso.refl z.snd.fst) z.iso (by
          change aF.map (𝟙 _) ≫ z.snd.iso.hom =
            ((z.fst.iso ≪≫ cF.mapIso z.iso ≪≫ z.snd.iso.symm).inv ≫
              qF.map (𝟙 z.fst.fst) ≫ z.fst.iso.hom) ≫ cF.map z.iso.hom
          simp [Category.assoc]))
        (by change 𝟙 z.fst.snd ≫ z.iso.hom = 𝟙 z.fst.snd ≫ z.iso.hom; rfl))
      (fun {z₁ z₂} f => by
        apply CategoricalPullback.hom_ext
        · apply CategoricalPullback.hom_ext <;> simp [F₀, G]
        · apply CategoricalPullback.hom_ext
          · simp [F₀, G]
          · exact f.w)
  exact ⟨F₀, (CategoryTheory.Equivalence.mk F₀ G unitIso counitIso).isEquivalence_functor,
    fun _ => rfl, fun _ => ⟨HEq.rfl, HEq.rfl, HEq.rfl⟩⟩

/-- For any maps of stacks `q : Q → D`, `fa : A → D`, `fc : C → D`, the square formed by the
iterated 2-fibre product `(Q ×_D A) ×_Q (Q ×_D C)`, `Q ×_D A`, `A ×_D C`, and `A` with the
canonical overlap lift is 2-Cartesian. -/
theorem twoFibreProduct_commonFst_isTwoCartesian
    {D Q A C : StackInGroupoids.{u}}
    (q : StackInGroupoids.Hom Q D) (fa : StackInGroupoids.Hom A D) (fc : StackInGroupoids.Hom C D) :
    let Ma : StackInGroupoids.{u} := twoFibreProductStack q fa
    let Mc : StackInGroupoids.{u} := twoFibreProductStack q fc
    let p₁ : StackInGroupoids.Hom Ma Q := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q fa
    let p₂ : StackInGroupoids.Hom Mc Q := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q fc
    let pA : StackInGroupoids.Hom Ma A := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q fa
    let pC : StackInGroupoids.Hom Mc C := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q fc
    let K : StackInGroupoids.{u} := twoFibreProductStack p₁ p₂
    let k1 : StackInGroupoids.Hom K Ma := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p₁ p₂
    let k2 : StackInGroupoids.Hom K Mc := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p₁ p₂
    let uL : StackInGroupoids.Hom K (twoFibreProductStack fa fc) :=
      twoFibreProductLift.{u, u + 1} fa fc (k1.vcomp pA) (k2.vcomp pC)
        (overlapBaseCell.{u, u + 1, u, u + 1} q fa fc)
    IsTwoCartesian (A := K) (B := Ma) (C := twoFibreProductStack fa fc) (D := A)
      k1 uL pA (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} fa fc) := by
  intro Ma Mc p₁ p₂ pA pC K k1 k2 uL
  let θ := overlapBaseCell.{u, u + 1, u, u + 1} q fa fc
  let cell : Iso (C := (K.toSchPseudofunctor ⟶ A.toSchPseudofunctor))
      (k1.vcomp pA) (uL.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} fa fc)) :=
    (twoFibreProductLift_fstIso.{u, u + 1} fa fc (k1.vcomp pA) (k2.vcomp pC) θ).symm
  refine ⟨{
    isGroupoidValued_source := fun U => Ma.isGroupoid U
    isGroupoidValued_target := fun U => A.isGroupoid U
    isGroupoidValued_base := fun U => (twoFibreProductStack fa fc).isGroupoid U
    apex := K.toSchPseudofunctor
    fst := k1
    snd := uL
    comm := cell
    isEquivalence := fun b => ?_ }, rfl, HEq.rfl, HEq.rfl⟩
  let V := LocallyDiscrete.mk b
  let qF := (q.app V).toFunctor
  let aF := (fa.app V).toFunctor
  let cF := (fc.app V).toFunctor
  let F := (CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
    (pA.app V).toFunctor
    ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} fa fc).app V).toFunctor
    (K.toSchPseudofunctor.obj V)).obj
    ({ fst := (k1.app V).toFunctor
       snd := (uL.app V).toFunctor
       iso := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cell V) } :
      CategoricalPullback.CatCommSqOver
        (pA.app V).toFunctor
        ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} fa fc).app V).toFunctor
        (K.toSchPseudofunctor.obj V))
  have hF_iso : ∀ k : CategoricalPullback (CategoricalPullback.π₁ qF aF) (CategoricalPullback.π₁ qF cF),
      (F.obj k).iso.hom = 𝟙 k.fst.snd := by
    intro k
    have hinv := congrArg (fun m => (m.as.app V).toNatTrans.app k)
      (twoFibreProductLift_fstIso.{u, u + 1} fa fc (k1.vcomp pA) (k2.vcomp pC) θ).hom_inv_id
    have hhom := twoFibreProductLift_fstIso_hom_app.{u, u + 1} fa fc (k1.vcomp pA) (k2.vcomp pC) θ V k
    change (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cell V)).hom.app k = 𝟙 _
    rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
    change ((twoFibreProductLift_fstIso.{u, u + 1} fa fc (k1.vcomp pA) (k2.vcomp pC) θ).inv.as.app V).toNatTrans.app k = 𝟙 _
    simp only [Pseudofunctor.StrongTrans.homCategory_comp_as_app, Cat.Hom₂.comp_app,
      Pseudofunctor.StrongTrans.homCategory_id_as_app] at hinv
    rw [hhom, Category.id_comp] at hinv
    exact hinv
  have hF_snd_iso : ∀ k : CategoricalPullback (CategoricalPullback.π₁ qF aF) (CategoricalPullback.π₁ qF cF),
      (F.obj k).snd.iso.hom = k.fst.iso.inv ≫ qF.map k.iso.hom ≫ k.snd.iso.hom := by
    intro k
    have h1 := twoFibreProductLift_app_obj_iso_hom.{u, u + 1} fa fc (k1.vcomp pA) (k2.vcomp pC) θ V k
    have h2 := overlapBaseCell_hom_app.{u, u + 1, u, u + 1} q fa fc V k
    change (((uL.app V).toFunctor.obj k).iso.hom) = _
    rw [h1, h2]
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl
  obtain ⟨F₀, hF₀_eq, hF₀_obj, hF₀_map⟩ := categoricalPullback_commonFst_equiv qF aF cF
  have : F₀.IsEquivalence := hF₀_eq
  have hobj : ∀ k, F₀.obj k = F.obj k := by
    intro k
    rw [hF₀_obj k]
    have hiso : Iso.refl k.fst.snd = (F.obj k).iso := Iso.ext (hF_iso k).symm
    have hsiso : k.fst.iso.symm ≪≫ qF.mapIso k.iso ≪≫ k.snd.iso = (F.obj k).snd.iso :=
      Iso.ext (hF_snd_iso k).symm
    rw [hsiso, hiso]
    rfl
  have hEqHom : ∀ {X₀ Y₀ X₁ Y₁ : CategoricalPullback (CategoricalPullback.π₂ qF aF) (CategoricalPullback.π₁ aF cF)}
      (hX : X₀ = Y₀) (hY : X₁ = Y₁) (g₁ : X₀ ⟶ X₁) (g₂ : Y₀ ⟶ Y₁),
      HEq g₁.fst g₂.fst → HEq g₁.snd.fst g₂.snd.fst → HEq g₁.snd.snd g₂.snd.snd →
      g₁ ≫ eqToHom hY = eqToHom hX ≫ g₂ := by
    rintro X₀ _ X₁ _ rfl rfl g₁ g₂ h1 h2 h3
    rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]
    apply CategoricalPullback.hom_ext
    · exact eq_of_heq h1
    · apply CategoricalPullback.hom_ext
      · exact eq_of_heq h2
      · exact eq_of_heq h3
  refine Functor.isEquivalence_of_iso (NatIso.ofComponents (fun k => eqToIso (hobj k)) ?_)
  intro X Y f
  exact hEqHom (hobj X) (hobj Y) (F₀.map f) (F.map f)
    (hF₀_map f).1 (hF₀_map f).2.1 (hF₀_map f).2.2

/-- For any maps of stacks `q : Q → D`, `fa : A → D`, `fc : C → D`, the square formed by the
iterated 2-fibre product `(Q ×_D A) ×_Q (Q ×_D C)`, `Q ×_D C`, `A ×_D C`, and `C` with the
canonical overlap lift is 2-Cartesian. -/
theorem twoFibreProduct_commonSnd_isTwoCartesian
    {D Q A C : StackInGroupoids.{u}}
    (q : StackInGroupoids.Hom Q D) (fa : StackInGroupoids.Hom A D) (fc : StackInGroupoids.Hom C D) :
    let Ma : StackInGroupoids.{u} := twoFibreProductStack q fa
    let Mc : StackInGroupoids.{u} := twoFibreProductStack q fc
    let p₁ : StackInGroupoids.Hom Ma Q := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q fa
    let p₂ : StackInGroupoids.Hom Mc Q := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q fc
    let pA : StackInGroupoids.Hom Ma A := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q fa
    let pC : StackInGroupoids.Hom Mc C := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q fc
    let K : StackInGroupoids.{u} := twoFibreProductStack p₁ p₂
    let k1 : StackInGroupoids.Hom K Ma := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p₁ p₂
    let k2 : StackInGroupoids.Hom K Mc := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p₁ p₂
    let uL : StackInGroupoids.Hom K (twoFibreProductStack fa fc) :=
      twoFibreProductLift.{u, u + 1} fa fc (k1.vcomp pA) (k2.vcomp pC)
        (overlapBaseCell.{u, u + 1, u, u + 1} q fa fc)
    IsTwoCartesian (A := K) (B := Mc) (C := twoFibreProductStack fa fc) (D := C)
      k2 uL pC (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} fa fc) := by
  intro Ma Mc p₁ p₂ pA pC K k1 k2 uL
  let θ := overlapBaseCell.{u, u + 1, u, u + 1} q fa fc
  let cell : Iso (C := (K.toSchPseudofunctor ⟶ C.toSchPseudofunctor))
      (k2.vcomp pC) (uL.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} fa fc)) :=
    (twoFibreProductLift_sndIso.{u, u + 1} fa fc (k1.vcomp pA) (k2.vcomp pC) θ).symm
  refine ⟨{
    isGroupoidValued_source := fun U => Mc.isGroupoid U
    isGroupoidValued_target := fun U => C.isGroupoid U
    isGroupoidValued_base := fun U => (twoFibreProductStack fa fc).isGroupoid U
    apex := K.toSchPseudofunctor
    fst := k2
    snd := uL
    comm := cell
    isEquivalence := fun b => ?_ }, rfl, HEq.rfl, HEq.rfl⟩
  let V := LocallyDiscrete.mk b
  let qF := (q.app V).toFunctor
  let aF := (fa.app V).toFunctor
  let cF := (fc.app V).toFunctor
  let F := (CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
    (pC.app V).toFunctor
    ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} fa fc).app V).toFunctor
    (K.toSchPseudofunctor.obj V)).obj
    ({ fst := (k2.app V).toFunctor
       snd := (uL.app V).toFunctor
       iso := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cell V) } :
      CategoricalPullback.CatCommSqOver
        (pC.app V).toFunctor
        ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} fa fc).app V).toFunctor
        (K.toSchPseudofunctor.obj V))
  have hF_iso : ∀ k : CategoricalPullback (CategoricalPullback.π₁ qF aF) (CategoricalPullback.π₁ qF cF),
      (F.obj k).iso.hom = 𝟙 k.snd.snd := by
    intro k
    have hinv := congrArg (fun m => (m.as.app V).toNatTrans.app k)
      (twoFibreProductLift_sndIso.{u, u + 1} fa fc (k1.vcomp pA) (k2.vcomp pC) θ).hom_inv_id
    have hhom := twoFibreProductLift_sndIso_hom_app.{u, u + 1} fa fc (k1.vcomp pA) (k2.vcomp pC) θ V k
    change (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cell V)).hom.app k = 𝟙 _
    rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
    change ((twoFibreProductLift_sndIso.{u, u + 1} fa fc (k1.vcomp pA) (k2.vcomp pC) θ).inv.as.app V).toNatTrans.app k = 𝟙 _
    simp only [Pseudofunctor.StrongTrans.homCategory_comp_as_app, Cat.Hom₂.comp_app,
      Pseudofunctor.StrongTrans.homCategory_id_as_app] at hinv
    rw [hhom, Category.id_comp] at hinv
    exact hinv
  have hF_snd_iso : ∀ k : CategoricalPullback (CategoricalPullback.π₁ qF aF) (CategoricalPullback.π₁ qF cF),
      (F.obj k).snd.iso.hom = k.fst.iso.inv ≫ qF.map k.iso.hom ≫ k.snd.iso.hom := by
    intro k
    have h1 := twoFibreProductLift_app_obj_iso_hom.{u, u + 1} fa fc (k1.vcomp pA) (k2.vcomp pC) θ V k
    have h2 := overlapBaseCell_hom_app.{u, u + 1, u, u + 1} q fa fc V k
    change (((uL.app V).toFunctor.obj k).iso.hom) = _
    rw [h1, h2]
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl
  obtain ⟨F₀, hF₀_eq, hF₀_obj, hF₀_map⟩ := categoricalPullback_commonSnd_equiv qF aF cF
  have : F₀.IsEquivalence := hF₀_eq
  have hobj : ∀ k, F₀.obj k = F.obj k := by
    intro k
    rw [hF₀_obj k]
    have hiso : Iso.refl k.snd.snd = (F.obj k).iso := Iso.ext (hF_iso k).symm
    have hsiso : k.fst.iso.symm ≪≫ qF.mapIso k.iso ≪≫ k.snd.iso = (F.obj k).snd.iso :=
      Iso.ext (hF_snd_iso k).symm
    rw [hsiso, hiso]
    rfl
  have hEqHom : ∀ {X₀ Y₀ X₁ Y₁ : CategoricalPullback (CategoricalPullback.π₂ qF cF) (CategoricalPullback.π₂ aF cF)}
      (hX : X₀ = Y₀) (hY : X₁ = Y₁) (g₁ : X₀ ⟶ X₁) (g₂ : Y₀ ⟶ Y₁),
      HEq g₁.fst g₂.fst → HEq g₁.snd.fst g₂.snd.fst → HEq g₁.snd.snd g₂.snd.snd →
      g₁ ≫ eqToHom hY = eqToHom hX ≫ g₂ := by
    rintro X₀ _ X₁ _ rfl rfl g₁ g₂ h1 h2 h3
    rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]
    apply CategoricalPullback.hom_ext
    · exact eq_of_heq h1
    · apply CategoricalPullback.hom_ext
      · exact eq_of_heq h2
      · exact eq_of_heq h3
  refine Functor.isEquivalence_of_iso (NatIso.ofComponents (fun k => eqToIso (hobj k)) ?_)
  intro X Y f
  exact hEqHom (hobj X) (hobj Y) (F₀.map f) (F.map f)
    (hF₀_map f).1 (hF₀_map f).2.1 (hF₀_map f).2.2

end HodgeAtoms.Stack
