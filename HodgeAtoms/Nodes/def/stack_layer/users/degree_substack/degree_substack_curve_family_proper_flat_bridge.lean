module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import StacksFrontier.AlgebraicGeometry.ChowFiniteType.ModuleSupport
public import StacksFrontier.AlgebraicGeometry.Limits.DescendingMorphisms.Flat
import HodgeAtoms.Nodes.«def».stack_layer.users.degree_substack.spec_isLimit_fg_subalgebras

public section

open CategoryTheory AlgebraicGeometry Opposite Limits

namespace HodgeAtoms.Stack

universe u

/-- Refine a finitely generated subalgebra so that the pulled-back family is proper and flat. -/
@[blueprint "degree_substack_curve_family_proper_flat_bridge"]
theorem degree_substack_curve_family_proper_flat_bridge
    (R : Type u) [CommRing R] (A : Type u) [CommRing A] [Algebra R A]
    (C : Scheme.{u}) (π : C ⟶ Spec (.of A))
    (hproper : IsProper π) (hflat : Flat π)
    (A₀ : Subalgebra R A) (hA₀ : A₀.FG)
    (C₀ : Scheme.{u}) (π₀ : C₀ ⟶ Spec (.of A₀))
    (hlfp₀ : LocallyOfFinitePresentation π₀)
    (hqc₀ : QuasiCompact π₀) (hqs₀ : QuasiSeparated π₀)
    (φ₀ : Spec (.of A) ⟶ Spec (.of A₀))
    (hφcanonical₀ : φ₀ = Spec.map (CommRingCat.ofHom A₀.val.toRingHom))
    (e₀ : pullback π₀ φ₀ ≅ C)
    (hebase₀ : e₀.hom ≫ π = pullback.snd π₀ φ₀) :
    ∃ A₁ : Subalgebra R A,
      ∃ hA₁ : A₁.FG,
        ∃ hA₀₁ : A₀ ≤ A₁,
          IsProper (pullback.snd π₀
            (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hA₀₁).toRingHom))) ∧
          Flat (pullback.snd π₀
            (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hA₀₁).toRingHom))) := by
  classical
  haveI : QuasiCompact π₀ := hqc₀
  haveI : QuasiSeparated π₀ := hqs₀
  haveI : LocallyOfFinitePresentation π₀ := hlfp₀
  have hCpt : CompactSpace C₀ := QuasiCompact.compactSpace_of_compactSpace π₀
  have hQS : QuasiSeparatedSpace C₀ := quasiSeparatedSpace_of_quasiSeparated π₀
  haveI : MorphismProperty.RespectsIso (@IsProper) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  haveI : MorphismProperty.RespectsIso (@Flat) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  let J := {B : Subalgebra R A // B.FG}
  let : Nonempty J := ⟨⟨A₀, hA₀⟩⟩
  let : IsDirectedOrder J := ⟨fun B C =>
    ⟨⟨B.1 ⊔ C.1, B.2.sup C.2⟩, show B.1 ≤ B.1 ⊔ C.1 from le_sup_left,
      show C.1 ≤ B.1 ⊔ C.1 from le_sup_right⟩⟩
  let D : Jᵒᵖ ⥤ Scheme.{u} :=
    { obj := fun B => Spec (.of B.unop.1)
      map := fun f => Spec.map (CommRingCat.ofHom
        (Subalgebra.inclusion (show _ ≤ _ from leOfHom f.unop)).toRingHom)
      map_id := fun B => (congrArg Spec.map (by ext x; rfl)).trans (Spec.map_id _)
      map_comp := fun f g => (congrArg Spec.map (by ext x; rfl)).trans (Spec.map_comp _ _) }
  let c : Cone D :=
    { pt := Spec (.of A)
      π :=
        { app := fun B => Spec.map (CommRingCat.ofHom B.unop.1.val.toRingHom)
          naturality := fun B C f => by
            dsimp [D]
            rw [Category.id_comp, ← Spec.map_comp]
            rfl } }
  obtain ⟨hc⟩ : Nonempty (IsLimit c) := spec_isLimit_fg_subalgebras R A
  let : ∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f) := fun f =>
    inferInstanceAs (IsAffineHom (Spec.map _))
  let (i : Jᵒᵖ) : CompactSpace (D.obj i) := inferInstanceAs (CompactSpace (Spec _))
  let (i : Jᵒᵖ) : QuasiSeparatedSpace (D.obj i) :=
    inferInstanceAs (QuasiSeparatedSpace (Spec _))
  let i₀ : Jᵒᵖ := op ⟨A₀, hA₀⟩
  have hleg : c.π.app i₀ = φ₀ := hφcanonical₀.symm
  -- Properness and flatness of the given base change over `Spec A`.
  have hlim : ∀ (P : MorphismProperty Scheme.{u}) [P.RespectsIso],
      P π → P (pullback.snd π₀ φ₀) := by
    intro P _ hP
    rw [← hebase₀]
    exact (P.cancel_left_of_respectsIso e₀.hom π).mpr hP
  -- The slice morphism of `π₀` into the terminal object over the stage.
  let X₀ : Over (D.obj i₀) := Over.mk π₀
  let Y₀ : Over (D.obj i₀) := Over.mk (𝟙 (D.obj i₀))
  let F : X₀ ⟶ Y₀ := Over.homMk π₀ (Category.comp_id π₀)
  haveI : LocallyOfFiniteType F.left := inferInstanceAs (LocallyOfFiniteType π₀)
  haveI : LocallyOfFinitePresentation F.left :=
    inferInstanceAs (LocallyOfFinitePresentation π₀)
  haveI : CompactSpace X₀.left := hCpt
  haveI : QuasiSeparatedSpace X₀.left := hQS
  haveI : CompactSpace Y₀.left := inferInstanceAs (CompactSpace (D.obj i₀))
  haveI : QuasiSeparatedSpace Y₀.left := inferInstanceAs (QuasiSeparatedSpace (D.obj i₀))
  -- A base-change-stable property of the `Over.pullback` of `F` is the same property of
  -- the ordinary pullback of `π₀`.
  have hiff : ∀ (P : MorphismProperty Scheme.{u}) [P.RespectsIso]
      {S : Scheme.{u}} (g : S ⟶ D.obj i₀),
      P ((Over.pullback g).map F).left ↔ P (pullback.snd π₀ g) := by
    intro P _ S g
    haveI : IsIso (pullback.snd (𝟙 (D.obj i₀)) g) := by
      refine ⟨(pullback.lift g (𝟙 S) (by simp) : S ⟶ pullback (𝟙 (D.obj i₀)) g), ?_, ?_⟩
      · refine pullback.hom_ext ?_ ?_
        · rw [Category.assoc, pullback.lift_fst]
          exact pullback.condition.symm.trans (Category.comp_id _)
        · rw [Category.assoc, pullback.lift_snd, Category.comp_id, Category.id_comp]
      · exact pullback.lift_snd _ _ _
    have hw : ((Over.pullback g).map F).left ≫ pullback.snd (𝟙 (D.obj i₀)) g =
        pullback.snd π₀ g := Over.w ((Over.pullback g).map F)
    rw [← P.cancel_right_of_respectsIso ((Over.pullback g).map F).left
      (pullback.snd (𝟙 (D.obj i₀)) g), hw]
  haveI : IsProper ((Over.pullback (c.π.app i₀)).map F).left :=
    (hiff (@IsProper) _).mpr (hleg ▸ hlim (@IsProper) hproper)
  haveI : Flat ((Over.pullback (c.π.app i₀)).map F).left :=
    (hiff (@Flat) _).mpr (hleg ▸ hlim (@Flat) hflat)
  obtain ⟨j₁, e₁, hp₁⟩ := Stacks.AlgebraicGeometry.exists_isProper_baseChange_of_isLimit D c i₀ hc X₀ Y₀ F
  obtain ⟨j₂, e₂, hf₂⟩ := Stacks.AlgebraicGeometry.exists_flat_baseChange_of_limitBaseChange D c i₀ X₀ Y₀ F hc
  -- Both properties persist under passage to a later stage.
  have htrans : ∀ (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange]
      {j k : Jᵒᵖ} (e : j ⟶ i₀) (g : k ⟶ j),
      P ((Over.pullback (D.map e)).map F).left →
      P ((Over.pullback (D.map (g ≫ e))).map F).left := by
    intro P _ j k e g hp
    have : P.RespectsIso := MorphismProperty.IsStableUnderBaseChange.respectsIso
    rw [D.map_comp]
    refine (MorphismProperty.arrow_mk_iso_iff P (Arrow.isoMk
      ((Over.forget _).mapIso ((Over.pullbackComp (D.map g) (D.map e)).app X₀))
      ((Over.forget _).mapIso ((Over.pullbackComp (D.map g) (D.map e)).app Y₀))
      (congrArg (fun z ↦ z.left)
        ((Over.pullbackComp (D.map g) (D.map e)).hom.naturality F)).symm)).2 ?_
    exact MorphismProperty.overPullbackMap (P := P) (D.map g) _ hp
  obtain ⟨k, g, h, hcomm⟩ := IsCofiltered.cospan e₁ e₂
  have hp : IsProper ((Over.pullback (D.map (g ≫ e₁))).map F).left := htrans _ e₁ g hp₁
  have hf : Flat ((Over.pullback (D.map (h ≫ e₂))).map F).left := htrans _ e₂ h hf₂
  rw [← hcomm] at hf
  refine ⟨k.unop.1, k.unop.2, leOfHom (g ≫ e₁).unop, ?_, ?_⟩
  · exact (hiff (@IsProper) _).mp hp
  · exact (hiff (@Flat) _).mp hf

end HodgeAtoms.Stack
