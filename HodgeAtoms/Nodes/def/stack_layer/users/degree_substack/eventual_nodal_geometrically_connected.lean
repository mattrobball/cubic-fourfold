module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import StacksFrontier.AlgebraicGeometry.F6Rank136.AtWorstNodalDescentAlongLimit
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.RelativeDimensionOne.LimitStages
import StacksFrontier.AlgebraicGeometry.Curves.NodalLocality
import HodgeAtoms.Nodes.«def».stack_layer.users.degree_substack.spec_isLimit_fg_subalgebras
import HodgeAtoms.Nodes.«def».stack_layer.users.degree_substack.degree_substack_curve_family_proper_flat_bridge

/-! # Eventual Stacks nodalness and geometric connectedness over FG subalgebras -/

public section

open CategoryTheory AlgebraicGeometry Opposite Limits

namespace HodgeAtoms.Stack

universe u

/-- If the base change of a locally finitely presented, quasi-compact, quasi-separated
`π₀` to `Spec A` along the canonical map is geometrically connected and Stacks nodal
of relative dimension one, both hold over every FG subalgebra containing some stage
`A₁ ≥ A₀`. -/
@[blueprint "def.stack_layer.users.degree_substack.eventual_nodal_geometrically_connected"]
theorem eventual_nodal_geometrically_connected
    (R : Type u) [CommRing R] (A : Type u) [CommRing A] [Algebra R A]
    (A₀ : Subalgebra R A) (hA₀ : A₀.FG)
    (C₀ : Scheme.{u}) (π₀ : C₀ ⟶ Spec (.of A₀))
    (hlfp : LocallyOfFinitePresentation π₀)
    (hqc : QuasiCompact π₀) (hqs : QuasiSeparated π₀)
    (hconn : GeometricallyConnected (pullback.snd π₀
      (Spec.map (CommRingCat.ofHom A₀.val.toRingHom))))
    (hnodal : Stacks.AlgebraicGeometry.IsAtWorstNodalOfRelativeDimensionOne (pullback.snd π₀
      (Spec.map (CommRingCat.ofHom A₀.val.toRingHom)))) :
    ∃ A₁ : Subalgebra R A,
      ∃ hA₁ : A₁.FG,
        ∃ hA₀₁ : A₀ ≤ A₁,
          ∀ (B : Subalgebra R A) (hB : B.FG) (h₁B : A₁ ≤ B),
            GeometricallyConnected (pullback.snd π₀
              (Spec.map (CommRingCat.ofHom
                (Subalgebra.inclusion (hA₀₁.trans h₁B)).toRingHom))) ∧
            Stacks.AlgebraicGeometry.IsAtWorstNodalOfRelativeDimensionOne (pullback.snd π₀
              (Spec.map (CommRingCat.ofHom
                (Subalgebra.inclusion (hA₀₁.trans h₁B)).toRingHom))) := by
  classical
  haveI : QuasiCompact π₀ := hqc
  haveI : QuasiSeparated π₀ := hqs
  haveI : LocallyOfFinitePresentation π₀ := hlfp
  have hCpt : CompactSpace C₀ := QuasiCompact.compactSpace_of_compactSpace π₀
  have hQS : QuasiSeparatedSpace C₀ := quasiSeparatedSpace_of_quasiSeparated π₀
  haveI : MorphismProperty.RespectsIso (@GeometricallyConnected.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  haveI : MorphismProperty.RespectsIso
      (@Stacks.AlgebraicGeometry.IsAtWorstNodalOfRelativeDimensionOne.{u}) :=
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
  -- Over pullback of `F` is the ordinary pullback of `π₀`.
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
  have hfin : Stacks.AlgebraicGeometry.FinitePresentation F.left := ⟨hlfp, hqc, hqs⟩
  haveI : IsAffine Y₀.left := inferInstanceAs (IsAffine (Spec (.of A₀)))
  obtain ⟨j₁, g₁, hconnStage⟩ :=
    Stacks.AlgebraicGeometry.LimitStages.exists_geometricallyConnected_stage D c hc i₀ F hfin
      ((hiff (@GeometricallyConnected) _).mpr hconn)
  obtain ⟨j₂, g₂, hnodalStage⟩ :=
    Stacks.AlgebraicGeometry.exists_isAtWorstNodalOfRelativeDimensionOne_baseChange_of_limitBaseChange
      D c i₀ X₀ Y₀ F (inferInstanceAs (LocallyOfFinitePresentation π₀)) hc
      ((hiff (@Stacks.AlgebraicGeometry.IsAtWorstNodalOfRelativeDimensionOne) _).mpr hnodal)
  -- A base-change-stable property persists to later stages.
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
  obtain ⟨k, ga, gb, hcomm⟩ := IsCofiltered.cospan g₁ g₂
  have hnodal_k : Stacks.AlgebraicGeometry.IsAtWorstNodalOfRelativeDimensionOne
      ((Over.pullback (D.map (ga ≫ g₁))).map F).left := by
    have h := htrans _ g₂ gb hnodalStage
    rwa [← hcomm] at h
  refine ⟨k.unop.1, k.unop.2, leOfHom (ga ≫ g₁).unop, ?_⟩
  intro B hB h₁B
  let gB : (Opposite.op ⟨B, hB⟩ : Jᵒᵖ) ⟶ k := (homOfLE h₁B).op
  have hconnB := hconnStage (Opposite.op ⟨B, hB⟩) (gB ≫ ga)
  rw [Category.assoc] at hconnB
  have hnodalB := htrans _ (ga ≫ g₁) gB hnodal_k
  exact ⟨(hiff (@GeometricallyConnected) _).mp hconnB,
    (hiff (@Stacks.AlgebraicGeometry.IsAtWorstNodalOfRelativeDimensionOne) _).mp hnodalB⟩

end HodgeAtoms.Stack
