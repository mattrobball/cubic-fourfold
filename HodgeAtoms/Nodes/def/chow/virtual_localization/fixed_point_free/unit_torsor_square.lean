module

public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit_square
public import HodgeAtoms.Nodes.Concepts.torsor_total_space_classifying_square
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.«def».stack_layer.torsor_classifying_comparison
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.quotient_stack_by_group_scheme.finite_type_atlas.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- A map from the base to `BG` that sends every point to the trivial torsor pulls every
torsor classifying map back to its given total space. -/
theorem isTwoCartesian_torsor_of_trivial {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Smooth G.X.hom] [QuasiCompact G.X.hom]
    (t : StackInGroupoids.Hom (schemeStack S) (quotientStackOver G.X (Over.mk (𝟙 S))).X)
    (ht : ∀ (T : Scheme.{u}) (x : T ⟶ S),
      ∃ e : (sliceExtensionTotalComparison (quotientSlice G.X (Over.mk (𝟙 S)))).obj
            ⟨T, (t.app ⟨op T⟩).toFunctor.obj ⟨⟨x⟩⟩⟩ ≅ (trivialTorsorFunctor G).obj (Over.mk x),
        ∃ h, (totalProj (quotientSlice G.X (Over.mk (𝟙 S)))).map e.hom = eqToHom h)
    {B : Over S} (P : QuotientStackObj G.X (Over.mk (𝟙 S)) B)
    (c : StackInGroupoids.Hom (schemeStack B.left) (quotientStackOver G.X (Over.mk (𝟙 S))).X)
    (hc : Nonempty ((c.app ⟨op B.left⟩).toFunctor.obj ⟨⟨𝟙 B.left⟩⟩ ≅
      (show (quotientStackOver G.X (Over.mk (𝟙 S))).X.toSchPseudofunctor.obj ⟨op B.left⟩ from
        SliceExtension.mk B.hom P))) :
    IsTwoCartesian (schemeStackMap P.E.hom) (schemeStackMap P.π.left) t c := by
  -- Evaluate the trivialization of the atlas torsor along its section.
  let a : StackInGroupoids.Hom (schemeStack S) (quotientStackOver G.X (Over.mk (𝟙 S))).X :=
    quotientAtlasMap G.X (Over.mk (𝟙 S))
  obtain ⟨N, s, hs, _, ha⟩ := quotientAtlasMap_point G.X (Over.mk (𝟙 S)) (𝟙 S)
  obtain ⟨i⟩ := torsor_classifyingMap_total_iso G N a ⟨eqToIso ha⟩ t ht
  have := (quotientStackOver G.X (Over.mk (𝟙 S))).X.isGroupoid S
  have m := (i.hom.as.app ⟨op S⟩).toNatTrans.app ⟨⟨s.left⟩⟩
  have h₁ : s.left ≫ N.π.left = 𝟙 S := congrArg CommaMorphism.left hs
  have h₂ : s.left ≫ N.E.hom = 𝟙 S := (Over.w s).trans (Category.id_comp _)
  have compare : ∀ (x y : S ⟶ S), x = 𝟙 S → y = 𝟙 S →
      ((a.app ⟨op S⟩).toFunctor.obj ⟨⟨x⟩⟩ ⟶ (t.app ⟨op S⟩).toFunctor.obj ⟨⟨y⟩⟩) →
      Nonempty ((a.app ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩ ≅ (t.app ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩) := by
    rintro _ _ rfl rfl f
    have : IsIso f := IsGroupoid.all_isIso f
    exact ⟨asIso f⟩
  obtain ⟨j⟩ := compare _ _ h₁ h₂ m
  exact torsor_total_isTwoCartesian G.X P c hc N s hs t ⟨j.symm ≪≫ eqToIso ha⟩

/-- The neutral map in the action quotient square simultaneously pulls every
torsor classifying map back to its given total space. -/
theorem exists_common_unit_torsor_square {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Smooth G.X.hom] [QuasiCompact G.X.hom]
    (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val) :
    ∃ (k : StackInGroupoids.Hom (StackOver.ofSlice X.val X.property.1 X.property.2).X
        (stackActionQuotient G X A).X)
      (t : StackInGroupoids.Hom (schemeStack S) (quotientStackOver G.X (Over.mk (𝟙 S))).X),
      IsTwoCartesian k (StackOver.ofSlice X.val X.property.1 X.property.2).toBase
        (stackActionQuotientForget G X A).left t ∧
      ∀ {B : Over S} (P : QuotientStackObj G.X (Over.mk (𝟙 S)) B)
        (c : StackInGroupoids.Hom (schemeStack B.left) (quotientStackOver G.X (Over.mk (𝟙 S))).X),
        Nonempty ((c.app ⟨op B.left⟩).toFunctor.obj ⟨⟨𝟙 B.left⟩⟩ ≅
          (show (quotientStackOver G.X (Over.mk (𝟙 S))).X.toSchPseudofunctor.obj ⟨op B.left⟩ from
            SliceExtension.mk B.hom P)) →
        IsTwoCartesian (schemeStackMap P.E.hom) (schemeStackMap P.π.left) t c := by
  obtain ⟨k, t, sq, ht⟩ := stackActionQuotient_unit_isTwoCartesian G X A
  exact ⟨k, t, sq, fun P c hc => isTwoCartesian_torsor_of_trivial G t ht P c hc⟩

end HodgeAtoms.Stack
