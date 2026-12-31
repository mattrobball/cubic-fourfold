module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_atlas_map
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.marked_unit
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.induction.torsor_dm
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit_square
import HodgeAtoms.Nodes.«def».stack_layer.torsor_classifying_comparison
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.quotient_stack_by_group_scheme.finite_type_atlas.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.two_yoneda_schemeStack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso

/-!
# The atlas of the quotient by a smooth affine group is smooth
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false in
local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2

set_option backward.isDefEq.respectTransparency false in
/-- The atlas of a quotient is the base change of a map isomorphic to the atlas of the classifying
stack. -/
private theorem exists_atlas_unit_square {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Smooth G.X.hom] [QuasiCompact G.X.hom]
    (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val) :
    ∃ t : StackInGroupoids.Hom (schemeStack S) (quotientStackOver G.X (Over.mk (𝟙 S))).X,
      IsTwoCartesian (stackActionQuotientAtlasMap G X A).left (OnBase X).toBase
        (stackActionQuotientForget G X A).left t ∧
      Nonempty (@Iso ((schemeStack S).toSchPseudofunctor ⟶
          (quotientStackOver G.X (Over.mk (𝟙 S))).X.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory (quotientAtlasMap G.X (Over.mk (𝟙 S))) t) := by
  obtain ⟨Φ, hΦ, θ, -, full, ess⟩ := markedUnit_cartesian G X A
  obtain ⟨k, t, sq, ht, eK, -⟩ := stackActionQuotient_unit_naturalSquare G X A Φ hΦ full ess
  obtain ⟨σ⟩ := stackActionQuotientAtlasMap_iso_of_total G X A k Φ θ eK
  refine ⟨t, isTwoCartesian_of_iso_top_bot σ (Iso.refl _) sq, ?_⟩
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
      Nonempty ((a.app ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩ ≅
        (t.app ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩) := by
    rintro _ _ rfl rfl f
    have : IsIso f := IsGroupoid.all_isIso f
    exact ⟨asIso f⟩
  obtain ⟨j⟩ := compare _ _ h₁ h₂ m
  exact ⟨strongTrans_iso_of_schemeStack_id a t j⟩

/-- Let `G` be a smooth affine group scheme over `S` acting on a stack `X`. The atlas `X ⟶ [X/G]` is
representable and smooth. -/
theorem stackActionQuotientAtlasMap_isRepresentableWith_smooth {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Smooth G.X.hom] [QuasiCompact G.X.hom]
    (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val) :
    IsRepresentableWith (HoldsViaSome @Smooth) (stackActionQuotientAtlasMap G X A).left := by
  obtain ⟨t, sq, ⟨i⟩⟩ := exists_atlas_unit_square G X A
  exact isRepresentableWith_fst_of_isTwoCartesian sq
    (isRepresentableWith_of_iso i (quotientAtlasMap_isRepresentable G.X (Over.mk (𝟙 S))).1)

end HodgeAtoms.Stack
