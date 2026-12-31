module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit_square
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas.is_algebraic_stack
import HodgeAtoms.Nodes.«def».stack_layer.torsor_classifying_comparison
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.quotient_stack_by_group_scheme.finite_type_atlas.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_surjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.composition_representable_etale_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import TauCeti.AlgebraicGeometry.Stack.Yoneda

/-! # The quotient of a Deligne--Mumford stack by a smooth affine group scheme is algebraic

The unit map `X ⟶ [X/G]` is a base change of the map `S ⟶ BG` given by the trivial torsor, which
is a smooth atlas of `BG`. An étale atlas of `X` followed by the unit map is a smooth atlas. -/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Limits
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

set_option backward.isDefEq.respectTransparency false

universe u

namespace HodgeAtoms.Stack

variable {S : Scheme.{u}} (G : Grp (Over S))
  [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]

/-- The map `S ⟶ BG` that sends every point of `S` to the trivial torsor is representable by
algebraic spaces, smooth and surjective when `G` is smooth, affine and quasi-compact over `S`. -/
theorem trivialTorsorMap_isRepresentableWith [Smooth G.X.hom] [QuasiCompact G.X.hom]
    (t : StackInGroupoids.Hom (schemeStack S) (quotientStackOver G.X (Over.mk (𝟙 S))).X)
    (ht : ∀ (T : Scheme.{u}) (x : T ⟶ S),
      ∃ e : (sliceExtensionTotalComparison (quotientSlice G.X (Over.mk (𝟙 S)))).obj
            ⟨T, (t.app ⟨op T⟩).toFunctor.obj ⟨⟨x⟩⟩⟩ ≅ (trivialTorsorFunctor G).obj (Over.mk x),
        ∃ h, (totalProj (quotientSlice G.X (Over.mk (𝟙 S)))).map e.hom = eqToHom h) :
    IsRepresentableWith (HoldsViaSome @Smooth) t ∧
      IsRepresentableWith (HoldsViaSome @Surjective) t := by
  let c : StackInGroupoids.Hom (schemeStack S) (quotientStackOver G.X (Over.mk (𝟙 S))).X :=
    quotientAtlasMap G.X (Over.mk (𝟙 S))
  obtain ⟨P, s, hs, -, hc⟩ := quotientAtlasMap_point G.X (Over.mk (𝟙 S)) (𝟙 S)
  obtain ⟨i⟩ := torsor_classifyingMap_total_iso G P c ⟨eqToIso hc⟩ t ht
  have := (quotientStackOver G.X (Over.mk (𝟙 S))).X.isGroupoid S
  have m := (i.hom.as.app ⟨op S⟩).toNatTrans.app ⟨⟨s.left⟩⟩
  have h₁ : s.left ≫ P.π.left = 𝟙 S := congrArg CommaMorphism.left hs
  have h₂ : s.left ≫ P.E.hom = 𝟙 S := (Over.w s).trans (Category.id_comp _)
  have key : ∀ (a b : S ⟶ S), a = 𝟙 S → b = 𝟙 S →
      ((c.app ⟨op S⟩).toFunctor.obj ⟨⟨a⟩⟩ ⟶ (t.app ⟨op S⟩).toFunctor.obj ⟨⟨b⟩⟩) →
      Nonempty ((c.app ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩ ≅ (t.app ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩) := by
    rintro _ _ rfl rfl f
    have : IsIso f := IsGroupoid.all_isIso f
    exact ⟨asIso f⟩
  obtain ⟨j⟩ := key _ _ h₁ h₂ m
  let e := (StackInGroupoids.yonedaEquiv S
    (quotientStackOver G.X (Over.mk (𝟙 S))).X).functor.preimageIso j
  obtain ⟨hsm, hsu⟩ := quotientAtlasMap_isRepresentable G.X (Over.mk (𝟙 S))
  exact ⟨isRepresentableWith_of_iso e hsm, isRepresentableWith_of_iso e hsu⟩

/-- The quotient of a Deligne--Mumford stack over `S` by an action of a smooth affine group scheme
over `S` is an algebraic stack. -/
@[blueprint "stack_action_quotient_algebraic"]
theorem stackActionQuotient_isAlgebraicStack [Smooth G.X.hom] [QuasiCompact G.X.hom]
    (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (hX : IsDeligneMumford (StackOver.ofSlice X.val X.property.1 X.property.2).X) :
    IsAlgebraicStack (stackActionQuotient G X A).X := by
  obtain ⟨k, t, sq, ht⟩ := stackActionQuotient_unit_isTwoCartesian G X A
  obtain ⟨hts, htu⟩ := trivialTorsorMap_isRepresentableWith G t ht
  have hks := isRepresentableWith_fst_of_isTwoCartesian sq hts
  have hku := isRepresentableWith_fst_of_isTwoCartesian sq htu
  obtain ⟨U, pU, hpU, hpUs⟩ := hX.exists_etale_atlas
  exact SmoothAtlas.isAlgebraicStack _ ⟨U, pU.vcomp k,
    compositionRepresentableEtaleSmooth pU k hpU hks,
    compositionRepresentableSurjective pU k hpU hpUs hku⟩

end HodgeAtoms.Stack
