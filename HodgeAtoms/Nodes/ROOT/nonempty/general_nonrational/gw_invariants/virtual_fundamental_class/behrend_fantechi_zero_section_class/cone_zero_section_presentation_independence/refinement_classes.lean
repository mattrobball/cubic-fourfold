module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_presentation_refinement_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.closed_substack_fundamental_chow_class
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.«def».chow.stack_points
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff
import HodgeAtoms.Nodes.«def».stack_layer.object_property_inverse_image.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
import HodgeAtoms.Nodes.«def».stack_layer.representable_with
import TauCeti.AlgebraicGeometry.Morphisms.PureRelativeDimension
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Bicategory Pseudofunctor Opposite
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

/-- Reindexing the fundamental class of a closed substack along an equality of
degrees gives the fundamental class in the other degree. -/
theorem closedSubstackFundamentalChowClass_reindex {K : Type u} [Field K]
    {X : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (Z : ClosedSubstack X.X) {d e : ℤ} (h : d = e) :
    rationalChowReindex h (closedSubstackFundamentalChowClass X hX Z d) =
      closedSubstackFundamentalChowClass X hX Z e := by
  subst h
  rfl

/-- The two inverse images of the chart cones in the refinement data agree,
since both equal the closed substack carried by the data. -/
theorem ConePresentationRefinementData.inverseImage_eq
    {Y V V' W : StackInGroupoids.{u}} {hY : IsDeligneMumford Y}
    {pW : StackInGroupoids.Hom W V} {qW : StackInGroupoids.Hom W V'}
    {p : StackInGroupoids.Hom V Y} {q : StackInGroupoids.Hom V' Y}
    {zeroP : StackInGroupoids.Hom Y V} {zeroQ : StackInGroupoids.Hom Y V'}
    {CG : ClosedSubstack V} {CH : ClosedSubstack V'}
    (R : ConePresentationRefinementData hY pW qW p q zeroP zeroQ CG CH) :
    CG.inverseImage pW = CH.inverseImage qW := by
  apply ClosedSubstack.ext
  have hprop : (CG.inverseImage pW).objects.prop =
      (CH.inverseImage qW).objects.prop := by
    funext T x
    rw [ClosedSubstack.mem_inverseImage_iff, ClosedSubstack.mem_inverseImage_iff,
      ← inverseImage_prop_iff, ← inverseImage_prop_iff, ← R.hCleft, ← R.hCright]
  exact congrArg Pseudofunctor.ObjectProperty.mk hprop

/-- A morphism of stacks with a section, whose target has a point, has at most
one pure relative dimension: base change to the point, where the section makes
the atlas nonempty, and a scheme morphism with nonempty source has at most one
pure relative dimension. -/
theorem isPureRelativeDimensionDMStacks_eq_of_section
    {X Y : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X Y} {n m : ℕ}
    (hn : IsPureRelativeDimensionDMStacks f n) (hm : IsPureRelativeDimensionDMStacks f m)
    (hne : Nonempty (StackPoints Y))
    (s : StackInGroupoids.Hom Y X)
    (hs : (show Y.toSchPseudofunctor ⟶ Y.toSchPseudofunctor from s.vcomp f) ≅
      Pseudofunctor.StrongTrans.id Y.toSchPseudofunctor) : n = m := by
  classical
  obtain ⟨y0⟩ := hne
  obtain ⟨⟨S, hS, x0⟩, -⟩ := Quot.exists_rep y0
  obtain ⟨K, hK, ⟨eS⟩⟩ := hS
  letI := hK.toField
  let t := pointTrans Y.toSchPseudofunctor S x0
  obtain ⟨⟨U, p, hpE, hpS⟩, hall⟩ := hn S t
  have hnpure := hall U p hpE hpS
  have hmpure := (hm S t).2 U p hpE hpS
  have hU : Nonempty U := by
    have e1 : ((s.vcomp f).app (.mk (op S))).toFunctor.obj x0 =
        (f.app (.mk (op S))).toFunctor.obj ((s.app (.mk (op S))).toFunctor.obj x0) := rfl
    have e2iso : (t.app (.mk (op S))).toFunctor.obj ⟨⟨𝟙 S⟩⟩ ≅ x0 :=
      (Cat.Hom.toNatIso (Y.toSchPseudofunctor.mapId (.mk (op S)))).app x0
    have hiso : (f.app (.mk (op S))).toFunctor.obj
          ((s.app (.mk (op S))).toFunctor.obj x0) ≅
        (t.app (.mk (op S))).toFunctor.obj ⟨⟨𝟙 S⟩⟩ :=
      eqToIso e1.symm ≪≫
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp hs (.mk (op S)))).app x0 ≪≫
        eqToIso (rfl : ((Pseudofunctor.StrongTrans.id
          Y.toSchPseudofunctor).app (.mk (op S))).toFunctor.obj x0 = x0) ≪≫
        e2iso.symm
    let z0 : (TauCeti.Stack.twoFiberProduct.{u + 1, u} f t).obj (.mk (op S)) :=
      ⟨(s.app (.mk (op S))).toFunctor.obj x0, ⟨⟨𝟙 S⟩⟩, hiso⟩
    let pt : (schemeStack S).toSchPseudofunctor.StrongTrans
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} f t) :=
      pointTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} f t) S z0
    obtain ⟨R, hR⟩ := hpS.2.2 S pt
    obtain ⟨π, hπ⟩ := hR
    haveI := hπ
    obtain ⟨u1, -⟩ := (yoneda.preimage (π.a ≫ R.toBase)).surjective
      (eS.inv ⟨⊥, Ideal.isPrime_bot⟩)
    exact ⟨yoneda.preimage (π.a ≫ R.toSource) u1⟩
  letI := hU
  letI := hnpure
  letI := hmpure
  exact TauCeti.AlgebraicGeometry.PureRelativeDimension.unique
    (yoneda.preimage (homOfStrongTrans
      (p.vcomp (TauCeti.Stack.twoFiberProduct.snd f t))))

end HodgeAtoms.Stack
