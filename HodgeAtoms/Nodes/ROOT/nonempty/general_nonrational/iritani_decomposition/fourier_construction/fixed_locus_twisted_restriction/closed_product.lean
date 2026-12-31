module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.closed_nested
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_image
import HodgeAtoms.Nodes.change.dm_stack_toSpec_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.base_change_transfer
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.cartier_finite_chart_projection.chart_lift
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
import HodgeAtoms.Nodes.Concepts.stack_flat_pullback_fundamental_class_from_class

public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms

/-- Exterior products of closed fundamental classes over a field.
The first substack is pure of dimension a. Neither need be reduced. -/
theorem bigJFixed_closed_product {K : Type} [Field K]
    {X Y P : StackOver (Spec (CommRingCat.of K))}
    (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y)
    (hP : IsSeparatedDMFiniteType P)
    (x : StackOver.Hom P X) (y : StackOver.Hom P Y)
    (prod : IsTwoCartesian x.left y.left X.toBase Y.toBase)
    (C : ClosedSubstack X.X) (D : ClosedSubstack Y.X) (V : ClosedSubstack P.X)
    (h : ∀ T z, V.objects.prop T z ↔
      C.objects.prop T ((x.left.app T).toFunctor.obj z) ∧
      D.objects.prop T ((y.left.app T).toFunctor.obj z))
    (a b : ℤ) (d : ℕ) (ha : a = (d : ℤ))
    (hd : IsPureRelativeDimensionDMStacks (C.toStackOver X).toBase d) :
    (bigJFixed_chow_product hX hY hP x y prod a b).exists.choose
      (closedSubstackFundamentalChowClass X hX C a)
      (closedSubstackFundamentalChowClass Y hY D b) =
    closedSubstackFundamentalChowClass P hP V (a+b) := by
  let I := C.toStackOver X
  let i := C.inclusionOver X
  let U := C.inverseImage x.left
  let R := U.toStackOver P
  let r := U.inclusionOver P
  let f : StackOver.Hom R Y := show R.toOver ⟶ Y.toOver from r ≫ y
  have hI := isSeparatedDMFiniteType_closedSubstack X hX C
  have hR := isSeparatedDMFiniteType_closedSubstack P hP U
  have hi := closedSubstack_inclusionOver_isProper hX C hI
  have hr := closedSubstack_inclusionOver_isProper hP U hR
  obtain ⟨m,⟨s⟩⟩ := cartier_inverseImage_isTwoCartesian x C
  have sq : IsTwoCartesian m.left r.left i.left x.left :=
    ⟨s.square,s.apex_eq,s.fst_heq,s.snd_heq⟩
  have outer : IsTwoCartesian f.left m.left Y.toBase I.toBase :=
    isTwoCartesian_paste_left (isTwoCartesian_swap prod) (isTwoCartesian_swap sq) rfl (Over.w i).symm
  obtain ⟨hf,df⟩ := isFlat_and_pure_of_isTwoCartesian_left (isTwoCartesian_swap outer)
    (dmStack_toSpec_flat I hI.1) hd
  have mem (T) (z : P.X.toSchPseudofunctor.obj T) : V.objects.prop T z ↔
      ∃ hz : U.objects.prop T z, (D.inverseImage f.left).objects.prop T ⟨z,hz⟩ := by
    rw [h T z]
    constructor
    · rintro ⟨u,v⟩
      exact ⟨(C.mem_inverseImage_iff x.left T z).mpr u,(D.mem_inverseImage_iff f.left T _).mpr v⟩
    · rintro ⟨u,v⟩
      exact ⟨(C.mem_inverseImage_iff x.left T z).mp u,(D.mem_inverseImage_iff f.left T _).mp v⟩
  have shift {l n : ℤ} (e : l = n) :
      rationalChowReindex e (closedSubstackFundamentalChowClass R hR (D.inverseImage f.left) l) =
        closedSubstackFundamentalChowClass R hR (D.inverseImage f.left) n := by
    subst n
    rfl
  rw [← bigJFixed_closed_push hX C hI hi a,
    bigJFixed_product_image hX hY hP x y prod hI i hi hR r hr m sq a b d (by omega) hf df,
    LinearMap.comp_apply, LinearMap.comp_apply,
    rationalChowFlatPullback_closedSubstackFundamentalChowClass, shift]
  exact bigJFixed_closed_nested hP U hR hr _ V mem _

end HodgeAtoms
