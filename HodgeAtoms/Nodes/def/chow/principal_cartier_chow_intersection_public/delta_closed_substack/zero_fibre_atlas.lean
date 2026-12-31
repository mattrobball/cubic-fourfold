module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.AlgebraicGeometry.AffineSpace
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.cartier_finite_chart_projection.chart_lift
public import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.delta_closed_substack.closed_atlas
import HodgeAtoms.Nodes.Concepts.scheme_pullback_is_two_cartesian
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.cartier_finite_chart_projection.two_cartesian_cancel_full
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.lift_comp_inclusion
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff

/-! # Atlases of the zero fibre of a closed substack -/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Let `C` be the zero fibre of a map `t` from `D` to the affine line, let `W` be a closed substack
of `D` with an étale atlas `A`, and let `τ` be the function on `A` given by `t`. Then the zero scheme
of `τ` is an étale atlas of the inverse image of `W` in `C`, and it contains every point of `A` which
lies over a point of `C`. -/
theorem exists_zeroFibre_atlas {S A I : Scheme.{u}} (D : StackOver S) (C W : ClosedSubstack D.X)
    (t : StackInGroupoids.Hom D.X (schemeStack 𝔸(PUnit.{u + 1}; S)))
    (z : StackInGroupoids.Hom C.toStack (schemeStack S))
    (hz : IsTwoCartesian z (C.inclusionOver D).left (HodgeAtoms.schemeStackMap (AffineSpace.homOfVector (𝟙 S) fun _ => 0)) t)
    (p : StackInGroupoids.Hom (schemeStack A) W.toStack)
    (het : IsRepresentableWith (HoldsViaSome @Etale) p)
    (hsurj : IsRepresentableWith (HoldsViaSome @Surjective) p)
    (τ : A ⟶ 𝔸(PUnit.{u + 1}; S))
    (hτ : (p.vcomp (W.inclusionOver D).left).vcomp t = HodgeAtoms.schemeStackMap τ)
    (i₀ : I ⟶ A) (v : I ⟶ S) (hpb : IsPullback i₀ v τ (AffineSpace.homOfVector (𝟙 S) fun _ => 0)) :
    ∃ q : StackInGroupoids.Hom (schemeStack I) (W.inverseImage (C.inclusionOver D).left).toStack,
      IsRepresentableWith (HoldsViaSome @Etale) q ∧
      IsRepresentableWith (HoldsViaSome @Surjective) q ∧
      (q.vcomp ((W.inverseImage (C.inclusionOver D).left).inclusionOver (C.toStackOver D)).left).vcomp
          (C.inclusionOver D).left =
        (HodgeAtoms.schemeStackMap i₀).vcomp (p.vcomp (W.inclusionOver D).left) ∧
      ∀ a : A, StackPoints.ofScheme (p.vcomp (W.inclusionOver D).left) a ∈
        Set.range (ClosedSubstack.pointsMap C) → a ∈ Set.range i₀.base := by
  classical
  haveI : C.objects.IsClosedUnderMapObj := C.isClosedUnderMapObj
  let inC := (C.inclusionOver D).left
  let inW := (W.inclusionOver D).left
  let Vi : ClosedSubstack C.toStack := W.inverseImage inC
  haveI : Vi.objects.IsClosedUnderMapObj := Vi.isClosedUnderMapObj
  have ho : IsTwoCartesian (HodgeAtoms.schemeStackMap v) (HodgeAtoms.schemeStackMap i₀)
      (HodgeAtoms.schemeStackMap (AffineSpace.homOfVector (𝟙 S) fun _ => 0)) ((p.vcomp inW).vcomp t) := by
    rw [hτ]
    exact schemePullbackIsTwoCartesian hpb.flip
  obtain ⟨qC, hqC, -, hqCcart⟩ := cartierFibreLift C (AffineSpace.homOfVector (𝟙 S) fun _ => 0) (𝔸(PUnit.{u + 1}; S) ↘ S)
    (by simp [AffineSpace.homOfVector_over]) z t (p.vcomp inW) i₀ v hz ho
  obtain ⟨rV, ⟨sq⟩⟩ := cartier_inverseImage_isTwoCartesian (C.inclusionOver D) W
  have hm : ∀ (b : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (y : (schemeStack I).toSchPseudofunctor.obj b),
      Vi.objects.prop b ((qC.app b).toFunctor.obj y) := by
    intro b y
    refine (ClosedSubstack.mem_inverseImage_iff W inC b ((qC.app b).toFunctor.obj y)).mpr ?_
    have h₁ : (inC.app b).toFunctor.obj ((qC.app b).toFunctor.obj y) =
        (inW.app b).toFunctor.obj ((p.app b).toFunctor.obj
          (((HodgeAtoms.schemeStackMap i₀).app b).toFunctor.obj y)) :=
      congrArg (fun F => (F.app b).toFunctor.obj y) hqC
    rw [h₁]
    exact ((p.app b).toFunctor.obj
      (((HodgeAtoms.schemeStackMap i₀).app b).toFunctor.obj y)).property
  let q := Vi.lift qC hm
  have hq : q.vcomp (Vi.inclusionOver (C.toStackOver D)).left = qC :=
    ClosedSubstack.lift_comp_inclusion Vi qC hm
  have hcart : IsTwoCartesian q (HodgeAtoms.schemeStackMap i₀) rV.left p := by
    refine isTwoCartesian_cancel_full (c := inC) (v := inW)
      (j := (Vi.inclusionOver (C.toStackOver D)).left) ?_ ?_ sq.comm.symm ?_
    · exact fun b => ⟨(ObjectProperty.fullyFaithfulι (Vi.objects.prop b)).full,
        (ObjectProperty.fullyFaithfulι (Vi.objects.prop b)).faithful⟩
    · exact fun b => ⟨(ObjectProperty.fullyFaithfulι (W.objects.prop b)).full,
        (ObjectProperty.fullyFaithfulι (W.objects.prop b)).faithful⟩
    · rw [hq]
      exact hqCcart
  refine ⟨q, isRepresentableWith_fst_of_isTwoCartesian hcart het,
    isRepresentableWith_fst_of_isTwoCartesian hcart hsurj, ?_,
    fun a ha => mem_range_of_points C qC i₀ (p.vcomp inW) hqCcart a ha⟩
  exact (congrArg (fun F : StackInGroupoids.Hom (schemeStack I) C.toStack => F.vcomp inC) hq).trans
    hqC

end HodgeAtoms.Stack
