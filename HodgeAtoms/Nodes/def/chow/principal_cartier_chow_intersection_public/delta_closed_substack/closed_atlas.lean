module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.cartier_finite_chart_projection.chart_lift
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.cartier_finite_chart_projection.two_cartesian_cancel_full
import HodgeAtoms.Nodes.«def».chow.stack_closed_substack_mem_of_reduced_points.field_case
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.lift_comp_inclusion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.closed_substack_cancel_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.closed_substack_inverse_image_scheme_rep
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

/-! # Atlases of a closed substack of a closed substack -/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A map `r` from a scheme to a closed substack `V` is isomorphic to a map `q` whose composite with
the inclusion is a given map isomorphic to the composite of `r` with the inclusion. -/
private theorem exists_strict_lift {B J : Scheme.{u}} {X : StackOver B} (V : ClosedSubstack X.X)
    (r : StackInGroupoids.Hom (schemeStack J) V.toStack)
    (a : StackInGroupoids.Hom (schemeStack J) X.X)
    (cell : @Iso _ Pseudofunctor.StrongTrans.homCategory (r.vcomp (V.inclusionOver X).left) a) :
    ∃ q : StackInGroupoids.Hom (schemeStack J) V.toStack,
      q.vcomp (V.inclusionOver X).left = a ∧
      Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory r q) := by
  have hm : ∀ (b : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : (schemeStack J).toSchPseudofunctor.obj b),
      V.objects.prop b ((a.app b).toFunctor.obj x) := by
    intro b x
    haveI : (V.objects.prop b).IsClosedUnderIsomorphisms :=
      V.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms b
    exact (V.objects.prop b).prop_of_iso
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cell b)).app x)
      ((r.app b).toFunctor.obj x).property
  have hq : (V.lift a hm).vcomp (V.inclusionOver X).left = a :=
    ClosedSubstack.lift_comp_inclusion V a hm
  exact ⟨V.lift a hm, hq, nonempty_iso_of_vcomp_inclusion_iso V ⟨cell ≪≫ eqToIso hq.symm⟩⟩

/-- In a 2-Cartesian square over the inclusion of a closed substack `V`, a point of the scheme `A`
whose image is a point of `V` lies in the image of the scheme `J`. -/
theorem mem_range_of_points {B J A : Scheme.{u}} {X : StackOver B} (V : ClosedSubstack X.X)
    (r : StackInGroupoids.Hom (schemeStack J) V.toStack) (i : J ⟶ A)
    (P : StackInGroupoids.Hom (schemeStack A) X.X)
    (h : IsTwoCartesian r (HodgeAtoms.schemeStackMap i) (V.inclusionOver X).left P)
    (x : A) (hx : StackPoints.ofScheme P x ∈ Set.range (ClosedSubstack.pointsMap V)) :
    x ∈ Set.range i.base := by
  classical
  obtain ⟨cell, hL⟩ := h.exists_lift_isEquivalence
  let S : Scheme.{u} := Spec (A.residueField x)
  let f : S ⟶ A := A.fromSpecResidueField x
  have hS : IsSpecOfField S := ⟨A.residueField x, Field.toIsField _, ⟨Iso.refl _⟩⟩
  let s : S := IsLocalRing.closedPoint (A.residueField x)
  have hs : f.base s = x := A.fromSpecResidueField_apply x s
  let b : LocallyDiscrete Scheme.{u}ᵒᵖ := ⟨op S⟩
  let w₀ : (schemeStack A).toSchPseudofunctor.obj b :=
    show ULift.{u + 1} (Discrete (S ⟶ A)) from ⟨⟨f⟩⟩
  let y : X.X.toSchPseudofunctor.obj b := (P.app b).toFunctor.obj w₀
  have hy : V.objects.prop b y := by
    refine ClosedSubstack.mem_of_isSpecOfField_of_points V hS y s ?_
    have h₁ : StackPoints.ofScheme ((HodgeAtoms.schemeStackMap f).vcomp P) s =
        StackPoints.ofScheme P x :=
      (StackPoints.ofScheme_precomp P f s).trans (congrArg (StackPoints.ofScheme P) hs)
    have h₂ : ((HodgeAtoms.schemeStackMap f).app b).toFunctor.obj
        (show ULift.{u + 1} (Discrete (S ⟶ S)) from ⟨⟨𝟙 S⟩⟩) = w₀ :=
      congrArg (fun m : S ⟶ A => (show ULift.{u + 1} (Discrete (S ⟶ A)) from ⟨⟨m⟩⟩))
        (Category.id_comp f)
    have h₃ : StackPoints.ofObj y s = StackPoints.ofScheme P x :=
      (congrArg (fun z => StackPoints.ofObj ((P.app b).toFunctor.obj z) s) h₂.symm).trans
        ((StackPoints.ofScheme_eq_ofObj ((HodgeAtoms.schemeStackMap f).vcomp P) s).symm.trans h₁)
    rw [h₃]
    exact hx
  let L := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} (V.inclusionOver X).left P r
    (HodgeAtoms.schemeStackMap i) cell
  let c : Limits.CategoricalPullback ((V.inclusionOver X).left.app b).toFunctor
      (P.app b).toFunctor := ⟨⟨y, hy⟩, w₀, Iso.refl y⟩
  haveI : (L.app b).toFunctor.EssSurj := (hL (op S)).essSurj
  let w := (L.app b).toFunctor.objPreimage c
  let e := (L.app b).toFunctor.objObjPreimageIso c
  let m : S ⟶ J := pt (yoneda.obj J) (T := S) w
  have hm : m ≫ i = f := hom_eq (yoneda.obj A) (T := S) e.hom.snd
  refine ⟨m.base s, ?_⟩
  rw [← hs, ← hm]
  rfl

/-- Let `V ≤ F` be closed substacks and let `A` be an étale atlas of `F`. Then `V` has an étale
atlas which is a closed subscheme of `A` containing every point of `A` over a point of `V`. -/
theorem exists_closedAtlas {B A : Scheme.{u}} (X : StackOver B) (F V : ClosedSubstack X.X)
    (hVF : V ≤ F) (p : StackInGroupoids.Hom (schemeStack A) F.toStack)
    (het : IsRepresentableWith (HoldsViaSome @Etale) p)
    (hsurj : IsRepresentableWith (HoldsViaSome @Surjective) p) :
    ∃ (J : Scheme.{u}) (i : J ⟶ A) (q : StackInGroupoids.Hom (schemeStack J) V.toStack),
      AlgebraicGeometry.IsClosedImmersion i ∧
      IsRepresentableWith (HoldsViaSome @Etale) q ∧
      IsRepresentableWith (HoldsViaSome @Surjective) q ∧
      q.vcomp (V.inclusionOver X).left =
        (HodgeAtoms.schemeStackMap i).vcomp (p.vcomp (F.inclusionOver X).left) ∧
      ∀ a : A, StackPoints.ofScheme (p.vcomp (F.inclusionOver X).left) a ∈
        Set.range (ClosedSubstack.pointsMap V) → a ∈ Set.range i.base := by
  classical
  haveI : F.objects.IsClosedUnderMapObj := F.isClosedUnderMapObj
  let inV := (V.inclusionOver X).left
  let inF := (F.inclusionOver X).left
  obtain ⟨J, i, r, hi, hr⟩ := closedSubstackInverseImageSchemeRep V A (p.vcomp inF)
  obtain ⟨cell⟩ := hr.twoCell
  obtain ⟨q, hq, ⟨e⟩⟩ := exists_strict_lift V r
    ((HodgeAtoms.schemeStackMap i).vcomp (p.vcomp inF)) cell
  have hr' : IsTwoCartesian q (HodgeAtoms.schemeStackMap i) inV (p.vcomp inF) :=
    isTwoCartesian_of_iso_top_bot e (Iso.refl _) hr
  have hm : ∀ (b : LocallyDiscrete Scheme.{u}ᵒᵖ) (y : V.toStack.toSchPseudofunctor.obj b),
      F.objects.prop b ((inV.app b).toFunctor.obj y) :=
    fun b y => hVF b _ y.property
  let j := F.lift inV hm
  have hj : j.vcomp inF = inV := ClosedSubstack.lift_comp_inclusion F inV hm
  have hsq : IsTwoCartesian q (HodgeAtoms.schemeStackMap i) j p := by
    refine isTwoCartesian_cancel_full (c := inV) (v := inF)
      (j := Pseudofunctor.StrongTrans.id V.toStack.toSchPseudofunctor) ?_ ?_ ?_ ?_
    · exact fun b => ⟨CategoryTheory.Functor.Full.id, CategoryTheory.Functor.Faithful.id⟩
    · exact fun b => ⟨(ObjectProperty.fullyFaithfulι (F.objects.prop b)).full,
        (ObjectProperty.fullyFaithfulι (F.objects.prop b)).faithful⟩
    · exact (λ_ (show V.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from inV)) ≪≫
        eqToIso hj.symm
    · exact isTwoCartesian_of_iso_top_bot
        (ρ_ (show (schemeStack J).toSchPseudofunctor ⟶ V.toStack.toSchPseudofunctor from q)).symm
        (Iso.refl _) hr'
  exact ⟨J, i, q, hi, isRepresentableWith_fst_of_isTwoCartesian hsq het,
    isRepresentableWith_fst_of_isTwoCartesian hsq hsurj, hq,
    fun a ha => mem_range_of_points V q i (p.vcomp inF) hr' a ha⟩

end HodgeAtoms.Stack
