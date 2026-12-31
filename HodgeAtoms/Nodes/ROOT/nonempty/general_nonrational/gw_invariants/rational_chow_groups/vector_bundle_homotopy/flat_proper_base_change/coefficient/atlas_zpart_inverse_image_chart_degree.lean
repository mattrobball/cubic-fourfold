module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.finite_point_fiber_degree_two_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_fiber_degree_isomorphic_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.strong_trans_iso_app_obj
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.pointTrans_schemeStackMap_modification
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import TauCeti.CategoryTheory.Sites.Descent.Yoneda

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The finite point fibre degree of the inverse-image chart `rAt` at a field
point `rT` of `T` equals the degree of `rA` at the scheme point of `A` that
`rT` matches through the inclusion. The square is 2-Cartesian, so a point of
`At` over that scheme point carries `rT`, and the two chart maps from
`Spec F` are isomorphic. Step of
`stack_flat_proper_atlas_zpart_hchart_pullback_mul`. -/
@[blueprint "atlas_zpart_inverse_image_chart_degree"]
theorem atlasZPartInverseImageChartDegree
    {AtSch ASch : Scheme.{u}} {T Y' : StackInGroupoids.{u}}
    (ιAt : AtSch ⟶ ASch)
    (rAt : StackInGroupoids.Hom (schemeStack AtSch) T)
    (incl : StackInGroupoids.Hom T Y')
    (rA : StackInGroupoids.Hom (schemeStack ASch) Y')
    (hsq : IsTwoCartesian rAt (HodgeAtoms.schemeStackMap ιAt) incl rA)
    {F : Type u} [Field F]
    (rT : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) T)
    (sA : Spec (CommRingCat.of F) ⟶ ASch)
    (hr : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack (Spec (CommRingCat.of F))).toSchPseudofunctor)
        (G := Y'.toSchPseudofunctor))
        (rT.vcomp incl) ((HodgeAtoms.schemeStackMap sA).vcomp rA))) :
    finitePointFiberDegree rAt rT =
      finitePointFiberDegree rA ((HodgeAtoms.schemeStackMap sA).vcomp rA) := by
  classical
  have hsq0 : IsTwoCartesian rAt (HodgeAtoms.schemeStackMap ιAt) incl rA := hsq
  obtain ⟨⟨_, _, _, P, k, l, _comm, hequiv⟩, hP, hk, hl⟩ := hsq
  change P = (schemeStack AtSch).toSchPseudofunctor at hP
  subst P
  change HEq k rAt at hk
  change HEq l (HodgeAtoms.schemeStackMap ιAt) at hl
  cases eq_of_heq hk
  cases eq_of_heq hl
  let S : Scheme.{u} := Spec (CommRingCat.of F)
  let idObj : (schemeStack S).toSchPseudofunctor.obj ⟨op S⟩ :=
    ULift.up (Discrete.mk (𝟙 S))
  obtain ⟨isoYR⟩ := hr
  obtain ⟨isoLeg⟩ := strongTrans_iso_app_obj isoYR idObj
  have hess := (hequiv (op S)).essSurj
  obtain ⟨pL, ⟨e⟩⟩ := hess.mem_essImage
    { fst := (rT.app ⟨op S⟩).toFunctor.obj idObj
      snd := ((HodgeAtoms.schemeStackMap sA).app ⟨op S⟩).toFunctor.obj idObj
      iso := isoLeg }
  let ℓ : S ⟶ AtSch := pL.down.as
  have hcomp : ℓ ≫ ιAt = sA := Discrete.eq_of_hom e.hom.snd
  have hpoint : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (schemeStack S).toSchPseudofunctor) (G := T.toSchPseudofunctor))
      ((HodgeAtoms.schemeStackMap ℓ).vcomp rAt) rT) := by
    obtain ⟨modL⟩ := pointTrans_schemeStackMap_modification AtSch S ℓ rAt
    let βAt : T.toSchPseudofunctor.obj ⟨op S⟩ :=
      (rAt.app ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk ℓ))
    let βT : T.toSchPseudofunctor.obj ⟨op S⟩ :=
      (rT.app ⟨op S⟩).toFunctor.obj idObj
    have hL : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack S).toSchPseudofunctor) (G := T.toSchPseudofunctor))
        (pointTrans T.toSchPseudofunctor S βAt)
        ((HodgeAtoms.schemeStackMap ℓ).vcomp rAt) :=
      asIso (Pseudofunctor.StrongTrans.Hom.of modL)
    have hFst : βAt ≅ βT := asIso e.hom.fst
    have hC : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack S).toSchPseudofunctor) (G := T.toSchPseudofunctor))
        (pointTrans T.toSchPseudofunctor S βAt)
        (pointTrans T.toSchPseudofunctor S βT) :=
      (CategoryTheory.Pseudofunctor.yonedaPullback T.toSchPseudofunctor S).mapIso hFst
    have hR : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack S).toSchPseudofunctor) (G := T.toSchPseudofunctor))
        rT (pointTrans T.toSchPseudofunctor S βT) :=
      CategoryTheory.Pseudofunctor.yonedaUnitIsoApp T.toSchPseudofunctor S rT
    exact ⟨hL.symm ≪≫ hC ≪≫ hR.symm⟩
  have hcart := finitePointFiberDegree_isTwoCartesian rAt
    (HodgeAtoms.schemeStackMap ιAt) incl rA hsq0 (HodgeAtoms.schemeStackMap ℓ)
  have hleft := finitePointFiberDegree_isomorphic_point rAt hpoint
  have hsm : HodgeAtoms.schemeStackMap (ℓ ≫ ιAt) =
      (HodgeAtoms.schemeStackMap ℓ).vcomp (HodgeAtoms.schemeStackMap ιAt) :=
    strongTrans_eq_of_pt (P := yoneda.obj ASch) (fun _ _ => rfl)
  have hright :
      finitePointFiberDegree rA
        (((HodgeAtoms.schemeStackMap ℓ).vcomp (HodgeAtoms.schemeStackMap ιAt)).vcomp rA) =
      finitePointFiberDegree rA ((HodgeAtoms.schemeStackMap sA).vcomp rA) := by
    rw [← hsm, hcomp]
  rw [hleft] at hcart
  exact hcart.trans hright

end HodgeAtoms.Stack
