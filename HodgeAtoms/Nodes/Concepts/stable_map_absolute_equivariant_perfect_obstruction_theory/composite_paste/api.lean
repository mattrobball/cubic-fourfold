module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.smooth_atlas_lift_public.IsSmoothAtlasLift
import all HodgeAtoms.Nodes.Concepts.smooth_atlas_lift_public.IsSmoothAtlasLift
import HodgeAtoms.Nodes.Concepts.smooth_atlas_lift.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.composite_lift
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct.RightEquiv
import all TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct.RightEquiv
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_smooth
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.representability_for_artin_clauses_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.chart_atlas_length_transport

public noncomputable section
open CategoryTheory Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
universe u
set_option backward.isDefEq.respectTransparency false


/-- Smoothness of the canonical lift of a comparison of base atlases. -/
theorem canonicalLift_of_atlasComparison
    {B S : StackInGroupoids.{u}} (h : StackInGroupoids.Hom B S)
    (a : SmoothAtlas S.toSchPseudofunctor) (b : SmoothAtlas B.toSchPseudofunctor)
    (j : b.U ⟶ a.U) (c : ofPresheafHom (yoneda.map j) ≫ a.map ≅ b.map ≫ h)
    (hl : IsSmoothAtlasLift h a b j c) :
    IsRepresentableWith (HoldsViaSome @Smooth)
      (TauCeti.Stack.twoFiberProduct.lift.{u+1,u} h a.map b.map (ofPresheafHom (yoneda.map j)) c.symm) := by
  obtain ⟨r, eB, eS, he, hr, _⟩ := hl
  refine representableWith_comparisonLift _ _ _ _ _ r eB eS ?_ hr
  rw [← he]
  unfold smoothAtlasLiftCell
  rw [chartSquareCell_eq]
  apply Iso.ext
  simp only [Iso.symm_inv, Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom,
    hom_inv_whiskerRight_assoc]

/-- Smoothness of the composite of an étale chart with the pullback of a smooth
comparison and the canonical equivalence for successive fibre products. -/
theorem smoothAtlasComparison_paste {X B S U V W : SchPseudofunctor.{u}}
    (g : X ⟶ B) (h : B ⟶ S) (a : U ⟶ S) (b : V ⟶ B)
    (j : V ⟶ U) (c : j ≫ a ≅ b ≫ h)
    (z : W ⟶ TauCeti.Stack.twoFiberProduct.{u+1,u} g b)
    (hX : IsGroupoidValued X)
    (hz : IsRepresentableWith (HoldsViaSome @Etale) z)
    (hj : IsRepresentableWith (HoldsViaSome @Smooth) (TauCeti.Stack.twoFiberProduct.lift.{u+1,u} h a b j c.symm)) :
    let k := TauCeti.Stack.twoFiberProduct.lift.{u+1,u} h a b j c.symm
    let e := (TauCeti.Stack.twoFiberProduct.liftCompFst.{u+1,u} h a b j c.symm).symm
    IsRepresentableWith (HoldsViaSome @Smooth)
      ((z ≫ TauCeti.Stack.twoFiberProduct.mapRight.{u+1,u} g k e) ≫ TauCeti.Stack.twoFiberProduct.pullbackRightPullbackFst.{u+1,u} h a g) := by
  intro k e
  have hs : IsRepresentableWith (HoldsViaSome @Smooth) z := by
    refine ⟨hz.1, hz.2.1, fun T t => ?_⟩
    obtain ⟨R, π, hπ⟩ := hz.2.2 T t
    have : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ
    exact ⟨R, π, inferInstance⟩
  have hr : IsRepresentableWith (HoldsViaSome @Smooth) (TauCeti.Stack.twoFiberProduct.mapRight.{u+1,u} g k e) :=
    twoFiberProduct_rightMap_isRepresentableWith g k e hX hj.2.1 hj.1 hj
  let E := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence (TauCeti.Stack.twoFiberProduct.pullbackRightPullbackFst.{u+1,u} h a g)
  exact (isRepresentableWith_vcomp_equivalence_hom_iff _ E _).mp
    (compositionRepresentableSmooth z (TauCeti.Stack.twoFiberProduct.mapRight.{u+1,u} g k e) hs hr)

end HodgeAtoms.Stack
