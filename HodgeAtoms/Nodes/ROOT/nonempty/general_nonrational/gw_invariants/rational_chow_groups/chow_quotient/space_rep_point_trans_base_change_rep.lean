module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composite_representation.space_rep_of_modification
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.space_rep_baseChange_schemeStackMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.pointTrans_schemeStackMap_modification
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Base-changing a scheme representation of a fibre over an arbitrary scheme preserves its representing
description and finite projection. -/
@[blueprint "space_rep_point_trans_base_change_rep"]
theorem spaceRep_pointTrans_baseChange_rep
    {S X : StackInGroupoids.{u}} (p : StackInGroupoids.Hom S X)
    {B L : Scheme.{u}} (s : L ⟶ B)
    (r : StackInGroupoids.Hom (schemeStack B) X)
    (R : SpaceRep p r) (T : Scheme.{u}) (e : yoneda.obj T ≅ R.space)
    (hfinite : IsFinite (yoneda.preimage (e.hom ≫ R.toBase))) :
    ∃ (R' : SpaceRep p (pointTrans X.toSchPseudofunctor L
        ((r.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk s)))))
      (e' : yoneda.obj
        (CategoryTheory.Limits.pullback (C := Scheme.{u})
          (yoneda.preimage (e.hom ≫ R.toBase)) s) ≅ R'.space),
      IsFinite (yoneda.preimage (e'.hom ≫ R'.toBase)) ∧
        yoneda.preimage (e'.hom ≫ R'.toBase) =
          CategoryTheory.Limits.pullback.snd (C := Scheme.{u})
            (yoneda.preimage (e.hom ≫ R.toBase)) s := by
  classical
  let a : T ⟶ B := yoneda.preimage (e.hom ≫ R.toBase)
  -- the restricted object of the point map `r` along `s`
  let c := (r.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk s))
  have hfin' : IsFinite (CategoryTheory.Limits.pullback.snd (C := Scheme.{u}) a s) :=
    inferInstance
  have hGX : IsGroupoidValued X.toSchPseudofunctor := fun T => X.isGroupoid T
  -- the base change of `R` to the composite leg `h_s ≫ r`
  obtain ⟨Rc, ec, hec⟩ : ∃ (Rc : SpaceRep p ((HodgeAtoms.schemeStackMap s).vcomp r))
      (ec : yoneda.obj (CategoryTheory.Limits.pullback (C := Scheme.{u}) a s) ≅ Rc.space),
      yoneda.preimage (ec.hom ≫ Rc.toBase) =
        CategoryTheory.Limits.pullback.snd (C := Scheme.{u}) a s :=
    spaceRep_baseChange_schemeStackMap p s r R T e hfinite
  -- a modification from the `pointTrans` leg to the composite leg
  obtain ⟨m⟩ : Nonempty (Pseudofunctor.StrongTrans.Modification
      (pointTrans X.toSchPseudofunctor L c)
      (show (schemeStack L).toSchPseudofunctor ⟶ X.toSchPseudofunctor from
        (HodgeAtoms.schemeStackMap s).vcomp r)) :=
    pointTrans_schemeStackMap_modification B L s r
  obtain ⟨R', ei, htb⟩ :=
    spaceRep_of_modification (G := X.toSchPseudofunctor)
      (t₁ := (show (schemeStack L).toSchPseudofunctor ⟶ X.toSchPseudofunctor from
        (HodgeAtoms.schemeStackMap s).vcomp r)) hGX m Rc
  refine ⟨R', ec ≪≫ ei.symm, ?_, ?_⟩
  · rw [Iso.trans_hom, Iso.symm_hom, htb, Category.assoc, Iso.inv_hom_id_assoc, hec]
    exact hfin'
  · rw [Iso.trans_hom, Iso.symm_hom, htb, Category.assoc, Iso.inv_hom_id_assoc, hec]

end HodgeAtoms.Stack
