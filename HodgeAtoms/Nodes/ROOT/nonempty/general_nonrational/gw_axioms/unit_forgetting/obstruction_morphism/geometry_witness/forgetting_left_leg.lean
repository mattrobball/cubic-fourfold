module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.stack_contraction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.left_leg_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.slice_extension_cone
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.relabeling_data_public.IsCoherentSliceComparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.coherent_slice_inclusion_iso

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
theorem forgettingCone_leftLeg
    {S : Scheme.{0}}
    {F G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {U : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    {V : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {iF : F ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension F)}
    {iG : G ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension G)}
    (hiF : IsSliceInclusion.{1, 0, 0, 1} F iF)
    (hiG : IsSliceInclusion.{1, 0, 0, 1} G iG)
    (k : sliceExtension F ⟶ V) (fst : V ⟶ sliceExtension G)
    (g : sliceExtension F ⟶ sliceExtension G) (q : F ⟶ G)
    (hc : IsCoherentSliceComparison rfl rfl q g)
    (e : F.comp catULift.{1} ⟶ U) (π : U ⟶ G.comp catULift.{1})
    (θ : e ≫ π ≅ liftStrongTrans.{1} q)
    (j : U ⟶ (Over.forget S).op.toPseudofunctor.comp (V.comp catULift.{1}))
    (hk : Nonempty (liftStrongTrans.{1} (iF ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft k) ≫
        eqToHom (pseudofunctor_comp_assoc (Over.forget S).op.toPseudofunctor V catULift.{1}) ≅
        e ≫ j))
    (hπ : Nonempty (j ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft (liftStrongTrans.{1} fst) ≅
      (π ≫ liftStrongTrans.{1} iG) ≫ eqToHom (pseudofunctor_comp_assoc
        (Over.forget S).op.toPseudofunctor (sliceExtension G) catULift.{1}))) :
    Nonempty (k ≫ fst ≅ g) := by
  let A := (Over.forget S).op.toPseudofunctor
  let t := iF ≫ A.whiskerLeft k
  let m := A.whiskerLeft fst
  let a := eqToHom (pseudofunctor_comp_assoc A V catULift.{1})
  let b := eqToHom (pseudofunctor_comp_assoc A (sliceExtension G) catULift.{1})
  let p := A.whiskerLeft (liftStrongTrans.{1} fst)
  obtain ⟨c⟩ := IsCoherentSliceComparison.nonempty_sliceInclusion_iso hiF hiG q g hc
  obtain ⟨u⟩ := liftStrongTrans_vcomp_iso.{1} t m
  obtain ⟨v⟩ := liftStrongTrans_vcomp_iso.{1} q iG
  obtain ⟨K⟩ := hk
  obtain ⟨P⟩ := hπ
  have w : liftStrongTrans.{1} m ≫ b ≅ a ≫ p :=
    whiskerLeftIso (liftStrongTrans.{1} m) (rightUnitor b).symm ≪≫
      eqToIso (liftStrongTrans_whiskerLeft_eq A fst)
  have step : liftStrongTrans.{1} (t ≫ m) ≫ b ≅
      liftStrongTrans.{1} (q ≫ iG) ≫ b :=
    whiskerRightIso u b ≪≫ (α_ (liftStrongTrans.{1} t) (liftStrongTrans.{1} m) b) ≪≫
      whiskerLeftIso (liftStrongTrans.{1} t) w ≪≫ (α_ (liftStrongTrans.{1} t) a p).symm ≪≫
      whiskerRightIso K p ≪≫ (α_ e j p) ≪≫ whiskerLeftIso e P ≪≫
      (α_ e (π ≫ liftStrongTrans.{1} iG) b).symm ≪≫
      whiskerRightIso ((α_ e π (liftStrongTrans.{1} iG)).symm ≪≫ whiskerRightIso θ (liftStrongTrans.{1} iG) ≪≫ v.symm) b
  have cancel {X Y Z : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}} (h : Y = Z) (f g : X ⟶ Y)
      (i : f ≫ eqToHom h ≅ g ≫ eqToHom h) : Nonempty (f ≅ g) := by
    subst Z
    exact ⟨(ρ_ f).symm ≪≫ i ≪≫ (ρ_ g)⟩
  obtain ⟨lifted⟩ := cancel (pseudofunctor_comp_assoc A (sliceExtension G) catULift.{1})
    (liftStrongTrans.{1} (t ≫ m)) (liftStrongTrans.{1} (q ≫ iG)) step
  obtain ⟨l⟩ := nonempty_unliftStrongTrans_liftStrongTrans_iso.{1} (t ≫ m)
  obtain ⟨r⟩ := nonempty_unliftStrongTrans_liftStrongTrans_iso.{1} (q ≫ iG)
  have rest : t ≫ m ≅ iF ≫ A.whiskerLeft g :=
    l.symm ≪≫ unliftStrongTransIso lifted ≪≫ r ≪≫ c.symm
  exact nonempty_sliceExtension_morphism_iso hiF (k := k) (fst := fst) (gLeft := g)
    (t := t) ⟨Iso.refl t⟩ ⟨rest⟩

end HodgeAtoms.Stack
