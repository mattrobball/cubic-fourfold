module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.morphism_pair
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.stacks_08F4_dm_derived_pullback_qcoh_children.stacks_08F4_ringed_site_equivalence
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.Relocalization

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.slice_transition_morphisms
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.two_morphism_vertical_composition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.geometric_iso_from_inverse_image

public section

open CategoryTheory

namespace HodgeAtoms.Stack

universe w

set_option backward.isDefEq.respectTransparency false in
/-- A continuous and cocontinuous change of site preserving the structure
presheaf induces a morphism of ringed topoi with invertible structure map. -/
theorem exists_reindexRingedTopos {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (u : D ⥤ C) [u.IsContinuous K J] [u.IsCocontinuous K J]
    (e : u.op ⋙ R.obj ≅ S.obj) :
    ∃ f : Sheaf.RingedToposMorphism R S,
      ∃ hL : f.geometric.L = u.sheafPushforwardContinuous (Type w) K J,
      f.geometric.R = u.sheafPushforwardCocontinuous (Type w) K J ∧
      IsIso f.structureMap ∧
      (∀ V z, f.structureMap.hom.app V z =
        e.hom.app V (((eqToIso hL).hom.app ((sheafCompose J (forget CommRingCat.{w})).obj R)).hom.app V z)) ∧
      ∀ (y : D) [(Over.post (X := y) u).IsContinuous (K.over y) (J.over (u.obj y))]
        [(Over.post (X := y) u).IsCocontinuous (K.over y) (J.over (u.obj y))],
        ∃ g : Sheaf.RingedToposMorphism (R.over (u.obj y)) (S.over y),
          g.geometric.L = (Over.post u).sheafPushforwardContinuous (Type w)
            (K.over y) (J.over (u.obj y)) ∧
          IsIso g.structureMap ∧
          Nonempty (Sheaf.RingedToposMorphism.Iso (f.comp (sliceProjectionStd S y))
            ((sliceProjectionStd R (u.obj y)).comp g)) := by
  let make {A B : Type w} [SmallCategory A] [SmallCategory B]
      {I : GrothendieckTopology A} {L : GrothendieckTopology B}
      (P : Sheaf I CommRingCat.{w}) (Q : Sheaf L CommRingCat.{w})
      (v : B ⥤ A) [v.IsContinuous L I] [v.IsCocontinuous L I]
      (a : v.op ⋙ P.obj ≅ Q.obj) :
      {f : Sheaf.RingedToposMorphism P Q // IsIso f.structureMap} :=
    let t : GeometricMorphism I L :=
      { L := v.sheafPushforwardContinuous (Type w) L I
        R := v.sheafPushforwardCocontinuous (Type w) L I
        adj := v.sheafAdjunctionCocontinuous (Type w) L I }
    let i : (v.sheafPushforwardContinuous CommRingCat.{w} L I).obj P ≅ Q :=
      (fullyFaithfulSheafToPresheaf L CommRingCat.{w}).preimageIso a
    let j : (Sheaf.ringedInverseImage t).obj P ≅ Q :=
      ringedInverseImageIsoOfIso t v P (Iso.refl _) ≪≫ i
    ⟨⟨t, j.hom⟩, j.isIso_hom⟩
  have sectionMap {A B : Type w} [SmallCategory A] [SmallCategory B]
      {I : GrothendieckTopology A} {L : GrothendieckTopology B}
      (P : Sheaf I CommRingCat.{w}) (Q : Sheaf L CommRingCat.{w})
      (v : B ⥤ A) [v.IsContinuous L I] [v.IsCocontinuous L I]
      (a : v.op ⋙ P.obj ≅ Q.obj) (V : Bᵒᵖ) (z : P.obj.obj (v.op.obj V)) :
      ((make P Q v a).val.structureMap.hom.app V) z = a.hom.app V z := by
    let t := (make P Q v a).val.geometric
    exact congrArg (fun b => a.hom.app V b)
      (ringedInverseImageIsoOfIso_hom_app t v P (Iso.refl _) V z)
  let f := make R S u e
  refine ⟨f.val, rfl, rfl, f.property, sectionMap R S u e, ?_⟩
  intro y _ _
  let x := u.obj y
  let g := make (R.over x) (S.over y) (Over.post u)
    (Functor.isoWhiskerLeft (Over.forget y).op e)
  refine ⟨g.val, rfl, g.property, ⟨?_⟩⟩
  let p := (make R (R.over x) (Over.forget x) (Iso.refl _)).val
  let q := (make S (S.over y) (Over.forget y) (Iso.refl _)).val
  let ip := sliceProjIsoStd R x p (Iso.refl _) (by
    ext V z
    exact sectionMap R (R.over x) (Over.forget x) (Iso.refl _) V z)
  let iq := sliceProjIsoStd S y q (Iso.refl _) (by
    ext V z
    exact sectionMap S (S.over y) (Over.forget y) (Iso.refl _) V z)
  refine (ringedToposIsoWhiskerLeft f.val (ringedToposIsoSymm iq)).trans
    (Sheaf.RingedToposMorphism.Iso.trans ?_ (ringedToposIsoWhiskerRight ip g.val))
  refine ⟨Sheaf.RingedToposMorphism.geometricIsoFromInverseImage (Iso.refl _), ?_⟩
  apply (sheafCompose (K.over y) (forget CommRingCat.{w})).map_injective
  ext V z
  let W := (Over.forget y).op.obj V
  have hp := sectionMap R (R.over x) (Over.forget x) (Iso.refl _)
    ((Over.post (X := y) u).op.obj V) z
  have hg := sectionMap (R.over x) (S.over y) (Over.post u)
    (Functor.isoWhiskerLeft (Over.forget y).op e) V z
  have hf := sectionMap R S u e W z
  have hq := sectionMap S (S.over y) (Over.forget y) (Iso.refl _) V
    (f.val.structureMap.hom.app W z)
  exact ((congrArg (fun b => g.val.structureMap.hom.app V b) hp).trans hg).trans
    (hq.trans hf).symm

end HodgeAtoms.Stack
