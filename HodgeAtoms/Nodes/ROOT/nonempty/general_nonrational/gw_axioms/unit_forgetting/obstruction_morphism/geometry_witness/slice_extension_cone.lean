module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_unlift_strong_trans
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_unlift_strong_trans.liftUnliftStrongTransAppIso
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans
public import HodgeAtoms.Nodes.«def».stack_layer.lift_strong_trans_iso
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.extension_along_inclusion
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.slice_inclusion_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.stack_contraction
public import Mathlib.CategoryTheory.Bicategory.EqToHom

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Opposite
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe w v u w₁ v₁ u₁

/-- The round-trip isomorphism `η ≅ liftStrongTrans (unliftStrongTrans η)` of strong
transformations between lifted pseudofunctors. -/
def liftUnliftStrongTransIso {B : Type u₁} [Bicategory.{w₁, v₁} B]
    {F G : B ⥤ᵖ Cat.{v, u}}
    (η : F.comp catULift.{w} ⟶ G.comp catULift.{w}) :
    η ≅ liftStrongTrans.{w} (unliftStrongTrans.{w} η) :=
  Pseudofunctor.StrongTrans.isoMk
    (fun a => liftUnliftStrongTransAppIso η a)
    (fun {_} {_} f => liftUnliftStrongTransAppIso_naturality η f)

/-- Given a lifted strong transformation from a slice stack to the universe lift of a stack
pseudofunctor, there is an extension across the slice inclusion whose lifted restriction agrees
with the original transformation after reassociation. -/
theorem exists_sliceExtension_cone_comparison
    {S : Scheme.{0}}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {V : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (hV : ∀ T : Scheme.{0}ᵒᵖ, IsGroupoid (V.obj ⟨T⟩))
    {iF : F ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension F)}
    (hiF : IsSliceInclusion.{1, 0, 0, 1} F iF)
    (right : F.comp catULift.{1} ⟶
      (Over.forget S).op.toPseudofunctor.comp (V.comp catULift.{1})) :
    ∃ k : sliceExtension F ⟶ V,
      Nonempty (iF ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft k ≅
        unliftStrongTrans.{1}
          (right ≫ eqToHom (pseudofunctor_comp_assoc (Over.forget S).op.toPseudofunctor V
            catULift.{1}).symm)) ∧
      Nonempty (liftStrongTrans.{1} (iF ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft k) ≫
        eqToHom (pseudofunctor_comp_assoc (Over.forget S).op.toPseudofunctor V catULift.{1}) ≅
          right) := by
  classical
  let abs : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ LocallyDiscrete Scheme.{0}ᵒᵖ :=
    (Over.forget S).op.toPseudofunctor
  let assoc := pseudofunctor_comp_assoc abs V catULift.{1}
  let rightA : F.comp catULift.{1} ⟶ (abs.comp V).comp catULift.{1} :=
    right ≫ eqToHom assoc.symm
  let t : F ⟶ abs.comp V := unliftStrongTrans.{1} rightA
  obtain ⟨k, ⟨hL⟩⟩ := exists_extension_of_sliceInclusion hV hiF t
  refine ⟨k, ⟨hL⟩, ?_⟩
  have h1 : liftStrongTrans.{1} (iF ≫ abs.whiskerLeft k) ≅ liftStrongTrans.{1} t :=
    liftStrongTransIso hL
  have h2 : liftStrongTrans.{1} t ≅ rightA :=
    (liftUnliftStrongTransIso rightA).symm
  have hleft : liftStrongTrans.{1} (iF ≫ abs.whiskerLeft k) ≅ rightA := h1 ≪≫ h2
  have hleftW : liftStrongTrans.{1} (iF ≫ abs.whiskerLeft k) ≫ eqToHom assoc ≅
      rightA ≫ eqToHom assoc :=
    Bicategory.whiskerRightIso hleft (eqToHom assoc)
  have hcancelIso : (eqToHom assoc.symm ≫ eqToHom assoc) ≅
      (𝟙 (abs.comp (V.comp catULift.{1}))) :=
    (Bicategory.eqToHomTransIso assoc.symm assoc).symm ≪≫
      CategoryTheory.eqToIso (eqToHom_refl (abs.comp (V.comp catULift.{1}))
        (assoc.symm.trans assoc))
  have hrightA : rightA ≫ eqToHom assoc ≅ right :=
    (Bicategory.associator right (eqToHom assoc.symm) (eqToHom assoc)).trans
      ((Bicategory.whiskerLeftIso right hcancelIso).trans
        (Bicategory.rightUnitor right))
  exact ⟨(hleftW ≪≫ hrightA)⟩

/-- If an extension of a lifted slice comparison matches a target on the slices once composed
with a projection, then the same holds on the slice extensions. -/
theorem nonempty_sliceExtension_morphism_iso
    {S : Scheme.{0}}
    {F G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {V : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {iF : F ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension F)}
    (hiF : IsSliceInclusion.{1, 0, 0, 1} F iF)
    {k : sliceExtension F ⟶ V} {fst : V ⟶ sliceExtension G}
    {gLeft : sliceExtension F ⟶ sliceExtension G}
    {t : F ⟶ (Over.forget S).op.toPseudofunctor.comp V}
    (hL : Nonempty (iF ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft k ≅ t))
    (hrest : Nonempty (t ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft fst ≅
      iF ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft gLeft)) :
    Nonempty (k ≫ fst ≅ gLeft) := by
  classical
  let abs : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ LocallyDiscrete Scheme.{0}ᵒᵖ :=
    (Over.forget S).op.toPseudofunctor
  obtain ⟨hL⟩ := hL
  obtain ⟨hrest⟩ := hrest
  obtain ⟨hcomp⟩ := nonempty_whiskerLeft_comp_iso abs k fst
  have hleft : iF ≫ abs.whiskerLeft (k ≫ fst) ≅
      iF ≫ (abs.whiskerLeft k ≫ abs.whiskerLeft fst) :=
    Bicategory.whiskerLeftIso iF hcomp
  have hassoc : iF ≫ (abs.whiskerLeft k ≫ abs.whiskerLeft fst) ≅
      (iF ≫ abs.whiskerLeft k) ≫ abs.whiskerLeft fst :=
    (Bicategory.associator iF (abs.whiskerLeft k) (abs.whiskerLeft fst)).symm
  have hright : (iF ≫ abs.whiskerLeft k) ≫ abs.whiskerLeft fst ≅
      t ≫ abs.whiskerLeft fst :=
    Bicategory.whiskerRightIso hL (abs.whiskerLeft fst)
  have htotal : iF ≫ abs.whiskerLeft (k ≫ fst) ≅
      iF ≫ abs.whiskerLeft gLeft :=
    hleft ≪≫ hassoc ≪≫ hright ≪≫ hrest
  exact ⟨strongTransIsoOfSliceRestriction hiF htotal⟩

end HodgeAtoms.Stack
