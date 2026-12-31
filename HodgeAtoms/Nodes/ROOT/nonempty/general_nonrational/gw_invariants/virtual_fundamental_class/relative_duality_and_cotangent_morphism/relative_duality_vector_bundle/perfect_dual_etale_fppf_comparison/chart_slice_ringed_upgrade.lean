module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.inverse_image_two_morphism_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.underlying_inverse_image_identification
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.composition
public import Mathlib.CategoryTheory.Sites.Over

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open Sheaf.RingedToposMorphism (underlyingInverseImageIdentification)

namespace HodgeAtoms.Stack

universe w

/-- A geometric comparison between composites of ringed-topos morphisms transports their
structure-sheaf maps to a ringed morphism between the slice topoi. -/
@[blueprint "chart_slice_ringed_upgrade"]
theorem chartSliceRingedUpgrade
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [HasSheafify J (Type w)] [HasSheafify K (Type w)]
    (R : Sheaf J CommRingCat.{w}) (T : Sheaf K CommRingCat.{w})
    (v : Sheaf.RingedToposMorphism R T) (U : C) (V : D)
    (rEt : Sheaf.RingedToposMorphism R (R.over U))
    (rFl : Sheaf.RingedToposMorphism T (T.over V))
    (eEt : rEt.geometric.L ≅ J.overPullback (Type w) U)
    (eFl : rFl.geometric.L ≅ K.overPullback (Type w) V)
    (hRingEt : (underlyingInverseImageIdentification rEt.geometric).hom.app R ≫
      (sheafCompose (J.over U) (forget CommRingCat.{w})).map rEt.structureMap =
      eEt.hom.app ((sheafCompose J (forget CommRingCat.{w})).obj R))
    (hRingFl : (underlyingInverseImageIdentification rFl.geometric).hom.app T ≫
      (sheafCompose (K.over V) (forget CommRingCat.{w})).map rFl.structureMap =
      eFl.hom.app ((sheafCompose K (forget CommRingCat.{w})).obj T))
    (vAgeom : GeometricMorphism (J.over U) (K.over V))
    (alpha : GeometricMorphism.Iso
      (GeometricMorphism.comp rEt.geometric vAgeom)
      (GeometricMorphism.comp v.geometric rFl.geometric)) :
    ∃ (sliceStructureMap : (Sheaf.ringedInverseImage vAgeom).obj (R.over U) ⟶ T.over V),
      (Sheaf.RingedToposMorphism.inverseImageTwoMorphismComparison alpha).hom.app
          R ≫ (Sheaf.RingedToposMorphism.comp v rFl).structureMap =
        (Sheaf.RingedToposMorphism.comp rEt
          ({ geometric := vAgeom, structureMap := sliceStructureMap } :
            Sheaf.RingedToposMorphism (R.over U) (T.over V))).structureMap := by
  let forgetEt := sheafCompose (J.over U) (forget CommRingCat.{w})
  let uEt := (underlyingInverseImageIdentification rEt.geometric).hom.app R
  have hEtCompositeIso : IsIso (uEt ≫ forgetEt.map rEt.structureMap) := by
    rw [hRingEt]
    exact CategoryTheory.NatIso.isIso_app_of_isIso eEt.hom _
  have hEtMapIso : IsIso (forgetEt.map rEt.structureMap) := by
    letI : IsIso uEt := by infer_instance
    letI : IsIso (uEt ≫ forgetEt.map rEt.structureMap) := hEtCompositeIso
    exact IsIso.of_isIso_comp_left uEt _
  have hEtIso : IsIso rEt.structureMap :=
    (CategoryTheory.isIso_iff_of_reflects_iso rEt.structureMap forgetEt).mp hEtMapIso
  let sliceStructureMap :=
    (asIso ((Sheaf.ringedInverseImage vAgeom).map rEt.structureMap)).inv ≫
      (Sheaf.RingedToposMorphism.inverseImageCompositionComparison
        rEt.geometric vAgeom).inv.app R ≫
      (Sheaf.RingedToposMorphism.inverseImageTwoMorphismComparison alpha).hom.app R ≫
      (Sheaf.RingedToposMorphism.inverseImageCompositionComparison
        v.geometric rFl.geometric).hom.app R ≫
      (Sheaf.ringedInverseImage rFl.geometric).map v.structureMap ≫
      rFl.structureMap
  refine ⟨sliceStructureMap, ?_⟩
  dsimp [sliceStructureMap, Sheaf.RingedToposMorphism.comp]
  simp [Category.assoc]

end HodgeAtoms.Stack
