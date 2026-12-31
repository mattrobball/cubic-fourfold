module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_open_restriction_cone_witness.geometry
public import HodgeAtoms.Nodes.Concepts.pot_hasRanks_stabilization_partition.pot_rank_biprod_comm
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_binary_products
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.behrend_fantechi_open_restriction_datum.etale_module_pullback_rank
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal

import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank.api

public section

open CategoryTheory Limits TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- A finite biproduct of copies of the unit sheaf has constant étale rank equal to the number
of copies. -/
theorem pot_rank_free_biprod (Y : StackInGroupoids.{u}) (hY : IsDeligneMumford Y) (m : ℕ) :
    EtaleModuleHasRank
      ((SheafOfModules.restrictScalars.{u + 1}
          (structureSheafComparison Y).inv).obj
        (⨁ fun _ : Fin m => SheafOfModules.unit (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)))) m := by
  classical
  let Rcomm := ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)
  haveI : HasBinaryProducts (AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) :=
    etaleSite_hasBinaryProducts Y hY
  let I : Type (u + 1) := ULift.{u + 1} (Fin m)
  let G0 := SheafOfModules.free.generatingSections (R := Rcomm) I
  let q0 : (SheafOfModules.free (R := Rcomm) I).LocalGeneratorsData.{u + 1} :=
    G0.localGeneratorsData
  have hq0 : q0.IsLocallyFreeData := inferInstance
  have hr0 : ∀ i, Nonempty ((q0.generators i).I ≃ Fin m) := by
    intro i
    have hI : (q0.generators i).I = I := by
      change ((SheafOfModules.GeneratingSections.localGeneratorsData
        (SheafOfModules.free.generatingSections (R := Rcomm) I)).generators i).I = I
      rw [SheafOfModules.GeneratingSections.localGeneratorsData_generators
        (R := Rcomm) (G := SheafOfModules.free.generatingSections (R := Rcomm) I)]
      rw [SheafOfModules.GeneratingSections.map_I
        (R := Rcomm) (G := SheafOfModules.free.generatingSections (R := Rcomm) I)]
      exact SheafOfModules.free.generatingSections_I (R := Rcomm) I
    exact ⟨(Equiv.cast hI).trans Equiv.ulift⟩
  obtain ⟨q1, hq1, hr1⟩ :=
    transport_rank_scalars (structureSheafComparison Y).symm
      (SheafOfModules.free (R := Rcomm) I) m q0 hq0 hr0
  let eUnit : (⨁ fun _ : I => SheafOfModules.unit Rcomm) ≅
      (⨁ fun _ : I => MonoidalCategoryStruct.tensorUnit (SheafOfModules Rcomm)) :=
    biproduct.mapIso fun _ : I =>
      eqToIso (TauCeti.SheafOfModules.tensorUnit_eq
        (R := structureSheafCommRing Y.toSchPseudofunctor)).symm
  let eFree : (⨁ fun _ : I => SheafOfModules.unit Rcomm) ≅
      SheafOfModules.free (R := Rcomm) I :=
    eUnit ≪≫ TauCeti.SheafOfModules.biproductIsoFree
      (R := structureSheafCommRing Y.toSchPseudofunctor) I
  let eULift : (⨁ fun _ : Fin m => SheafOfModules.unit Rcomm) ≅
      (⨁ fun _ : I => SheafOfModules.unit Rcomm) :=
    { hom := biproduct.desc fun i : Fin m =>
        biproduct.ι (fun _ : I => SheafOfModules.unit Rcomm) (ULift.up i)
      inv := biproduct.desc fun i : I =>
        biproduct.ι (fun _ : Fin m => SheafOfModules.unit Rcomm) i.down
      hom_inv_id := by
        apply biproduct.hom_ext'
        intro i
        simp only [biproduct.ι_desc_assoc, biproduct.ι_desc, Category.comp_id]
      inv_hom_id := by
        apply biproduct.hom_ext'
        intro i
        simp only [biproduct.ι_desc_assoc, biproduct.ι_desc, Category.comp_id]
        congr 1 }
  let eTotal : (⨁ fun _ : Fin m => SheafOfModules.unit Rcomm) ≅
      SheafOfModules.free (R := Rcomm) I := eULift ≪≫ eFree
  have hfreeI : EtaleModuleHasRank
      ((SheafOfModules.restrictScalars.{u + 1}
        (structureSheafComparison Y).inv).obj
        (SheafOfModules.free (R := Rcomm) I)) m :=
    EtaleModuleHasRank.intro q1 hq1 hr1
  exact etaleModuleHasRank_of_iso ((SheafOfModules.restrictScalars.{u + 1}
    (structureSheafComparison Y).inv).mapIso eTotal.symm) hfreeI

end HodgeAtoms.Stack
