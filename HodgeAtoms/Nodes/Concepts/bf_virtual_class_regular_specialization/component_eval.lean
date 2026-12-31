module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.flat_specialization
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.transported_cone

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.atlas_orders

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.pulled_frames
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.change_flat

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.normalized_point
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.length_boundary

import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.component_eval.api
public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open _root_.AlgebraicGeometry HodgeAtoms.Chow.FirstChernCapCommute
open IntegralSubstack Order Opposite

attribute [local instance] smallEtaleHasDerivedCategory

/-- Express the residue evaluation on a component by the generic scheme arrow. -/
theorem regularSpecialization_componentEval {U V : Scheme.{0}} (i : V ⟶ U)
    (y : V) (s : (U.residueField (i y))ˣ) :
    let C := cycleComponent V y
    ∃ j : Spec C.functionField ⟶ Spec (U.residueField (i y)),
      j ≫ U.fromSpecResidueField (i y) =
        C.fromSpecStalk (genericPoint C) ≫ cycleComponentι V y ≫ i ∧
      (Scheme.ΓSpecIso C.functionField).hom
        (j.appTop ((Scheme.ΓSpecIso (U.residueField (i y))).inv s.val)) =
        cycleComponentFunctionFieldEquiv y (i.residueFieldMap y s.val) := by
  intro C
  let a := cycleComponentι V y
  let x := genericPoint C
  have hx : a x = y := Scheme.IdealSheafData.subschemeι_genericPoint_vanishingIdeal_closure_singleton y
  have : IsIso (C.residue x) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    exact ⟨(C.residue x).hom.injective, C.residue_surjective x⟩
  let j : U.residueField (i y) ⟶ C.functionField :=
    i.residueFieldMap y ≫ (V.residueFieldCongr hx).inv ≫ a.residueFieldMap x ≫ inv (C.residue x)
  refine ⟨Spec.map j, ?_, ?_⟩
  · have hv : Spec.map (V.residueFieldCongr hx).inv ≫ V.fromSpecResidueField y =
        V.fromSpecResidueField (a x) := by
      rw [← V.residueFieldCongr_fromSpecResidueField hx, ← Spec.map_comp_assoc,
        Iso.hom_inv_id, Spec.map_id, Category.id_comp]
    dsimp only [j]
    rw [Spec.map_comp, Category.assoc, Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,
      Spec.map_comp, Category.assoc, ← Category.assoc _ (V.fromSpecResidueField y), hv,
      Spec.map_comp, Category.assoc, ← Category.assoc _ (V.fromSpecResidueField (a x)),
      Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
    unfold Scheme.fromSpecResidueField
    simp only [Category.assoc, ← Spec.map_comp_assoc]
    change Spec.map (C.residue x ≫ inv (C.residue x)) ≫ C.fromSpecStalk x ≫ a ≫ i = _
    rw [IsIso.hom_inv_id, Spec.map_id, Category.id_comp]
  · have hh : (Scheme.ΓSpecIso (U.residueField (i y))).inv ≫
        (Spec.map j).appTop ≫ (Scheme.ΓSpecIso C.functionField).hom = j := by
      rw [Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
    rw [regularSpecialization_genericResidueMap y hx]
    exact ConcreteCategory.congr_hom hh s.val

end HodgeAtoms.Stack
