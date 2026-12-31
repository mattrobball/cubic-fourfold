module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comm_ring
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
public import Mathlib.CategoryTheory.Sites.Point.Basic
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian

import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.StalkPullbackAtAPointPair
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_module_pullback_conservative.extendScalars_faithful_of_faithfullyFlat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_pullback_flat.module_inverse_image_exact
import StacksFrontier.AlgebraicGeometry.Spaces.Limits.RepresentedModuleLimit
import StacksFrontier.AlgebraicGeometry.Descent.AssociatedModule.FullOnFree

public section

open CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

/-- Stalk of a module pullback reflects vanishing along a faithfully flat stalk map: for a
morphism `g : Y ⟶ Z` of Deligne–Mumford stacks, a point `p` of the small étale site of `Z`
and a point `p'` of the small étale site of `Y` such that the fiber functor of `p` on sheaves
of types is naturally isomorphic to the inverse image along the induced étale geometric
morphism of `g` followed by the fiber functor of `p'` (i.e. `p.sheafFiber` is isomorphic to
the geometric inverse-image functor of `g` composed with `p'.sheafFiber`, which is the
composable order since the inverse image takes sheaves on `Z` to sheaves on `Y`), and such
that the stalk ring homomorphism of the structure map of the induced
étale ringed-topos morphism at `p'` is faithfully flat, vanishing of the stalk map of the
module pullback of `r` at `p'` implies vanishing of the stalk map of `r` at `p`. The stalk of a
module pullback is scalar extension along the stalk ring homomorphism (Stacks Project, Modules
on Sites, Lemma 18.36.4, Tag 05V5), and a faithfully flat ring homomorphism reflects vanishing
of linear maps. -/
@[blueprint "module_pullback_stalk_map_zero"]
theorem modulePullback_stalkMap_eq_zero_of_faithfullyFlat {Y Z : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom Y Z) (hZ : IsDeligneMumford Z) (hY : IsDeligneMumford Y)
    (A B : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor)))
    (r : A ⟶ B)
    (p : GrothendieckTopology.Point.{u + 1} (etaleTopology Z.toSchPseudofunctor))
    (p' : GrothendieckTopology.Point.{u + 1} (etaleTopology Y.toSchPseudofunctor))
    (e : p.sheafFiber (A := Type (u + 1)) ≅
      (inducedEtaleRingedToposMorphism g hZ hY).geometric.L ⋙
        p'.sheafFiber (A := Type (u + 1)))
    (hff : RingHom.FaithfullyFlat
      (((p'.sheafFiber (A := CommRingCat.{u + 1})).map
        (inducedEtaleRingedToposMorphism g hZ hY).structureMap).hom))
    (h : ((p'.sheafFiber (A := AddCommGrpCat.{u + 1})).map
      ((SheafOfModules.toSheaf (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor))).map
        ((Sheaf.modulePullback (structureSheafCommRing Z.toSchPseudofunctor)
          (structureSheafCommRing Y.toSchPseudofunctor)
          (inducedEtaleRingedToposMorphism g hZ hY)).map r))) = 0) :
    ((p.sheafFiber (A := AddCommGrpCat.{u + 1})).map
      ((SheafOfModules.toSheaf (ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor))).map
        r) = 0) := by
  classical
  -- Abbreviations for the induced ringed-topos morphism and its scalar-extension map.
  let φ := inducedEtaleRingedToposMorphism g hZ hY
  let f := φ.geometric
  let Rz := structureSheafCommRing Z.toSchPseudofunctor
  let Sy := structureSheafCommRing Y.toSchPseudofunctor
  let Rb := (Sheaf.ringedInverseImage f).obj Rz
  let JY := etaleTopology Y.toSchPseudofunctor
  let JZ := etaleTopology Z.toSchPseudofunctor
  let α : ringCatSheaf Rb ⟶
      ((𝟭 _).sheafPushforwardContinuous RingCat.{u + 1} JY JY).obj (ringCatSheaf Sy) :=
    (sheafCompose JY (forget₂ CommRingCat RingCat.{u + 1})).map φ.structureMap ≫
      (Functor.sheafPushforwardContinuousId RingCat.{u + 1} JY).inv.app (ringCatSheaf Sy)
  letI : (PresheafOfModules.pushforward.{u + 1} (F := 𝟭 _) α.hom).IsRightAdjoint :=
    Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
      (PresheafOfModules.pullbackObjIsDefined_eq_top (F := 𝟭 _) α.hom)
  letI : (SheafOfModules.pushforward.{u + 1} (F := 𝟭 _) (J := JY) (K := JY) α).IsRightAdjoint :=
    (SheafOfModules.PullbackConstruction.adjunction.{u + 1}
      (F := 𝟭 _) (J := JY) (K := JY) α).isRightAdjoint
  -- The module pullback is module inverse image followed by scalar extension.
  have hdecomp : (Sheaf.modulePullback Rz Sy φ).map r =
      (SheafOfModules.pullback.{u + 1} (F := 𝟭 _) (J := JY) (K := JY) α).map
        ((Sheaf.moduleInverseImage f Rz).map r) := by
    rfl
  letI : (Sheaf.moduleInverseImage f Rz).Additive := by
    letI := (Sheaf.moduleInverseImage_exact f Rz).2
    letI : (Sheaf.moduleInverseImage f Rz).PreservesZeroMorphisms :=
      Functor.preservesZeroMorphisms_of_preserves_initial_object
    letI : Limits.PreservesBinaryBiproducts (Sheaf.moduleInverseImage f Rz) :=
      Limits.preservesBinaryBiproducts_of_preservesBinaryCoproducts
        (Sheaf.moduleInverseImage f Rz)
    exact Functor.additive_of_preservesBinaryBiproducts (F := Sheaf.moduleInverseImage f Rz)
  -- Scalar extension along `φ.structureMap` is faithful on the stalk at `p'`
  -- (the argument of `sheafPullback_map_eq_on_fiber`, specialised here).
  have hstep2 : (p'.sheafFiber (A := AddCommGrpCat.{u + 1})).map
        ((SheafOfModules.toSheaf (ringCatSheaf Rb)).map
          ((Sheaf.moduleInverseImage f Rz).map r)) = 0 := by
    have hEq : (p'.sheafFiber (A := AddCommGrpCat.{u + 1})).map
          ((SheafOfModules.toSheaf (ringCatSheaf Sy)).map
            ((SheafOfModules.pullback.{u + 1} (F := 𝟭 _) (J := JY) (K := JY) α).map
              ((Sheaf.moduleInverseImage f Rz).map r))) =
        (p'.sheafFiber (A := AddCommGrpCat.{u + 1})).map
          ((SheafOfModules.toSheaf (ringCatSheaf Sy)).map
            ((SheafOfModules.pullback.{u + 1} (F := 𝟭 _) (J := JY) (K := JY) α).map
              (0 : (Sheaf.moduleInverseImage f Rz).obj A ⟶
                (Sheaf.moduleInverseImage f Rz).obj B))) := by
      rw [← hdecomp]
      show (p'.sheafFiber (A := AddCommGrpCat.{u + 1})).map
          ((SheafOfModules.toSheaf
            (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor))).map
            ((Sheaf.modulePullback (structureSheafCommRing Z.toSchPseudofunctor)
              (structureSheafCommRing Y.toSchPseudofunctor)
              (inducedEtaleRingedToposMorphism g hZ hY)).map r)) = _
      rw [h]
      simp only [Functor.map_zero]
      exact Eq.refl _
    -- Both extensions are left adjoints to restriction along the structure map.
    let U := sheafCompose JY (forget₂ CommRingCat RingCat.{u + 1})
    let h₁ := (U.obj Rb).property
    let h₂ := (U.obj Sy).property
    let adj := SheafOfModules.pullbackPushforwardAdjunction.{u + 1} (F := 𝟭 _) (J := JY) (K := JY)
      α
    have hψ : U.map φ.structureMap ≫
        (Functor.sheafPushforwardContinuousId RingCat.{u + 1} JY).inv.app (U.obj Sy) =
        U.map φ.structureMap := Category.comp_id _
    let eR : SheafOfModules.pushforward.{u + 1} (F := 𝟭 _) (J := JY) (K := JY) α ≅
        SheafOfModules.restrictScalars.{u + 1} (U.map φ.structureMap) :=
      eqToIso (congrArg (SheafOfModules.pushforward.{u + 1} (F := 𝟭 _) (J := JY) (K := JY)
        (R := U.obj Sy)) hψ)
    let cmp := Adjunction.leftAdjointUniq (adj.ofNatIsoRight eR)
      (Stacks.Sheaves.RingedToposModules.extendRestrictScalarsAdjunction JY φ.structureMap.hom
        h₁ h₂)
    let e := Functor.isoWhiskerRight cmp (Stacks.Sheaves.StalkPullback.sheafStalk p' Sy.obj h₂) ≪≫
      Stacks.Sheaves.StalkPullback.extendScalarsSheafStalkNatIso p' φ.structureMap.hom h₁ h₂
    let ρ := Stacks.SitePointBaseChange.stalkRingHom φ.structureMap.hom p'
    let := ρ.toAlgebra
    have hfaith : (ModuleCat.extendScalars ρ).Faithful :=
      HodgeAtoms.extendScalars_faithful_of_faithfullyFlat
        (R := Stacks.ringFiber p' Rb.obj) (S := Stacks.ringFiber p' Sy.obj) hff
    have hB := Stacks.CategoryTheory.Functor.map_eq_of_comp_iso
      (Stacks.sheafModuleFiberCompForget₂ p' (U.obj Sy)).symm
      (f := (SheafOfModules.pullback.{u + 1} (F := 𝟭 _) (J := JY) (K := JY) α).map
        ((Sheaf.moduleInverseImage f Rz).map r))
      (g := (SheafOfModules.pullback.{u + 1} (F := 𝟭 _) (J := JY) (K := JY) α).map
        (0 : (Sheaf.moduleInverseImage f Rz).obj A ⟶ (Sheaf.moduleInverseImage f Rz).obj B)) hEq
    let V := ModuleCat.restrictScalars.{u + 1} (Stacks.toRingFiber p' Sy.obj)
    have hG := congrArg V.map hB
    have key := Stacks.CategoryTheory.Functor.map_eq_of_comp_iso e
      (f := (Sheaf.moduleInverseImage f Rz).map r)
      (g := (0 : (Sheaf.moduleInverseImage f Rz).obj A ⟶
        (Sheaf.moduleInverseImage f Rz).obj B)) hG
    have hfinal : (p'.sheafFiber (A := AddCommGrpCat.{u + 1})).map
          ((SheafOfModules.toSheaf (ringCatSheaf Rb)).map
            ((Sheaf.moduleInverseImage f Rz).map r)) =
        (p'.sheafFiber (A := AddCommGrpCat.{u + 1})).map
          ((SheafOfModules.toSheaf (ringCatSheaf Rb)).map
            (0 : (Sheaf.moduleInverseImage f Rz).obj A ⟶
              (Sheaf.moduleInverseImage f Rz).obj B)) := by
      apply Stacks.CategoryTheory.Functor.map_map_eq_of_comp_iso
        (Stacks.sheafModuleFiberCompForget₂ p' (U.obj Rb)).symm
      apply (ModuleCat.restrictScalars.{u + 1} (Stacks.toRingFiber p' Rb.obj)).map_injective
      exact key
    rw [hfinal]
    simp
  -- Transport through the point compatibility `e` and forgetful functors.
  -- Underlying type sheaf of the module inverse image is `f.L` of the underlying type sheaf.
  have hid : ∀ h : A ⟶ B,
      ((SheafOfModules.toSheaf (ringCatSheaf Rb) ⋙
        sheafCompose JY (forget AddCommGrpCat.{u + 1})).map
          ((Sheaf.moduleInverseImage f Rz).map h)) =
        f.L.map (((SheafOfModules.toSheaf (ringCatSheaf Rz) ⋙
          sheafCompose JZ (forget AddCommGrpCat.{u + 1}))).map h) := by
    intro h
    ext W x
    rfl
  -- Comparison of type stalks with abelian stalks at `p` and at `p'`.
  have hcompZ := Functor.isoWhiskerLeft
    (SheafOfModules.toSheaf (ringCatSheaf Rz))
    (p.sheafFiberCompIso (forget AddCommGrpCat.{u + 1}))
  have hcompY := Functor.isoWhiskerLeft
    (Sheaf.moduleInverseImage f Rz ⋙ SheafOfModules.toSheaf (ringCatSheaf Rb))
    (p'.sheafFiberCompIso (forget AddCommGrpCat.{u + 1}))
  -- Start from `hstep2`, as equality with the zero map, and push it to type stalks.
  have hYadd : (p'.sheafFiber (A := AddCommGrpCat.{u + 1})).map
        ((SheafOfModules.toSheaf (ringCatSheaf Rb)).map
          ((Sheaf.moduleInverseImage f Rz).map r)) =
      (p'.sheafFiber (A := AddCommGrpCat.{u + 1})).map
        ((SheafOfModules.toSheaf (ringCatSheaf Rb)).map
          ((Sheaf.moduleInverseImage f Rz).map 0)) := by
    rw [hstep2]
    simp
  have hYtype : (p'.sheafFiber (A := Type (u + 1))).map
        ((sheafCompose JY (forget AddCommGrpCat.{u + 1})).map
          ((SheafOfModules.toSheaf (ringCatSheaf Rb)).map
            ((Sheaf.moduleInverseImage f Rz).map r))) =
      (p'.sheafFiber (A := Type (u + 1))).map
        ((sheafCompose JY (forget AddCommGrpCat.{u + 1})).map
          ((SheafOfModules.toSheaf (ringCatSheaf Rb)).map
            ((Sheaf.moduleInverseImage f Rz).map 0))) := by
    have βY : (Sheaf.moduleInverseImage f Rz ⋙ SheafOfModules.toSheaf (ringCatSheaf Rb)) ⋙
          (sheafCompose JY (forget AddCommGrpCat.{u + 1}) ⋙
            p'.sheafFiber (A := Type (u + 1))) ≅
        (Sheaf.moduleInverseImage f Rz ⋙ SheafOfModules.toSheaf (ringCatSheaf Rb) ⋙
          p'.sheafFiber (A := AddCommGrpCat.{u + 1})) ⋙
          forget AddCommGrpCat.{u + 1} := hcompY
    exact Stacks.CategoryTheory.Functor.map_map_eq_of_comp_iso βY hYadd
  -- Rewrite the inverse-image type stalks using `hid`.
  have hL : (p'.sheafFiber (A := Type (u + 1))).map
        (f.L.map (((SheafOfModules.toSheaf (ringCatSheaf Rz) ⋙
          sheafCompose JZ (forget AddCommGrpCat.{u + 1}))).map r)) =
      (p'.sheafFiber (A := Type (u + 1))).map
        (f.L.map (((SheafOfModules.toSheaf (ringCatSheaf Rz) ⋙
          sheafCompose JZ (forget AddCommGrpCat.{u + 1}))).map 0)) := by
    have h1 : ∀ h : A ⟶ B, (p'.sheafFiber (A := Type (u + 1))).map
        (f.L.map (((SheafOfModules.toSheaf (ringCatSheaf Rz) ⋙
          sheafCompose JZ (forget AddCommGrpCat.{u + 1}))).map h)) =
        (p'.sheafFiber (A := Type (u + 1))).map
          ((sheafCompose JY (forget AddCommGrpCat.{u + 1})).map
            ((SheafOfModules.toSheaf (ringCatSheaf Rb)).map
              ((Sheaf.moduleInverseImage f Rz).map h))) := by
      intro h
      exact congrArg (p'.sheafFiber (A := Type (u + 1))).map (hid h).symm
    rw [h1 r, h1 0]
    exact hYtype
  -- Transfer along the point compatibility `e`.
  have hZtype : (p.sheafFiber (A := Type (u + 1))).map
        (((SheafOfModules.toSheaf (ringCatSheaf Rz) ⋙
          sheafCompose JZ (forget AddCommGrpCat.{u + 1}))).map r) =
      (p.sheafFiber (A := Type (u + 1))).map
        (((SheafOfModules.toSheaf (ringCatSheaf Rz) ⋙
          sheafCompose JZ (forget AddCommGrpCat.{u + 1}))).map 0) := by
    have βe : f.L ⋙ p'.sheafFiber (A := Type (u + 1)) ≅
        p.sheafFiber (A := Type (u + 1)) ⋙ 𝟭 (Type (u + 1)) := e.symm
    exact Stacks.CategoryTheory.Functor.map_eq_of_comp_iso βe hL
  -- Back to abelian stalks at `p`, using faithfulness of forgetting to types.
  have hZadd : (p.sheafFiber (A := AddCommGrpCat.{u + 1})).map
        ((SheafOfModules.toSheaf (ringCatSheaf Rz)).map r) =
      (p.sheafFiber (A := AddCommGrpCat.{u + 1})).map
        ((SheafOfModules.toSheaf (ringCatSheaf Rz)).map 0) := by
    have βZ : SheafOfModules.toSheaf (ringCatSheaf Rz) ⋙
          (sheafCompose JZ (forget AddCommGrpCat.{u + 1}) ⋙
            p.sheafFiber (A := Type (u + 1))) ≅
        (SheafOfModules.toSheaf (ringCatSheaf Rz) ⋙
          p.sheafFiber (A := AddCommGrpCat.{u + 1})) ⋙
          forget AddCommGrpCat.{u + 1} := hcompZ
    exact Stacks.CategoryTheory.Functor.map_eq_of_comp_iso βZ hZtype
  rw [hZadd]
  simp

end HodgeAtoms.Stack
