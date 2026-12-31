module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.zariski_lifted_ringed_topos_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.ringed_direct_image_precomposition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_inverse_direct_adjunction
import StacksFrontier.AlgebraicGeometry.Descent.AssociatedModule.LocalComparisonPseudonaturalProofRightAdjoint
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.CategoryTheory.Sites.CoverLifting

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry TopologicalSpace Opposite

namespace HodgeAtoms.SchemeEtaleZariski

universe u

set_option backward.isDefEq.respectTransparency false in
/-- For an open immersion of schemes, the structure map of the induced morphism of lifted
Zariski ringed topoi is an isomorphism. -/
@[blueprint "zariskiOpenImmersion_structureMap_isIso"]
theorem zariskiLiftedRingedToposMorphism_structureMap_isIso
    {T P : Scheme.{u}} (j : T ⟶ P) [IsOpenImmersion j] :
    IsIso (zariskiLiftedRingedToposMorphism.{u, u + 1} j).structureMap := by
  classical
  let fZ := zariskiLiftedRingedToposMorphism.{u, u + 1} j
  let eP : P.Opens ≌ AsSmall.{u + 1} P.Opens := AsSmall.equiv
  let eT : T.Opens ≌ AsSmall.{u + 1} T.Opens := AsSmall.equiv
  let JP0 := Opens.grothendieckTopology P
  let JT0 := Opens.grothendieckTopology T
  let JP := eP.inverse.inducedTopology JP0
  let JT := eT.inverse.inducedTopology JT0
  let F_site : AsSmall.{u + 1} P.Opens ⥤ AsSmall.{u + 1} T.Opens :=
    eP.inverse ⋙ Opens.map j.base ⋙ eT.functor
  let L_site : AsSmall.{u + 1} T.Opens ⥤ AsSmall.{u + 1} P.Opens :=
    eT.inverse ⋙ j.opensFunctor ⋙ eP.functor
  let : (Opens.map j.base ⋙ eT.functor).IsContinuous JP0 JT :=
    Functor.isContinuous_comp _ _ JP0 JT0 JT
  let : F_site.IsContinuous JP JT := Functor.isContinuous_comp _ _ JP JP0 JT
  let : (j.opensFunctor ⋙ eP.functor).IsContinuous JT0 JP :=
    Functor.isContinuous_comp _ _ JT0 JP0 JP
  let : L_site.IsContinuous JT JP := Functor.isContinuous_comp _ _ JT JT0 JP
  let adj_site : L_site ⊣ F_site :=
    ((eT.symm.toAdjunction.comp (j.opensFunctorAdjunction.comp eP.toAdjunction)).ofNatIsoLeft
      (Functor.associator _ _ _).symm).ofNatIsoRight (Functor.associator _ _ _)
  change IsIso fZ.structureMap
  let A := (zariskiLiftedCommRingSheaf.{u, u + 1} P).1
  let B := (zariskiLiftedCommRingSheaf.{u, u + 1} T).1
  let adj_ring := adj_site.sheafPushforwardContinuous (E := CommRingCat.{u + 1}) JT JP
  let adj_ringed := RingedToposMorphism.ringedInverseDirectAdjunction fZ.geometric
  let δ := Classical.choose (ringedDirectImage_precomposition F_site fZ.geometric rfl)
  let h : A ⟶ (F_site.sheafPushforwardContinuous CommRingCat.{u + 1} JP JT).obj B :=
    ⟨{ app := fun U => CommRingCat.ofHom
          (j.toLRSHom.c.app (eP.inverse.op.obj U)).hom.ulift
       naturality := by
         intro U V a
         ext s
         exact congrArg ULift.up (ConcreteCategory.congr_hom
           (j.toLRSHom.c.naturality (eP.inverse.op.map a)) s.down) }⟩
  let αRing : ringedInverseImage fZ.geometric ≅
      L_site.sheafPushforwardContinuous CommRingCat.{u + 1} JT JP :=
    (conjugateIsoEquiv adj_ring adj_ringed).symm δ
  have hfac : fZ.structureMap = αRing.hom.app A ≫ (adj_ring.homEquiv A B).symm h := by
    have hconj_eq : conjugateIsoEquiv adj_ring adj_ringed αRing = δ :=
      (conjugateIsoEquiv adj_ring adj_ringed).apply_symm_apply δ
    have hunit : adj_ringed.unit.app A ≫
        (ringedDirectImage fZ.geometric).map (αRing.hom.app A) =
        adj_ring.unit.app A ≫ δ.hom.app ((L_site.sheafPushforwardContinuous _ JT JP).obj A) := by
      have h1 := Stacks.Mates.unit_comp_conjugateIsoEquiv_inv_app adj_ring adj_ringed αRing A
      rw [hconj_eq] at h1
      have h2 := congrArg (fun m => m ≫ δ.hom.app ((ringedInverseImage fZ.geometric).obj A) ≫
          (ringedDirectImage fZ.geometric).map (αRing.hom.app A)) h1
      rw [Category.assoc, Iso.inv_hom_id_app_assoc] at h2
      rw [h2, Category.assoc, ← δ.hom.naturality (αRing.hom.app A),
        ← Category.assoc ((F_site.sheafPushforwardContinuous _ JP JT).map _),
        ← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp]
    apply (adj_ringed.homEquiv A B).injective
    have hLHS : (adj_ringed.homEquiv A B) fZ.structureMap = h ≫ δ.hom.app B :=
      (adj_ringed.homEquiv A B).apply_symm_apply (h ≫ δ.hom.app B)
    rw [hLHS, Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc, hunit,
      Category.assoc, ← δ.hom.naturality, ← Category.assoc, ← Adjunction.homEquiv_unit,
      Equiv.apply_symm_apply]
  have hAdjIso : IsIso ((adj_ring.homEquiv A B).symm h) := by
    have hAppIso : ∀ W, IsIso (((adj_ring.homEquiv A B).symm h).hom.app W) := fun W => by
      rw [Adjunction.homEquiv_symm_apply]
      have hUnitW : IsIso (adj_site.unit.app W.unop) := by
        have hObjEq : W.unop = F_site.obj (L_site.obj W.unop) :=
          congrArg eT.functor.obj (j.preimage_image_eq (eT.inverse.obj W.unop)).symm
        refine ⟨(eqToIso hObjEq).inv,
          eT.inverse.map_injective (Subsingleton.elim _ _),
          eT.inverse.map_injective (Subsingleton.elim _ _)⟩
      have hCounitW : IsIso ((adj_ring.counit.app B).hom.app W) := by
        change IsIso (B.obj.map (adj_site.unit.app W.unop).op)
        infer_instance
      have hMapW : IsIso (((L_site.sheafPushforwardContinuous CommRingCat.{u + 1} JT JP).map h).hom.app W) := by
        let V : T.Opens := eT.inverse.obj W.unop
        have hjIso : IsIso (j.app (j ''ᵁ V)) := by
          have h2 : IsIso ((j.appIso V).inv ≫ j.app (j ''ᵁ V)) := by
            rw [j.appIso_inv_app V]
            infer_instance
          exact IsIso.of_isIso_comp_left (j.appIso V).inv (j.app (j ''ᵁ V))
        change IsIso (CommRingCat.ofHom (j.app (j ''ᵁ V)).hom.ulift)
        let eV : Γ(P, j ''ᵁ V) ≅ Γ(T, j ⁻¹ᵁ (j ''ᵁ V)) := asIso (j.app (j ''ᵁ V))
        refine ⟨CommRingCat.ofHom eV.inv.hom.ulift, ?_, ?_⟩
        · ext x
          exact ConcreteCategory.congr_hom eV.hom_inv_id x.down
        · ext x
          exact ConcreteCategory.congr_hom eV.inv_hom_id x.down
      change IsIso ((((L_site.sheafPushforwardContinuous CommRingCat.{u + 1} JT JP).map h).hom.app W) ≫
        (adj_ring.counit.app B).hom.app W)
      infer_instance
    have : IsIso ((sheafToPresheaf JT CommRingCat.{u + 1}).map ((adj_ring.homEquiv A B).symm h)) :=
      NatIso.isIso_of_isIso_app ((adj_ring.homEquiv A B).symm h).hom
    exact isIso_of_reflects_iso ((adj_ring.homEquiv A B).symm h)
      (sheafToPresheaf JT CommRingCat.{u + 1})
  rw [hfac]
  infer_instance

end HodgeAtoms.SchemeEtaleZariski
