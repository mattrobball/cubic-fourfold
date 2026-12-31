module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_ordered_conormal_determinant
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_ordered_conormal_determinant.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.kalg.weakly_regular_conormal_basis
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.adjunction_from_conormal.exterior_power_map_mk
public import HodgeAtoms.Nodes.def.koszul_complex_public.koszulSequenceIdeal_eq_functionalRange
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.dual_frame_of_basis
public import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
public import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback
public import TauCeti.AlgebraicGeometry.IdealSheaf.Tilde
public import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
public import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Pullback.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Free
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic
public import TauCeti.RingTheory.Ideal.Cotangent.ExtendScalars
public import StacksFrontier.AlgebraicGeometry.ConormalComparison.AffineModel
public import StacksFrontier.AlgebraicGeometry.Topologies.AssociatedModuleGlobalGeneration
public import StacksFrontier.AlgebraicGeometry.Topologies.ZariskiRefinementModuleIso
public import StacksFrontier.Topology.Sheaves.Modules.Generators.KernelTensorInvertible
public import StacksFrontier.AlgebraicGeometry.QuasiAffineNonvanishing.Basic
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FreeSheafSections
public import StacksFrontier.AlgebraicGeometry.Descent.PullbackSectionsSheaf.UnitComparison
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.Data.Set.PowersetCard
public import Mathlib.Order.Hom.PowersetCard

public section

open CategoryTheory AlgebraicGeometry Opposite
open Scheme.Modules (pullback pullbackComp pullbackCongr pullbackObjUnitIso
  pullbackExteriorPowerComparison)
open scoped MonoidalCategory

namespace HodgeAtoms

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false in
theorem compat_ofIdealTop_helper
    {R : CommRingCat.{u}} (J : Ideal R) :
    (Scheme.IdealSheafData.ofIdealTopSheafIsoTilde (R := R) J).hom ≫
      (tilde.functor R).map (ModuleCat.ofHom (Submodule.subtype J)) ≫
      (tildeSelf (R := R)).hom =
    (Scheme.IdealSheafData.ofIdealTop (J.map (Scheme.ΓSpecIso R).inv.hom)).sheafι := by
  classical
  let I := Scheme.IdealSheafData.ofIdealTop (J.map (Scheme.ΓSpecIso R).inv.hom)
  let e := Scheme.IdealSheafData.ofIdealTopSheafIsoTilde (R := R) J
  let M := ModuleCat.of R J
  have key : (tilde.functor R).map (ModuleCat.ofHom (Submodule.subtype J)) =
      e.inv ≫ I.sheafι := by
    rw [Scheme.IdealSheafData.ofIdealTopSheafIsoTilde_inv]
    apply TauCeti.AlgebraicGeometry.tilde_hom_ext
    intro x
    simp only [tilde.functor_map]
    have hL := TauCeti.AlgebraicGeometry.tilde_map_val_app_toOpen
      (R := R) (ModuleCat.ofHom (Submodule.subtype J)) (⊤ : (Spec R).Opens) x
    erw [hL]
    change (tilde.toOpen (ModuleCat.of R R) ⊤).hom x.val = _
    rw [Stacks.Conormal.AffineModel.toOpen_top_eq_ΓSpecIso_inv]
    change (ConcreteCategory.hom (Scheme.ΓSpecIso R).inv) x.val =
      (ConcreteCategory.hom
        (((tilde.map (ModuleCat.ofHom (Scheme.IdealSheafData.ofIdealTopSectionsEquiv J).toLinearMap) ≫
            I.sheaf.fromTildeΓ) ≫ I.sheafι).val.app (op ⊤)))
        ((ConcreteCategory.hom (tilde.toOpen M ⊤)) x)
    erw [SheafOfModules.comp_val]
    erw [PresheafOfModules.comp_app]
    erw [ConcreteCategory.comp_apply]
    erw [SheafOfModules.comp_val]
    erw [PresheafOfModules.comp_app]
    erw [ConcreteCategory.comp_apply]
    erw [TauCeti.AlgebraicGeometry.tilde_map_val_app_toOpen
      (R := R) (f := ModuleCat.ofHom
        (Scheme.IdealSheafData.ofIdealTopSectionsEquiv J).toLinearMap)
      (U := (⊤ : (Spec R).Opens)) (m := x)]
    erw [Scheme.Modules.fromTildeΓ_val_app_toOpen_top I.sheaf
      (R := R) (m := Scheme.IdealSheafData.ofIdealTopSectionsEquiv J x)]
    rw [Scheme.IdealSheafData.ofIdealTopSectionsEquiv_apply]
    exact (Scheme.IdealSheafData.sheafι_app_ofIdealTopSectionsMk J x).symm
  have h1 : (Scheme.IdealSheafData.ofIdealTopSheafIsoTilde (R := R) J).hom ≫
      (tilde.functor R).map (ModuleCat.ofHom (Submodule.subtype J)) =
    (Scheme.IdealSheafData.ofIdealTop (J.map (Scheme.ΓSpecIso R).inv.hom)).sheafι := by
    rw [key]
    rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  rw [← Category.assoc]
  rw [h1]
  have hself : (tildeSelf (R := R)).hom = 𝟙 (tilde (ModuleCat.of R R)) := rfl
  rw [hself]
  exact Category.comp_id _

theorem exists_topExteriorPower_iso_helper
    {Y : Scheme.{u}} (N : Y.Modules) (c : ℕ)
    (s : Fin c → N.val.obj (op ⊤))
    (e : SheafOfModules.free (R := Y.ringCatSheaf) (ULift.{u} (Fin c)) ≅ N)
    (he : ∀ j : Fin c,
      (Stacks.AlgebraicGeometry.Scheme.Modules.freeHomEquivAppTop Y N (ULift.{u} (Fin c))
        e.hom (ULift.up j)) = s j) :
    ∃ (topN : (SheafOfModules.exteriorPower Y.sheaf c).obj N ≅ 𝟙_ Y.Modules),
      topN.inv.val.app (op ⊤) (1 : Γ(Y, ⊤)) =
        N.exteriorPowerMk (R := Y.sheaf) (op ⊤) s := by
  classical
  let I := ULift.{u} (Fin c)
  have hcard : Fintype.card I = c := by
    dsimp [I]
    simp [Fintype.card_ulift]
  let F : Y.Modules := SheafOfModules.free (R := Y.ringCatSheaf) I
  let univSet : Set.powersetCard I c := ⟨Finset.univ, hcard⟩
  have hofin : (Set.powersetCard.ofFinEmbEquiv.symm univSet : Fin c → I) =
      fun j => ULift.up j := by
    funext j
    rw [Set.powersetCard.ofFinEmbEquiv_symm_apply]
    let upEmb : Fin c ↪o I :=
      { toFun := fun j => ULift.up j
        inj' := fun a b h => ULift.up_injective h
        map_rel_iff' := Iff.rfl }
    have h : upEmb = (Set.powersetCard.ofFinEmbEquiv.symm univSet) := by
      apply Finset.orderEmbOfFin_unique'
      intro x
      simp [univSet]
    have := congrArg (fun f : Fin c ↪o I => f j) h
    exact this.symm
  let eSet : Set.powersetCard I c ≃ PUnit.{u + 1} :=
    { toFun := fun _ => PUnit.unit
      invFun := fun _ => univSet
      left_inv := fun s => by
        apply Subtype.ext
        simpa [univSet] using (Finset.eq_univ_of_card (s : Finset I)
          (by rw [hcard]; exact s.2)).symm
      right_inv := fun x => by
        cases x
        rfl }
  let freeSetUnit : SheafOfModules.free (R := Y.ringCatSheaf) (Set.powersetCard I c) ≅
      𝟙_ Y.Modules :=
    (SheafOfModules.freeFunctor (R := Y.ringCatSheaf)).mapIso eSet.toIso ≪≫
      TauCeti.SheafOfModules.freePUnitIsoUnit Y.ringCatSheaf
  let eEx : (SheafOfModules.exteriorPower Y.sheaf c).obj F ≅
      SheafOfModules.free (R := Y.ringCatSheaf) (Set.powersetCard I c) :=
    SheafOfModules.exteriorPowerFreeIso (R := Y.sheaf) I c
  let exFree : (SheafOfModules.exteriorPower Y.sheaf c).obj F ≅ 𝟙_ Y.Modules :=
    eEx ≪≫ freeSetUnit
  let m : Fin c → F.val.obj (op ⊤) := fun j =>
    (SheafOfModules.freeSection (R := Y.ringCatSheaf) (ULift.up j)).val (op ⊤)
  have hA : eEx.hom.val.app (op ⊤) (F.exteriorPowerMk (R := Y.sheaf) (op ⊤) m) =
      (SheafOfModules.freeSection (R := Y.ringCatSheaf) univSet).val (op ⊤) := by
    let P := (PresheafOfModulesOfCommRing.exteriorPower (R := Y.sheaf.obj) c).obj F.val
    have hIsoMk :
        (SheafOfModules.exteriorPowerIso c F).hom.val.app (op ⊤)
          (F.exteriorPowerMk (R := Y.sheaf) (op ⊤) m) =
        (ConcreteCategory.hom
          (((PresheafOfModules.sheafificationAdjunction
            (𝟙 (TauCeti.SheafOfModules.ringCatSheaf Y.sheaf).obj)).unit.app P).app (op ⊤)))
          (ModuleCat.exteriorPower.mk m :
            P.obj (op ⊤)) := by
      have hmk := SheafOfModules.exteriorPowerMk_def F (op ⊤) m
      rw [hmk]
      erw [← ConcreteCategory.comp_apply, ← PresheafOfModules.comp_app,
        ← SheafOfModules.comp_val, Iso.inv_hom_id, SheafOfModules.id_val,
        ConcreteCategory.id_apply]
    have hPresheaf :
        (SheafOfModules.presheafExteriorPowerFreeIso (R := Y.sheaf) I c).hom.app (op ⊤)
          (ModuleCat.exteriorPower.mk m : P.obj (op ⊤)) =
        (SheafOfModules.freeSection (R := Y.ringCatSheaf) univSet).eval (op ⊤) := by
      have hfam := SheafOfModules.presheafExteriorPowerFreeIso_hom_app_ιMulti_family
        (R := Y.sheaf) (I := I) c (op ⊤) univSet
      have harg : (ModuleCat.exteriorPower.mk m : P.obj (op ⊤)) =
          exteriorPower.ιMulti_family (Y.sheaf.obj.obj (op ⊤)) c
            (fun i : I =>
              (SheafOfModules.freeSection (R := Y.ringCatSheaf) i).eval (op ⊤)) univSet := by
        change exteriorPower.ιMulti (Y.sheaf.obj.obj (op ⊤)) c m =
          exteriorPower.ιMulti (Y.sheaf.obj.obj (op ⊤)) c
            ((fun i : I =>
              (SheafOfModules.freeSection (R := Y.ringCatSheaf) i).eval (op ⊤)) ∘
                Set.powersetCard.ofFinEmbEquiv.symm univSet)
        congr 1
        funext j
        rw [hofin]
        rfl
      rw [harg, hfam]
    change (SheafOfModules.presheafExteriorPowerFreeIso (R := Y.sheaf) I c).hom.app (op ⊤)
          (ModuleCat.exteriorPower.mk m : P.obj (op ⊤)) =
        (SheafOfModules.freeSection (R := Y.ringCatSheaf) univSet).val (op ⊤) at hPresheaf
    have hchain := TauCeti.SheafOfModules.unit_comp_val_sheafification_map_comp_sheafificationIso_hom
      (R := TauCeti.SheafOfModules.ringCatSheaf Y.sheaf)
      (P := P) (M := SheafOfModules.free (R := Y.ringCatSheaf) (Set.powersetCard I c))
      (SheafOfModules.presheafExteriorPowerFreeIso (R := Y.sheaf) I c).hom
    have hval := congrArg (fun φ => (ConcreteCategory.hom (φ.app (op ⊤)))
        (ModuleCat.exteriorPower.mk m : P.obj (op ⊤))) hchain
    have hcalc : eEx.hom.val.app (op ⊤) (F.exteriorPowerMk (R := Y.sheaf) (op ⊤) m) =
        (ConcreteCategory.hom
          (((SheafOfModules.presheafExteriorPowerFreeIso (R := Y.sheaf) I c).hom.app (op ⊤))))
          (ModuleCat.exteriorPower.mk m : P.obj (op ⊤)) := by
      change (SheafOfModules.exteriorPowerFreeIso (R := Y.sheaf) I c).hom.val.app (op ⊤)
        (F.exteriorPowerMk (R := Y.sheaf) (op ⊤) m) = _
      rw [SheafOfModules.exteriorPowerFreeIso_hom (R := Y.sheaf) I c]
      simp only [SheafOfModules.comp_val, PresheafOfModules.comp_app,
        ConcreteCategory.comp_apply]
      rw [hIsoMk]
      exact hval
    rw [hcalc, hPresheaf]
  have hB : freeSetUnit.hom.val.app (op ⊤)
      ((SheafOfModules.freeSection (R := Y.ringCatSheaf) univSet).val (op ⊤)) =
      (1 : Γ(Y, ⊤)) := by
    let fIdx := eSet.toIso
    have hmapSec :
        SheafOfModules.sectionsMap
          ((SheafOfModules.freeFunctor (R := Y.ringCatSheaf)).map fIdx.hom)
          (SheafOfModules.freeSection (R := Y.ringCatSheaf) univSet) =
        SheafOfModules.freeSection (R := Y.ringCatSheaf) PUnit.unit := by
      rw [SheafOfModules.freeFunctor_map]
      simp [fIdx, eSet, Equiv.toIso_hom_hom_apply]
    have hmapVal' : ((SheafOfModules.freeFunctor (R := Y.ringCatSheaf)).mapIso fIdx).hom.val.app
        (op ⊤) ((SheafOfModules.freeSection (R := Y.ringCatSheaf) univSet).val (op ⊤)) =
        (SheafOfModules.freeSection (R := Y.ringCatSheaf) PUnit.unit).val (op ⊤) := by
      change ((SheafOfModules.freeFunctor (R := Y.ringCatSheaf)).map fIdx.hom).val.app (op ⊤)
        ((SheafOfModules.freeSection (R := Y.ringCatSheaf) univSet).val (op ⊤)) = _
      rw [← PresheafOfModules.sectionsMap_coe
        (((SheafOfModules.freeFunctor (R := Y.ringCatSheaf)).map fIdx.hom).val)
        (SheafOfModules.freeSection (R := Y.ringCatSheaf) univSet) (op ⊤)]
      change (SheafOfModules.sectionsMap
        ((SheafOfModules.freeFunctor (R := Y.ringCatSheaf)).map fIdx.hom)
        (SheafOfModules.freeSection (R := Y.ringCatSheaf) univSet)).val (op ⊤) = _
      rw [hmapSec]
    have hPunit : (TauCeti.SheafOfModules.freePUnitIsoUnit Y.ringCatSheaf).hom.val.app (op ⊤)
        ((SheafOfModules.freeSection (R := Y.ringCatSheaf) PUnit.unit).val (op ⊤)) =
        (1 : Γ(Y, ⊤)) := by
      have hinv := TauCeti.SheafOfModules.freePUnitIsoUnit_inv Y.ringCatSheaf
      have hsec : (SheafOfModules.freeSection (R := Y.ringCatSheaf) PUnit.unit).val (op ⊤) =
          (TauCeti.SheafOfModules.freePUnitIsoUnit Y.ringCatSheaf).inv.val.app (op ⊤)
            (1 : Γ(Y, ⊤)) := by
        rw [hinv]
        rfl
      rw [hsec]
      have hid := congrArg (fun φ => φ.val.app (op ⊤) (1 : Γ(Y, ⊤)))
        (Iso.inv_hom_id (TauCeti.SheafOfModules.freePUnitIsoUnit Y.ringCatSheaf))
      change ((TauCeti.SheafOfModules.freePUnitIsoUnit Y.ringCatSheaf).inv ≫
        (TauCeti.SheafOfModules.freePUnitIsoUnit Y.ringCatSheaf).hom).val.app (op ⊤)
          (1 : Γ(Y, ⊤)) = (1 : Γ(Y, ⊤))
      rw [hid]
      rfl
    change (TauCeti.SheafOfModules.freePUnitIsoUnit Y.ringCatSheaf).hom.val.app (op ⊤)
      (((SheafOfModules.freeFunctor (R := Y.ringCatSheaf)).mapIso fIdx).hom.val.app (op ⊤)
        ((SheafOfModules.freeSection (R := Y.ringCatSheaf) univSet).val (op ⊤))) = (1 : Γ(Y, ⊤))
    rw [hmapVal', hPunit]
  have hforward : exFree.hom.val.app (op ⊤) (F.exteriorPowerMk (R := Y.sheaf) (op ⊤) m) =
      (1 : Γ(Y, ⊤)) := by
    change ((eEx ≪≫ freeSetUnit).hom.val.app (op ⊤)) _ = (1 : Γ(Y, ⊤))
    rw [Iso.trans_hom]
    change freeSetUnit.hom.val.app (op ⊤)
      (eEx.hom.val.app (op ⊤) (F.exteriorPowerMk (R := Y.sheaf) (op ⊤) m)) = (1 : Γ(Y, ⊤))
    rw [hA, hB]
  have hm : exFree.inv.val.app (op ⊤) (1 : Γ(Y, ⊤)) =
      F.exteriorPowerMk (R := Y.sheaf) (op ⊤) m := by
    rw [← hforward]
    change (exFree.hom ≫ exFree.inv).val.app (op ⊤)
      (F.exteriorPowerMk (R := Y.sheaf) (op ⊤) m) =
      F.exteriorPowerMk (R := Y.sheaf) (op ⊤) m
    rw [Iso.hom_inv_id]
    rfl
  let topN : (SheafOfModules.exteriorPower Y.sheaf c).obj N ≅ 𝟙_ Y.Modules :=
    (SheafOfModules.exteriorPower Y.sheaf c).mapIso e.symm ≪≫ exFree
  refine ⟨topN, ?_⟩
  have hfreeApp (j : Fin c) :
      (Stacks.AlgebraicGeometry.Scheme.Modules.freeHomEquivAppTop Y N I e.hom
        (ULift.up j)) = e.hom.val.app (op ⊤) (m j) := by
    let l : I := ULift.up j
    let x : Γ(N, ⊤) :=
      Stacks.AlgebraicGeometry.Scheme.Modules.freeHomEquivAppTop Y N I e.hom l
    have h1 := Stacks.AlgebraicGeometry.Scheme.Modules.unitHomEquivTop_freeHomEquivAppTop
      N I e.hom l
    have h2 := congrArg
      (fun φ : SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf Y.sheaf) ⟶ N =>
        (SheafOfModules.unitHomEquiv N φ).val (op ⊤))
      h1
    have hL : (SheafOfModules.unitHomEquiv N
        (Stacks.AlgebraicGeometry.Scheme.Modules.unitHomEquivTop N x)).val (op ⊤) = x := by
      rw [Stacks.AlgebraicGeometry.Scheme.Modules.unitHomEquiv_unitHomEquivTop]
      simpa using Stacks.AlgebraicGeometry.Scheme.Modules.sectionsTopEquiv_val N x (op ⊤)
    have hR : (SheafOfModules.unitHomEquiv N
        (SheafOfModules.ιFree (R := Y.ringCatSheaf) l ≫ e.hom)).val (op ⊤) =
        e.hom.val.app (op ⊤) (m j) := by
      change ((SheafOfModules.ιFree (R := Y.ringCatSheaf) l ≫ e.hom).val.app (op ⊤))
        (1 : Γ(Y, ⊤)) = e.hom.val.app (op ⊤) (m j)
      change e.hom.val.app (op ⊤)
        (((SheafOfModules.ιFree (R := Y.ringCatSheaf) l).val.app (op ⊤))
          (1 : Γ(Y, ⊤))) = e.hom.val.app (op ⊤) (m j)
      rfl
    exact hL.symm.trans (h2.trans hR)
  have htopinv_val : topN.inv.val.app (op ⊤) (1 : Γ(Y, ⊤)) =
      ((SheafOfModules.exteriorPower Y.sheaf c).map e.hom).val.app (op ⊤)
        (F.exteriorPowerMk (R := Y.sheaf) (op ⊤) m) := by
    change (((SheafOfModules.exteriorPower Y.sheaf c).mapIso e.symm ≪≫ exFree).inv.val.app
      (op ⊤)) (1 : Γ(Y, ⊤)) = _
    rw [Iso.trans_inv]
    change ((SheafOfModules.exteriorPower Y.sheaf c).map e.hom).val.app (op ⊤)
      (exFree.inv.val.app (op ⊤) (1 : Γ(Y, ⊤))) = _
    rw [hm]
  rw [htopinv_val]
  rw [SheafOfModules.exteriorPower_map_val_app_mk (R := Y.sheaf) c e.hom (op ⊤) m]
  congr 1
  funext j
  exact (hfreeApp j).symm.trans (he j)


set_option backward.isDefEq.respectTransparency false in
theorem IsOrderedConormalDeterminant.exists_frame
    {C P : Scheme.{u}} (i : C ⟶ P) [IsClosedImmersion i]
    {A : Type u} [CommRing A] {c : ℕ} (r : Fin c → A)
    (a : Spec (CommRingCat.of A) ⟶ P) [IsOpenImmersion a]
    (k : Spec (CommRingCat.of (A ⧸ (Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))) ⟶ C)
    (sq : IsPullback k (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
      (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))) i a)
    (hwr : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn r)) :
    ∃ (eI : (pullback a).obj i.ker.sheaf
          ≅ tilde (ModuleCat.of A (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))
      (eE : (pullback k).obj ((SheafOfModules.exteriorPower C.sheaf c).obj i.conormal.obj)
          ≅ 𝟙_ _),
      IsOrderedConormalDeterminant i r a k sq eI eE := by
  classical
  let R : CommRingCat.{u} := CommRingCat.of A
  let I : Ideal A := Ideal.span (Set.range (dotProductEquiv A (Fin c) r))
  let B : CommRingCat.{u} := CommRingCat.of (A ⧸ I)
  let q : (Spec B) ⟶ (Spec R) := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  let F := tilde.functor R
  let unitX : (Spec R).Modules := SheafOfModules.unit (Spec R).ringCatSheaf
  let u : tilde (ModuleCat.of A A) ≅ unitX := tildeSelf (R := R)
  -- eI
  have hsq_ker : q.ker = i.ker.comap a := by
    exact Scheme.IdealSheafData.ker_eq_comap_of_isPullback_of_isOpenImmersion a sq.flip
  have hqJ : q.ker = Scheme.IdealSheafData.ofIdealTop (I.map (Scheme.ΓSpecIso R).inv.hom) := by
    rw [Scheme.Hom.ker_Spec_map]
    congr 1
    have hker :
        RingHom.ker (CommRingCat.Hom.hom (CommRingCat.ofHom (Ideal.Quotient.mk I))) = I := by
      change RingHom.ker (Ideal.Quotient.mk I) = I
      exact Ideal.mk_ker
    exact congrArg (Ideal.map (Scheme.ΓSpecIso R).inv.hom) hker
  let Jsh : (Spec R).IdealSheafData :=
    Scheme.IdealSheafData.ofIdealTop (I.map (Scheme.ΓSpecIso R).inv.hom)
  have hcomap : i.ker.comap a = Jsh := hsq_ker.symm.trans hqJ
  let eI0 : (pullback a).obj i.ker.sheaf ≅ Jsh.sheaf :=
    asIso (i.ker.pullbackSheafHom a) ≪≫
      eqToIso (congrArg Scheme.IdealSheafData.sheaf hcomap)
  let eI : (pullback a).obj i.ker.sheaf ≅
      tilde (ModuleCat.of A (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))) :=
    eI0 ≪≫ Scheme.IdealSheafData.ofIdealTopSheafIsoTilde (R := R) I
  have heI0 : eI0.hom ≫ Jsh.sheafι =
      (pullback a).map i.ker.sheafι ≫ (pullbackObjUnitIso a).hom := by
    dsimp only [eI0]
    rw [Iso.trans_hom, Category.assoc]
    have heq : ∀ {J₁ J₂ : (Spec R).IdealSheafData} (h : J₁ = J₂),
        (eqToIso (congrArg Scheme.IdealSheafData.sheaf h)).hom ≫ J₂.sheafι = J₁.sheafι := by
      rintro J₁ _ rfl; exact Category.id_comp _
    rw [heq hcomap]
    change i.ker.pullbackSheafHom a ≫ (i.ker.comap a).sheafι =
      (pullback a).map i.ker.sheafι ≫ (pullbackObjUnitIso a).hom
    exact Scheme.IdealSheafData.pullbackSheafHom_sheafι i.ker a
  have heI_eq : eI.hom ≫ (tilde.functor R).map (ModuleCat.ofHom (Submodule.subtype I)) ≫
      (tildeSelf (R := R)).hom =
      (pullback a).map i.ker.sheafι ≫ (pullbackObjUnitIso a).hom := by
    change (eI0.hom ≫ (Scheme.IdealSheafData.ofIdealTopSheafIsoTilde (R := R) I).hom) ≫
      (tilde.functor R).map (ModuleCat.ofHom (Submodule.subtype I)) ≫
      (tildeSelf (R := R)).hom = _
    rw [Category.assoc]
    rw [compat_ofIdealTop_helper (R := R) I]
    exact heI0
  -- beta
  let E : C.Modules := i.conormal.obj
  let N : (Spec B).Modules := (pullback k).obj E
  let v : (pullback q).obj ((pullback a).obj i.ker.sheaf) ≅ N :=
    (pullbackComp q a).app i.ker.sheaf ≪≫
      (pullbackCongr sq.w.symm).app i.ker.sheaf ≪≫
      ((pullbackComp k i).app i.ker.sheaf).symm ≪≫
      (pullback k).mapIso i.conormalObjIsoPullbackKer.symm
  let qRing : R ⟶ B := CommRingCat.ofHom (Ideal.Quotient.mk I)
  let M : ModuleCat.{u} B := ModuleCat.of B I.Cotangent
  let eTilde : (pullback q).obj (tilde (ModuleCat.of A I)) ≅
      tilde (ModuleCat.of B
        ((ModuleCat.extendScalars qRing.hom).obj (ModuleCat.of A I))) :=
    (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso qRing).app (ModuleCat.of A I)
  let eScal : tilde (ModuleCat.of B
        ((ModuleCat.extendScalars qRing.hom).obj (ModuleCat.of A I))) ≅
      tilde M :=
    (tilde.functor B).mapIso (Ideal.extendScalarsMkEquivCotangent I).toModuleIso
  let eC : (pullback q).obj (tilde (ModuleCat.of A I)) ≅ tilde M := eTilde ≪≫ eScal
  let β : N ≅ tilde M := v.symm ≪≫ ((pullback q).mapIso eI ≪≫ eC)
  -- sections
  let rI : Fin c → I := fun j => ⟨r j, by
    change r j ∈ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))
    rw [HodgeAtoms.koszulSequenceIdeal_eq_functionalRange A r]
    exact Ideal.subset_span (by simp [List.mem_ofFn])⟩
  let mk (j : Fin c) : unitX ⟶ (pullback a).obj i.ker.sheaf :=
    u.inv ≫ tilde.map (R := R) (ModuleCat.ofHom (LinearMap.toSpanSingleton A I (rI j))) ≫
      eI.inv
  let m (j : Fin c) : 𝟙_ (Spec B).Modules ⟶ N :=
    (pullbackObjUnitIso q).inv ≫ (pullback q).map (mk j) ≫ v.hom
  let s (j : Fin c) : N.val.obj (op ⊤) := (m j).val.app (op ⊤) (1 : Γ((Spec B), ⊤))
  have hs_beta (j : Fin c) :
      β.hom.val.app (op ⊤) (s j) =
        tilde.toOpen M ⊤ (I.toCotangent (rI j)) := by
    have tmap : ∀ {S : CommRingCat.{u}} {M N : ModuleCat.{u} S} (t : M ⟶ N) (x : M),
        ((tilde.functor S).map t).val.app (op ⊤) (tilde.toOpen M ⊤ x) =
          tilde.toOpen N ⊤ (t x) := by
      intro S M N t x
      have h := congrArg
        (fun g : M ⟶ (modulesSpecToSheaf.obj (tilde N)).presheaf.obj (op ⊤) => g x)
        (tilde.toOpen_map_app t (⊤ : (Spec S).Opens))
      exact h
    have hmβ : m j ≫ β.hom =
        (pullbackObjUnitIso q).inv ≫
          (pullback q).map (u.inv ≫ tilde.map (R := R) (ModuleCat.ofHom
            (LinearMap.toSpanSingleton A I (rI j)))) ≫ eC.hom := by
      dsimp only [m, β, mk]
      simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc]
      rw [Iso.hom_inv_id_assoc v]
      have hmap : (pullback q).map
            (u.inv ≫ tilde.map (R := R) (ModuleCat.ofHom
              (LinearMap.toSpanSingleton A I (rI j))) ≫ eI.inv) ≫
          (pullback q).map eI.hom =
          (pullback q).map (u.inv ≫ tilde.map (R := R) (ModuleCat.ofHom
              (LinearMap.toSpanSingleton A I (rI j)))) := by
        rw [← (pullback q).map_comp]
        congr 1
        simp
      calc
        (pullbackObjUnitIso q).inv ≫
            (pullback q).map (u.inv ≫ tilde.map (R := R) (ModuleCat.ofHom
              (LinearMap.toSpanSingleton A I (rI j))) ≫ eI.inv) ≫
            (pullback q).map eI.hom ≫ eC.hom
            = (pullbackObjUnitIso q).inv ≫
                ((pullback q).map (u.inv ≫ tilde.map (R := R) (ModuleCat.ofHom
                  (LinearMap.toSpanSingleton A I (rI j))) ≫ eI.inv) ≫
                  (pullback q).map eI.hom) ≫ eC.hom := by
                simp only [Category.assoc]
        _ = (pullbackObjUnitIso q).inv ≫
              (pullback q).map (u.inv ≫ tilde.map (R := R) (ModuleCat.ofHom
                (LinearMap.toSpanSingleton A I (rI j)))) ≫ eC.hom := by
              rw [hmap]
    have hβ_eq := congrArg
      (fun φ : 𝟙_ (Spec B).Modules ⟶ tilde M => φ.val.app (op ⊤) (1 : Γ((Spec B), ⊤))) hmβ
    change ((m j ≫ β.hom).val.app (op ⊤)) (1 : Γ((Spec B), ⊤)) = _
    rw [hβ_eq]
    erw [SheafOfModules.comp_val]
    erw [SheafOfModules.comp_val]
    erw [PresheafOfModules.comp_app]
    erw [PresheafOfModules.comp_app]
    erw [ConcreteCategory.comp_apply]
    erw [ConcreteCategory.comp_apply]
    erw [Scheme.Hom.pullbackObjUnitIso_inv_app_one (g := q)]
    erw [Scheme.Hom.pullbackSections_naturality (g := q)
      (M := 𝟙_ (Spec R).Modules)
      (f := u.inv ≫ tilde.map (ModuleCat.ofHom
        (LinearMap.toSpanSingleton A I (rI j))))
      (U := (⊤ : (Spec R).Opens)) (s := (1 : Γ((Spec R), ⊤)))]
    have hu : (ConcreteCategory.hom (Scheme.Modules.Hom.app u.inv (⊤ : (Spec R).Opens)))
        (1 : Γ((Spec R), ⊤)) =
        (ConcreteCategory.hom (tilde.toOpen (R := R) (ModuleCat.of A A) ⊤))
          (1 : A) := by
      rw [Stacks.Conormal.AffineModel.toOpen_top_eq_ΓSpecIso_inv]
      simp only [map_one]
      rfl
    have hcomp : (Scheme.Modules.Hom.app (u.inv ≫ tilde.map (ModuleCat.ofHom
          (LinearMap.toSpanSingleton A I (rI j)))) (⊤ : (Spec R).Opens))
        (1 : Γ((Spec R), ⊤)) =
        (tilde.map (ModuleCat.ofHom (LinearMap.toSpanSingleton A I (rI j)))).val.app (op ⊤)
          (tilde.toOpen (R := R) (ModuleCat.of A A) ⊤ (1 : A)) := by
      erw [Scheme.Modules.Hom.comp_app]
      erw [ConcreteCategory.comp_apply]
      rw [hu]
      rfl
    erw [hcomp]
    have hσ : (tilde.map (ModuleCat.ofHom (LinearMap.toSpanSingleton A I (rI j)))).val.app (op ⊤)
        (tilde.toOpen (R := R) (ModuleCat.of A A) ⊤ (1 : A)) =
        tilde.toOpen (R := R) (ModuleCat.of A I) ⊤ (rI j) := by
      erw [TauCeti.AlgebraicGeometry.tilde_map_val_app_toOpen
        (R := R) (f := ModuleCat.ofHom (LinearMap.toSpanSingleton A I (rI j)))
        (U := (⊤ : (Spec R).Opens)) (m := (1 : A))]
      congr 1
      change (LinearMap.toSpanSingleton A I (rI j)) (1 : A) = rI j
      simp
    erw [hσ]
    erw [Scheme.Hom.pullbackSections_apply]
    dsimp only [eC]
    rw [Iso.trans_hom]
    erw [SheafOfModules.comp_val]
    erw [PresheafOfModules.comp_app]
    erw [ConcreteCategory.comp_apply]
    erw [TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso_hom_app_unit_toOpen
      (φ := qRing) (M := ModuleCat.of A I) (m := rI j)]
    erw [TauCeti.AlgebraicGeometry.tilde_map_val_app_toOpen
      (R := B) (f := (Ideal.extendScalarsMkEquivCotangent I).toModuleIso.hom)
      (U := (⊤ : (Spec B).Opens))
      (m := ((1 : B) ⊗ₜ[↑R] rI j :
        (ModuleCat.extendScalars qRing.hom).obj (ModuleCat.of A I)))]
    congr 1
    change I.extendScalarsMkEquivCotangent ((1 : B) ⊗ₜ[↑R] rI j) =
      I.toCotangent (rI j)
    rw [show (1 : B) = Ideal.Quotient.mk I (1 : A) from rfl]
    rw [Ideal.extendScalarsMkEquivCotangent_mk_tmul]
    simp
  -- basis and e
  obtain ⟨b, hb⟩ := HodgeAtoms.weaklyRegularConormalBasis r hwr
  have hIlist : I = Ideal.ofList (List.ofFn r) := by
    dsimp [I]
    exact HodgeAtoms.koszulSequenceIdeal_eq_functionalRange A r
  let bI : Module.Basis (Fin c) (A ⧸ I) I.Cotangent :=
    Eq.mpr (congrArg (fun J : Ideal A =>
      Module.Basis (Fin c) (A ⧸ J) J.Cotangent) hIlist) b
  let Iidx := ULift.{u} (Fin c)
  let bB : Module.Basis Iidx (A ⧸ I) I.Cotangent := bI.reindex Equiv.ulift.symm
  have hbB_eq (j : Fin c) : bB (ULift.up j) = I.toCotangent (rI j) := by
    rw [Module.Basis.reindex_apply]
    simp only [Equiv.symm_symm]
    change bI j = I.toCotangent (rI j)
    have key : ∀ (J : Ideal A) (h : I = J)
        (B : Module.Basis (Fin c) (A ⧸ J) J.Cotangent) (j : Fin c)
        (hj : B j = J.toCotangent ⟨r j, h ▸ (rI j).2⟩),
        (Eq.mpr (congrArg (fun K : Ideal A =>
          Module.Basis (Fin c) (A ⧸ K) K.Cotangent) h) B) j =
        I.toCotangent (rI j) := by
      intro J h B j hj
      cases h
      exact hj.trans (congrArg I.toCotangent (Subtype.ext rfl))
    exact key (Ideal.ofList (List.ofFn r)) hIlist b j (by simpa using hb j)
  let e_top : (moduleSpecΓFunctor (R := B)).obj N ≅ M :=
    (moduleSpecΓFunctor (R := B)).mapIso β ≪≫ (tilde.isoTop M).symm
  have he_top_s (j : Fin c) : e_top.hom (s j) = bB (ULift.up j) := by
    change (tilde.isoTop M).inv
      (((moduleSpecΓFunctor (R := B)).map β.hom) (s j)) = bB (ULift.up j)
    have h1 : ((moduleSpecΓFunctor (R := B)).map β.hom) (s j) =
        β.hom.val.app (op ⊤) (s j) := rfl
    rw [h1, hs_beta j]
    rw [← tilde.isoTop_hom M]
    rw [Iso.hom_inv_id_apply]
    exact (hbB_eq j).symm
  let b_N_B : Module.Basis Iidx (A ⧸ I)
      ((moduleSpecΓFunctor (R := B)).obj N) :=
    bB.map e_top.symm.toLinearEquiv
  let eRing : B ≃+* Γ((Spec B), ⊤) :=
    (Scheme.ΓSpecIso B).symm.commRingCatIsoToRingEquiv
  letI : Module B (N.val.obj (op ⊤)) := inferInstanceAs
    (Module B ((moduleSpecΓFunctor (R := B)).obj N))
  have hscalar : ∀ (b : B) (x : N.val.obj (op ⊤)),
      eRing b • x = b • x := by
    intro b x
    rfl
  let b_N : Module.Basis Iidx Γ((Spec B), ⊤) (N.val.obj (op ⊤)) :=
    Stacks.Module.Basis.ofRingEquiv eRing hscalar b_N_B
  have hs_N (j : Fin c) : b_N (ULift.up j) = s j := by
    rw [Stacks.Module.Basis.ofRingEquiv_apply]
    dsimp only [b_N_B]
    change e_top.symm.toLinearEquiv (bB (ULift.up j)) = s j
    have hlin : e_top.toLinearEquiv (s j) = bB (ULift.up j) := by
      rw [CategoryTheory.Iso.toLinearEquiv_apply]
      exact he_top_s j
    rw [← CategoryTheory.Iso.toLinearEquiv_symm e_top]
    rw [← hlin]
    exact e_top.toLinearEquiv.symm_apply_apply (s j)
  let s_full : Iidx → N.sections := fun k =>
    (Stacks.SheafOfModules.FiniteTypeKernel.sectionsEquivOfTerminal N
      (Stacks.AlgebraicGeometry.Scheme.isTerminalTop (Spec B))).symm (s k.down)
  have hs_full (k : Iidx) : (s_full k).eval (op ⊤) = b_N k := by
    cases k with
    | up j =>
      dsimp only [s_full]
      change (Stacks.SheafOfModules.FiniteTypeKernel.sectionsEquivOfTerminal N
        (Stacks.AlgebraicGeometry.Scheme.isTerminalTop (Spec B)))
        ((Stacks.SheafOfModules.FiniteTypeKernel.sectionsEquivOfTerminal N
          (Stacks.AlgebraicGeometry.Scheme.isTerminalTop (Spec B))).symm (s j)) = b_N (ULift.up j)
      rw [Equiv.apply_symm_apply]
      exact (hs_N j).symm
  let e_hom : SheafOfModules.free (R := (Spec B).ringCatSheaf) Iidx ⟶ N :=
    N.freeHomEquiv.symm s_full
  let eBasis : M ≅ ModuleCat.of B (Iidx →₀ B) := bB.repr.toModuleIso
  let eTildeFree : tilde M ≅ SheafOfModules.free (R := (Spec B).ringCatSheaf) Iidx :=
    (tilde.functor B).mapIso eBasis ≪≫ AlgebraicGeometry.tildeFinsupp (R := B) Iidx
  let t : SheafOfModules.free (R := (Spec B).ringCatSheaf) Iidx ≅ N :=
    eTildeFree.symm ≪≫ β.symm
  haveI : IsIso e_hom :=
    HodgeAtoms.Stack.isIso_freeHomEquiv_symm_of_basis (Spec B).sheaf
      (Stacks.AlgebraicGeometry.Scheme.isTerminalTop (Spec B)) N t s_full b_N hs_full
  let e : SheafOfModules.free (R := (Spec B).ringCatSheaf) Iidx ≅ N := asIso e_hom
  have he : ∀ j : Fin c,
      (Stacks.AlgebraicGeometry.Scheme.Modules.freeHomEquivAppTop (Spec B) N Iidx
        e.hom (ULift.up j)) = s j := by
    intro j
    change (Stacks.SheafOfModules.FiniteTypeKernel.sectionsEquivOfTerminal N
      (Stacks.AlgebraicGeometry.Scheme.isTerminalTop (Spec B)))
      (N.freeHomEquiv e.hom (ULift.up j)) = s j
    rw [show e.hom = e_hom from rfl]
    rw [show e_hom = N.freeHomEquiv.symm s_full from rfl]
    rw [N.freeHomEquiv.apply_symm_apply]
    dsimp only [s_full]
    exact Equiv.apply_symm_apply
      (Stacks.SheafOfModules.FiniteTypeKernel.sectionsEquivOfTerminal N
        (Stacks.AlgebraicGeometry.Scheme.isTerminalTop (Spec B))) (s j)
  obtain ⟨topN, htopN⟩ :=
    exists_topExteriorPower_iso_helper N c s e he
  let cmp := (pullbackExteriorPowerComparison k c).app E
  haveI : IsIso cmp := inferInstance
  let eE : (pullback k).obj ((SheafOfModules.exteriorPower C.sheaf c).obj E) ≅
      𝟙_ (Spec B).Modules := asIso cmp ≪≫ topN
  refine ⟨eI, eE, ?_⟩
  rw [isOrderedConormalDeterminant_iff]
  refine ⟨heI_eq, ?_⟩
  have heE_cmp : eE.inv ≫ cmp = topN.inv := by
    dsimp only [eE]
    rw [Iso.trans_inv]
    change topN.inv ≫ (asIso cmp).inv ≫ cmp = topN.inv
    change topN.inv ≫ ((asIso cmp).inv ≫ (asIso cmp).hom) = topN.inv
    rw [Iso.inv_hom_id (asIso cmp)]
    exact Category.comp_id topN.inv
  change (eE.inv ≫ (pullbackExteriorPowerComparison k c).app i.conormal.obj).val.app
      (op ⊤) (1 : Γ((Spec B), ⊤)) = _
  rw [show cmp = (pullbackExteriorPowerComparison k c).app E from rfl] at heE_cmp
  change (eE.inv ≫ cmp).val.app (op ⊤) (1 : Γ((Spec B), ⊤)) = _
  rw [heE_cmp]
  erw [← SheafOfModules.exteriorPowerMk_def N (op ⊤) s]
  exact htopN

end

end HodgeAtoms
