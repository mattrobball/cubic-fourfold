module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.stable_map_curve_point_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.stable_map_curve_space_section_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.slice_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.slice_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.test_map
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono.api

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

/-- Two points of a presheaf pullback over a scheme are equal when their projections agree. -/
private theorem presheaf_pullback_ext' {X Y Z : SchemePresheaf.{0}} {f : X ⟶ Z} {g : Y ⟶ Z}
    {W : Scheme.{0}} {p q : (Limits.pullback f g).obj (op W)}
    (hf : (Limits.pullback.fst f g).app (op W) p = (Limits.pullback.fst f g).app (op W) q)
    (hg : (Limits.pullback.snd f g).app (op W) p = (Limits.pullback.snd f g).app (op W) q) :
    p = q := by
  apply yonedaEquiv.symm.injective
  apply Limits.pullback.hom_ext
  · apply yonedaEquiv.injective
    simpa [yonedaEquiv_comp] using hf
  · apply yonedaEquiv.injective
    simpa [yonedaEquiv_comp] using hg

/-- Restricting a 2-fibre-product object `zM ≅ ⟨a, ptv, η⟩` along `w : W ⟶ V` identifies the
restricted 2-fibre-product object `⟨M(w)(a), wz.snd, cell ≪≫ wz.iso⟩` with
`(twoFiberProduct.map p h' w.op).obj zM`. -/
private def twoFiberProduct_map_liftIso {Mabs Babs : SchPseudofunctor.{0}}
    (p : Mabs ⟶ Babs) {T' : Scheme.{0}}
    (h' : (schemeStack T').toSchPseudofunctor ⟶ Babs)
    {V W : Scheme.{0}} (w : W ⟶ V) (v : V ⟶ T')
    (a : Mabs.obj ⟨op V⟩)
    (η : (p.app ⟨op V⟩).toFunctor.obj a ≅
      (h'.app ⟨op V⟩).toFunctor.obj (⟨⟨v⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op V⟩))
    (zM : CategoricalPullback (p.app ⟨op V⟩).toFunctor (h'.app ⟨op V⟩).toFunctor)
    (ezM : zM ≅ ⟨a, ⟨⟨v⟩⟩, η⟩)
    (wz_snd : (schemeStack T').toSchPseudofunctor.obj ⟨op W⟩)
    (ept : ((schemeStack T').toSchPseudofunctor.map w.op.toLoc).toFunctor.obj
      (⟨⟨v⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op V⟩) ≅ wz_snd) :
    let ptv : (schemeStack T').toSchPseudofunctor.obj ⟨op V⟩ := ⟨⟨v⟩⟩
    let cellBase :
        (p.app ⟨op W⟩).toFunctor.obj ((Mabs.map w.op.toLoc).toFunctor.obj a) ≅
          (h'.app ⟨op W⟩).toFunctor.obj wz_snd :=
      (Cat.Hom.toNatIso (p.naturality w.op.toLoc)).app a ≪≫
        (Babs.map w.op.toLoc).toFunctor.mapIso η ≪≫
        ((Cat.Hom.toNatIso (h'.naturality w.op.toLoc)).app ptv).symm ≪≫
        (h'.app ⟨op W⟩).toFunctor.mapIso ept
    let zM_W : CategoricalPullback (p.app ⟨op W⟩).toFunctor (h'.app ⟨op W⟩).toFunctor :=
      ⟨(Mabs.map w.op.toLoc).toFunctor.obj a, wz_snd, cellBase⟩
    zM_W ≅ (TauCeti.Stack.twoFiberProduct.map p h' w.op).obj zM := by
  intro ptv cellBase zM_W
  let fstIso : (Mabs.map w.op.toLoc).toFunctor.obj a ≅
      (Mabs.map w.op.toLoc).toFunctor.obj zM.fst :=
    (Mabs.map w.op.toLoc).toFunctor.mapIso ((CategoricalPullback.π₁ _ _).mapIso ezM.symm)
  let sndIso : wz_snd ≅ ((schemeStack T').toSchPseudofunctor.map w.op.toLoc).toFunctor.obj zM.snd :=
    ept.symm ≪≫
      ((schemeStack T').toSchPseudofunctor.map w.op.toLoc).toFunctor.mapIso
        ((CategoricalPullback.π₂ _ _).mapIso ezM.symm)
  have hw_hom :
      (p.app ⟨op W⟩).toFunctor.map fstIso.hom ≫
        ((TauCeti.Stack.twoFiberProduct.map p h' w.op).obj zM).iso.hom =
      zM_W.iso.hom ≫ (h'.app ⟨op W⟩).toFunctor.map sndIso.hom := by
    have hnat_p :
        (p.app ⟨op W⟩).toFunctor.map ((Mabs.map w.op.toLoc).toFunctor.map ezM.inv.fst) ≫
          ((Cat.Hom.toNatIso (p.naturality w.op.toLoc)).app zM.fst).hom =
        ((Cat.Hom.toNatIso (p.naturality w.op.toLoc)).app a).hom ≫
          (Babs.map w.op.toLoc).toFunctor.map ((p.app ⟨op V⟩).toFunctor.map ezM.inv.fst) :=
      (p.naturality w.op.toLoc).hom.toNatTrans.naturality ezM.inv.fst
    have hnat_h' :
        (Babs.map w.op.toLoc).toFunctor.map ((h'.app ⟨op V⟩).toFunctor.map ezM.inv.snd) ≫
          ((Cat.Hom.toNatIso (h'.naturality w.op.toLoc)).app zM.snd).inv =
        ((Cat.Hom.toNatIso (h'.naturality w.op.toLoc)).app ptv).inv ≫
          (h'.app ⟨op W⟩).toFunctor.map
            (((schemeStack T').toSchPseudofunctor.map w.op.toLoc).toFunctor.map ezM.inv.snd) :=
      (h'.naturality w.op.toLoc).inv.toNatTrans.naturality ezM.inv.snd
    have hez : (p.app ⟨op V⟩).toFunctor.map ezM.inv.fst ≫ zM.iso.hom =
        η.hom ≫ (h'.app ⟨op V⟩).toFunctor.map ezM.inv.snd := ezM.inv.w
    have hB_ez :
        (Babs.map w.op.toLoc).toFunctor.map ((p.app ⟨op V⟩).toFunctor.map ezM.inv.fst) ≫
          (Babs.map w.op.toLoc).toFunctor.map zM.iso.hom =
        (Babs.map w.op.toLoc).toFunctor.map η.hom ≫
          (Babs.map w.op.toLoc).toFunctor.map ((h'.app ⟨op V⟩).toFunctor.map ezM.inv.snd) := by
      rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, hez]
    have hfst : fstIso.hom = (Mabs.map w.op.toLoc).toFunctor.map ezM.inv.fst := rfl
    have hsnd : sndIso.hom =
        ept.inv ≫ ((schemeStack T').toSchPseudofunctor.map w.op.toLoc).toFunctor.map ezM.inv.snd := rfl
    rw [hfst, hsnd]
    dsimp only [zM_W, cellBase, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
      TauCeti.Stack.twoFiberProduct.map, TauCeti.Stack.twoFiberProduct.mapIso]
    simp only [CategoryTheory.Functor.map_comp, Category.assoc]
    rw [← CategoryTheory.Functor.map_comp_assoc, ept.hom_inv_id, CategoryTheory.Functor.map_id,
      Category.id_comp]
    rw [← Category.assoc ((p.app ⟨op W⟩).toFunctor.map _), hnat_p, Category.assoc,
      ← Category.assoc ((Babs.map w.op.toLoc).toFunctor.map _), hB_ez, Category.assoc, hnat_h']
  have hw_inv :
      (p.app ⟨op W⟩).toFunctor.map fstIso.inv ≫ zM_W.iso.hom =
      ((TauCeti.Stack.twoFiberProduct.map p h' w.op).obj zM).iso.hom ≫
        (h'.app ⟨op W⟩).toFunctor.map sndIso.inv := by
    have h1 := congrArg (fun g => (p.app ⟨op W⟩).toFunctor.map fstIso.inv ≫ g ≫
      (h'.app ⟨op W⟩).toFunctor.map sndIso.inv) hw_hom.symm
    have hL : (p.app ⟨op W⟩).toFunctor.map fstIso.inv ≫
        (zM_W.iso.hom ≫ (h'.app ⟨op W⟩).toFunctor.map sndIso.hom) ≫
          (h'.app ⟨op W⟩).toFunctor.map sndIso.inv =
        (p.app ⟨op W⟩).toFunctor.map fstIso.inv ≫ zM_W.iso.hom := by
      rw [Category.assoc zM_W.iso.hom, ← CategoryTheory.Functor.map_comp, sndIso.hom_inv_id,
        CategoryTheory.Functor.map_id, Category.comp_id]
    have hR : (p.app ⟨op W⟩).toFunctor.map fstIso.inv ≫
        ((p.app ⟨op W⟩).toFunctor.map fstIso.hom ≫
          ((TauCeti.Stack.twoFiberProduct.map p h' w.op).obj zM).iso.hom) ≫
          (h'.app ⟨op W⟩).toFunctor.map sndIso.inv =
        ((TauCeti.Stack.twoFiberProduct.map p h' w.op).obj zM).iso.hom ≫
          (h'.app ⟨op W⟩).toFunctor.map sndIso.inv := by
      have hf : (p.app ⟨op W⟩).toFunctor.map fstIso.inv ≫
          (p.app ⟨op W⟩).toFunctor.map fstIso.hom = 𝟙 _ := by
        rw [← CategoryTheory.Functor.map_comp, fstIso.inv_hom_id, CategoryTheory.Functor.map_id]
      have hmid' :
          (p.app ⟨op W⟩).toFunctor.map fstIso.inv ≫
            (p.app ⟨op W⟩).toFunctor.map fstIso.hom ≫
              ((TauCeti.Stack.twoFiberProduct.map p h' w.op).obj zM).iso.hom =
          ((TauCeti.Stack.twoFiberProduct.map p h' w.op).obj zM).iso.hom :=
        (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hf).trans (Category.id_comp _))
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hmid')
    exact hL.symm.trans (h1.trans hR)
  exact
    { hom := { fst := fstIso.hom, snd := sndIso.hom, w := hw_hom }
      inv := { fst := fstIso.inv, snd := sndIso.inv, w := hw_inv }
      hom_inv_id := by
        ext
        · exact fstIso.hom_inv_id
        · exact sndIso.hom_inv_id
      inv_hom_id := by
        ext
        · exact fstIso.inv_hom_id
        · exact sndIso.inv_hom_id }

/-- Reassociating the inverse of a 5-fold isomorphism composition whose last factor is `i₅.symm`. -/
private theorem iso_trans_four_inv {C : Type*} [Category* C]
    {A B₁ B₂ B₃ B₄ D : C}
    (i₁ : A ≅ B₁) (i₂ : B₁ ≅ B₂) (i₃ : B₂ ≅ B₃) (i₄ : B₃ ≅ B₄) (i₅ : D ≅ B₄) :
    (i₁ ≪≫ i₂ ≪≫ i₃ ≪≫ i₄).inv = i₅.inv ≫ (i₁ ≪≫ i₂ ≪≫ i₃ ≪≫ i₄ ≪≫ i₅.symm).inv := by
  simp only [Iso.trans_inv, Iso.symm_inv, Category.assoc, Iso.inv_hom_id_assoc]

/-- Base-projection identity for a slice lift of a 2-fibre-product object, with arbitrary
`Mabs : SchPseudofunctor.{0}` (avoiding any `sliceExtension` reduction on `Mabs`). -/
private theorem sliceLift_base_of_fibre_anyM {S : Scheme.{0}}
    {M₀ B₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {Mabs : SchPseudofunctor.{0}}
    (iM : M₀ ⟶ (Over.forget S).op.toPseudofunctor.comp Mabs)
    (iB : B₀ ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension B₀))
    (hB : IsSliceInclusion.{1, 0, 0, 1} B₀ iB) (p₀ : M₀ ⟶ B₀)
    (p : Mabs ⟶ sliceExtension B₀)
    (ip : iM ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft p ≅ p₀ ≫ iB)
    {T : Scheme.{0}} (t : (schemeStack T).toSchPseudofunctor ⟶ sliceExtension B₀)
    (x₀ : (schemeStack T).toSchPseudofunctor.obj ⟨op T⟩) {W : Scheme.{0}} (a : W ⟶ T)
    (z : CategoricalPullback (p.app ⟨op W⟩).toFunctor (t.app ⟨op W⟩).toFunctor)
    (h : ((schemeStack T).toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x₀ = z.snd)
    (k : W ⟶ S) (u : M₀.obj ⟨op (Over.mk k)⟩)
    (e : (iM.app ⟨op (Over.mk k)⟩).toFunctor.obj u ≅ z.fst) :
    a ≫ SliceExtension.g ((t.app ⟨op T⟩).toFunctor.obj x₀) = k := by
  have s1 : SliceExtension.g ((iB.app ⟨op (Over.mk k)⟩).toFunctor.obj
      ((p₀.app ⟨op (Over.mk k)⟩).toFunctor.obj u)) = k :=
    sliceLift_base iB hB k _ (Iso.refl _)
  have s2 : SliceExtension.g ((p.app ⟨op W⟩).toFunctor.obj
        ((iM.app ⟨op (Over.mk k)⟩).toFunctor.obj u)) =
      SliceExtension.g ((iB.app ⟨op (Over.mk k)⟩).toFunctor.obj
        ((p₀.app ⟨op (Over.mk k)⟩).toFunctor.obj u)) :=
    SliceExtension.g_eq_of_hom ((ip.hom.as.app ⟨op (Over.mk k)⟩).toNatTrans.app u)
  have s3 := SliceExtension.g_eq_of_hom ((p.app ⟨op W⟩).toFunctor.map e.hom)
  have s4 := SliceExtension.g_eq_of_hom z.iso.hom
  have s5 : SliceExtension.g ((t.app ⟨op W⟩).toFunctor.obj z.snd) =
      SliceExtension.g ((((sliceExtension B₀).map a.op.toLoc).toFunctor).obj
        ((t.app ⟨op T⟩).toFunctor.obj x₀)) := by
    rw [← h]
    exact SliceExtension.g_eq_of_hom ((t.naturality a.op.toLoc).hom.toNatTrans.app x₀)
  exact (sliceExtension_g_map a _).symm.trans
    (s5.symm.trans (s4.symm.trans (s3.symm.trans (s2.trans s1))))

set_option backward.isDefEq.respectTransparency false in
/-- Abstract compatibility of `fibreCurveComparison ≫ liftCurveComparison` across the
tautological-curve cell `hm_cell`: composing the moduli-side comparison `cmp_M` with the
curve isomorphism `m.hom` equals the curve-side comparison `cmp_C`. -/
private theorem cmp_comp_m_eq_cmpC {S : Scheme.{0}} {n : ℕ}
    {M₀ C₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {Mabs Cabs Babs : SchPseudofunctor.{0}}
    (p₀ : M₀ ⟶ prestableCurveStack n S)
    (q₀ : C₀ ⟶ prestableCurveStack n S)
    (iM : M₀ ⟶ (Over.forget S).op.toPseudofunctor.comp Mabs)
    (iC : C₀ ⟶ (Over.forget S).op.toPseudofunctor.comp Cabs)
    (iB : prestableCurveStack n S ⟶ (Over.forget S).op.toPseudofunctor.comp Babs)
    (p : Mabs ⟶ Babs) (q : Cabs ⟶ Babs) (bCurve : Babs ⟶ markedCurveStack.{0} n)
    (ib : iB ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft bCurve ≅
      𝟙 (prestableCurveStack n S))
    (ip : iM ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft p ≅ p₀ ≫ iB)
    (iq : iC ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft q ≅ q₀ ≫ iB)
    {T' : Scheme.{0}} (h' : (schemeStack T').toSchPseudofunctor ⟶ Babs)
    (x₀ : (schemeStack T').toSchPseudofunctor.obj ⟨op T'⟩)
    {W : Scheme.{0}} (kW : W ⟶ S) (vW : W ⟶ T')
    (wz : CategoricalPullback (q.app ⟨op W⟩).toFunctor (h'.app ⟨op W⟩).toFunctor)
    (hW_snd : ((schemeStack T').toSchPseudofunctor.map vW.op.toLoc).toFunctor.obj x₀ = wz.snd)
    (pt_fst : Mabs.obj ⟨op W⟩)
    (pt_iso : (p.app ⟨op W⟩).toFunctor.obj pt_fst ≅ (q.app ⟨op W⟩).toFunctor.obj wz.fst)
    (y : CategoricalPullback (p.app ⟨op W⟩).toFunctor (q.app ⟨op W⟩).toFunctor)
    (eU_inv : ({ fst := pt_fst, snd := wz.fst, iso := pt_iso } :
      CategoricalPullback (p.app ⟨op W⟩).toFunctor (q.app ⟨op W⟩).toFunctor) ⟶ y)
    (uM : M₀.obj ⟨op (Over.mk kW)⟩) (uC : C₀.obj ⟨op (Over.mk kW)⟩)
    (eπ_hom : y.fst ⟶ (iM.app ⟨op (Over.mk kW)⟩).toFunctor.obj uM)
    (ep'_hom : y.snd ⟶ (iC.app ⟨op (Over.mk kW)⟩).toFunctor.obj uC)
    (m : (p₀.app ⟨op (Over.mk kW)⟩).toFunctor.obj uM ⟶
      (q₀.app ⟨op (Over.mk kW)⟩).toFunctor.obj uC)
    (hm_cell :
      y.iso.hom ≫ (q.app ⟨op W⟩).toFunctor.map ep'_hom ≫
        (iq.hom.as.app ⟨op (Over.mk kW)⟩).toNatTrans.app uC =
      (p.app ⟨op W⟩).toFunctor.map eπ_hom ≫
        (ip.hom.as.app ⟨op (Over.mk kW)⟩).toNatTrans.app uM ≫
        (iB.app ⟨op (Over.mk kW)⟩).toFunctor.map m)
    (zM_iso : (p.app ⟨op W⟩).toFunctor.obj pt_fst ≅ (h'.app ⟨op W⟩).toFunctor.obj wz.snd)
    (hzM_iso : zM_iso.inv = wz.iso.inv ≫ pt_iso.inv)
    (eM_W : (iM.app ⟨op (Over.mk kW)⟩).toFunctor.obj uM ≅ pt_fst)
    (heM_inv : eM_W.inv = eU_inv.fst ≫ eπ_hom)
    (eC_W : (iC.app ⟨op (Over.mk kW)⟩).toFunctor.obj uC ≅ wz.fst)
    (heC_inv : eC_W.inv = eU_inv.snd ≫ ep'_hom) :
    (fibreCurveComparison p bCurve h' vW x₀
      ({ fst := pt_fst, snd := wz.snd, iso := zM_iso } :
        CategoricalPullback (p.app ⟨op W⟩).toFunctor (h'.app ⟨op W⟩).toFunctor) hW_snd ≫
      (bCurve.app ⟨op W⟩).toFunctor.map ((p.app ⟨op W⟩).toFunctor.map eM_W.inv) ≫
      liftCurveComparison p₀ iM iB p bCurve ib ip (s := ⟨op (Over.mk kW)⟩) uM) ≫ m =
    fibreCurveComparison q bCurve h' vW x₀ wz hW_snd ≫
      (bCurve.app ⟨op W⟩).toFunctor.map ((q.app ⟨op W⟩).toFunctor.map eC_W.inv) ≫
      liftCurveComparison q₀ iC iB q bCurve ib iq (s := ⟨op (Over.mk kW)⟩) uC := by
  have hmid : zM_iso.inv ≫ (p.app ⟨op W⟩).toFunctor.map eM_W.inv ≫
      (ip.hom.as.app ⟨op (Over.mk kW)⟩).toNatTrans.app uM ≫
      (iB.app ⟨op (Over.mk kW)⟩).toFunctor.map m =
      wz.iso.inv ≫ (q.app ⟨op W⟩).toFunctor.map eC_W.inv ≫
        (iq.hom.as.app ⟨op (Over.mk kW)⟩).toNatTrans.app uC := by
    have hp_comp : (p.app ⟨op W⟩).toFunctor.map eM_W.inv =
        (p.app ⟨op W⟩).toFunctor.map eU_inv.fst ≫ (p.app ⟨op W⟩).toFunctor.map eπ_hom :=
      (congrArg (p.app ⟨op W⟩).toFunctor.map heM_inv).trans
        ((p.app ⟨op W⟩).toFunctor.map_comp eU_inv.fst eπ_hom)
    have hq_comp : (q.app ⟨op W⟩).toFunctor.map eC_W.inv =
        (q.app ⟨op W⟩).toFunctor.map eU_inv.snd ≫ (q.app ⟨op W⟩).toFunctor.map ep'_hom :=
      (congrArg (q.app ⟨op W⟩).toFunctor.map heC_inv).trans
        ((q.app ⟨op W⟩).toFunctor.map_comp eU_inv.snd ep'_hom)
    rw [hzM_iso, hp_comp, hq_comp]
    have heU_w : pt_iso.inv ≫ (p.app ⟨op W⟩).toFunctor.map eU_inv.fst =
        (q.app ⟨op W⟩).toFunctor.map eU_inv.snd ≫ y.iso.inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, ← eU_inv.w, Category.assoc, y.iso.hom_inv_id,
        Category.comp_id]
    calc (wz.iso.inv ≫ pt_iso.inv) ≫
          ((p.app ⟨op W⟩).toFunctor.map eU_inv.fst ≫ (p.app ⟨op W⟩).toFunctor.map eπ_hom) ≫
          (ip.hom.as.app ⟨op (Over.mk kW)⟩).toNatTrans.app uM ≫
          (iB.app ⟨op (Over.mk kW)⟩).toFunctor.map m
        = wz.iso.inv ≫ (pt_iso.inv ≫ (p.app ⟨op W⟩).toFunctor.map eU_inv.fst) ≫
            ((p.app ⟨op W⟩).toFunctor.map eπ_hom ≫
              (ip.hom.as.app ⟨op (Over.mk kW)⟩).toNatTrans.app uM ≫
              (iB.app ⟨op (Over.mk kW)⟩).toFunctor.map m) := by
          simp only [Category.assoc]
      _ = wz.iso.inv ≫ ((q.app ⟨op W⟩).toFunctor.map eU_inv.snd ≫ y.iso.inv) ≫
            (y.iso.hom ≫ (q.app ⟨op W⟩).toFunctor.map ep'_hom ≫
              (iq.hom.as.app ⟨op (Over.mk kW)⟩).toNatTrans.app uC) := by
          rw [heU_w, ← hm_cell]
      _ = wz.iso.inv ≫ ((q.app ⟨op W⟩).toFunctor.map eU_inv.snd ≫
            (q.app ⟨op W⟩).toFunctor.map ep'_hom) ≫
            (iq.hom.as.app ⟨op (Over.mk kW)⟩).toNatTrans.app uC := by
          simp only [Category.assoc, Iso.inv_hom_id_assoc]
  have hib_nat :
      (bCurve.app ⟨op W⟩).toFunctor.map ((iB.app ⟨op (Over.mk kW)⟩).toFunctor.map m) ≫
        (ib.hom.as.app ⟨op (Over.mk kW)⟩).toNatTrans.app ((q₀.app ⟨op (Over.mk kW)⟩).toFunctor.obj uC) =
      (ib.hom.as.app ⟨op (Over.mk kW)⟩).toNatTrans.app ((p₀.app ⟨op (Over.mk kW)⟩).toFunctor.obj uM) ≫
        m :=
    (ib.hom.as.app ⟨op (Over.mk kW)⟩).toNatTrans.naturality m
  have hb :
      (bCurve.app ⟨op W⟩).toFunctor.map zM_iso.inv ≫
        (bCurve.app ⟨op W⟩).toFunctor.map ((p.app ⟨op W⟩).toFunctor.map eM_W.inv) ≫
        (bCurve.app ⟨op W⟩).toFunctor.map ((ip.hom.as.app ⟨op (Over.mk kW)⟩).toNatTrans.app uM) ≫
        (bCurve.app ⟨op W⟩).toFunctor.map ((iB.app ⟨op (Over.mk kW)⟩).toFunctor.map m) =
      (bCurve.app ⟨op W⟩).toFunctor.map wz.iso.inv ≫
        (bCurve.app ⟨op W⟩).toFunctor.map ((q.app ⟨op W⟩).toFunctor.map eC_W.inv) ≫
        (bCurve.app ⟨op W⟩).toFunctor.map ((iq.hom.as.app ⟨op (Over.mk kW)⟩).toNatTrans.app uC) := by
    have h0 := congrArg (bCurve.app ⟨op W⟩).toFunctor.map hmid
    have hL1 := (bCurve.app ⟨op W⟩).toFunctor.map_comp zM_iso.inv
      ((p.app ⟨op W⟩).toFunctor.map eM_W.inv ≫
        (ip.hom.as.app ⟨op (Over.mk kW)⟩).toNatTrans.app uM ≫
        (iB.app ⟨op (Over.mk kW)⟩).toFunctor.map m)
    have hL2 := (bCurve.app ⟨op W⟩).toFunctor.map_comp ((p.app ⟨op W⟩).toFunctor.map eM_W.inv)
      ((ip.hom.as.app ⟨op (Over.mk kW)⟩).toNatTrans.app uM ≫
        (iB.app ⟨op (Over.mk kW)⟩).toFunctor.map m)
    have hL3 := (bCurve.app ⟨op W⟩).toFunctor.map_comp
      ((ip.hom.as.app ⟨op (Over.mk kW)⟩).toNatTrans.app uM)
      ((iB.app ⟨op (Over.mk kW)⟩).toFunctor.map m)
    have hR1 := (bCurve.app ⟨op W⟩).toFunctor.map_comp wz.iso.inv
      ((q.app ⟨op W⟩).toFunctor.map eC_W.inv ≫
        (iq.hom.as.app ⟨op (Over.mk kW)⟩).toNatTrans.app uC)
    have hR2 := (bCurve.app ⟨op W⟩).toFunctor.map_comp ((q.app ⟨op W⟩).toFunctor.map eC_W.inv)
      ((iq.hom.as.app ⟨op (Over.mk kW)⟩).toNatTrans.app uC)
    rw [hL1, hL2, hL3, hR1, hR2] at h0
    exact h0
  have htail :
      ((bCurve.app ⟨op W⟩).toFunctor.map zM_iso.inv ≫
        (bCurve.app ⟨op W⟩).toFunctor.map ((p.app ⟨op W⟩).toFunctor.map eM_W.inv) ≫
        (bCurve.app ⟨op W⟩).toFunctor.map ((ip.hom.as.app ⟨op (Over.mk kW)⟩).toNatTrans.app uM) ≫
        (ib.hom.as.app ⟨op (Over.mk kW)⟩).toNatTrans.app ((p₀.app ⟨op (Over.mk kW)⟩).toFunctor.obj uM)) ≫
        m =
      (bCurve.app ⟨op W⟩).toFunctor.map wz.iso.inv ≫
        (bCurve.app ⟨op W⟩).toFunctor.map ((q.app ⟨op W⟩).toFunctor.map eC_W.inv) ≫
        (bCurve.app ⟨op W⟩).toFunctor.map ((iq.hom.as.app ⟨op (Over.mk kW)⟩).toNatTrans.app uC) ≫
        (ib.hom.as.app ⟨op (Over.mk kW)⟩).toNatTrans.app ((q₀.app ⟨op (Over.mk kW)⟩).toFunctor.obj uC) := by
    let f1 := (bCurve.app ⟨op W⟩).toFunctor.map zM_iso.inv
    let f2 := (bCurve.app ⟨op W⟩).toFunctor.map ((p.app ⟨op W⟩).toFunctor.map eM_W.inv)
    let f3 := (bCurve.app ⟨op W⟩).toFunctor.map ((ip.hom.as.app ⟨op (Over.mk kW)⟩).toNatTrans.app uM)
    let f4 := (ib.hom.as.app ⟨op (Over.mk kW)⟩).toNatTrans.app ((p₀.app ⟨op (Over.mk kW)⟩).toFunctor.obj uM)
    let g4 := (bCurve.app ⟨op W⟩).toFunctor.map ((iB.app ⟨op (Over.mk kW)⟩).toFunctor.map m)
    let ibC := (ib.hom.as.app ⟨op (Over.mk kW)⟩).toNatTrans.app ((q₀.app ⟨op (Over.mk kW)⟩).toFunctor.obj uC)
    have hstep1 : (f1 ≫ f2 ≫ f3 ≫ f4) ≫ m = f1 ≫ f2 ≫ f3 ≫ (f4 ≫ m) :=
      (Category.assoc _ _ _).trans (congrArg (f1 ≫ ·)
        ((Category.assoc _ _ _).trans (congrArg (f2 ≫ ·) (Category.assoc _ _ _))))
    have hstep2 : f1 ≫ f2 ≫ f3 ≫ (f4 ≫ m) = f1 ≫ f2 ≫ f3 ≫ (g4 ≫ ibC) :=
      congrArg (fun r => f1 ≫ f2 ≫ f3 ≫ r) hib_nat.symm
    have hstep3 : f1 ≫ f2 ≫ f3 ≫ (g4 ≫ ibC) = (f1 ≫ f2 ≫ f3 ≫ g4) ≫ ibC :=
      ((Category.assoc _ _ _).trans (congrArg (f1 ≫ ·)
        ((Category.assoc _ _ _).trans (congrArg (f2 ≫ ·) (Category.assoc _ _ _))))).symm
    have hstep4 : (f1 ≫ f2 ≫ f3 ≫ g4) ≫ ibC =
        ((bCurve.app ⟨op W⟩).toFunctor.map wz.iso.inv ≫
          (bCurve.app ⟨op W⟩).toFunctor.map ((q.app ⟨op W⟩).toFunctor.map eC_W.inv) ≫
          (bCurve.app ⟨op W⟩).toFunctor.map ((iq.hom.as.app ⟨op (Over.mk kW)⟩).toNatTrans.app uC)) ≫ ibC :=
      congrArg (· ≫ ibC) hb
    have hstep5 :
        ((bCurve.app ⟨op W⟩).toFunctor.map wz.iso.inv ≫
          (bCurve.app ⟨op W⟩).toFunctor.map ((q.app ⟨op W⟩).toFunctor.map eC_W.inv) ≫
          (bCurve.app ⟨op W⟩).toFunctor.map ((iq.hom.as.app ⟨op (Over.mk kW)⟩).toNatTrans.app uC)) ≫ ibC =
        (bCurve.app ⟨op W⟩).toFunctor.map wz.iso.inv ≫
          (bCurve.app ⟨op W⟩).toFunctor.map ((q.app ⟨op W⟩).toFunctor.map eC_W.inv) ≫
          (bCurve.app ⟨op W⟩).toFunctor.map ((iq.hom.as.app ⟨op (Over.mk kW)⟩).toNatTrans.app uC) ≫ ibC :=
      (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))
    exact hstep1.trans (hstep2.trans (hstep3.trans (hstep4.trans hstep5)))
  rw [fibreCurveComparison_def, fibreCurveComparison_def,
    liftCurveComparison_def, liftCurveComparison_def]
  let a0 := ((h' ≫ bCurve).naturality vW.op.toLoc).inv.toNatTrans.app x₀
  let a1 := ((h' ≫ bCurve).app ⟨op W⟩).toFunctor.map (eqToHom hW_snd)
  let hhead := congrArg ((a0 ≫ a1) ≫ ·) htail
  have hL :
      (((a0 ≫ a1 ≫ (bCurve.app ⟨op W⟩).toFunctor.map zM_iso.inv) ≫
          (bCurve.app ⟨op W⟩).toFunctor.map ((p.app ⟨op W⟩).toFunctor.map eM_W.inv) ≫
          (bCurve.app ⟨op W⟩).toFunctor.map ((ip.hom.as.app ⟨op (Over.mk kW)⟩).toNatTrans.app uM) ≫
          (ib.hom.as.app ⟨op (Over.mk kW)⟩).toNatTrans.app ((p₀.app ⟨op (Over.mk kW)⟩).toFunctor.obj uM)) ≫
        m) =
      (a0 ≫ a1) ≫
        (((bCurve.app ⟨op W⟩).toFunctor.map zM_iso.inv ≫
          (bCurve.app ⟨op W⟩).toFunctor.map ((p.app ⟨op W⟩).toFunctor.map eM_W.inv) ≫
          (bCurve.app ⟨op W⟩).toFunctor.map ((ip.hom.as.app ⟨op (Over.mk kW)⟩).toNatTrans.app uM) ≫
          (ib.hom.as.app ⟨op (Over.mk kW)⟩).toNatTrans.app ((p₀.app ⟨op (Over.mk kW)⟩).toFunctor.obj uM)) ≫
        m) := by
    have h1 : (a0 ≫ a1 ≫ (bCurve.app ⟨op W⟩).toFunctor.map zM_iso.inv) =
        (a0 ≫ a1) ≫ (bCurve.app ⟨op W⟩).toFunctor.map zM_iso.inv :=
      (Category.assoc _ _ _).symm
    exact (congrArg (fun r => (r ≫ _) ≫ m) h1).trans
      ((congrArg (· ≫ m) (Category.assoc _ _ _)).trans (Category.assoc _ _ _))
  have hR :
      (a0 ≫ a1) ≫
        ((bCurve.app ⟨op W⟩).toFunctor.map wz.iso.inv ≫
          (bCurve.app ⟨op W⟩).toFunctor.map ((q.app ⟨op W⟩).toFunctor.map eC_W.inv) ≫
          (bCurve.app ⟨op W⟩).toFunctor.map ((iq.hom.as.app ⟨op (Over.mk kW)⟩).toNatTrans.app uC) ≫
          (ib.hom.as.app ⟨op (Over.mk kW)⟩).toNatTrans.app ((q₀.app ⟨op (Over.mk kW)⟩).toFunctor.obj uC)) =
      (a0 ≫ a1 ≫ (bCurve.app ⟨op W⟩).toFunctor.map wz.iso.inv) ≫
        (bCurve.app ⟨op W⟩).toFunctor.map ((q.app ⟨op W⟩).toFunctor.map eC_W.inv) ≫
        (bCurve.app ⟨op W⟩).toFunctor.map ((iq.hom.as.app ⟨op (Over.mk kW)⟩).toNatTrans.app uC) ≫
        (ib.hom.as.app ⟨op (Over.mk kW)⟩).toNatTrans.app ((q₀.app ⟨op (Over.mk kW)⟩).toFunctor.obj uC) := by
    have h1 : (a0 ≫ a1) ≫ (bCurve.app ⟨op W⟩).toFunctor.map wz.iso.inv =
        a0 ≫ a1 ≫ (bCurve.app ⟨op W⟩).toFunctor.map wz.iso.inv :=
      Category.assoc _ _ _
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h1)
  exact hL.trans (hhead.trans hR)

set_option backward.isDefEq.respectTransparency false in
/-- Transporting a section of `uC` along an isomorphism `m.inv : q₀(uC) ⟶ p₀(uM)` produces a
section of `p₀(uM)`. -/
theorem section_transport_id {n : ℕ} {S : Scheme.{0}}
    {M₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (p₀ : M₀ ⟶ prestableCurveStack n S)
    {W : Scheme.{0}} (kW : W ⟶ S)
    (uM : M₀.obj ⟨op (Over.mk kW)⟩)
    (uC : ((universalPrestableCurve.{0} n).over S).obj ⟨op (Over.mk kW)⟩)
    (m : (p₀.app ⟨op (Over.mk kW)⟩).toFunctor.obj uM ≅
      (((universalPrestableCurve.{0} n).projectionOver S).app
        ⟨op (Over.mk kW)⟩).toFunctor.obj uC) :
    (uC.val.section_ ≫ (MarkedCurveSections.familyHom m.inv).left) ≫
      (MarkedCurveSections.familyOf ((p₀.app ⟨op (Over.mk kW)⟩).toFunctor.obj uM)).space.hom =
    𝟙 (AlgSpace.ofScheme.obj W) := by
  rw [Category.assoc, Over.w (MarkedCurveSections.familyHom m.inv)]
  exact uC.val.id

set_option backward.isDefEq.respectTransparency false in
/-- On a tautological-curve object `x` over `Over.mk kW`, if `m : p₀(x.fst) ≅ q₀(x.snd)` satisfies
the `hCell` family identity, then `universalTargetMorphism` at `x` equals `smallCurveMap` at
`x.fst` evaluated on the transported section `x.snd.val.section_ ≫ (familyHom m.inv).left`. -/
theorem universalTarget_point_eq_smallCurveMap_of_hCell
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    [hClosed : (degreeStableMapProperty Y n β).IsClosedUnderMapObj]
    (p₀ : (degreeStableMapProperty Y n β).fullsubcategory ⟶
      prestableCurveStack n (Spec (.of ℂ)))
    (mp : liftStrongTrans.{1} p₀ ≫
        markedCurveStackLiftToFamilies n (Spec (.of ℂ)) ≅
      degreeForgetfulMorphism Y n β)
    {W : Scheme.{0}} (kW : W ⟶ Spec (.of ℂ))
    (x : (tautologicalCurve Y n β).1.obj ⟨op (Over.mk kW)⟩)
    (m : (p₀.app ⟨op (Over.mk kW)⟩).toFunctor.obj x.fst ≅
      (((universalPrestableCurve.{0} n).projectionOver (Spec (.of ℂ))).app
        ⟨op (Over.mk kW)⟩).toFunctor.obj x.snd)
    (hm_fam :
      ((markedCurveStackLiftToFamilies n (Spec (.of ℂ))).app ⟨op (Over.mk kW)⟩).toFunctor.map
          (ULiftHom.up.map m.hom) =
        (mp.hom.as.app ⟨op (Over.mk kW)⟩).toNatTrans.app x.fst ≫ x.iso.hom) :
    let tW : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ := ⟨op (Over.mk kW)⟩
    let qpt : AlgSpace.ofScheme.obj W ⟶
        (MarkedCurveSections.familyOf
          ((p₀.app tW).toFunctor.obj x.fst)).space.left :=
      x.snd.val.section_ ≫ (MarkedCurveSections.familyHom m.inv).left
    universalTargetCodomainPoint Y
        (((universalTargetMorphism Y n β).app tW).toFunctor.obj x) =
      (smallCurveMap (sY := Y.structureMap) (S := Spec (.of ℂ)) (Y := Y.scheme)
        (degreeStableMapProperty Y n β) p₀ mp (s := tW) x.fst).app (op W)
        (qpt.hom.app (op W) (𝟙 W)) := by
  intro tW qpt
  let L := ((markedCurveStackLiftToFamilies n (Spec (.of ℂ))).app tW).toFunctor
  have hm_fam' : L.map (ULiftHom.up.map m.hom) = (mp.hom.as.app tW).toNatTrans.app x.fst ≫ x.iso.hom :=
    hm_fam
  have hinv_eq :
      x.iso.inv = L.map (ULiftHom.up.map m.inv) ≫ (mp.hom.as.app tW).toNatTrans.app x.fst := by
    have h1 := congrArg (fun φ => L.map (ULiftHom.up.map m.inv) ≫ φ ≫ x.iso.inv) hm_fam'
    simp only [Category.assoc] at h1
    rw [x.iso.hom_inv_id, Category.comp_id, ← L.map_comp_assoc, ← ULiftHom.up.map_comp,
      m.inv_hom_id, ULiftHom.up.map_id, L.map_id, Category.id_comp] at h1
    exact h1
  have hinv_left :
      x.iso.inv.hom.iso.hom.1.left.hom =
        (MarkedCurveSections.familyHom m.inv).left.hom ≫
          ((mp.hom.as.app tW).toNatTrans.app x.fst).hom.iso.hom.1.left.hom := by
    have h2 := congrArg (fun φ => φ.hom.iso.hom.1.left.hom) hinv_eq
    have hLcomp :
        ((L.map (ULiftHom.up.map m.inv) ≫ (mp.hom.as.app tW).toNatTrans.app x.fst).hom.iso.hom).1.left.hom =
        (L.map (ULiftHom.up.map m.inv)).hom.iso.hom.1.left.hom ≫
          ((mp.hom.as.app tW).toNatTrans.app x.fst).hom.iso.hom.1.left.hom := by
      have hc :
          ((L.map (ULiftHom.up.map m.inv) ≫ (mp.hom.as.app tW).toNatTrans.app x.fst).hom.iso.hom).1.left.hom =
          ((L.map (ULiftHom.up.map m.inv)).hom.iso.hom ≫
            ((mp.hom.as.app tW).toNatTrans.app x.fst).hom.iso.hom).1.left.hom := rfl
      rw [hc, MarkedCurveFamily.comp_left_hom]
    have hLfam :
        (L.map (ULiftHom.up.map m.inv)).hom.iso.hom.1.left.hom =
          (MarkedCurveSections.familyHom m.inv).left.hom := rfl
    exact h2.trans (hLcomp.trans (congrArg (· ≫ _) hLfam))
  dsimp only [universalTargetMorphism, universalTargetMorphismApp, Functor.toCatHom_toFunctor]
  rw [universalTargetCodomainPoint_of_ulift, smallCurveMap_def]
  apply yoneda.map_injective
  rw [yoneda.map_comp, yoneda.map_preimage, hinv_left, Category.assoc]
  apply yonedaEquiv.injective
  change (qpt.hom ≫ (((mp.hom.as.app tW).toNatTrans.app x.fst).hom.iso.hom.1.left.hom ≫
      yoneda.map (x.fst.obj.of.obj.map ≫ Limits.pullback.fst Y.structureMap kW))).app (op W) (𝟙 W) = _
  simp only [yonedaEquiv_apply, NatTrans.comp_app, ConcreteCategory.comp_apply, yoneda_map_app]
  exact (Category.id_comp _).symm

set_option backward.isDefEq.respectTransparency false in
/-- Evaluating `liftCurveMap` at a pullback point `pt_D` over `(w, eR.hom z)` via restriction
along `w` and a comparison triangle `hcmp_tri` relating the moduli-side and curve-side
comparisons through `m`. -/
private theorem liftCurveMap_eval_of_cmp_tri
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    [hClosed : (degreeStableMapProperty Y n β).IsClosedUnderMapObj]
    (p₀ : (degreeStableMapProperty Y n β).fullsubcategory ⟶
      prestableCurveStack n (Spec (.of ℂ)))
    (mp : liftStrongTrans.{1} p₀ ≫
        markedCurveStackLiftToFamilies n (Spec (.of ℂ)) ≅
      degreeForgetfulMorphism Y n β)
    {Mabs : SchPseudofunctor.{0}}
    (iM : (degreeStableMapProperty Y n β).fullsubcategory ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp Mabs)
    (iB : prestableCurveStack n (Spec (.of ℂ)) ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        (sliceExtension (prestableCurveStack n (Spec (.of ℂ)))))
    (iC : (universalPrestableCurve.{0} n).over (Spec (.of ℂ)) ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        (sliceExtension ((universalPrestableCurve.{0} n).over (Spec (.of ℂ)))))
    (p : Mabs ⟶ sliceExtension (prestableCurveStack n (Spec (.of ℂ))))
    (q : sliceExtension ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) ⟶
      sliceExtension (prestableCurveStack n (Spec (.of ℂ))))
    (bCurve : sliceExtension (prestableCurveStack n (Spec (.of ℂ))) ⟶ markedCurveStack.{0} n)
    (ib : iB ≫ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft bCurve ≅
      𝟙 (prestableCurveStack n (Spec (.of ℂ))))
    (ip : iM ≫ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft p ≅ p₀ ≫ iB)
    (iq : iC ≫ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft q ≅
      (universalPrestableCurve.{0} n).projectionOver (Spec (.of ℂ)) ≫ iB)
    (hFullM : ∀ (W : Scheme.{0}) (k : W ⟶ Spec (.of ℂ)),
      (iM.app ⟨op (Over.mk k)⟩).toFunctor.Full)
    (hSliceB : IsSliceInclusion.{1, 0, 0, 1} (prestableCurveStack n (Spec (.of ℂ))) iB)
    {T' : Scheme.{0}}
    (h' : (schemeStack T').toSchPseudofunctor ⟶
      sliceExtension (prestableCurveStack n (Spec (.of ℂ))))
    (R' : SpaceRep q h')
    (eR : R'.space ≅
      (MarkedCurveSections.familyOf
        (((h' ≫ bCurve).app ⟨op T'⟩).toFunctor.obj
          (⟨⟨𝟙 T'⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op T'⟩))).space.left.obj)
    (heR_base : eR.hom ≫
      (MarkedCurveSections.familyOf
        (((h' ≫ bCurve).app ⟨op T'⟩).toFunctor.obj
          (⟨⟨𝟙 T'⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op T'⟩))).space.hom.hom = R'.toBase)
    (heR_sec :
      let idT' : (schemeStack T').toSchPseudofunctor.obj ⟨op T'⟩ := ⟨⟨𝟙 T'⟩⟩
      let Ccurve := MarkedCurveSections.familyOf (((h' ≫ bCurve).app ⟨op T'⟩).toFunctor.obj idT')
      ∀ (W : Scheme.{0}) (z : R'.space.obj (op W))
        (vW : W ⟶ T'), R'.toBase.app (op W) z = vW →
        ∀ (h_snd : ((schemeStack T').toSchPseudofunctor.map vW.op.toLoc).toFunctor.obj idT' =
          ((R'.equiv (op W)).obj ⟨⟨z⟩⟩).snd)
        (k : W ⟶ Spec (.of ℂ))
        (c₀ : ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))).obj ⟨op (Over.mk k)⟩)
        (ec : (iC.app ⟨op (Over.mk k)⟩).toFunctor.obj c₀ ≅ ((R'.equiv (op W)).obj ⟨⟨z⟩⟩).fst)
        (pt : (Limits.pullback Ccurve.space.hom.hom (yoneda.map vW)).obj (op W)),
        (Limits.pullback.fst Ccurve.space.hom.hom (yoneda.map vW)).app (op W) pt =
          eR.hom.app (op W) z →
        (Limits.pullback.snd Ccurve.space.hom.hom (yoneda.map vW)).app (op W) pt = 𝟙 W →
        (MarkedCurveSections.familyHom
          (fibreCurveComparison q bCurve h' vW idT' ((R'.equiv (op W)).obj ⟨⟨z⟩⟩) h_snd ≫
            (bCurve.app ⟨op W⟩).toFunctor.map ((q.app ⟨op W⟩).toFunctor.map ec.inv) ≫
            liftCurveComparison ((universalPrestableCurve.{0} n).projectionOver (Spec (.of ℂ)))
              iC iB q bCurve ib iq (s := ⟨op (Over.mk k)⟩) c₀)).left.hom.app (op W) pt =
          c₀.val.section_.hom.app (op W) (𝟙 W))
    {V W : Scheme.{0}} (w : W ⟶ V) (v : V ⟶ T')
    (zM : CategoricalPullback (p.app ⟨op V⟩).toFunctor (h'.app ⟨op V⟩).toFunctor)
    (hM_snd : ((schemeStack T').toSchPseudofunctor.map v.op.toLoc).toFunctor.obj
      (⟨⟨𝟙 T'⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op T'⟩) = zM.snd)
    (kV : V ⟶ Spec (.of ℂ))
    (uV : (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op (Over.mk kV)⟩)
    (eV : (iM.app ⟨op (Over.mk kV)⟩).toFunctor.obj uV ≅ zM.fst)
    (z : R'.space.obj (op W))
    (hz : ((R'.equiv (op W)).obj ⟨⟨z⟩⟩).snd =
      (⟨⟨w ≫ v⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op W⟩))
    (zM_W : CategoricalPullback (p.app ⟨op W⟩).toFunctor (h'.app ⟨op W⟩).toFunctor)
    (hW_snd : ((schemeStack T').toSchPseudofunctor.map (w ≫ v).op.toLoc).toFunctor.obj
      (⟨⟨𝟙 T'⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op T'⟩) = zM_W.snd)
    (hW_snd_C : ((schemeStack T').toSchPseudofunctor.map (w ≫ v).op.toLoc).toFunctor.obj
      (⟨⟨𝟙 T'⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op T'⟩) =
      ((R'.equiv (op W)).obj ⟨⟨z⟩⟩).snd)
    (l_M : zM_W ≅ (TauCeti.Stack.twoFiberProduct.map p h' w.op).obj zM)
    (kW : W ⟶ Spec (.of ℂ))
    (uM : (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op (Over.mk kW)⟩)
    (eM_W : (iM.app ⟨op (Over.mk kW)⟩).toFunctor.obj uM ≅ zM_W.fst)
    (uC : ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))).obj ⟨op (Over.mk kW)⟩)
    (eC_W : (iC.app ⟨op (Over.mk kW)⟩).toFunctor.obj uC ≅ ((R'.equiv (op W)).obj ⟨⟨z⟩⟩).fst)
    (m : (p₀.app ⟨op (Over.mk kW)⟩).toFunctor.obj uM ≅
      (((universalPrestableCurve.{0} n).projectionOver (Spec (.of ℂ))).app
        ⟨op (Over.mk kW)⟩).toFunctor.obj uC)
    (hcmp_tri :
      (fibreCurveComparison p bCurve h' (w ≫ v)
          (⟨⟨𝟙 T'⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op T'⟩) zM_W hW_snd ≫
        (bCurve.app ⟨op W⟩).toFunctor.map ((p.app ⟨op W⟩).toFunctor.map eM_W.inv) ≫
        liftCurveComparison p₀ iM iB p bCurve ib ip (s := ⟨op (Over.mk kW)⟩) uM) ≫ m.hom =
      fibreCurveComparison q bCurve h' (w ≫ v)
          (⟨⟨𝟙 T'⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op T'⟩)
          ((R'.equiv (op W)).obj ⟨⟨z⟩⟩) hW_snd_C ≫
        (bCurve.app ⟨op W⟩).toFunctor.map ((q.app ⟨op W⟩).toFunctor.map eC_W.inv) ≫
        liftCurveComparison ((universalPrestableCurve.{0} n).projectionOver (Spec (.of ℂ)))
          iC iB q bCurve ib iq (s := ⟨op (Over.mk kW)⟩) uC)
    (pt_D : (Limits.pullback (yoneda.map v)
      (MarkedCurveSections.familyOf
        (((h' ≫ bCurve).app ⟨op T'⟩).toFunctor.obj
          (⟨⟨𝟙 T'⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op T'⟩))).space.hom.hom).obj (op W))
    (hpt_fst : (Limits.pullback.fst (yoneda.map v)
      (MarkedCurveSections.familyOf
        (((h' ≫ bCurve).app ⟨op T'⟩).toFunctor.obj
          (⟨⟨𝟙 T'⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op T'⟩))).space.hom.hom).app (op W) pt_D = w)
    (hpt_snd : (Limits.pullback.snd (yoneda.map v)
      (MarkedCurveSections.familyOf
        (((h' ≫ bCurve).app ⟨op T'⟩).toFunctor.obj
          (⟨⟨𝟙 T'⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op T'⟩))).space.hom.hom).app (op W) pt_D =
      eR.hom.app (op W) z) :
    let S : Scheme.{0} := Spec (.of ℂ)
    let idT' : (schemeStack T').toSchPseudofunctor.obj ⟨op T'⟩ := ⟨⟨𝟙 T'⟩⟩
    let tW : LocallyDiscrete (Over S)ᵒᵖ := ⟨op (Over.mk kW)⟩
    let qpt : AlgSpace.ofScheme.obj W ⟶
        (MarkedCurveSections.familyOf ((p₀.app tW).toFunctor.obj uM)).space.left :=
      uC.val.section_ ≫ (MarkedCurveSections.familyHom m.inv).left
    (liftCurveMap (sY := Y.structureMap) (S := S) (Y := Y.scheme)
      (degreeStableMapProperty Y n β) p₀ mp iM iB p bCurve ib ip h' idT'
      v zM hM_snd kV uV eV).app (op W) pt_D =
    (smallCurveMap (sY := Y.structureMap) (S := S) (Y := Y.scheme)
      (degreeStableMapProperty Y n β) p₀ mp (s := tW) uM).app (op W)
      (qpt.hom.app (op W) (𝟙 W)) := by
  intro S idT' tW qpt
  let X₀ : MarkedCurveSections.Family n T' := ((h' ≫ bCurve).app ⟨op T'⟩).toFunctor.obj idT'
  let d := (MarkedCurveSections.familyOf X₀).space.hom.hom
  let vW : W ⟶ T' := w ≫ v
  have hkW_eq : w ≫ kV = kW := by
    have hV_base := sliceLift_base_of_fibre_anyM iM iB hSliceB p₀ p ip h' idT' v zM hM_snd kV uV eV
    have hW_base := sliceLift_base_of_fibre_anyM iM iB hSliceB p₀ p ip h' idT' vW zM_W hW_snd kW uM eM_W
    rw [← hV_base, ← Category.assoc]
    exact hW_base
  let D : Limits.pullback (yoneda.map vW) d ⟶ Limits.pullback (yoneda.map v) d :=
    Limits.pullback.lift
      (Limits.pullback.fst (yoneda.map vW) d ≫ yoneda.map w)
      (Limits.pullback.snd (yoneda.map vW) d)
      (by
        rw [Category.assoc, ← CategoryTheory.Functor.map_comp]
        exact Limits.pullback.condition)
  have hD₁ : D ≫ Limits.pullback.fst (yoneda.map v) d =
      Limits.pullback.fst (yoneda.map vW) d ≫ yoneda.map w :=
    Limits.pullback.lift_fst _ _ _
  have hD₂ : D ≫ Limits.pullback.snd (yoneda.map v) d =
      Limits.pullback.snd (yoneda.map vW) d :=
    Limits.pullback.lift_snd _ _ _
  have hrest := liftCurveMap_restrict (sY := Y.structureMap) (S := S) (Y := Y.scheme)
    (degreeStableMapProperty Y n β) p₀ mp iM iB p bCurve ib ip h' idT'
    w v vW rfl zM hM_snd zM_W hW_snd l_M kV kW hkW_eq
    (hFullM W kW) uV eV uM eM_W D hD₁ hD₂
  have hvW_base : R'.toBase.app (op W) z = vW := by
    have hsnd := R'.objOf_snd z
    have heq : schemePt (R'.toBase.app (op W) z) =
        (⟨⟨vW⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op W⟩) :=
      hsnd.symm.trans hz
    rw [schemePt_eq_mk] at heq
    exact congrArg (fun u => u.down.as) heq
  have heR_d : yonedaEquiv.symm (eR.hom.app (op W) z) ≫ d = yoneda.map vW := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
    have h1 := congrArg (fun η => η.app (op W) z) heR_base
    exact h1.trans hvW_base
  let pt_W_mor : yoneda.obj W ⟶ Limits.pullback (yoneda.map vW) d :=
    Limits.pullback.lift (𝟙 (yoneda.obj W)) (yonedaEquiv.symm (eR.hom.app (op W) z))
      (by rw [Category.id_comp, heR_d])
  let pt_W : (Limits.pullback (yoneda.map vW) d).obj (op W) := yonedaEquiv pt_W_mor
  have hpt_W_fst : (Limits.pullback.fst (yoneda.map vW) d).app (op W) pt_W = 𝟙 W := by
    have h := congrArg yonedaEquiv (Limits.pullback.lift_fst (𝟙 (yoneda.obj W))
      (yonedaEquiv.symm (eR.hom.app (op W) z)) (by rw [Category.id_comp, heR_d]))
    rw [yonedaEquiv_comp] at h
    exact h
  have hpt_W_snd : (Limits.pullback.snd (yoneda.map vW) d).app (op W) pt_W = eR.hom.app (op W) z := by
    have h := congrArg yonedaEquiv (Limits.pullback.lift_snd (𝟙 (yoneda.obj W))
      (yonedaEquiv.symm (eR.hom.app (op W) z)) (by rw [Category.id_comp, heR_d]))
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply] at h
    exact h
  have hD_ptW : D.app (op W) pt_W = pt_D := by
    apply presheaf_pullback_ext'
    · have h1 := congrArg (fun η => η.app (op W) pt_W) hD₁
      refine h1.trans ?_
      rw [hpt_fst]
      change ((Limits.pullback.fst (yoneda.map vW) d).app (op W) pt_W) ≫ w = w
      rw [hpt_W_fst, Category.id_comp]
    · have h2 := congrArg (fun η => η.app (op W) pt_W) hD₂
      exact h2.trans (hpt_W_snd.trans hpt_snd.symm)
  let pt_sym : (Limits.pullback d (yoneda.map vW)).obj (op W) :=
    (Limits.pullbackSymmetry (yoneda.map vW) d).hom.app (op W) pt_W
  have hsym_fst : (Limits.pullback.fst d (yoneda.map vW)).app (op W) pt_sym = eR.hom.app (op W) z := by
    have h1 := congrArg (fun η => η.app (op W) pt_W)
      (Limits.pullbackSymmetry_hom_comp_fst (yoneda.map vW) d)
    exact h1.trans hpt_W_snd
  have hsym_snd : (Limits.pullback.snd d (yoneda.map vW)).app (op W) pt_sym = 𝟙 W := by
    have h1 := congrArg (fun η => η.app (op W) pt_W)
      (Limits.pullbackSymmetry_hom_comp_snd (yoneda.map vW) d)
    exact h1.trans hpt_W_fst
  have hsec_C := heR_sec W z vW hvW_base hW_snd_C kW uC eC_W pt_sym hsym_fst hsym_snd
  let cmpC := fibreCurveComparison q bCurve h' vW idT' ((R'.equiv (op W)).obj ⟨⟨z⟩⟩) hW_snd_C ≫
    (bCurve.app ⟨op W⟩).toFunctor.map ((q.app ⟨op W⟩).toFunctor.map eC_W.inv) ≫
    liftCurveComparison ((universalPrestableCurve.{0} n).projectionOver S)
      iC iB q bCurve ib iq (s := tW) uC
  let cmpM := fibreCurveComparison p bCurve h' vW idT' zM_W hW_snd ≫
    (bCurve.app ⟨op W⟩).toFunctor.map ((p.app ⟨op W⟩).toFunctor.map eM_W.inv) ≫
    liftCurveComparison p₀ iM iB p bCurve ib ip (s := tW) uM
  have hcmp_M_pt :
      (MarkedCurveSections.familyHom cmpM).left.hom.app (op W) pt_sym =
        qpt.hom.app (op W) (𝟙 W) := by
    have hM_eq : cmpM = cmpC ≫ m.inv := by
      dsimp only [cmpM, cmpC]
      rw [← hcmp_tri, Category.assoc, m.hom_inv_id, Category.comp_id]
    rw [hM_eq, familyHom_comp_left_hom]
    change (MarkedCurveSections.familyHom m.inv).left.hom.app (op W)
      ((MarkedCurveSections.familyHom cmpC).left.hom.app (op W) pt_sym) = _
    rw [hsec_C]
    rfl
  rw [← hD_ptW]
  have hrest_app :
      (liftCurveMap (sY := Y.structureMap) (S := S) (Y := Y.scheme)
        (degreeStableMapProperty Y n β) p₀ mp iM iB p bCurve ib ip h' idT'
        vW zM_W hW_snd kW uM eM_W).app (op W) pt_W =
      (liftCurveMap (sY := Y.structureMap) (S := S) (Y := Y.scheme)
        (degreeStableMapProperty Y n β) p₀ mp iM iB p bCurve ib ip h' idT'
        v zM hM_snd kV uV eV).app (op W) (D.app (op W) pt_W) :=
    congrArg (fun η => η.app (op W) pt_W) hrest
  rw [← hrest_app, liftCurveMap_def, testCurveMap_def]
  change (smallCurveMap (sY := Y.structureMap) (S := S) (Y := Y.scheme)
    (degreeStableMapProperty Y n β) p₀ mp (s := tW) uM).app (op W)
    ((MarkedCurveSections.familyHom cmpM).left.hom.app (op W) pt_sym) = _
  rw [hcmp_M_pt]

set_option backward.isDefEq.respectTransparency false in
/-- Combining `stableMapCurvePointValue_of_preimage` with `universalTarget_point_eq_smallCurveMap_of_hCell`
with `p`, `q`, `eAbs`, `F`, `hF` typed identically to `stableMapCurvePointValue`. -/
private theorem stableMapCurvePointValue_of_hCell
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    [hClosed : (degreeStableMapProperty Y n β).IsClosedUnderMapObj]
    (p₀ : (degreeStableMapProperty Y n β).fullsubcategory ⟶
      prestableCurveStack n (Spec (.of ℂ)))
    (mp : liftStrongTrans.{1} p₀ ≫
        markedCurveStackLiftToFamilies n (Spec (.of ℂ)) ≅
      degreeForgetfulMorphism Y n β)
    (hBG : ∀ T : (Over (Spec (.of ℂ)))ᵒᵖ, IsGroupoid ((prestableCurveStack n (Spec (.of ℂ))).obj ⟨T⟩))
    (hBS : (prestableCurveStack n (Spec (.of ℂ))).IsStack
      (Scheme.fppfTopology.over (Spec (.of ℂ))))
    (hCG : ∀ T : (Over (Spec (.of ℂ)))ᵒᵖ,
      IsGroupoid (((universalPrestableCurve.{0} n).over (Spec (.of ℂ))).obj ⟨T⟩))
    (hCS : ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))).IsStack
      (Scheme.fppfTopology.over (Spec (.of ℂ))))
    (p : (stableMapDMRealization Y n β).X.toSchPseudofunctor ⟶
      sliceExtension (prestableCurveStack n (Spec (.of ℂ))))
    (q : sliceExtension ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) ⟶
      sliceExtension (prestableCurveStack n (Spec (.of ℂ))))
    (iU : (tautologicalCurve Y n β).1 ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        (sliceExtension (tautologicalCurve Y n β).1))
    (eAbs : sliceExtension (tautologicalCurve Y n β).1 ⟶
      (TauCeti.Stack.twoFiberProduct p q).comp catULift.{1})
    (F : StackInGroupoids.Hom
      (twoFibreProductStack
        (Y := (StackOver.ofSlice (prestableCurveStack n (Spec (.of ℂ))) hBG hBS).X)
        (Z := (StackOver.ofSlice ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) hCG hCS).X)
        (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X
          (StackOver.ofSlice (prestableCurveStack n (Spec (.of ℂ))) hBG hBS).X)
        (q : StackInGroupoids.Hom
          (StackOver.ofSlice ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) hCG hCS).X
          (StackOver.ofSlice (prestableCurveStack n (Spec (.of ℂ))) hBG hBS).X))
      (schemeStack Y.scheme))
    (hF : IsUniversalStableMapTargetAbsoluteLift.onComparison Y n β
      (B := (StackOver.ofSlice (prestableCurveStack n (Spec (.of ℂ))) hBG hBS).X)
      (C := (StackOver.ofSlice ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) hCG hCS).X)
      (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X
        (StackOver.ofSlice (prestableCurveStack n (Spec (.of ℂ))) hBG hBS).X)
      (q : StackInGroupoids.Hom
        (StackOver.ofSlice ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) hCG hCS).X
        (StackOver.ofSlice (prestableCurveStack n (Spec (.of ℂ))) hBG hBS).X)
      iU eAbs F)
    (hSliceU : IsSliceInclusion.{1, 0, 1, 1} (tautologicalCurve Y n β).1 iU)
    {W : Scheme.{0}} (kW : W ⟶ Spec (.of ℂ))
    (x : (tautologicalCurve Y n β).1.obj ⟨op (Over.mk kW)⟩)
    (m : (p₀.app ⟨op (Over.mk kW)⟩).toFunctor.obj x.fst ≅
      (((universalPrestableCurve.{0} n).projectionOver (Spec (.of ℂ))).app
        ⟨op (Over.mk kW)⟩).toFunctor.obj x.snd)
    (hm_fam :
      ((markedCurveStackLiftToFamilies n (Spec (.of ℂ))).app ⟨op (Over.mk kW)⟩).toFunctor.map
          (ULiftHom.up.map m.hom) =
        (mp.hom.as.app ⟨op (Over.mk kW)⟩).toNatTrans.app x.fst ≫ x.iso.hom)
    {point : (TauCeti.Stack.twoFiberProduct.{1, 0} p q).obj ⟨op W⟩}
    (eU_lift : ((eAbs.app ⟨op W⟩).toFunctor.obj ((iU.app ⟨op (Over.mk kW)⟩).toFunctor.obj x) :
      ((TauCeti.Stack.twoFiberProduct p q).comp catULift.{1}).obj ⟨op W⟩) ≅ point) :
    let S : Scheme.{0} := Spec (.of ℂ)
    let tW : LocallyDiscrete (Over S)ᵒᵖ := ⟨op (Over.mk kW)⟩
    let qpt : AlgSpace.ofScheme.obj W ⟶
        (MarkedCurveSections.familyOf ((p₀.app tW).toFunctor.obj x.fst)).space.left :=
      x.snd.val.section_ ≫ (MarkedCurveSections.familyHom m.inv).left
    ((F.app ⟨op W⟩).toFunctor.obj point).down.as =
      (smallCurveMap (sY := Y.structureMap) (S := S) (Y := Y.scheme)
        (degreeStableMapProperty Y n β) p₀ mp (s := tW) x.fst).app (op W)
        (qpt.hom.app (op W) (𝟙 W)) := by
  let B := (StackOver.ofSlice (prestableCurveStack n (Spec (.of ℂ))) hBG hBS).X
  let C' := (StackOver.ofSlice ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) hCG hCS).X
  exact stableMapCurvePointValue_of_preimage Y n β p₀ mp (B := B) (C := C')
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C' B) iU eAbs F hF hSliceU
    kW x x.fst (x.snd.val.section_ ≫ (MarkedCurveSections.familyHom m.inv).left)
    (section_transport_id p₀ kW x.fst x.snd m) eU_lift
    (universalTarget_point_eq_smallCurveMap_of_hCell Y n β p₀ mp kW x m hm_fam)

/-- Pointwise evaluation compatibility (`hval`): for the universal stable-map comparison square,
given a base family `h'`, a space representation `R'` of the universal curve pullback with its
section-matching curve isomorphism `(eR, heR_base, heR_sec)` from `stableMapCurveSpaceSectionIso`,
a moduli point `(a, η)` over `v : V ⟶ T'` represented by `(zM, ezM)` with slice lift `(kV, uV, eV)`,
and a curve point `z : R'.space(W)` over `w : W ⟶ V`, the `Y`-point obtained by evaluating the
universal target morphism `F` at the induced 2-fibre-product object equals the value of
`liftCurveMap` at the corresponding pullback point `pt_D`. -/
theorem stableMapCurvePointValue
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    [hClosed : (degreeStableMapProperty Y n β).IsClosedUnderMapObj]
    (p₀ : (degreeStableMapProperty Y n β).fullsubcategory ⟶
      prestableCurveStack n (Spec (.of ℂ)))
    (mp : liftStrongTrans.{1} p₀ ≫
        markedCurveStackLiftToFamilies n (Spec (.of ℂ)) ≅
      degreeForgetfulMorphism Y n β)
    (hBG : ∀ T : (Over (Spec (.of ℂ)))ᵒᵖ, IsGroupoid ((prestableCurveStack n (Spec (.of ℂ))).obj ⟨T⟩))
    (hBS : (prestableCurveStack n (Spec (.of ℂ))).IsStack
      (Scheme.fppfTopology.over (Spec (.of ℂ))))
    (hCG : ∀ T : (Over (Spec (.of ℂ)))ᵒᵖ,
      IsGroupoid (((universalPrestableCurve.{0} n).over (Spec (.of ℂ))).obj ⟨T⟩))
    (hCS : ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))).IsStack
      (Scheme.fppfTopology.over (Spec (.of ℂ))))
    (iM : (degreeStableMapProperty Y n β).fullsubcategory ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        (stableMapDMRealization Y n β).X.toSchPseudofunctor)
    (iB : prestableCurveStack n (Spec (.of ℂ)) ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        (sliceExtension (prestableCurveStack n (Spec (.of ℂ)))))
    (iC : (universalPrestableCurve.{0} n).over (Spec (.of ℂ)) ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        (sliceExtension ((universalPrestableCurve.{0} n).over (Spec (.of ℂ)))))
    (p : (stableMapDMRealization Y n β).X.toSchPseudofunctor ⟶
      sliceExtension (prestableCurveStack n (Spec (.of ℂ))))
    (q : sliceExtension ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) ⟶
      sliceExtension (prestableCurveStack n (Spec (.of ℂ))))
    (bCurve : sliceExtension (prestableCurveStack n (Spec (.of ℂ))) ⟶ markedCurveStack.{0} n)
    (ib : iB ≫ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft bCurve ≅
      𝟙 (prestableCurveStack n (Spec (.of ℂ))))
    (ip : iM ≫ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft p ≅ p₀ ≫ iB)
    (iq : iC ≫ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft q ≅
      (universalPrestableCurve.{0} n).projectionOver (Spec (.of ℂ)) ≫ iB)
    (hFullM : ∀ (W : Scheme.{0}) (k : W ⟶ Spec (.of ℂ)),
      (iM.app ⟨op (Over.mk k)⟩).toFunctor.Full)
    (hSliceB : IsSliceInclusion.{1, 0, 0, 1} (prestableCurveStack n (Spec (.of ℂ))) iB)
    (iU : (tautologicalCurve Y n β).1 ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        (sliceExtension (tautologicalCurve Y n β).1))
    (eAbs : sliceExtension (tautologicalCurve Y n β).1 ⟶
      (TauCeti.Stack.twoFiberProduct p q).comp catULift.{1})
    (eπ : ∀ T : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ,
      (iU ≫ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft
        (eAbs ≫ liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.fst p q))).app T ≅
      ((tautologicalCurve Y n β).2 ≫ liftStrongTrans.{1} iM).app T)
    (ep' : ∀ T : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ,
      (iU ≫ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft
        (eAbs ≫ liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.snd p q))).app T ≅
      (TauCeti.Stack.twoFiberProduct.snd.{0, 1, 0, 1} (degreeForgetfulMorphism Y n β)
        (liftStrongTrans.{1} ((universalPrestableCurve.{0} n).projectionOver (Spec (.of ℂ))) ≫
          markedCurveStackLiftToFamilies n (Spec (.of ℂ))) ≫ liftStrongTrans.{1} iC).app T)
    (hSliceU : IsSliceInclusion.{1, 0, 1, 1} (tautologicalCurve Y n β).1 iU)
    (hAbsEquivalence : ∀ T : Scheme.{0}, (eAbs.app ⟨op T⟩).toFunctor.IsEquivalence)
    (hCell :
      ∀ (T : Over (Spec (.of ℂ))) (x : (tautologicalCurve Y n β).1.obj ⟨op T⟩),
        let t := (⟨op T⟩ : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ)
        let b := (⟨op T.left⟩ : LocallyDiscrete Scheme.{0}ᵒᵖ)
        let y : (TauCeti.Stack.twoFiberProduct p q).obj b :=
          (eAbs.app b).toFunctor.obj ((iU.app t).toFunctor.obj x)
        ∃ m : (p₀.app t).toFunctor.obj x.fst ≅
            (((universalPrestableCurve.{0} n).projectionOver (Spec (.of ℂ))).app t).toFunctor.obj x.snd,
          ((markedCurveStackLiftToFamilies n (Spec (.of ℂ))).app t).toFunctor.map
              (ULiftHom.up.map m.hom) =
            (mp.hom.as.app t).toNatTrans.app x.fst ≫ x.iso.hom ∧
          ((twoFibreProductComm p q).hom.as.app b).toNatTrans.app y ≫
              (q.app b).toFunctor.map ((ep' t).hom.toNatTrans.app x).down ≫
              (iq.hom.as.app t).toNatTrans.app x.snd =
            (p.app b).toFunctor.map ((eπ t).hom.toNatTrans.app x).down ≫
              (ip.hom.as.app t).toNatTrans.app x.fst ≫ (iB.app t).toFunctor.map m.hom)
    (F : StackInGroupoids.Hom
      (twoFibreProductStack
        (Y := (StackOver.ofSlice (prestableCurveStack n (Spec (.of ℂ))) hBG hBS).X)
        (Z := (StackOver.ofSlice ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) hCG hCS).X)
        (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X
          (StackOver.ofSlice (prestableCurveStack n (Spec (.of ℂ))) hBG hBS).X)
        (q : StackInGroupoids.Hom
          (StackOver.ofSlice ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) hCG hCS).X
          (StackOver.ofSlice (prestableCurveStack n (Spec (.of ℂ))) hBG hBS).X))
      (schemeStack Y.scheme))
    (hF : IsUniversalStableMapTargetAbsoluteLift.onComparison Y n β
      (B := (StackOver.ofSlice (prestableCurveStack n (Spec (.of ℂ))) hBG hBS).X)
      (C := (StackOver.ofSlice ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) hCG hCS).X)
      (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X
        (StackOver.ofSlice (prestableCurveStack n (Spec (.of ℂ))) hBG hBS).X)
      (q : StackInGroupoids.Hom
        (StackOver.ofSlice ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) hCG hCS).X
        (StackOver.ofSlice (prestableCurveStack n (Spec (.of ℂ))) hBG hBS).X)
      iU eAbs F)
    {T' : Scheme.{0}}
    (h' : (schemeStack T').toSchPseudofunctor ⟶
      sliceExtension (prestableCurveStack n (Spec (.of ℂ))))
    (R' : SpaceRep q h')
    (eR : R'.space ≅
      (MarkedCurveSections.familyOf
        (((h' ≫ bCurve).app ⟨op T'⟩).toFunctor.obj
          (⟨⟨𝟙 T'⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op T'⟩))).space.left.obj)
    (heR_base : eR.hom ≫
      (MarkedCurveSections.familyOf
        (((h' ≫ bCurve).app ⟨op T'⟩).toFunctor.obj
          (⟨⟨𝟙 T'⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op T'⟩))).space.hom.hom = R'.toBase)
    (heR_sec :
      let idT' : (schemeStack T').toSchPseudofunctor.obj ⟨op T'⟩ := ⟨⟨𝟙 T'⟩⟩
      let Ccurve := MarkedCurveSections.familyOf (((h' ≫ bCurve).app ⟨op T'⟩).toFunctor.obj idT')
      ∀ (W : Scheme.{0}) (z : R'.space.obj (op W))
        (vW : W ⟶ T'), R'.toBase.app (op W) z = vW →
        ∀ (h_snd : ((schemeStack T').toSchPseudofunctor.map vW.op.toLoc).toFunctor.obj idT' =
          ((R'.equiv (op W)).obj ⟨⟨z⟩⟩).snd)
        (k : W ⟶ Spec (.of ℂ))
        (c₀ : ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))).obj ⟨op (Over.mk k)⟩)
        (ec : (iC.app ⟨op (Over.mk k)⟩).toFunctor.obj c₀ ≅ ((R'.equiv (op W)).obj ⟨⟨z⟩⟩).fst)
        (pt : (Limits.pullback Ccurve.space.hom.hom (yoneda.map vW)).obj (op W)),
        (Limits.pullback.fst Ccurve.space.hom.hom (yoneda.map vW)).app (op W) pt =
          eR.hom.app (op W) z →
        (Limits.pullback.snd Ccurve.space.hom.hom (yoneda.map vW)).app (op W) pt = 𝟙 W →
        (MarkedCurveSections.familyHom
          (fibreCurveComparison q bCurve h' vW idT' ((R'.equiv (op W)).obj ⟨⟨z⟩⟩) h_snd ≫
            (bCurve.app ⟨op W⟩).toFunctor.map ((q.app ⟨op W⟩).toFunctor.map ec.inv) ≫
            liftCurveComparison ((universalPrestableCurve.{0} n).projectionOver (Spec (.of ℂ)))
              iC iB q bCurve ib iq (s := ⟨op (Over.mk k)⟩) c₀)).left.hom.app (op W) pt =
          c₀.val.section_.hom.app (op W) (𝟙 W))
    {V : Scheme.{0}} (v : V ⟶ T')
    (a : (stableMapDMRealization Y n β).X.toSchPseudofunctor.obj ⟨op V⟩)
    (η : (p.app ⟨op V⟩).toFunctor.obj a ≅
      (h'.app ⟨op V⟩).toFunctor.obj (⟨⟨v⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op V⟩))
    (zM : CategoricalPullback (p.app ⟨op V⟩).toFunctor (h'.app ⟨op V⟩).toFunctor)
    (ezM : zM ≅ ⟨a, ⟨⟨v⟩⟩, η⟩)
    (hM_snd : ((schemeStack T').toSchPseudofunctor.map v.op.toLoc).toFunctor.obj
      (⟨⟨𝟙 T'⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op T'⟩) = zM.snd)
    (kV : V ⟶ Spec (.of ℂ))
    (uV : (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op (Over.mk kV)⟩)
    (eV : (iM.app ⟨op (Over.mk kV)⟩).toFunctor.obj uV ≅ zM.fst)
    {W : Scheme.{0}} (w : W ⟶ V) (z : R'.space.obj (op W))
    (hz : ((R'.equiv (op W)).obj ⟨⟨z⟩⟩).snd =
      (⟨⟨w ≫ v⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op W⟩))
    (pt_D : (Limits.pullback (yoneda.map v)
      (MarkedCurveSections.familyOf
        (((h' ≫ bCurve).app ⟨op T'⟩).toFunctor.obj
          (⟨⟨𝟙 T'⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op T'⟩))).space.hom.hom).obj (op W))
    (hpt_fst : (Limits.pullback.fst (yoneda.map v)
      (MarkedCurveSections.familyOf
        (((h' ≫ bCurve).app ⟨op T'⟩).toFunctor.obj
          (⟨⟨𝟙 T'⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op T'⟩))).space.hom.hom).app (op W) pt_D = w)
    (hpt_snd : (Limits.pullback.snd (yoneda.map v)
      (MarkedCurveSections.familyOf
        (((h' ≫ bCurve).app ⟨op T'⟩).toFunctor.obj
          (⟨⟨𝟙 T'⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op T'⟩))).space.hom.hom).app (op W) pt_D =
      eR.hom.app (op W) z) :
    let B := (StackOver.ofSlice (prestableCurveStack n (Spec (.of ℂ))) hBG hBS).X
    let wz := (R'.equiv (op W)).obj ⟨⟨z⟩⟩
    let ptv : (schemeStack T').toSchPseudofunctor.obj ⟨op V⟩ := ⟨⟨v⟩⟩
    let ept : ((schemeStack T').toSchPseudofunctor.map w.op.toLoc).toFunctor.obj ptv ≅ wz.snd :=
      eqToIso hz.symm
    let cell := (Cat.Hom.toNatIso (p.naturality w.op.toLoc)).app a ≪≫
      (B.toSchPseudofunctor.map w.op.toLoc).toFunctor.mapIso η ≪≫
      ((Cat.Hom.toNatIso (h'.naturality w.op.toLoc)).app ptv).symm ≪≫
      (h'.app ⟨op W⟩).toFunctor.mapIso ept ≪≫ wz.iso.symm
    let point : (TauCeti.Stack.twoFiberProduct.{1, 0} p q).obj ⟨op W⟩ :=
      ⟨((stableMapDMRealization Y n β).X.toSchPseudofunctor.map w.op.toLoc).toFunctor.obj a,
        wz.fst, cell⟩
    ((F.app ⟨op W⟩).toFunctor.obj point).down.as =
      (liftCurveMap (sY := Y.structureMap) (S := Spec (.of ℂ)) (Y := Y.scheme)
        (degreeStableMapProperty Y n β) p₀ mp iM iB p bCurve ib ip h' ⟨⟨𝟙 T'⟩⟩
        v zM hM_snd kV uV eV).app (op W) pt_D := by
  intro B wz ptv ept cell point
  let S : Scheme.{0} := Spec (.of ℂ)
  let idT' : (schemeStack T').toSchPseudofunctor.obj ⟨op T'⟩ := ⟨⟨𝟙 T'⟩⟩
  let X₀ : MarkedCurveSections.Family n T' := ((h' ≫ bCurve).app ⟨op T'⟩).toFunctor.obj idT'
  let Ccurve := MarkedCurveSections.familyOf X₀
  let d := Ccurve.space.hom.hom
  let vW : W ⟶ T' := w ≫ v
  -- Step 1: lift `point` through `eAbs` and `iU`
  have : (eAbs.app ⟨op W⟩).toFunctor.IsEquivalence := hAbsEquivalence W
  let zU : (sliceExtension (tautologicalCurve Y n β).1).obj ⟨op W⟩ :=
    (eAbs.app ⟨op W⟩).toFunctor.objPreimage point
  let e1 : (eAbs.app ⟨op W⟩).toFunctor.obj zU ≅ point :=
    (eAbs.app ⟨op W⟩).toFunctor.objObjPreimageIso point
  obtain ⟨kW, x, ⟨e2⟩⟩ := exists_sliceLift_of_isSliceInclusion hSliceU zU
  let tW : LocallyDiscrete (Over S)ᵒᵖ := ⟨op (Over.mk kW)⟩
  let y : (TauCeti.Stack.twoFiberProduct.{1, 0} p q).obj ⟨op W⟩ :=
    (eAbs.app ⟨op W⟩).toFunctor.obj ((iU.app tW).toFunctor.obj x)
  let eU_lift : ((eAbs.app ⟨op W⟩).toFunctor.obj ((iU.app tW).toFunctor.obj x) :
      ((TauCeti.Stack.twoFiberProduct p q).comp catULift.{1}).obj ⟨op W⟩) ≅ point :=
    (eAbs.app ⟨op W⟩).toFunctor.mapIso e2 ≪≫ e1
  let eU_down : y ≅ point := ULiftHom.down.mapIso eU_lift
  -- Step 2: apply `hCell` at `(Over.mk kW, x)`
  obtain ⟨m, hm_fam, hm_cell⟩ := hCell (Over.mk kW) x
  -- Step 3: construct `zM_W` and `l_M : zM_W ≅ (twoFiberProduct.map p h' w.op).obj zM`
  let cellBase :
      (p.app ⟨op W⟩).toFunctor.obj
        (((stableMapDMRealization Y n β).X.toSchPseudofunctor.map w.op.toLoc).toFunctor.obj a) ≅
        (h'.app ⟨op W⟩).toFunctor.obj wz.snd :=
    (Cat.Hom.toNatIso (p.naturality w.op.toLoc)).app a ≪≫
      (B.toSchPseudofunctor.map w.op.toLoc).toFunctor.mapIso η ≪≫
      ((Cat.Hom.toNatIso (h'.naturality w.op.toLoc)).app ptv).symm ≪≫
      (h'.app ⟨op W⟩).toFunctor.mapIso ept
  let zM_W : CategoricalPullback (p.app ⟨op W⟩).toFunctor (h'.app ⟨op W⟩).toFunctor :=
    ⟨((stableMapDMRealization Y n β).X.toSchPseudofunctor.map w.op.toLoc).toFunctor.obj a,
      wz.snd, cellBase⟩
  let l_M : zM_W ≅ (TauCeti.Stack.twoFiberProduct.map p h' w.op).obj zM :=
    twoFiberProduct_map_liftIso p h' w v a η zM ezM wz.snd ept
  have hzM_iso : zM_W.iso.inv = wz.iso.inv ≫ point.iso.inv :=
    iso_trans_four_inv
      ((Cat.Hom.toNatIso (p.naturality w.op.toLoc)).app a)
      ((B.toSchPseudofunctor.map w.op.toLoc).toFunctor.mapIso η)
      ((Cat.Hom.toNatIso (h'.naturality w.op.toLoc)).app ptv).symm
      ((h'.app ⟨op W⟩).toFunctor.mapIso ept)
      wz.iso
  -- Step 4: extract `eM_W` and `eC_W` from `eπ`, `ep'`, and `eU_down`
  let eπ_x : y.fst ≅ (iM.app tW).toFunctor.obj x.fst :=
    ULiftHom.down.mapIso ((Cat.Hom.toNatIso (eπ tW)).app x)
  let ep'_x : y.snd ≅ (iC.app tW).toFunctor.obj x.snd :=
    ULiftHom.down.mapIso ((Cat.Hom.toNatIso (ep' tW)).app x)
  let eM_W : (iM.app tW).toFunctor.obj x.fst ≅ zM_W.fst :=
    eπ_x.symm ≪≫ (CategoricalPullback.π₁ _ _).mapIso eU_down
  let eC_W : (iC.app tW).toFunctor.obj x.snd ≅ wz.fst :=
    ep'_x.symm ≪≫ (CategoricalPullback.π₂ _ _).mapIso eU_down
  -- Step 5: `cmp_M ≫ m.hom = cmp_C`
  have hW_snd : ((schemeStack T').toSchPseudofunctor.map vW.op.toLoc).toFunctor.obj idT' = wz.snd := by
    have h1 : ((schemeStack T').toSchPseudofunctor.map vW.op.toLoc).toFunctor.obj idT' =
        (⟨⟨vW⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op W⟩) := by
      have hid : idT' = schemePt (𝟙 T') := (schemePt_eq_mk (𝟙 T')).symm
      rw [hid]
      exact (schemePt_map vW.op (𝟙 T')).trans
        ((congrArg schemePt (Category.comp_id vW)).trans (schemePt_eq_mk vW))
    exact h1.trans hz.symm
  have hcmp_tri :
      (fibreCurveComparison p bCurve h' vW idT' zM_W hW_snd ≫
        (bCurve.app ⟨op W⟩).toFunctor.map ((p.app ⟨op W⟩).toFunctor.map eM_W.inv) ≫
        liftCurveComparison p₀ iM iB p bCurve ib ip (s := tW) x.fst) ≫ m.hom =
      fibreCurveComparison q bCurve h' vW idT' wz hW_snd ≫
        (bCurve.app ⟨op W⟩).toFunctor.map ((q.app ⟨op W⟩).toFunctor.map eC_W.inv) ≫
        liftCurveComparison ((universalPrestableCurve.{0} n).projectionOver S)
          iC iB q bCurve ib iq (s := tW) x.snd :=
    cmp_comp_m_eq_cmpC p₀ ((universalPrestableCurve.{0} n).projectionOver S)
      iM iC iB p q bCurve ib ip iq h' idT' kW vW wz hW_snd
      (((stableMapDMRealization Y n β).X.toSchPseudofunctor.map w.op.toLoc).toFunctor.obj a)
      cell y eU_down.inv x.fst x.snd eπ_x.hom ep'_x.hom m.hom hm_cell cellBase hzM_iso
      eM_W rfl eC_W rfl
  -- Steps 6–8: evaluate `liftCurveMap` at `pt_D` and match with `F` at `point`
  have hlift_val := liftCurveMap_eval_of_cmp_tri Y n β p₀ mp iM iB iC p q bCurve ib ip iq
    hFullM hSliceB h' R' eR heR_base heR_sec w v zM hM_snd kV uV eV z hz
    zM_W hW_snd hW_snd l_M kW x.fst eM_W x.snd eC_W m hcmp_tri pt_D hpt_fst hpt_snd
  have hval := stableMapCurvePointValue_of_hCell Y n β p₀ mp hBG hBS hCG hCS
    p q iU eAbs F hF hSliceU kW x m hm_fam eU_lift
  exact hval.trans hlift_val.symm

end HodgeAtoms.Stack

end
