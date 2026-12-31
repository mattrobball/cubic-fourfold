module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_marked_section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.projection_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.presentation_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.section_tests
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.fibre_iso
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.isoP.api
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.iso_p_hom_induced_pull_incl_map
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public noncomputable section

open CategoryTheory CategoryTheory.Limits Bicategory AlgebraicGeometry Opposite
open TauCeti TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option cleanup.letToHave false

set_option backward.isDefEq.respectTransparency false in
/-- The inverse identity constraint of the fixed-degree stable-map pseudofunctor, followed by the
first pullback projection along `𝟙 T`, is the identity on the curve total space. -/
theorem degreeStableMap_mapId_inv_curve_comp_fst
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (T : Over (Spec (.of ℂ)))
    (η : letI := degreeStableMapProperty_isClosed Y n β
      (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op T⟩) :
    letI := degreeStableMapProperty_isClosed Y n β
    let N₀ := (degreeStableMapProperty Y n β).fullsubcategory
    ((N₀.mapId ⟨op T⟩).inv.toNatTrans.app η).hom.iso.hom.hom.curve.hom ≫
      pullback.fst η.obj.of.obj.curve.toBase (𝟙 T.left) = 𝟙 _ := by
  let _ := degreeStableMapProperty_isClosed Y n β
  let N₀ := (degreeStableMapProperty Y n β).fullsubcategory
  have hhom : ((N₀.mapId ⟨op T⟩).hom.toNatTrans.app η).hom.iso.hom.hom.curve.hom =
      pullback.fst η.obj.of.obj.curve.toBase (𝟙 T.left) := by
    change ((markedMapPullId Y.structureMap n T).hom.app η.obj).iso.hom.hom.curve.hom = _
    simp only [markedMapPullId]
    erw [ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom, PrestableMap.isoMk_hom_curve]
    simp
  rw [← hhom]
  have hid : (N₀.mapId ⟨op T⟩).inv.toNatTrans.app η ≫
      (N₀.mapId ⟨op T⟩).hom.toNatTrans.app η = 𝟙 η :=
    congrArg (fun τ => τ.toNatTrans.app η) (N₀.mapId ⟨op T⟩).inv_hom_id
  exact congrArg (fun k => k.hom.iso.hom.hom.curve.hom) hid

set_option backward.isDefEq.respectTransparency false in
/-- Forward pullback compatibility square extracted from a coherent slice comparison. -/
theorem coherentSliceComparison_nat_hom {S : Scheme.{0}}
    {F G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {q : F ⟶ G} {Q : sliceExtension F ⟶ sliceExtension G}
    (qCoh : ∀ (R : Scheme.{0}) (g : R ⟶ S),
      inclFibre (F := F) R g ⋙ (Q.app ⟨op R⟩).toFunctor ≅
        (q.app ⟨op (Over.mk g)⟩).toFunctor ⋙ inclFibre (F := G) R g)
    (hq : ∀ (R R' : Scheme.{0}) (f : R' ⟶ R) (g : R ⟶ S) (x : F.obj ⟨op (Over.mk g)⟩),
      let fOver : Over.mk (f ≫ g) ⟶ Over.mk g := Over.homMk f rfl
      ((sliceExtension G).map f.op.toLoc).toFunctor.map ((qCoh R g).hom.app x) ≫
        (eqToIso (pullObj_mk (F := G) fOver ((q.app ⟨op (Over.mk g)⟩).toFunctor.obj x)).symm).hom ≫
        (inclFibre (F := G) R' (f ≫ g)).map ((q.naturality fOver.op.toLoc).inv.toNatTrans.app x) =
      (Q.naturality f.op.toLoc).inv.toNatTrans.app ((inclFibre (F := F) R g).obj x) ≫
        (Q.app ⟨op R'⟩).toFunctor.map (eqToIso (pullObj_mk (F := F) fOver x).symm).hom ≫
        (qCoh R' (f ≫ g)).hom.app ((F.map fOver.op.toLoc).toFunctor.obj x))
    {R R' : Scheme.{0}} (f : R' ⟶ R) (g : R ⟶ S) (x : F.obj ⟨op (Over.mk g)⟩) :
    let fOver : Over.mk (f ≫ g) ⟶ Over.mk g := Over.homMk f rfl
    (qCoh R' (f ≫ g)).inv.app ((F.map fOver.op.toLoc).toFunctor.obj x) ≫
        (Q.app ⟨op R'⟩).toFunctor.map (eqToHom (inclFibre_pull_eq F f g x)) ≫
        (Q.naturality f.op.toLoc).hom.toNatTrans.app ((inclFibre (F := F) R g).obj x) =
      (inclFibre (F := G) R' (f ≫ g)).map ((q.naturality fOver.op.toLoc).hom.toNatTrans.app x) ≫
        eqToHom (inclFibre_pull_eq G f g ((q.app ⟨op (Over.mk g)⟩).toFunctor.obj x)) ≫
        ((sliceExtension G).map f.op.toLoc).toFunctor.map ((qCoh R g).inv.app x) := by
  intro fOver
  have h1 := hq R R' f g x
  dsimp only [eqToIso.hom, eqToHom_refl] at h1
  erw [Category.id_comp, CategoryTheory.Functor.map_id, Category.id_comp] at h1
  have hQid : (Q.naturality f.op.toLoc).hom.toNatTrans.app ((inclFibre (F := F) R g).obj x) ≫
      (Q.naturality f.op.toLoc).inv.toNatTrans.app ((inclFibre (F := F) R g).obj x) = 𝟙 _ :=
    congrArg (fun τ => τ.toNatTrans.app ((inclFibre (F := F) R g).obj x))
      (Q.naturality f.op.toLoc).hom_inv_id
  have hqid : (q.naturality fOver.op.toLoc).inv.toNatTrans.app x ≫
      (q.naturality fOver.op.toLoc).hom.toNatTrans.app x = 𝟙 _ :=
    congrArg (fun τ => τ.toNatTrans.app x) (q.naturality fOver.op.toLoc).inv_hom_id
  have hqMap : (inclFibre (F := G) R' (f ≫ g)).map ((q.naturality fOver.op.toLoc).inv.toNatTrans.app x) ≫
      (inclFibre (F := G) R' (f ≫ g)).map ((q.naturality fOver.op.toLoc).hom.toNatTrans.app x) = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, hqid, CategoryTheory.Functor.map_id]
  have hfwd : (qCoh R' (f ≫ g)).hom.app ((F.map fOver.op.toLoc).toFunctor.obj x) ≫
      (inclFibre (F := G) R' (f ≫ g)).map ((q.naturality fOver.op.toLoc).hom.toNatTrans.app x) =
      (Q.naturality f.op.toLoc).hom.toNatTrans.app ((inclFibre (F := F) R g).obj x) ≫
        ((sliceExtension G).map f.op.toLoc).toFunctor.map ((qCoh R g).hom.app x) := by
    have h2 := congrArg (fun k =>
      (Q.naturality f.op.toLoc).hom.toNatTrans.app ((inclFibre (F := F) R g).obj x) ≫ k ≫
        (inclFibre (F := G) R' (f ≫ g)).map ((q.naturality fOver.op.toLoc).hom.toNatTrans.app x)) h1
    simp only [Category.assoc] at h2
    erw [hqMap, Category.comp_id, ← Category.assoc, hQid, Category.id_comp] at h2
    exact h2.symm
  have h3 := congrArg (fun k =>
    (qCoh R' (f ≫ g)).inv.app ((F.map fOver.op.toLoc).toFunctor.obj x) ≫ k ≫
      ((sliceExtension G).map f.op.toLoc).toFunctor.map ((qCoh R g).inv.app x)) hfwd
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc] at h3
  rw [← CategoryTheory.Functor.map_comp, Iso.hom_inv_id_app] at h3
  erw [CategoryTheory.Functor.map_id, Category.comp_id] at h3
  erw [eqToHom_refl, eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp]
  exact h3.symm

set_option backward.isDefEq.respectTransparency false in
private theorem bubble_fibre_product_base_change_eq
    {S : Scheme.{0}}
    {F G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (sLeft : sliceExtension F ⟶ sliceExtension G)
    (q : F ⟶ G)
    (cf : ∀ (R : Scheme.{0}) (g : R ⟶ S),
      inclFibre (F := F) R g ⋙ (sLeft.app ⟨op R⟩).toFunctor ≅
        (q.app ⟨op (Over.mk g)⟩).toFunctor ⋙ inclFibre (F := G) R g)
    (hcf : ∀ (R R' : Scheme.{0}) (f : R' ⟶ R) (g : R ⟶ S) (x : F.obj ⟨op (Over.mk g)⟩),
      let fOver : Over.mk (f ≫ g) ⟶ Over.mk g := Over.homMk f rfl
      ((sliceExtension G).map f.op.toLoc).toFunctor.map ((cf R g).hom.app x) ≫
        (eqToIso (pullObj_mk (F := G) fOver ((q.app ⟨op (Over.mk g)⟩).toFunctor.obj x)).symm).hom ≫
        (inclFibre (F := G) R' (f ≫ g)).map ((q.naturality fOver.op.toLoc).inv.toNatTrans.app x) =
      (sLeft.naturality f.op.toLoc).inv.toNatTrans.app ((inclFibre (F := F) R g).obj x) ≫
        (sLeft.app ⟨op R'⟩).toFunctor.map (eqToIso (pullObj_mk (F := F) fOver x).symm).hom ≫
        (cf R' (f ≫ g)).hom.app ((F.map fOver.op.toLoc).toFunctor.obj x))
    (T V : Scheme.{0}) (f : V ⟶ T)
    (g : T ⟶ S) (ξ : F.obj ⟨op (Over.mk g)⟩)
    (m : (sliceExtension F).obj ⟨op T⟩) (mk : (inclFibre (F := F) T g).obj ξ = m)
    (Z : (sliceExtension G).obj ⟨op V⟩)
    (k : ((sliceExtension G).map f.op.toLoc).toFunctor.obj ((sLeft.app ⟨op T⟩).toFunctor.obj m) ⟶ Z) :
    let fOver : Over.mk (f ≫ g) ⟶ Over.mk g := Over.homMk f rfl
    let eFst : (inclFibre (F := F) V (f ≫ g)).obj ((F.map fOver.op.toLoc).toFunctor.obj ξ) ≅
        ((sliceExtension F).map f.op.toLoc).toFunctor.obj m :=
      eqToIso (inclFibre_pull_eq F f g ξ) ≪≫
        ((sliceExtension F).map f.op.toLoc).toFunctor.mapIso (eqToIso mk)
    ∀ (ξ' : F.obj ⟨op (Over.mk (f ≫ g))⟩)
    (mk' : (inclFibre (F := F) V (f ≫ g)).obj ξ' = ((sliceExtension F).map f.op.toLoc).toFunctor.obj m)
    (δ : ξ' ⟶ (F.map fOver.op.toLoc).toFunctor.obj ξ),
    (inclFibre (F := F) V (f ≫ g)).map δ = eqToHom mk' ≫ eFst.inv →
    let φ : (q.app ⟨op (Over.mk (f ≫ g))⟩).toFunctor.obj ξ' ⟶
        (G.map fOver.op.toLoc).toFunctor.obj
          ((q.app ⟨op (Over.mk g)⟩).toFunctor.obj ξ) :=
      (q.app ⟨op (Over.mk (f ≫ g))⟩).toFunctor.map δ ≫
        (q.naturality fOver.op.toLoc).hom.toNatTrans.app ξ
    (inclFibre (F := G) V (f ≫ g)).map φ ≫
      eqToHom (inclFibre_pull_eq G f g ((q.app ⟨op (Over.mk g)⟩).toFunctor.obj ξ)) ≫
      ((sliceExtension G).map f.op.toLoc).toFunctor.map ((cf T g).inv.app ξ) ≫
      ((sliceExtension G).map f.op.toLoc).toFunctor.map ((sLeft.app ⟨op T⟩).toFunctor.map (eqToHom mk)) ≫ k =
    (cf V (f ≫ g)).inv.app ξ' ≫
      (sLeft.app ⟨op V⟩).toFunctor.map (eqToHom mk') ≫
      (sLeft.naturality f.op.toLoc).hom.toNatTrans.app m ≫ k := by
      intro fOver eFst ξ' mk' δ hδ φ
      have hnat_cf := (cf V (f ≫ g)).inv.naturality δ
      dsimp only [CategoryTheory.Functor.comp_map] at hnat_cf
      have hcoh := coherentSliceComparison_nat_hom (F := F) (G := G) (q := q)
        (Q := sLeft) cf hcf f g ξ
      dsimp only at hcoh
      have hsn := (sLeft.naturality f.op.toLoc).hom.toNatTrans.naturality
          (eqToHom mk)
      dsimp only [Cat.Hom.comp_toFunctor, CategoryTheory.Functor.comp_map] at hsn
      have heFst_inv_comp : eFst.inv ≫ eqToHom (inclFibre_pull_eq F f g ξ) ≫
          ((sliceExtension F).map f.op.toLoc).toFunctor.map (eqToHom mk) =
          𝟙 (((sliceExtension F).map f.op.toLoc).toFunctor.obj m) := by
        exact eFst.inv_hom_id
      dsimp only [φ]
      rw [CategoryTheory.Functor.map_comp, Category.assoc,
        ← reassoc_of% hcoh, reassoc_of% hnat_cf]
      rw [← reassoc_of% hsn,
        ← reassoc_of% (sLeft.app ⟨op V⟩).toFunctor.map_comp,
        ← reassoc_of% (sLeft.app ⟨op V⟩).toFunctor.map_comp, hδ, Category.assoc, Category.assoc (eqToHom mk'),
        heFst_inv_comp, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
private theorem bubble_fibre_product_pull_square
    {S : Scheme.{0}}
    {F G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {SU : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (sLeft : sliceExtension F ⟶ sliceExtension G)
    (πU : SU ⟶ sliceExtension G)
    (q : F ⟶ G)
    (cf : ∀ (R : Scheme.{0}) (g : R ⟶ S),
      inclFibre (F := F) R g ⋙ (sLeft.app ⟨op R⟩).toFunctor ≅
        (q.app ⟨op (Over.mk g)⟩).toFunctor ⋙ inclFibre (F := G) R g)
    (hcf : ∀ (R R' : Scheme.{0}) (f : R' ⟶ R) (g : R ⟶ S) (x : F.obj ⟨op (Over.mk g)⟩),
      let fOver : Over.mk (f ≫ g) ⟶ Over.mk g := Over.homMk f rfl
      ((sliceExtension G).map f.op.toLoc).toFunctor.map ((cf R g).hom.app x) ≫
        (eqToIso (pullObj_mk (F := G) fOver ((q.app ⟨op (Over.mk g)⟩).toFunctor.obj x)).symm).hom ≫
        (inclFibre (F := G) R' (f ≫ g)).map ((q.naturality fOver.op.toLoc).inv.toNatTrans.app x) =
      (sLeft.naturality f.op.toLoc).inv.toNatTrans.app ((inclFibre (F := F) R g).obj x) ≫
        (sLeft.app ⟨op R'⟩).toFunctor.map (eqToIso (pullObj_mk (F := F) fOver x).symm).hom ≫
        (cf R' (f ≫ g)).hom.app ((F.map fOver.op.toLoc).toFunctor.obj x))
    (T V : Scheme.{0}) (f : V ⟶ T)
    (x : (TauCeti.Stack.twoFiberProduct sLeft πU).obj ⟨op T⟩) :
    let P := TauCeti.Stack.twoFiberProduct sLeft πU
    let gOf {R : Scheme.{0}} (m : (sliceExtension F).obj ⟨op R⟩) : R ⟶ S :=
      SliceExtension.g m
    let ξOf {R : Scheme.{0}} (m : (sliceExtension F).obj ⟨op R⟩) :
        F.obj ⟨op (Over.mk (gOf m))⟩ :=
      (SliceExtension.base_eq m).symm ▸ m.1.fiber
    let βOf (R : Scheme.{0}) (r : P.obj ⟨op R⟩) :
        (inclFibre (F := G) R (gOf r.fst)).obj
          ((q.app ⟨op (Over.mk (gOf r.fst))⟩).toFunctor.obj (ξOf r.fst)) ≅
        (πU.app ⟨op R⟩).toFunctor.obj r.snd :=
      ((cf R (gOf r.fst)).app (ξOf r.fst)).symm ≪≫
        (sLeft.app ⟨op R⟩).toFunctor.mapIso (eqToIso (SliceExtension.mk_eta r.fst)) ≪≫ r.iso
    let y := (P.map f.op.toLoc).toFunctor.obj x
    let g := gOf x.fst
    let ξ := ξOf x.fst
    let fOver : Over.mk (f ≫ g) ⟶ Over.mk g := Over.homMk f rfl
    let eFst : (inclFibre (F := F) V (f ≫ g)).obj ((F.map fOver.op.toLoc).toFunctor.obj ξ) ≅
        y.fst :=
      eqToIso (inclFibre_pull_eq F f g ξ) ≪≫
        ((sliceExtension F).map f.op.toLoc).toFunctor.mapIso (eqToIso (SliceExtension.mk_eta x.fst))
    ∀ (ξ' : F.obj ⟨op (Over.mk (f ≫ g))⟩)
    (mk' : (inclFibre (F := F) V (f ≫ g)).obj ξ' = y.fst)
    (δ : ξ' ⟶ (F.map fOver.op.toLoc).toFunctor.obj ξ),
    (inclFibre (F := F) V (f ≫ g)).map δ = eqToHom mk' ≫ eFst.inv →
    let β' := ((cf V (f ≫ g)).app ξ').symm ≪≫
        (sLeft.app ⟨op V⟩).toFunctor.mapIso (eqToIso mk') ≪≫ y.iso
    let φ : (q.app ⟨op (Over.mk (f ≫ g))⟩).toFunctor.obj ξ' ⟶
        (G.map fOver.op.toLoc).toFunctor.obj
          ((q.app ⟨op (Over.mk g)⟩).toFunctor.obj ξ) :=
      (q.app ⟨op (Over.mk (f ≫ g))⟩).toFunctor.map δ ≫
        (q.naturality fOver.op.toLoc).hom.toNatTrans.app ξ
    let α' : (inclFibre (F := G) V (f ≫ g)).obj
        ((G.map fOver.op.toLoc).toFunctor.obj
          ((q.app ⟨op (Over.mk g)⟩).toFunctor.obj ξ)) ≅
        (πU.app ⟨op V⟩).toFunctor.obj y.snd :=
      eqToIso (inclFibre_pull_eq G f g ((q.app ⟨op (Over.mk g)⟩).toFunctor.obj ξ)) ≪≫
        ((sliceExtension G).map f.op.toLoc).toFunctor.mapIso (βOf T x) ≪≫
        (Cat.Hom.toNatIso (πU.naturality f.op.toLoc)).symm.app x.snd
    (inclFibre (F := G) V (f ≫ g)).map φ ≫ α'.hom =
        β'.hom ≫ (πU.app ⟨op V⟩).toFunctor.map (𝟙 y.snd) := by
      intro P gOf ξOf βOf y g ξ fOver eFst ξ' mk' δ hδ β' φ α'
      rw [CategoryTheory.Functor.map_id, Category.comp_id]
      have hy_iso : y.iso.hom =
          (sLeft.naturality f.op.toLoc).hom.toNatTrans.app x.fst ≫
            ((sliceExtension G).map f.op.toLoc).toFunctor.map x.iso.hom ≫
            (πU.naturality f.op.toLoc).inv.toNatTrans.app x.snd := rfl
      have hβ' : β'.hom =
          ((cf V (f ≫ g)).inv.app ξ') ≫
            (sLeft.app ⟨op V⟩).toFunctor.map (eqToHom mk') ≫
            (sLeft.naturality f.op.toLoc).hom.toNatTrans.app x.fst ≫
            ((sliceExtension G).map f.op.toLoc).toFunctor.map x.iso.hom ≫
            (πU.naturality f.op.toLoc).inv.toNatTrans.app x.snd := by
        simp only [β', Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.mapIso_hom,
          eqToIso.hom, hy_iso]
        rfl
      have hα' : α'.hom =
          eqToHom (inclFibre_pull_eq G f g ((q.app ⟨op (Over.mk g)⟩).toFunctor.obj ξ)) ≫
            ((sliceExtension G).map f.op.toLoc).toFunctor.map ((cf T g).inv.app ξ) ≫
            ((sliceExtension G).map f.op.toLoc).toFunctor.map
              ((sLeft.app ⟨op T⟩).toFunctor.map (eqToHom (SliceExtension.mk_eta x.fst))) ≫
            ((sliceExtension G).map f.op.toLoc).toFunctor.map x.iso.hom ≫
            (πU.naturality f.op.toLoc).inv.toNatTrans.app x.snd := by
        simp only [α', βOf, Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.mapIso_hom,
          eqToIso.hom, CategoryTheory.Functor.map_comp, Category.assoc]
        rfl
      rw [hβ', hα']
      exact bubble_fibre_product_base_change_eq sLeft q cf hcf T V f g ξ x.fst
        (SliceExtension.mk_eta x.fst) _
        (((sliceExtension G).map f.op.toLoc).toFunctor.map x.iso.hom ≫
          (πU.naturality f.op.toLoc).inv.toNatTrans.app x.snd) ξ' mk' δ hδ

set_option backward.isDefEq.respectTransparency false in
/-- Pullback compatibility of the bubble-chart open and coordinate on the 2-fibre product `P`,
stated polymorphically over slice pseudofunctors `(F, G, SU)` to avoid unfolding moduli stacks. -/
theorem bubble_fibre_product_pullback
    {S : Scheme.{0}}
    {F G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {SU : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (sLeft : sliceExtension F ⟶ sliceExtension G)
    (πU : SU ⟶ sliceExtension G)
    (q : F ⟶ G)
    (cf : ∀ (R : Scheme.{0}) (g : R ⟶ S),
      inclFibre (F := F) R g ⋙ (sLeft.app ⟨op R⟩).toFunctor ≅
        (q.app ⟨op (Over.mk g)⟩).toFunctor ⋙ inclFibre (F := G) R g)
    (hcf : ∀ (R R' : Scheme.{0}) (f : R' ⟶ R) (g : R ⟶ S) (x : F.obj ⟨op (Over.mk g)⟩),
      let fOver : Over.mk (f ≫ g) ⟶ Over.mk g := Over.homMk f rfl
      ((sliceExtension G).map f.op.toLoc).toFunctor.map ((cf R g).hom.app x) ≫
        (eqToIso (pullObj_mk (F := G) fOver ((q.app ⟨op (Over.mk g)⟩).toFunctor.obj x)).symm).hom ≫
        (inclFibre (F := G) R' (f ≫ g)).map ((q.naturality fOver.op.toLoc).inv.toNatTrans.app x) =
      (sLeft.naturality f.op.toLoc).inv.toNatTrans.app ((inclFibre (F := F) R g).obj x) ≫
        (sLeft.app ⟨op R'⟩).toFunctor.map (eqToIso (pullObj_mk (F := F) fOver x).symm).hom ≫
        (cf R' (f ≫ g)).hom.app ((F.map fOver.op.toLoc).toFunctor.obj x))
    (curveTotal : ∀ (R : Over S), G.obj ⟨op R⟩ → Scheme.{0})
    (curveHom : ∀ {R : Over S} {η₁ η₂ : G.obj ⟨op R⟩},
      (η₁ ⟶ η₂) → (curveTotal R η₁ ⟶ curveTotal R η₂))
    (curvePullFst : ∀ {R₁ R₂ : Over S} (f : R₂ ⟶ R₁) (η : G.obj ⟨op R₁⟩),
      curveTotal R₂ ((G.map f.op.toLoc).toFunctor.obj η) ⟶ curveTotal R₁ η)
    (Obub : ∀ (R : Over S) (ξ : F.obj ⟨op R⟩),
      (R.left ⟶ curveTotal R ((q.app ⟨op R⟩).toFunctor.obj ξ)) → R.left.Opens)
    (wbub : ∀ (R : Over S) (ξ : F.obj ⟨op R⟩)
      (z : R.left ⟶ curveTotal R ((q.app ⟨op R⟩).toFunctor.obj ξ)),
      Obub R ξ z = ⊤ → Γ(R.left, ⊤))
    (hnat_bub : ∀ (R₁ R₂ : Over S) (g : R₂ ⟶ R₁) (ξ : F.obj ⟨op R₁⟩) (ζ : F.obj ⟨op R₂⟩)
      (φ : (q.app ⟨op R₂⟩).toFunctor.obj ζ ⟶
        (G.map g.op.toLoc).toFunctor.obj ((q.app ⟨op R₁⟩).toFunctor.obj ξ))
      (z : R₁.left ⟶ curveTotal R₁ ((q.app ⟨op R₁⟩).toFunctor.obj ξ))
      (y : R₂.left ⟶ curveTotal R₂ ((q.app ⟨op R₂⟩).toFunctor.obj ζ)),
      y ≫ curveHom φ ≫ curvePullFst g ((q.app ⟨op R₁⟩).toFunctor.obj ξ) = g.left ≫ z →
      Obub R₂ ζ y = g.left ⁻¹ᵁ Obub R₁ ξ z ∧
      ∀ h h', wbub R₂ ζ y h' = g.left.appTop (wbub R₁ ξ z h))
    (pt : ∀ (T : Scheme.{0}) (g : T ⟶ S) (η : G.obj ⟨op (Over.mk g)⟩)
      (u : SU.obj ⟨op T⟩),
      ((inclFibre (F := G) T g).obj η ≅ (πU.app ⟨op T⟩).toFunctor.obj u) →
      (T ⟶ curveTotal (Over.mk g) η))
    (hpt_mor : ∀ T g (η₁ η₂ : G.obj ⟨op (Over.mk g)⟩) (θ : η₁ ⟶ η₂)
      (u₁ u₂ : SU.obj ⟨op T⟩) (ψ : u₁ ⟶ u₂)
      (α₁ : (inclFibre (F := G) T g).obj η₁ ≅ (πU.app ⟨op T⟩).toFunctor.obj u₁)
      (α₂ : (inclFibre (F := G) T g).obj η₂ ≅ (πU.app ⟨op T⟩).toFunctor.obj u₂),
      (inclFibre (F := G) T g).map θ ≫ α₂.hom = α₁.hom ≫ (πU.app ⟨op T⟩).toFunctor.map ψ →
      pt T g η₁ u₁ α₁ ≫ curveHom θ = pt T g η₂ u₂ α₂)
    (hpt_pull : ∀ {V T : Scheme.{0}} (f : V ⟶ T) (g : T ⟶ S)
      (η : G.obj ⟨op (Over.mk g)⟩) (u : SU.obj ⟨op T⟩)
      (α : (inclFibre (F := G) T g).obj η ≅ (πU.app ⟨op T⟩).toFunctor.obj u),
      let fOver : Over.mk (f ≫ g) ⟶ Over.mk g := Over.homMk f rfl
      let η' : G.obj ⟨op (Over.mk (f ≫ g))⟩ := (G.map fOver.op.toLoc).toFunctor.obj η
      let u' : SU.obj ⟨op V⟩ := (SU.map f.op.toLoc).toFunctor.obj u
      let α' : (inclFibre (F := G) V (f ≫ g)).obj η' ≅ (πU.app ⟨op V⟩).toFunctor.obj u' :=
        eqToIso (inclFibre_pull_eq G f g η) ≪≫
          ((sliceExtension G).map f.op.toLoc).toFunctor.mapIso α ≪≫
          (Cat.Hom.toNatIso (πU.naturality f.op.toLoc)).symm.app u
      pt V (f ≫ g) η' u' α' ≫ curvePullFst fOver η = f ≫ pt T g η u α)
    (T V : Scheme.{0}) (f : V ⟶ T)
    (x : (TauCeti.Stack.twoFiberProduct sLeft πU).obj ⟨op T⟩) :
    let P := TauCeti.Stack.twoFiberProduct sLeft πU
    let gOf {R : Scheme.{0}} (m : (sliceExtension F).obj ⟨op R⟩) : R ⟶ S :=
      SliceExtension.g m
    let ξOf {R : Scheme.{0}} (m : (sliceExtension F).obj ⟨op R⟩) :
        F.obj ⟨op (Over.mk (gOf m))⟩ :=
      (SliceExtension.base_eq m).symm ▸ m.1.fiber
    let βOf (R : Scheme.{0}) (r : P.obj ⟨op R⟩) :
        (inclFibre (F := G) R (gOf r.fst)).obj
          ((q.app ⟨op (Over.mk (gOf r.fst))⟩).toFunctor.obj (ξOf r.fst)) ≅
        (πU.app ⟨op R⟩).toFunctor.obj r.snd :=
      ((cf R (gOf r.fst)).app (ξOf r.fst)).symm ≪≫
        (sLeft.app ⟨op R⟩).toFunctor.mapIso (eqToIso (SliceExtension.mk_eta r.fst)) ≪≫ r.iso
    let zP (R : Scheme.{0}) (r : P.obj ⟨op R⟩) :=
      pt R (gOf r.fst) ((q.app ⟨op (Over.mk (gOf r.fst))⟩).toFunctor.obj (ξOf r.fst))
        r.snd (βOf R r)
    let y := (P.map f.op.toLoc).toFunctor.obj x
    Obub (Over.mk (gOf y.fst)) (ξOf y.fst) (zP V y) =
      f ⁻¹ᵁ Obub (Over.mk (gOf x.fst)) (ξOf x.fst) (zP T x) ∧
    ∀ hx hy,
      wbub (Over.mk (gOf y.fst)) (ξOf y.fst) (zP V y) hy =
        f.appTop (wbub (Over.mk (gOf x.fst)) (ξOf x.fst) (zP T x) hx) := by
  intro P gOf ξOf βOf zP y
  let g := gOf x.fst
  let ξ := ξOf x.fst
  let fOver : Over.mk (f ≫ g) ⟶ Over.mk g := Over.homMk f rfl
  let eFst : (inclFibre (F := F) V (f ≫ g)).obj ((F.map fOver.op.toLoc).toFunctor.obj ξ) ≅
      y.fst :=
    eqToIso (inclFibre_pull_eq F f g ξ) ≪≫
      ((sliceExtension F).map f.op.toLoc).toFunctor.mapIso (eqToIso (SliceExtension.mk_eta x.fst))
  let eY : (inclFibre (F := F) V (gOf y.fst)).obj (ξOf y.fst) ≅
      (inclFibre (F := F) V (f ≫ g)).obj ((F.map fOver.op.toLoc).toFunctor.obj ξ) :=
    eqToIso (SliceExtension.mk_eta y.fst) ≪≫ eFst.symm
  have hgy : gOf y.fst = f ≫ g := eq_of_inclFibre_iso eY
  have hpull_at : ∀ (g' : V ⟶ S) (hg' : g' = f ≫ g)
      (ξ' : F.obj ⟨op (Over.mk g')⟩)
      (mk' : (inclFibre (F := F) V g').obj ξ' = y.fst),
      let β' := ((cf V g').app ξ').symm ≪≫
        (sLeft.app ⟨op V⟩).toFunctor.mapIso (eqToIso mk') ≪≫ y.iso
      Obub (Over.mk g') ξ' (pt V g' ((q.app ⟨op (Over.mk g')⟩).toFunctor.obj ξ') y.snd β') =
        f ⁻¹ᵁ Obub (Over.mk (gOf x.fst)) (ξOf x.fst) (zP T x) ∧
      ∀ hx hy,
        wbub (Over.mk g') ξ' (pt V g' ((q.app ⟨op (Over.mk g')⟩).toFunctor.obj ξ') y.snd β') hy =
          f.appTop (wbub (Over.mk (gOf x.fst)) (ξOf x.fst) (zP T x) hx) := by
    rintro _ rfl ξ' mk' β'
    have : (inclFibre (F := F) V (f ≫ g)).Full := inclFibre_full V (f ≫ g)
    let δ : ξ' ⟶ (F.map fOver.op.toLoc).toFunctor.obj ξ :=
      (inclFibre (F := F) V (f ≫ g)).preimage (eqToHom mk' ≫ eFst.inv)
    have hδ : (inclFibre (F := F) V (f ≫ g)).map δ = eqToHom mk' ≫ eFst.inv :=
      CategoryTheory.Functor.map_preimage _ _
    let φ : (q.app ⟨op (Over.mk (f ≫ g))⟩).toFunctor.obj ξ' ⟶
        (G.map fOver.op.toLoc).toFunctor.obj
          ((q.app ⟨op (Over.mk g)⟩).toFunctor.obj ξ) :=
      (q.app ⟨op (Over.mk (f ≫ g))⟩).toFunctor.map δ ≫
        (q.naturality fOver.op.toLoc).hom.toNatTrans.app ξ
    let α' : (inclFibre (F := G) V (f ≫ g)).obj
        ((G.map fOver.op.toLoc).toFunctor.obj
          ((q.app ⟨op (Over.mk g)⟩).toFunctor.obj ξ)) ≅
        (πU.app ⟨op V⟩).toFunctor.obj y.snd :=
      eqToIso (inclFibre_pull_eq G f g ((q.app ⟨op (Over.mk g)⟩).toFunctor.obj ξ)) ≪≫
        ((sliceExtension G).map f.op.toLoc).toFunctor.mapIso (βOf T x) ≪≫
        (Cat.Hom.toNatIso (πU.naturality f.op.toLoc)).symm.app x.snd
    have hsq : (inclFibre (F := G) V (f ≫ g)).map φ ≫ α'.hom =
        β'.hom ≫ (πU.app ⟨op V⟩).toFunctor.map (𝟙 y.snd) := by
      exact bubble_fibre_product_pull_square sLeft πU q cf hcf T V f x ξ' mk' δ hδ
    have hpt1 := hpt_mor V (f ≫ g) _ _ φ y.snd y.snd (𝟙 y.snd) β' α' hsq
    have hpt2 := hpt_pull f g ((q.app ⟨op (Over.mk g)⟩).toFunctor.obj ξ) x.snd (βOf T x)
    have hcomm : pt V (f ≫ g) ((q.app ⟨op (Over.mk (f ≫ g))⟩).toFunctor.obj ξ') y.snd β' ≫
        curveHom φ ≫ curvePullFst fOver ((q.app ⟨op (Over.mk g)⟩).toFunctor.obj ξ) =
        f ≫ zP T x := by
      rw [← Category.assoc, hpt1]
      exact hpt2
    exact hnat_bub (Over.mk g) (Over.mk (f ≫ g)) fOver ξ ξ' φ (zP T x)
      (pt V (f ≫ g) ((q.app ⟨op (Over.mk (f ≫ g))⟩).toFunctor.obj ξ') y.snd β') hcomm
  exact hpull_at (gOf y.fst) hgy (ξOf y.fst) (SliceExtension.mk_eta y.fst)

set_option backward.isDefEq.respectTransparency false in
private theorem bubble_fibre_product_mark_zero
    {S : Scheme.{0}}
    {F G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {SU : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (sLeft : sliceExtension F ⟶ sliceExtension G)
    (πU : SU ⟶ sliceExtension G)
    (q : F ⟶ G)
    (cf : ∀ (R : Scheme.{0}) (g : R ⟶ S),
      inclFibre (F := F) R g ⋙ (sLeft.app ⟨op R⟩).toFunctor ≅
        (q.app ⟨op (Over.mk g)⟩).toFunctor ⋙ inclFibre (F := G) R g)
    (σU : sliceExtension G ⟶ SU)
    (t : (sliceExtension F) ⟶ TauCeti.Stack.twoFiberProduct sLeft πU)
    (ht_pi : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := (sliceExtension F)) (G := (sliceExtension F)))
      (t.vcomp (TauCeti.Stack.twoFiberProduct.fst.{1, 0} sLeft πU))
      (Pseudofunctor.StrongTrans.id (sliceExtension F)))
    (ht_g : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := (sliceExtension F)) (G := SU))
      (t.vcomp (TauCeti.Stack.twoFiberProduct.snd.{1, 0} sLeft πU))
      (sLeft.vcomp σU))
    (curveTotal : ∀ (R : Over S), G.obj ⟨op R⟩ → Scheme.{0})
    (curveHom : ∀ {R : Over S} {η₁ η₂ : G.obj ⟨op R⟩},
      (η₁ ⟶ η₂) → (curveTotal R η₁ ⟶ curveTotal R η₂))
    (curveMark : ∀ (R : Over S) (η : G.obj ⟨op R⟩), R.left ⟶ curveTotal R η)
    (Obub : ∀ (R : Over S) (ξ : F.obj ⟨op R⟩),
      (R.left ⟶ curveTotal R ((q.app ⟨op R⟩).toFunctor.obj ξ)) → R.left.Opens)
    (wbub : ∀ (R : Over S) (ξ : F.obj ⟨op R⟩)
      (z : R.left ⟶ curveTotal R ((q.app ⟨op R⟩).toFunctor.obj ξ)),
      Obub R ξ z = ⊤ → Γ(R.left, ⊤))
    (hmark_bub : ∀ (R : Over S) (ξ : F.obj ⟨op R⟩),
      ∃ h : Obub R ξ (curveMark R ((q.app ⟨op R⟩).toFunctor.obj ξ)) = ⊤,
        wbub R ξ (curveMark R ((q.app ⟨op R⟩).toFunctor.obj ξ)) h = 0)
    (pt : ∀ (T : Scheme.{0}) (g : T ⟶ S) (η : G.obj ⟨op (Over.mk g)⟩)
      (u : SU.obj ⟨op T⟩),
      ((inclFibre (F := G) T g).obj η ≅ (πU.app ⟨op T⟩).toFunctor.obj u) →
      (T ⟶ curveTotal (Over.mk g) η))
    (hpt_mor : ∀ T g (η₁ η₂ : G.obj ⟨op (Over.mk g)⟩) (θ : η₁ ⟶ η₂)
      (u₁ u₂ : SU.obj ⟨op T⟩) (ψ : u₁ ⟶ u₂)
      (α₁ : (inclFibre (F := G) T g).obj η₁ ≅ (πU.app ⟨op T⟩).toFunctor.obj u₁)
      (α₂ : (inclFibre (F := G) T g).obj η₂ ≅ (πU.app ⟨op T⟩).toFunctor.obj u₂),
      (inclFibre (F := G) T g).map θ ≫ α₂.hom = α₁.hom ≫ (πU.app ⟨op T⟩).toFunctor.map ψ →
      pt T g η₁ u₁ α₁ ≫ curveHom θ = pt T g η₂ u₂ α₂)
    (hpt_mark : ∀ T g (η : G.obj ⟨op (Over.mk g)⟩)
      (α : (inclFibre (F := G) T g).obj η ≅
        (πU.app ⟨op T⟩).toFunctor.obj
          ((σU.app ⟨op T⟩).toFunctor.obj ((inclFibre (F := G) T g).obj η))),
      pt T g η ((σU.app ⟨op T⟩).toFunctor.obj ((inclFibre (F := G) T g).obj η)) α =
        curveMark (Over.mk g) η)
    (hbub_sameBase : ∀ (T : Scheme.{0}) (g : T ⟶ S)
      (ξ₁ ξ₂ : F.obj ⟨op (Over.mk g)⟩)
      (θ : (q.app ⟨op (Over.mk g)⟩).toFunctor.obj ξ₁ ⟶
        (q.app ⟨op (Over.mk g)⟩).toFunctor.obj ξ₂)
      (z₁ : T ⟶ curveTotal (Over.mk g) ((q.app ⟨op (Over.mk g)⟩).toFunctor.obj ξ₁))
      (z₂ : T ⟶ curveTotal (Over.mk g) ((q.app ⟨op (Over.mk g)⟩).toFunctor.obj ξ₂)),
      z₁ ≫ curveHom θ = z₂ →
      Obub (Over.mk g) ξ₁ z₁ = Obub (Over.mk g) ξ₂ z₂ ∧
      ∀ h₁ h₂, wbub (Over.mk g) ξ₁ z₁ h₁ = wbub (Over.mk g) ξ₂ z₂ h₂) :
    let P := TauCeti.Stack.twoFiberProduct sLeft πU
    let gOf {T : Scheme.{0}} (m : (sliceExtension F).obj ⟨op T⟩) : T ⟶ S :=
      SliceExtension.g m
    let ξOf {T : Scheme.{0}} (m : (sliceExtension F).obj ⟨op T⟩) :
        F.obj ⟨op (Over.mk (gOf m))⟩ :=
      (SliceExtension.base_eq m).symm ▸ m.1.fiber
    let βOf (T : Scheme.{0}) (x : P.obj ⟨op T⟩) :
        (inclFibre (F := G) T (gOf x.fst)).obj
          ((q.app ⟨op (Over.mk (gOf x.fst))⟩).toFunctor.obj (ξOf x.fst)) ≅
        (πU.app ⟨op T⟩).toFunctor.obj x.snd :=
      ((cf T (gOf x.fst)).app (ξOf x.fst)).symm ≪≫
        (sLeft.app ⟨op T⟩).toFunctor.mapIso (eqToIso (SliceExtension.mk_eta x.fst)) ≪≫
        x.iso
    let zP (T : Scheme.{0}) (x : P.obj ⟨op T⟩) :
        T ⟶ curveTotal (Over.mk (gOf x.fst))
          ((q.app ⟨op (Over.mk (gOf x.fst))⟩).toFunctor.obj (ξOf x.fst)) :=
      pt T (gOf x.fst) ((q.app ⟨op (Over.mk (gOf x.fst))⟩).toFunctor.obj (ξOf x.fst))
        x.snd (βOf T x)
    let O (T : Scheme.{0}) (x : P.obj ⟨op T⟩) : T.Opens :=
      Obub (Over.mk (gOf x.fst)) (ξOf x.fst) (zP T x)
    let w (T : Scheme.{0}) (x : P.obj ⟨op T⟩) (h : O T x = ⊤) : Γ(T, ⊤) :=
      wbub (Over.mk (gOf x.fst)) (ξOf x.fst) (zP T x) h
    (∀ (T : Scheme.{0}) (m : (sliceExtension F).obj ⟨op T⟩),
        ∃ h : O T ((t.app ⟨op T⟩).toFunctor.obj m) = ⊤,
          w T ((t.app ⟨op T⟩).toFunctor.obj m) h = 0) := by
    intro P gOf ξOf βOf zP O w T m
    let y := (t.app ⟨op T⟩).toFunctor.obj m
    let g := gOf m
    let ξ := ξOf m
    let e_fst : y.fst ≅ m :=
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ht_pi ⟨op T⟩)).app m
    let e_snd : y.snd ≅ ((σU.app ⟨op T⟩).toFunctor.obj ((sLeft.app ⟨op T⟩).toFunctor.obj m)) :=
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ht_g ⟨op T⟩)).app m
    let eF : (inclFibre (F := F) T (gOf y.fst)).obj (ξOf y.fst) ≅
        (inclFibre (F := F) T g).obj ξ :=
      eqToIso (SliceExtension.mk_eta y.fst) ≪≫ e_fst ≪≫ (eqToIso (SliceExtension.mk_eta m)).symm
    have hg : gOf y.fst = g := eq_of_inclFibre_iso eF
    have hmark_at : ∀ (g' : T ⟶ S) (hg' : g' = g)
        (ξ' : F.obj ⟨op (Over.mk g')⟩)
        (eF' : (inclFibre (F := F) T g').obj ξ' ≅ (inclFibre (F := F) T g).obj ξ)
        (β' : (inclFibre (F := G) T g').obj
          ((q.app ⟨op (Over.mk g')⟩).toFunctor.obj ξ') ≅ (πU.app ⟨op T⟩).toFunctor.obj y.snd),
        ∃ h : Obub (Over.mk g') ξ' (pt T g' ((q.app ⟨op (Over.mk g')⟩).toFunctor.obj ξ') y.snd β') = ⊤,
          wbub (Over.mk g') ξ' (pt T g' ((q.app ⟨op (Over.mk g')⟩).toFunctor.obj ξ') y.snd β') h = 0 := by
      rintro _ rfl ξ' eF' β'
      have : (inclFibre (F := F) T g).Full := inclFibre_full T g
      have : (inclFibre (F := F) T g).Faithful := inclFibre_faithful T g
      let δ : ξ' ≅ ξ := (Functor.FullyFaithful.ofFullyFaithful (inclFibre (F := F) T g)).preimageIso eF'
      let θ := (q.app ⟨op (Over.mk g)⟩).toFunctor.mapIso δ
      let u_mark := (σU.app ⟨op T⟩).toFunctor.obj
        ((inclFibre (F := G) T g).obj ((q.app ⟨op (Over.mk g)⟩).toFunctor.obj ξ))
      let ψ : y.snd ≅ u_mark :=
        e_snd ≪≫ (σU.app ⟨op T⟩).toFunctor.mapIso
          ((sLeft.app ⟨op T⟩).toFunctor.mapIso (eqToIso (SliceExtension.mk_eta m)).symm ≪≫
            (cf T g).app ξ)
      let α_mark : (inclFibre (F := G) T g).obj
          ((q.app ⟨op (Over.mk g)⟩).toFunctor.obj ξ) ≅
          (πU.app ⟨op T⟩).toFunctor.obj u_mark :=
        ((inclFibre (F := G) T g).mapIso θ).symm ≪≫ β' ≪≫ (πU.app ⟨op T⟩).toFunctor.mapIso ψ
      have hsq : (inclFibre (F := G) T g).map θ.hom ≫ α_mark.hom =
          β'.hom ≫ (πU.app ⟨op T⟩).toFunctor.map ψ.hom := by
        simp only [α_mark, Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.mapIso_hom,
          CategoryTheory.Functor.mapIso_inv, ← CategoryTheory.Functor.map_comp_assoc,
          Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]
      have hpt_eq : pt T g ((q.app ⟨op (Over.mk g)⟩).toFunctor.obj ξ') y.snd β' ≫
          curveHom θ.hom = curveMark (Over.mk g) ((q.app ⟨op (Over.mk g)⟩).toFunctor.obj ξ) := by
        rw [hpt_mor T g _ _ θ.hom y.snd u_mark ψ.hom β' α_mark hsq]
        exact hpt_mark T g ((q.app ⟨op (Over.mk g)⟩).toFunctor.obj ξ) α_mark
      obtain ⟨hO_eq, hw_eq⟩ := hbub_sameBase T g ξ' ξ θ.hom _ _ hpt_eq
      obtain ⟨h_m, hw_m⟩ := hmark_bub (Over.mk g) ξ
      refine ⟨hO_eq.trans h_m, (hw_eq _ h_m).trans hw_m⟩
    exact hmark_at (gOf y.fst) hg (ξOf y.fst) eF (βOf T y)

set_option backward.isDefEq.respectTransparency false in
private theorem bubble_fibre_product_mor
    {S : Scheme.{0}}
    {F G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {SU : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (sLeft : sliceExtension F ⟶ sliceExtension G)
    (πU : SU ⟶ sliceExtension G)
    (q : F ⟶ G)
    (cf : ∀ (R : Scheme.{0}) (g : R ⟶ S),
      inclFibre (F := F) R g ⋙ (sLeft.app ⟨op R⟩).toFunctor ≅
        (q.app ⟨op (Over.mk g)⟩).toFunctor ⋙ inclFibre (F := G) R g)
    (hP_grp : ∀ T : Scheme.{0},
      IsGroupoid ((TauCeti.Stack.twoFiberProduct sLeft πU).obj ⟨op T⟩))
    (curveTotal : ∀ (R : Over S), G.obj ⟨op R⟩ → Scheme.{0})
    (curveHom : ∀ {R : Over S} {η₁ η₂ : G.obj ⟨op R⟩},
      (η₁ ⟶ η₂) → (curveTotal R η₁ ⟶ curveTotal R η₂))
    (Obub : ∀ (R : Over S) (ξ : F.obj ⟨op R⟩),
      (R.left ⟶ curveTotal R ((q.app ⟨op R⟩).toFunctor.obj ξ)) → R.left.Opens)
    (wbub : ∀ (R : Over S) (ξ : F.obj ⟨op R⟩)
      (z : R.left ⟶ curveTotal R ((q.app ⟨op R⟩).toFunctor.obj ξ)),
      Obub R ξ z = ⊤ → Γ(R.left, ⊤))
    (pt : ∀ (T : Scheme.{0}) (g : T ⟶ S) (η : G.obj ⟨op (Over.mk g)⟩)
      (u : SU.obj ⟨op T⟩),
      ((inclFibre (F := G) T g).obj η ≅ (πU.app ⟨op T⟩).toFunctor.obj u) →
      (T ⟶ curveTotal (Over.mk g) η))
    (hpt_mor : ∀ T g (η₁ η₂ : G.obj ⟨op (Over.mk g)⟩) (θ : η₁ ⟶ η₂)
      (u₁ u₂ : SU.obj ⟨op T⟩) (ψ : u₁ ⟶ u₂)
      (α₁ : (inclFibre (F := G) T g).obj η₁ ≅ (πU.app ⟨op T⟩).toFunctor.obj u₁)
      (α₂ : (inclFibre (F := G) T g).obj η₂ ≅ (πU.app ⟨op T⟩).toFunctor.obj u₂),
      (inclFibre (F := G) T g).map θ ≫ α₂.hom = α₁.hom ≫ (πU.app ⟨op T⟩).toFunctor.map ψ →
      pt T g η₁ u₁ α₁ ≫ curveHom θ = pt T g η₂ u₂ α₂)
    (hbub_sameBase : ∀ (T : Scheme.{0}) (g : T ⟶ S)
      (ξ₁ ξ₂ : F.obj ⟨op (Over.mk g)⟩)
      (θ : (q.app ⟨op (Over.mk g)⟩).toFunctor.obj ξ₁ ⟶
        (q.app ⟨op (Over.mk g)⟩).toFunctor.obj ξ₂)
      (z₁ : T ⟶ curveTotal (Over.mk g) ((q.app ⟨op (Over.mk g)⟩).toFunctor.obj ξ₁))
      (z₂ : T ⟶ curveTotal (Over.mk g) ((q.app ⟨op (Over.mk g)⟩).toFunctor.obj ξ₂)),
      z₁ ≫ curveHom θ = z₂ →
      Obub (Over.mk g) ξ₁ z₁ = Obub (Over.mk g) ξ₂ z₂ ∧
      ∀ h₁ h₂, wbub (Over.mk g) ξ₁ z₁ h₁ = wbub (Over.mk g) ξ₂ z₂ h₂) :
    let P := TauCeti.Stack.twoFiberProduct sLeft πU
    let gOf {T : Scheme.{0}} (m : (sliceExtension F).obj ⟨op T⟩) : T ⟶ S :=
      SliceExtension.g m
    let ξOf {T : Scheme.{0}} (m : (sliceExtension F).obj ⟨op T⟩) :
        F.obj ⟨op (Over.mk (gOf m))⟩ :=
      (SliceExtension.base_eq m).symm ▸ m.1.fiber
    let βOf (T : Scheme.{0}) (x : P.obj ⟨op T⟩) :
        (inclFibre (F := G) T (gOf x.fst)).obj
          ((q.app ⟨op (Over.mk (gOf x.fst))⟩).toFunctor.obj (ξOf x.fst)) ≅
        (πU.app ⟨op T⟩).toFunctor.obj x.snd :=
      ((cf T (gOf x.fst)).app (ξOf x.fst)).symm ≪≫
        (sLeft.app ⟨op T⟩).toFunctor.mapIso (eqToIso (SliceExtension.mk_eta x.fst)) ≪≫
        x.iso
    let zP (T : Scheme.{0}) (x : P.obj ⟨op T⟩) :
        T ⟶ curveTotal (Over.mk (gOf x.fst))
          ((q.app ⟨op (Over.mk (gOf x.fst))⟩).toFunctor.obj (ξOf x.fst)) :=
      pt T (gOf x.fst) ((q.app ⟨op (Over.mk (gOf x.fst))⟩).toFunctor.obj (ξOf x.fst))
        x.snd (βOf T x)
    let O (T : Scheme.{0}) (x : P.obj ⟨op T⟩) : T.Opens :=
      Obub (Over.mk (gOf x.fst)) (ξOf x.fst) (zP T x)
    let w (T : Scheme.{0}) (x : P.obj ⟨op T⟩) (h : O T x = ⊤) : Γ(T, ⊤) :=
      wbub (Over.mk (gOf x.fst)) (ξOf x.fst) (zP T x) h
    (∀ (T : Scheme.{0}) (x y : P.obj ⟨op T⟩), (x ⟶ y) →
        O T x = O T y ∧ ∀ hx hy, w T x hx = w T y hy) := by
    intro P gOf ξOf βOf zP O w
    let π := TauCeti.Stack.twoFiberProduct.fst.{1, 0} sLeft πU
    intro T x₁ x₂ e
    have : IsGroupoid (P.obj ⟨op T⟩) := hP_grp T
    have : IsIso e := IsGroupoid.all_isIso e
    have : IsIso e.fst := CategoryTheory.Functor.map_isIso (π.app ⟨op T⟩).toFunctor e
    let eF : (inclFibre (F := F) T (gOf x₁.fst)).obj (ξOf x₁.fst) ≅
        (inclFibre (F := F) T (gOf x₂.fst)).obj (ξOf x₂.fst) :=
      eqToIso (SliceExtension.mk_eta x₁.fst) ≪≫ asIso e.fst ≪≫
        (eqToIso (SliceExtension.mk_eta x₂.fst)).symm
    have hg : gOf x₁.fst = gOf x₂.fst := eq_of_inclFibre_iso eF
    have hmor_at : ∀ (g₁ g₂ : T ⟶ S) (hg : g₁ = g₂)
        (ξ₁ : F.obj ⟨op (Over.mk g₁)⟩) (ξ₂ : F.obj ⟨op (Over.mk g₂)⟩)
        (mk₁ : (inclFibre (F := F) T g₁).obj ξ₁ = x₁.fst)
        (mk₂ : (inclFibre (F := F) T g₂).obj ξ₂ = x₂.fst),
        let β₁ := ((cf T g₁).app ξ₁).symm ≪≫
          (sLeft.app ⟨op T⟩).toFunctor.mapIso (eqToIso mk₁) ≪≫ x₁.iso
        let β₂ := ((cf T g₂).app ξ₂).symm ≪≫
          (sLeft.app ⟨op T⟩).toFunctor.mapIso (eqToIso mk₂) ≪≫ x₂.iso
        Obub (Over.mk g₁) ξ₁ (pt T g₁ ((q.app ⟨op (Over.mk g₁)⟩).toFunctor.obj ξ₁) x₁.snd β₁) =
          Obub (Over.mk g₂) ξ₂ (pt T g₂ ((q.app ⟨op (Over.mk g₂)⟩).toFunctor.obj ξ₂) x₂.snd β₂) ∧
        ∀ h₁ h₂,
          wbub (Over.mk g₁) ξ₁ (pt T g₁ ((q.app ⟨op (Over.mk g₁)⟩).toFunctor.obj ξ₁) x₁.snd β₁) h₁ =
          wbub (Over.mk g₂) ξ₂ (pt T g₂ ((q.app ⟨op (Over.mk g₂)⟩).toFunctor.obj ξ₂) x₂.snd β₂) h₂ := by
      rintro g _ rfl ξ₁ ξ₂ mk₁ mk₂ β₁ β₂
      have : (inclFibre (F := F) T g).Full := inclFibre_full T g
      let θ₀ : ξ₁ ⟶ ξ₂ := (inclFibre (F := F) T g).preimage
        (eqToHom mk₁ ≫ e.fst ≫ eqToHom mk₂.symm)
      have hθ₀ : (inclFibre (F := F) T g).map θ₀ = eqToHom mk₁ ≫ e.fst ≫ eqToHom mk₂.symm :=
        CategoryTheory.Functor.map_preimage _ _
      let θ := (q.app ⟨op (Over.mk g)⟩).toFunctor.map θ₀
      have hsq : (inclFibre (F := G) T g).map θ ≫ β₂.hom =
          β₁.hom ≫ (πU.app ⟨op T⟩).toFunctor.map e.snd := by
        have hnat_cf := (cf T g).inv.naturality θ₀
        dsimp only [CategoryTheory.Functor.comp_map] at hnat_cf
        simp only [β₁, β₂, Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.mapIso_hom,
          eqToIso.hom, Iso.app_inv, θ, Category.assoc]
        rw [reassoc_of% hnat_cf, ← reassoc_of% (sLeft.app ⟨op T⟩).toFunctor.map_comp,
            hθ₀, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
            CategoryTheory.Functor.map_comp, Category.assoc, e.w]
      exact hbub_sameBase T g ξ₁ ξ₂ θ _ _ (hpt_mor T g _ _ θ x₁.snd x₂.snd e.snd β₁ β₂ hsq)
    exact hmor_at (gOf x₁.fst) (gOf x₂.fst) hg (ξOf x₁.fst) (ξOf x₂.fst)
      (SliceExtension.mk_eta x₁.fst) (SliceExtension.mk_eta x₂.fst)

set_option backward.isDefEq.respectTransparency false in
private theorem bubble_fibre_product_unique
    {S : Scheme.{0}}
    {F G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {SU : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (sLeft : sliceExtension F ⟶ sliceExtension G)
    (πU : SU ⟶ sliceExtension G)
    (q : F ⟶ G)
    (cf : ∀ (R : Scheme.{0}) (g : R ⟶ S),
      inclFibre (F := F) R g ⋙ (sLeft.app ⟨op R⟩).toFunctor ≅
        (q.app ⟨op (Over.mk g)⟩).toFunctor ⋙ inclFibre (F := G) R g)
    (hSF_grp : ∀ T : Scheme.{0}, IsGroupoid ((sliceExtension F).obj ⟨op T⟩))
    (curveTotal : ∀ (R : Over S), G.obj ⟨op R⟩ → Scheme.{0})
    (curveToBase : ∀ (R : Over S) (η : G.obj ⟨op R⟩), curveTotal R η ⟶ R.left)
    (curveHom : ∀ {R : Over S} {η₁ η₂ : G.obj ⟨op R⟩},
      (η₁ ⟶ η₂) → (curveTotal R η₁ ⟶ curveTotal R η₂))
    (hcurveHom_toBase : ∀ {R : Over S} {η₁ η₂ : G.obj ⟨op R⟩} (θ : η₁ ⟶ η₂),
      curveHom θ ≫ curveToBase R η₂ = curveToBase R η₁)
    (Obub : ∀ (R : Over S) (ξ : F.obj ⟨op R⟩),
      (R.left ⟶ curveTotal R ((q.app ⟨op R⟩).toFunctor.obj ξ)) → R.left.Opens)
    (wbub : ∀ (R : Over S) (ξ : F.obj ⟨op R⟩)
      (z : R.left ⟶ curveTotal R ((q.app ⟨op R⟩).toFunctor.obj ξ)),
      Obub R ξ z = ⊤ → Γ(R.left, ⊤))
    (hunit_bub : ∀ (R : Over S) (ξ : F.obj ⟨op R⟩)
      (z : R.left ⟶ curveTotal R ((q.app ⟨op R⟩).toFunctor.obj ξ))
      (h : Obub R ξ z = ⊤), IsUnit (wbub R ξ z h - 1))
    (hlift_bub : ∀ (R : Over S) (ξ : F.obj ⟨op R⟩) (v : Γ(R.left, ⊤)), IsUnit (v - 1) →
      ∃! z : R.left ⟶ curveTotal R ((q.app ⟨op R⟩).toFunctor.obj ξ),
        z ≫ curveToBase R ((q.app ⟨op R⟩).toFunctor.obj ξ) = 𝟙 R.left ∧
        ∃ h : Obub R ξ z = ⊤, wbub R ξ z h = v)
    (pt : ∀ (T : Scheme.{0}) (g : T ⟶ S) (η : G.obj ⟨op (Over.mk g)⟩)
      (u : SU.obj ⟨op T⟩),
      ((inclFibre (F := G) T g).obj η ≅ (πU.app ⟨op T⟩).toFunctor.obj u) →
      (T ⟶ curveTotal (Over.mk g) η))
    (hpt_sec : ∀ T g η u α, pt T g η u α ≫ curveToBase (Over.mk g) η = 𝟙 T)
    (hpt_arr : ∀ T g (η₁ η₂ : G.obj ⟨op (Over.mk g)⟩) (θ : η₁ ⟶ η₂)
      (u₁ u₂ : SU.obj ⟨op T⟩)
      (α₁ : (inclFibre (F := G) T g).obj η₁ ≅ (πU.app ⟨op T⟩).toFunctor.obj u₁)
      (α₂ : (inclFibre (F := G) T g).obj η₂ ≅ (πU.app ⟨op T⟩).toFunctor.obj u₂),
      pt T g η₁ u₁ α₁ ≫ curveHom θ = pt T g η₂ u₂ α₂ →
      ∃! ψ : u₁ ⟶ u₂,
        (inclFibre (F := G) T g).map θ ≫ α₂.hom = α₁.hom ≫ (πU.app ⟨op T⟩).toFunctor.map ψ)
    (hbub_sameBase : ∀ (T : Scheme.{0}) (g : T ⟶ S)
      (ξ₁ ξ₂ : F.obj ⟨op (Over.mk g)⟩)
      (θ : (q.app ⟨op (Over.mk g)⟩).toFunctor.obj ξ₁ ⟶
        (q.app ⟨op (Over.mk g)⟩).toFunctor.obj ξ₂)
      (z₁ : T ⟶ curveTotal (Over.mk g) ((q.app ⟨op (Over.mk g)⟩).toFunctor.obj ξ₁))
      (z₂ : T ⟶ curveTotal (Over.mk g) ((q.app ⟨op (Over.mk g)⟩).toFunctor.obj ξ₂)),
      z₁ ≫ curveHom θ = z₂ →
      Obub (Over.mk g) ξ₁ z₁ = Obub (Over.mk g) ξ₂ z₂ ∧
      ∀ h₁ h₂, wbub (Over.mk g) ξ₁ z₁ h₁ = wbub (Over.mk g) ξ₂ z₂ h₂) :
    let P := TauCeti.Stack.twoFiberProduct sLeft πU
    let π := TauCeti.Stack.twoFiberProduct.fst.{1, 0} sLeft πU
    let gOf {T : Scheme.{0}} (m : (sliceExtension F).obj ⟨op T⟩) : T ⟶ S :=
      SliceExtension.g m
    let ξOf {T : Scheme.{0}} (m : (sliceExtension F).obj ⟨op T⟩) :
        F.obj ⟨op (Over.mk (gOf m))⟩ :=
      (SliceExtension.base_eq m).symm ▸ m.1.fiber
    let βOf (T : Scheme.{0}) (x : P.obj ⟨op T⟩) :
        (inclFibre (F := G) T (gOf x.fst)).obj
          ((q.app ⟨op (Over.mk (gOf x.fst))⟩).toFunctor.obj (ξOf x.fst)) ≅
        (πU.app ⟨op T⟩).toFunctor.obj x.snd :=
      ((cf T (gOf x.fst)).app (ξOf x.fst)).symm ≪≫
        (sLeft.app ⟨op T⟩).toFunctor.mapIso (eqToIso (SliceExtension.mk_eta x.fst)) ≪≫
        x.iso
    let zP (T : Scheme.{0}) (x : P.obj ⟨op T⟩) :
        T ⟶ curveTotal (Over.mk (gOf x.fst))
          ((q.app ⟨op (Over.mk (gOf x.fst))⟩).toFunctor.obj (ξOf x.fst)) :=
      pt T (gOf x.fst) ((q.app ⟨op (Over.mk (gOf x.fst))⟩).toFunctor.obj (ξOf x.fst))
        x.snd (βOf T x)
    let O (T : Scheme.{0}) (x : P.obj ⟨op T⟩) : T.Opens :=
      Obub (Over.mk (gOf x.fst)) (ξOf x.fst) (zP T x)
    let w (T : Scheme.{0}) (x : P.obj ⟨op T⟩) (h : O T x = ⊤) : Γ(T, ⊤) :=
      wbub (Over.mk (gOf x.fst)) (ξOf x.fst) (zP T x) h
    (∀ (T : Scheme.{0}) (x y : P.obj ⟨op T⟩)
        (hx : O T x = ⊤) (hy : O T y = ⊤), w T x hx = w T y hy →
        ∀ f : (π.app ⟨op T⟩).toFunctor.obj x ⟶ (π.app ⟨op T⟩).toFunctor.obj y,
          ∃! g : x ⟶ y, (π.app ⟨op T⟩).toFunctor.map g = f) := by
    intro P π gOf ξOf βOf zP O w T x₁ x₂ hx₁ hx₂ hw fM
    have : IsGroupoid ((sliceExtension F).obj ⟨op T⟩) := hSF_grp T
    have : IsIso fM := IsGroupoid.all_isIso fM
    let eF : (inclFibre (F := F) T (gOf x₁.fst)).obj (ξOf x₁.fst) ≅
        (inclFibre (F := F) T (gOf x₂.fst)).obj (ξOf x₂.fst) :=
      eqToIso (SliceExtension.mk_eta x₁.fst) ≪≫ asIso fM ≪≫
        (eqToIso (SliceExtension.mk_eta x₂.fst)).symm
    have hg : gOf x₁.fst = gOf x₂.fst := eq_of_inclFibre_iso eF
    have harrow_at : ∀ (g₁ g₂ : T ⟶ S) (hg : g₁ = g₂)
        (ξ₁ : F.obj ⟨op (Over.mk g₁)⟩) (ξ₂ : F.obj ⟨op (Over.mk g₂)⟩)
        (mk₁ : (inclFibre (F := F) T g₁).obj ξ₁ = x₁.fst)
        (mk₂ : (inclFibre (F := F) T g₂).obj ξ₂ = x₂.fst),
        let β₁ := ((cf T g₁).app ξ₁).symm ≪≫
          (sLeft.app ⟨op T⟩).toFunctor.mapIso (eqToIso mk₁) ≪≫ x₁.iso
        let β₂ := ((cf T g₂).app ξ₂).symm ≪≫
          (sLeft.app ⟨op T⟩).toFunctor.mapIso (eqToIso mk₂) ≪≫ x₂.iso
        (h₁ : Obub (Over.mk g₁) ξ₁ (pt T g₁ ((q.app ⟨op (Over.mk g₁)⟩).toFunctor.obj ξ₁) x₁.snd β₁) = ⊤) →
        (h₂ : Obub (Over.mk g₂) ξ₂ (pt T g₂ ((q.app ⟨op (Over.mk g₂)⟩).toFunctor.obj ξ₂) x₂.snd β₂) = ⊤) →
        wbub (Over.mk g₁) ξ₁ (pt T g₁ ((q.app ⟨op (Over.mk g₁)⟩).toFunctor.obj ξ₁) x₁.snd β₁) h₁ =
          wbub (Over.mk g₂) ξ₂ (pt T g₂ ((q.app ⟨op (Over.mk g₂)⟩).toFunctor.obj ξ₂) x₂.snd β₂) h₂ →
        ∃! k : x₁ ⟶ x₂, (π.app ⟨op T⟩).toFunctor.map k = fM := by
      rintro g _ rfl ξ₁ ξ₂ mk₁ mk₂ β₁ β₂ h₁ h₂ hw'
      have : (inclFibre (F := F) T g).Full := inclFibre_full T g
      let θ₀ : ξ₁ ⟶ ξ₂ := (inclFibre (F := F) T g).preimage
        (eqToHom mk₁ ≫ fM ≫ eqToHom mk₂.symm)
      have hθ₀ : (inclFibre (F := F) T g).map θ₀ = eqToHom mk₁ ≫ fM ≫ eqToHom mk₂.symm :=
        CategoryTheory.Functor.map_preimage _ _
      let θ := (q.app ⟨op (Over.mk g)⟩).toFunctor.map θ₀
      let z₁ := pt T g ((q.app ⟨op (Over.mk g)⟩).toFunctor.obj ξ₁) x₁.snd β₁
      let z₂ := pt T g ((q.app ⟨op (Over.mk g)⟩).toFunctor.obj ξ₂) x₂.snd β₂
      have hpt_eq : z₁ ≫ curveHom θ = z₂ := by
        obtain ⟨hO_eq, hw_eq⟩ := hbub_sameBase T g ξ₁ ξ₂ θ z₁ (z₁ ≫ curveHom θ) rfl
        have hsec1 : (z₁ ≫ curveHom θ) ≫
            curveToBase (Over.mk g) ((q.app ⟨op (Over.mk g)⟩).toFunctor.obj ξ₂) = 𝟙 T := by
          rw [Category.assoc, hcurveHom_toBase]
          exact hpt_sec T g _ x₁.snd β₁
        have hsec2 : z₂ ≫
            curveToBase (Over.mk g) ((q.app ⟨op (Over.mk g)⟩).toFunctor.obj ξ₂) = 𝟙 T :=
          hpt_sec T g _ x₂.snd β₂
        have hu := hunit_bub (Over.mk g) ξ₂ z₂ h₂
        have huniq := hlift_bub (Over.mk g) ξ₂ (wbub (Over.mk g) ξ₂ z₂ h₂) hu
        exact huniq.unique
          ⟨hsec1, hO_eq.symm.trans h₁, (hw_eq h₁ (hO_eq.symm.trans h₁)).symm.trans hw'⟩
          ⟨hsec2, h₂, rfl⟩
      obtain ⟨ψ, hψ_sq, hψ_uniq⟩ := hpt_arr T g _ _ θ x₁.snd x₂.snd β₁ β₂ hpt_eq
      have hsq_iff : ∀ ψ' : x₁.snd ⟶ x₂.snd,
          (inclFibre (F := G) T g).map θ ≫ β₂.hom = β₁.hom ≫ (πU.app ⟨op T⟩).toFunctor.map ψ' ↔
          (sLeft.app ⟨op T⟩).toFunctor.map fM ≫ x₂.iso.hom =
            x₁.iso.hom ≫ (πU.app ⟨op T⟩).toFunctor.map ψ' := by
        intro ψ'
        have hnat_cf := (cf T g).inv.naturality θ₀
        dsimp only [CategoryTheory.Functor.comp_map] at hnat_cf
        have hL : (inclFibre (F := G) T g).map θ ≫ β₂.hom =
            (cf T g).inv.app ξ₁ ≫ (sLeft.app ⟨op T⟩).toFunctor.map (eqToHom mk₁) ≫
              (sLeft.app ⟨op T⟩).toFunctor.map fM ≫ x₂.iso.hom := by
          simp only [β₂, Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.mapIso_hom,
            eqToIso.hom, Iso.app_inv, θ]
          rw [reassoc_of% hnat_cf, ← reassoc_of% (sLeft.app ⟨op T⟩).toFunctor.map_comp,
            hθ₀, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
            CategoryTheory.Functor.map_comp, Category.assoc]
        have hR : β₁.hom ≫ (πU.app ⟨op T⟩).toFunctor.map ψ' =
            (cf T g).inv.app ξ₁ ≫ (sLeft.app ⟨op T⟩).toFunctor.map (eqToHom mk₁) ≫
              x₁.iso.hom ≫ (πU.app ⟨op T⟩).toFunctor.map ψ' := by
          simp only [β₁, Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.mapIso_hom,
            eqToIso.hom, Iso.app_inv, Category.assoc]
        rw [hL, hR]
        constructor
        · intro h
          have h' := (cancel_epi ((cf T g).inv.app ξ₁)).mp h
          exact (cancel_epi ((sLeft.app ⟨op T⟩).toFunctor.map (eqToHom mk₁))).mp h'
        · intro h
          rw [h]
      refine ⟨⟨fM, ψ, (hsq_iff ψ).mp hψ_sq⟩, rfl, ?_⟩
      intro k hk
      apply CategoricalPullback.hom_ext hk
      apply hψ_uniq k.snd
      apply (hsq_iff k.snd).mpr
      have hw_k := k.w
      rw [← hk]
      exact hw_k
    exact harrow_at (gOf x₁.fst) (gOf x₂.fst) hg (ξOf x₁.fst) (ξOf x₂.fst)
      (SliceExtension.mk_eta x₁.fst) (SliceExtension.mk_eta x₂.fst) hx₁ hx₂ hw

set_option backward.isDefEq.respectTransparency false in
private theorem bubble_fibre_product_realize
    {S : Scheme.{0}}
    {F G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {SU : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (sLeft : sliceExtension F ⟶ sliceExtension G)
    (πU : SU ⟶ sliceExtension G)
    (q : F ⟶ G)
    (cf : ∀ (R : Scheme.{0}) (g : R ⟶ S),
      inclFibre (F := F) R g ⋙ (sLeft.app ⟨op R⟩).toFunctor ≅
        (q.app ⟨op (Over.mk g)⟩).toFunctor ⋙ inclFibre (F := G) R g)
    (curveTotal : ∀ (R : Over S), G.obj ⟨op R⟩ → Scheme.{0})
    (curveToBase : ∀ (R : Over S) (η : G.obj ⟨op R⟩), curveTotal R η ⟶ R.left)
    (Obub : ∀ (R : Over S) (ξ : F.obj ⟨op R⟩),
      (R.left ⟶ curveTotal R ((q.app ⟨op R⟩).toFunctor.obj ξ)) → R.left.Opens)
    (wbub : ∀ (R : Over S) (ξ : F.obj ⟨op R⟩)
      (z : R.left ⟶ curveTotal R ((q.app ⟨op R⟩).toFunctor.obj ξ)),
      Obub R ξ z = ⊤ → Γ(R.left, ⊤))
    (hlift_bub : ∀ (R : Over S) (ξ : F.obj ⟨op R⟩) (v : Γ(R.left, ⊤)), IsUnit (v - 1) →
      ∃! z : R.left ⟶ curveTotal R ((q.app ⟨op R⟩).toFunctor.obj ξ),
        z ≫ curveToBase R ((q.app ⟨op R⟩).toFunctor.obj ξ) = 𝟙 R.left ∧
        ∃ h : Obub R ξ z = ⊤, wbub R ξ z h = v)
    (pt : ∀ (T : Scheme.{0}) (g : T ⟶ S) (η : G.obj ⟨op (Over.mk g)⟩)
      (u : SU.obj ⟨op T⟩),
      ((inclFibre (F := G) T g).obj η ≅ (πU.app ⟨op T⟩).toFunctor.obj u) →
      (T ⟶ curveTotal (Over.mk g) η))
    (hpt_surj : ∀ T g (η : G.obj ⟨op (Over.mk g)⟩) (z : T ⟶ curveTotal (Over.mk g) η),
      z ≫ curveToBase (Over.mk g) η = 𝟙 T →
      ∃ (u : SU.obj ⟨op T⟩)
        (α : (inclFibre (F := G) T g).obj η ≅ (πU.app ⟨op T⟩).toFunctor.obj u),
        pt T g η u α = z) :
    let P := TauCeti.Stack.twoFiberProduct sLeft πU
    let π := TauCeti.Stack.twoFiberProduct.fst.{1, 0} sLeft πU
    let gOf {T : Scheme.{0}} (m : (sliceExtension F).obj ⟨op T⟩) : T ⟶ S :=
      SliceExtension.g m
    let ξOf {T : Scheme.{0}} (m : (sliceExtension F).obj ⟨op T⟩) :
        F.obj ⟨op (Over.mk (gOf m))⟩ :=
      (SliceExtension.base_eq m).symm ▸ m.1.fiber
    let βOf (T : Scheme.{0}) (x : P.obj ⟨op T⟩) :
        (inclFibre (F := G) T (gOf x.fst)).obj
          ((q.app ⟨op (Over.mk (gOf x.fst))⟩).toFunctor.obj (ξOf x.fst)) ≅
        (πU.app ⟨op T⟩).toFunctor.obj x.snd :=
      ((cf T (gOf x.fst)).app (ξOf x.fst)).symm ≪≫
        (sLeft.app ⟨op T⟩).toFunctor.mapIso (eqToIso (SliceExtension.mk_eta x.fst)) ≪≫
        x.iso
    let zP (T : Scheme.{0}) (x : P.obj ⟨op T⟩) :
        T ⟶ curveTotal (Over.mk (gOf x.fst))
          ((q.app ⟨op (Over.mk (gOf x.fst))⟩).toFunctor.obj (ξOf x.fst)) :=
      pt T (gOf x.fst) ((q.app ⟨op (Over.mk (gOf x.fst))⟩).toFunctor.obj (ξOf x.fst))
        x.snd (βOf T x)
    let O (T : Scheme.{0}) (x : P.obj ⟨op T⟩) : T.Opens :=
      Obub (Over.mk (gOf x.fst)) (ξOf x.fst) (zP T x)
    let w (T : Scheme.{0}) (x : P.obj ⟨op T⟩) (h : O T x = ⊤) : Γ(T, ⊤) :=
      wbub (Over.mk (gOf x.fst)) (ξOf x.fst) (zP T x) h
    (∀ (T : Scheme.{0}) (m : (sliceExtension F).obj ⟨op T⟩)
        (v : Γ(T, ⊤)), IsUnit (v - 1) →
        ∃ (x : P.obj ⟨op T⟩) (hx : O T x = ⊤),
          w T x hx = v ∧ Nonempty ((π.app ⟨op T⟩).toFunctor.obj x ≅ m)) := by
    intro P π gOf ξOf βOf zP O w T m v hv
    let g := gOf m
    let ξ := ξOf m
    obtain ⟨z, ⟨hz, hOz, hwz⟩, -⟩ := hlift_bub (Over.mk g) ξ v hv
    obtain ⟨u, α, hpt_z⟩ := hpt_surj T g ((q.app ⟨op (Over.mk g)⟩).toFunctor.obj ξ) z hz
    let x : P.obj ⟨op T⟩ :=
      ⟨m, u, (sLeft.app ⟨op T⟩).toFunctor.mapIso (eqToIso (SliceExtension.mk_eta m)).symm ≪≫
        (cf T g).app ξ ≪≫ α⟩
    have hβ : βOf T x = α := by
      apply Iso.ext
      simp only [βOf, x, Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.mapIso_hom,
        eqToIso.hom, eqToIso.inv,
        ← CategoryTheory.Functor.map_comp_assoc, eqToHom_trans, eqToHom_refl,
        CategoryTheory.Functor.map_id, Category.id_comp]
      exact (cf T g).app ξ |>.inv_hom_id_assoc α.hom
    have hzP : zP T x = z := by
      dsimp only [zP]
      rw [hβ]
      exact hpt_z
    refine ⟨x, ?_, ?_, ⟨Iso.refl m⟩⟩
    · change Obub (Over.mk g) ξ (zP T x) = ⊤
      rw [hzP]
      exact hOz
    · change wbub (Over.mk g) ξ (zP T x) _ = v
      have hcast : ∀ (z' : T ⟶ curveTotal (Over.mk g) ((q.app ⟨op (Over.mk g)⟩).toFunctor.obj ξ))
          (hz' : z' = z) (h : Obub (Over.mk g) ξ z' = ⊤), wbub (Over.mk g) ξ z' h = v := by
        rintro _ rfl h; exact hwz
      exact hcast (zP T x) hzP _

set_option backward.isDefEq.respectTransparency false in
/-- Abstract construction of the bubble-chart open and coordinate on a 2-fibre product
`P = SF ×_{SG} SU` of slice extensions, polymorphic over `(F, G, SF, SG, SU)`. -/
theorem bubble_fibre_product_tests_abstract
    {S : Scheme.{0}}
    {F G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {SF SG SU : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (hF : SF = sliceExtension F) (hG : SG = sliceExtension G)
    (hSF_grp : ∀ T : Scheme.{0}, IsGroupoid (SF.obj ⟨op T⟩))
    (sLeft : SF ⟶ SG) (πU : SU ⟶ SG) (σU : SG ⟶ SU)
    (hP_grp : ∀ T : Scheme.{0},
      IsGroupoid ((TauCeti.Stack.twoFiberProduct sLeft πU).obj ⟨op T⟩))
    (t : SF ⟶ TauCeti.Stack.twoFiberProduct sLeft πU)
    (ht_pi : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := SF) (G := SF))
      (t.vcomp (TauCeti.Stack.twoFiberProduct.fst.{1, 0} sLeft πU))
      (Pseudofunctor.StrongTrans.id SF))
    (ht_g : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := SF) (G := SU))
      (t.vcomp (TauCeti.Stack.twoFiberProduct.snd.{1, 0} sLeft πU))
      (sLeft.vcomp σU))
    (q : F ⟶ G)
    (hCoh : IsCoherentSliceComparison hF hG q sLeft)
    (π0 : SU ⟶ sliceExtension G) (hπ0 : HEq π0 πU)
    (σ0 : sliceExtension G ⟶ SU) (hσ0 : HEq σ0 σU)
    (curveTotal : ∀ (R : Over S), G.obj ⟨op R⟩ → Scheme.{0})
    (curveToBase : ∀ (R : Over S) (η : G.obj ⟨op R⟩), curveTotal R η ⟶ R.left)
    (curveHom : ∀ {R : Over S} {η₁ η₂ : G.obj ⟨op R⟩},
      (η₁ ⟶ η₂) → (curveTotal R η₁ ⟶ curveTotal R η₂))
    (curvePullFst : ∀ {R₁ R₂ : Over S} (f : R₂ ⟶ R₁) (η : G.obj ⟨op R₁⟩),
      curveTotal R₂ ((G.map f.op.toLoc).toFunctor.obj η) ⟶ curveTotal R₁ η)
    (curveMark : ∀ (R : Over S) (η : G.obj ⟨op R⟩), R.left ⟶ curveTotal R η)
    (hcurveHom_comp : ∀ {R : Over S} {η₁ η₂ η₃ : G.obj ⟨op R⟩}
      (θ₁ : η₁ ⟶ η₂) (θ₂ : η₂ ⟶ η₃),
      curveHom (θ₁ ≫ θ₂) = curveHom θ₁ ≫ curveHom θ₂)
    (hcurveHom_toBase : ∀ {R : Over S} {η₁ η₂ : G.obj ⟨op R⟩} (θ : η₁ ⟶ η₂),
      curveHom θ ≫ curveToBase R η₂ = curveToBase R η₁)
    (hmapId_inv : ∀ (R : Over S) (η : G.obj ⟨op R⟩),
      curveHom ((G.mapId ⟨op R⟩).inv.toNatTrans.app η) ≫ curvePullFst (𝟙 R) η = 𝟙 _)
    (Obub : ∀ (R : Over S) (ξ : F.obj ⟨op R⟩),
      (R.left ⟶ curveTotal R ((q.app ⟨op R⟩).toFunctor.obj ξ)) → R.left.Opens)
    (wbub : ∀ (R : Over S) (ξ : F.obj ⟨op R⟩)
      (z : R.left ⟶ curveTotal R ((q.app ⟨op R⟩).toFunctor.obj ξ)),
      Obub R ξ z = ⊤ → Γ(R.left, ⊤))
    (hmark_bub : ∀ (R : Over S) (ξ : F.obj ⟨op R⟩),
      ∃ h : Obub R ξ (curveMark R ((q.app ⟨op R⟩).toFunctor.obj ξ)) = ⊤,
        wbub R ξ (curveMark R ((q.app ⟨op R⟩).toFunctor.obj ξ)) h = 0)
    (hunit_bub : ∀ (R : Over S) (ξ : F.obj ⟨op R⟩)
      (z : R.left ⟶ curveTotal R ((q.app ⟨op R⟩).toFunctor.obj ξ))
      (h : Obub R ξ z = ⊤), IsUnit (wbub R ξ z h - 1))
    (hlift_bub : ∀ (R : Over S) (ξ : F.obj ⟨op R⟩) (v : Γ(R.left, ⊤)), IsUnit (v - 1) →
      ∃! z : R.left ⟶ curveTotal R ((q.app ⟨op R⟩).toFunctor.obj ξ),
        z ≫ curveToBase R ((q.app ⟨op R⟩).toFunctor.obj ξ) = 𝟙 R.left ∧
        ∃ h : Obub R ξ z = ⊤, wbub R ξ z h = v)
    (hnat_bub : ∀ (R₁ R₂ : Over S) (g : R₂ ⟶ R₁) (ξ : F.obj ⟨op R₁⟩) (ζ : F.obj ⟨op R₂⟩)
      (φ : (q.app ⟨op R₂⟩).toFunctor.obj ζ ⟶
        (G.map g.op.toLoc).toFunctor.obj ((q.app ⟨op R₁⟩).toFunctor.obj ξ))
      (z : R₁.left ⟶ curveTotal R₁ ((q.app ⟨op R₁⟩).toFunctor.obj ξ))
      (y : R₂.left ⟶ curveTotal R₂ ((q.app ⟨op R₂⟩).toFunctor.obj ζ)),
      y ≫ curveHom φ ≫ curvePullFst g ((q.app ⟨op R₁⟩).toFunctor.obj ξ) = g.left ≫ z →
      Obub R₂ ζ y = g.left ⁻¹ᵁ Obub R₁ ξ z ∧
      ∀ h h', wbub R₂ ζ y h' = g.left.appTop (wbub R₁ ξ z h))
    (pt : ∀ (T : Scheme.{0}) (g : T ⟶ S) (η : G.obj ⟨op (Over.mk g)⟩)
      (u : SU.obj ⟨op T⟩),
      ((inclFibre (F := G) T g).obj η ≅ (π0.app ⟨op T⟩).toFunctor.obj u) →
      (T ⟶ curveTotal (Over.mk g) η))
    (hpt_sec : ∀ T g η u α, pt T g η u α ≫ curveToBase (Over.mk g) η = 𝟙 T)
    (hpt_mor : ∀ T g (η₁ η₂ : G.obj ⟨op (Over.mk g)⟩) (θ : η₁ ⟶ η₂)
      (u₁ u₂ : SU.obj ⟨op T⟩) (ψ : u₁ ⟶ u₂)
      (α₁ : (inclFibre (F := G) T g).obj η₁ ≅ (π0.app ⟨op T⟩).toFunctor.obj u₁)
      (α₂ : (inclFibre (F := G) T g).obj η₂ ≅ (π0.app ⟨op T⟩).toFunctor.obj u₂),
      (inclFibre (F := G) T g).map θ ≫ α₂.hom = α₁.hom ≫ (π0.app ⟨op T⟩).toFunctor.map ψ →
      pt T g η₁ u₁ α₁ ≫ curveHom θ = pt T g η₂ u₂ α₂)
    (hpt_pull : ∀ {V T : Scheme.{0}} (f : V ⟶ T) (g : T ⟶ S)
      (η : G.obj ⟨op (Over.mk g)⟩) (u : SU.obj ⟨op T⟩)
      (α : (inclFibre (F := G) T g).obj η ≅ (π0.app ⟨op T⟩).toFunctor.obj u),
      let fOver : Over.mk (f ≫ g) ⟶ Over.mk g := Over.homMk f rfl
      let η' : G.obj ⟨op (Over.mk (f ≫ g))⟩ := (G.map fOver.op.toLoc).toFunctor.obj η
      let u' : SU.obj ⟨op V⟩ := (SU.map f.op.toLoc).toFunctor.obj u
      let α' : (inclFibre (F := G) V (f ≫ g)).obj η' ≅ (π0.app ⟨op V⟩).toFunctor.obj u' :=
        eqToIso (inclFibre_pull_eq G f g η) ≪≫
          ((sliceExtension G).map f.op.toLoc).toFunctor.mapIso α ≪≫
          (Cat.Hom.toNatIso (π0.naturality f.op.toLoc)).symm.app u
      pt V (f ≫ g) η' u' α' ≫ curvePullFst fOver η = f ≫ pt T g η u α)
    (hpt_mark : ∀ T g (η : G.obj ⟨op (Over.mk g)⟩)
      (α : (inclFibre (F := G) T g).obj η ≅
        (π0.app ⟨op T⟩).toFunctor.obj
          ((σ0.app ⟨op T⟩).toFunctor.obj ((inclFibre (F := G) T g).obj η))),
      pt T g η ((σ0.app ⟨op T⟩).toFunctor.obj ((inclFibre (F := G) T g).obj η)) α =
        curveMark (Over.mk g) η)
    (hpt_arr : ∀ T g (η₁ η₂ : G.obj ⟨op (Over.mk g)⟩) (θ : η₁ ⟶ η₂)
      (u₁ u₂ : SU.obj ⟨op T⟩)
      (α₁ : (inclFibre (F := G) T g).obj η₁ ≅ (π0.app ⟨op T⟩).toFunctor.obj u₁)
      (α₂ : (inclFibre (F := G) T g).obj η₂ ≅ (π0.app ⟨op T⟩).toFunctor.obj u₂),
      pt T g η₁ u₁ α₁ ≫ curveHom θ = pt T g η₂ u₂ α₂ →
      ∃! ψ : u₁ ⟶ u₂,
        (inclFibre (F := G) T g).map θ ≫ α₂.hom = α₁.hom ≫ (π0.app ⟨op T⟩).toFunctor.map ψ)
    (hpt_surj : ∀ T g (η : G.obj ⟨op (Over.mk g)⟩) (z : T ⟶ curveTotal (Over.mk g) η),
      z ≫ curveToBase (Over.mk g) η = 𝟙 T →
      ∃ (u : SU.obj ⟨op T⟩)
        (α : (inclFibre (F := G) T g).obj η ≅ (π0.app ⟨op T⟩).toFunctor.obj u),
        pt T g η u α = z) :
    let P := TauCeti.Stack.twoFiberProduct sLeft πU
    let π := TauCeti.Stack.twoFiberProduct.fst.{1, 0} sLeft πU
    ∃ (O : ∀ T : Scheme.{0}, P.obj ⟨op T⟩ → T.Opens)
      (w : ∀ (T : Scheme.{0}) (x : P.obj ⟨op T⟩), O T x = ⊤ → Γ(T, ⊤)),
      (∀ T x h, IsUnit (w T x h - 1)) ∧
      (∀ (T : Scheme.{0}) (m : SF.obj ⟨op T⟩),
        ∃ h : O T ((t.app ⟨op T⟩).toFunctor.obj m) = ⊤,
          w T ((t.app ⟨op T⟩).toFunctor.obj m) h = 0) ∧
      (∀ (T : Scheme.{0}) (x y : P.obj ⟨op T⟩), (x ⟶ y) →
        O T x = O T y ∧ ∀ hx hy, w T x hx = w T y hy) ∧
      (∀ (T V : Scheme.{0}) (f : V ⟶ T) (x : P.obj ⟨op T⟩),
        O V ((P.map f.op.toLoc).toFunctor.obj x) = f ⁻¹ᵁ O T x ∧
        ∀ hx hy, w V ((P.map f.op.toLoc).toFunctor.obj x) hy =
          f.appTop (w T x hx)) ∧
      (∀ (T : Scheme.{0}) (x y : P.obj ⟨op T⟩)
        (hx : O T x = ⊤) (hy : O T y = ⊤), w T x hx = w T y hy →
        ∀ f : (π.app ⟨op T⟩).toFunctor.obj x ⟶ (π.app ⟨op T⟩).toFunctor.obj y,
          ∃! g : x ⟶ y, (π.app ⟨op T⟩).toFunctor.map g = f) ∧
      (∀ (T : Scheme.{0}) (m : SF.obj ⟨op T⟩)
        (v : Γ(T, ⊤)), IsUnit (v - 1) →
        ∃ (x : P.obj ⟨op T⟩) (hx : O T x = ⊤),
          w T x hx = v ∧ Nonempty ((π.app ⟨op T⟩).toFunctor.obj x ≅ m)) := by
  subst hF; subst hG
  have hπ0_eq : π0 = πU := eq_of_heq hπ0; clear hπ0; subst π0
  have hσ0_eq : σ0 = σU := eq_of_heq hσ0; clear hσ0; subst σ0
  dsimp only [IsCoherentSliceComparison] at hCoh
  obtain ⟨cf, hcf⟩ := hCoh
  let P := TauCeti.Stack.twoFiberProduct sLeft πU
  let π := TauCeti.Stack.twoFiberProduct.fst.{1, 0} sLeft πU
  let gOf {T : Scheme.{0}} (m : (sliceExtension F).obj ⟨op T⟩) : T ⟶ S :=
    SliceExtension.g m
  let ξOf {T : Scheme.{0}} (m : (sliceExtension F).obj ⟨op T⟩) :
      F.obj ⟨op (Over.mk (gOf m))⟩ :=
    (SliceExtension.base_eq m).symm ▸ m.1.fiber
  let βOf (T : Scheme.{0}) (x : P.obj ⟨op T⟩) :
      (inclFibre (F := G) T (gOf x.fst)).obj
        ((q.app ⟨op (Over.mk (gOf x.fst))⟩).toFunctor.obj (ξOf x.fst)) ≅
      (πU.app ⟨op T⟩).toFunctor.obj x.snd :=
    ((cf T (gOf x.fst)).app (ξOf x.fst)).symm ≪≫
      (sLeft.app ⟨op T⟩).toFunctor.mapIso (eqToIso (SliceExtension.mk_eta x.fst)) ≪≫
      x.iso
  let zP (T : Scheme.{0}) (x : P.obj ⟨op T⟩) :
      T ⟶ curveTotal (Over.mk (gOf x.fst))
        ((q.app ⟨op (Over.mk (gOf x.fst))⟩).toFunctor.obj (ξOf x.fst)) :=
    pt T (gOf x.fst) ((q.app ⟨op (Over.mk (gOf x.fst))⟩).toFunctor.obj (ξOf x.fst))
      x.snd (βOf T x)
  let O (T : Scheme.{0}) (x : P.obj ⟨op T⟩) : T.Opens :=
    Obub (Over.mk (gOf x.fst)) (ξOf x.fst) (zP T x)
  let w (T : Scheme.{0}) (x : P.obj ⟨op T⟩) (h : O T x = ⊤) : Γ(T, ⊤) :=
    wbub (Over.mk (gOf x.fst)) (ξOf x.fst) (zP T x) h
  have hbub_sameBase : ∀ (T : Scheme.{0}) (g : T ⟶ S)
      (ξ₁ ξ₂ : F.obj ⟨op (Over.mk g)⟩)
      (θ : (q.app ⟨op (Over.mk g)⟩).toFunctor.obj ξ₁ ⟶
        (q.app ⟨op (Over.mk g)⟩).toFunctor.obj ξ₂)
      (z₁ : T ⟶ curveTotal (Over.mk g) ((q.app ⟨op (Over.mk g)⟩).toFunctor.obj ξ₁))
      (z₂ : T ⟶ curveTotal (Over.mk g) ((q.app ⟨op (Over.mk g)⟩).toFunctor.obj ξ₂)),
      z₁ ≫ curveHom θ = z₂ →
      Obub (Over.mk g) ξ₁ z₁ = Obub (Over.mk g) ξ₂ z₂ ∧
      ∀ h₁ h₂, wbub (Over.mk g) ξ₁ z₁ h₁ = wbub (Over.mk g) ξ₂ z₂ h₂ := by
    intro T g ξ₁ ξ₂ θ z₁ z₂ hcomm
    let φ := θ ≫ (G.mapId ⟨op (Over.mk g)⟩).inv.toNatTrans.app
      ((q.app ⟨op (Over.mk g)⟩).toFunctor.obj ξ₂)
    have hφ_comm : z₁ ≫ curveHom φ ≫
        curvePullFst (𝟙 (Over.mk g)) ((q.app ⟨op (Over.mk g)⟩).toFunctor.obj ξ₂) =
        (𝟙 T : T ⟶ T) ≫ z₂ := by
      dsimp only [φ]
      rw [hcurveHom_comp, Category.assoc, hmapId_inv (Over.mk g)]
      erw [Category.comp_id, hcomm]
      exact (Category.id_comp z₂).symm
    obtain ⟨hO, hw⟩ := hnat_bub (Over.mk g) (Over.mk g) (𝟙 (Over.mk g)) ξ₂ ξ₁ φ z₂ z₁ hφ_comm
    refine ⟨hO, fun h₁ h₂ => ?_⟩
    have hw' := hw h₂ h₁
    change wbub (Over.mk g) ξ₁ z₁ h₁ = (𝟙 T : T ⟶ T).appTop (wbub (Over.mk g) ξ₂ z₂ h₂) at hw'
    rw [hw']
    simp
  refine ⟨O, w, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) IsUnit (w - 1)
    intro T x h
    exact hunit_bub (Over.mk (gOf x.fst)) (ξOf x.fst) (zP T x) h
  · exact bubble_fibre_product_mark_zero sLeft πU q cf σU t ht_pi ht_g curveTotal curveHom curveMark Obub wbub hmark_bub pt hpt_mor hpt_mark hbub_sameBase
  · exact bubble_fibre_product_mor sLeft πU q cf hP_grp curveTotal curveHom Obub wbub pt hpt_mor hbub_sameBase
  · -- (4) Pullback compatibility
    intro T V f x
    exact bubble_fibre_product_pullback sLeft πU q cf hcf curveTotal curveHom curvePullFst
      Obub wbub hnat_bub pt hpt_mor hpt_pull T V f x
  · exact bubble_fibre_product_unique sLeft πU q cf hSF_grp curveTotal curveToBase curveHom hcurveHom_toBase Obub wbub hunit_bub hlift_bub pt hpt_sec hpt_arr hbub_sameBase
  · exact bubble_fibre_product_realize sLeft πU q cf curveTotal curveToBase Obub wbub hlift_bub pt hpt_surj

set_option backward.isDefEq.respectTransparency false in
/-- On the 2-fibre product `P = M ×_{M'} U` of a forgetting marked section with the universal
curve presentation, the bubble chart defines a natural open `O` and coordinate `w` on `P`
satisfying all test-scheme axioms needed to extract an open substack neighbourhood of the lifted
marking `t` and trivialize its cotangent line. -/
theorem exists_bubble_tests_on_fibre_product
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hStable : β ≠ 0 ∨ 3 ≤ n) (i : Fin n) (s : ForgettingMarkedSection Y n β hStable i)
    (_hM : IsDeligneMumford (stableMapDMRealization Y n β).X)
    (hM' : IsDeligneMumford (stableMapDMRealization Y (n + 1) β).X)
    (p : StableMapMarkedCotangentPresentation Y (n + 1) β hM')
    (a : Fin (n + 1)) (ha : a = 0 ∨ a = i.succ)
    (t : StackInGroupoids.Hom (stableMapDMRealization Y n β).X
      (twoFibreProductStack s.hom.left p.π))
    (ht_pi : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (stableMapDMRealization Y n β).X.toSchPseudofunctor)
      (G := (stableMapDMRealization Y n β).X.toSchPseudofunctor))
      (t.vcomp (TauCeti.Stack.twoFiberProduct.fst.{1, 0} s.hom.left p.π))
      (Pseudofunctor.StrongTrans.id (stableMapDMRealization Y n β).X.toSchPseudofunctor))
    (ht_g : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (stableMapDMRealization Y n β).X.toSchPseudofunctor)
      (G := p.U.toSchPseudofunctor))
      (t.vcomp (TauCeti.Stack.twoFiberProduct.snd.{1, 0} s.hom.left p.π))
      (s.hom.left.vcomp (p.σ a))) :
    let P := twoFibreProductStack s.hom.left p.π
    let π : StackInGroupoids.Hom P (stableMapDMRealization Y n β).X :=
      TauCeti.Stack.twoFiberProduct.fst.{1, 0} s.hom.left p.π
    ∃ (O : ∀ T : Scheme.{0}, P.toSchPseudofunctor.obj ⟨op T⟩ → T.Opens)
      (w : ∀ (T : Scheme.{0}) (x : P.toSchPseudofunctor.obj ⟨op T⟩), O T x = ⊤ → Γ(T, ⊤)),
      (∀ T x h, IsUnit (w T x h - 1)) ∧
      (∀ (T : Scheme.{0}) (m : (stableMapDMRealization Y n β).X.toSchPseudofunctor.obj ⟨op T⟩),
        ∃ h : O T ((t.app ⟨op T⟩).toFunctor.obj m) = ⊤,
          w T ((t.app ⟨op T⟩).toFunctor.obj m) h = 0) ∧
      (∀ (T : Scheme.{0}) (x y : P.toSchPseudofunctor.obj ⟨op T⟩), (x ⟶ y) →
        O T x = O T y ∧ ∀ hx hy, w T x hx = w T y hy) ∧
      (∀ (T V : Scheme.{0}) (f : V ⟶ T) (x : P.toSchPseudofunctor.obj ⟨op T⟩),
        O V ((P.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj x) = f ⁻¹ᵁ O T x ∧
        ∀ hx hy, w V ((P.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj x) hy =
          f.appTop (w T x hx)) ∧
      (∀ (T : Scheme.{0}) (x y : P.toSchPseudofunctor.obj ⟨op T⟩)
        (hx : O T x = ⊤) (hy : O T y = ⊤), w T x hx = w T y hy →
        ∀ f : (π.app ⟨op T⟩).toFunctor.obj x ⟶ (π.app ⟨op T⟩).toFunctor.obj y,
          ∃! g : x ⟶ y, (π.app ⟨op T⟩).toFunctor.map g = f) ∧
      (∀ (T : Scheme.{0}) (m : (stableMapDMRealization Y n β).X.toSchPseudofunctor.obj ⟨op T⟩)
        (v : Γ(T, ⊤)), IsUnit (v - 1) →
        ∃ (x : P.toSchPseudofunctor.obj ⟨op T⟩) (hx : O T x = ⊤),
          w T x hx = v ∧ Nonempty ((π.app ⟨op T⟩).toFunctor.obj x ≅ m)) := by
  let _ := degreeStableMapProperty_isClosed Y n β
  let _ := degreeStableMapProperty_isClosed Y (n + 1) β
  let M₀ := (degreeStableMapProperty Y n β).fullsubcategory
  let N₀ := (degreeStableMapProperty Y (n + 1) β).fullsubcategory
  obtain ⟨σSlice, ⟨eSlice⟩, hCoh⟩ := s.isLift
  let a_pole : Fin (n + 1) := if a = 0 then i.succ else 0
  have hab : a_pole ≠ a := by
    rcases ha with rfl | rfl
    · simp only [a_pole, ↓reduceIte]; exact Fin.succ_ne_zero i
    · simp only [a_pole, Fin.succ_ne_zero, ↓reduceIte]; exact (Fin.succ_ne_zero i).symm
  have ha_pole : a_pole = 0 ∨ a_pole = i.succ := by
    by_cases h0 : a = 0
    · right; simp only [a_pole, h0, ↓reduceIte]
    · left; simp only [a_pole, h0, ↓reduceIte]
  obtain ⟨Obub, wbub, hmark_bub, hunit_bub, hlift_bub, hnat_bub⟩ :=
    section_bubble_tests Y n β hStable i a_pole a hab ha_pole ha σSlice eSlice
  obtain ⟨π0, hπ0heq, pt, hpt_sec, hpt_mor, hpt_pull, hpt_mark, hpt_arr, hpt_surj, -⟩ :=
    exists_markedCotangent_point p
  exact bubble_fibre_product_tests_abstract
    (F := M₀) (G := N₀)
    (SF := (stableMapDMRealization Y n β).X.toSchPseudofunctor)
    (SG := (stableMapDMRealization Y (n + 1) β).X.toSchPseudofunctor)
    (SU := p.U.toSchPseudofunctor)
    (degreeForgetfulMorphism_realization Y n β)
    (degreeForgetfulMorphism_realization Y (n + 1) β)
    (stableMapDMRealization Y n β).X.isGroupoid
    s.hom.left p.π (p.σ a)
    (twoFibreProductStack s.hom.left p.π).isGroupoid
    t ht_pi ht_g σSlice hCoh π0 hπ0heq (p.σ a) HEq.rfl
    (fun _ η => η.obj.of.obj.curve.total)
    (fun _ η => η.obj.of.obj.curve.toBase)
    (fun θ => θ.hom.iso.hom.hom.curve.hom)
    (fun f η => pullback.fst η.obj.of.obj.curve.toBase f.left)
    (fun _ η => η.obj.of.obj.curve.marking a)
    (fun _ _ => rfl)
    (fun θ => θ.hom.iso.hom.hom.curve.hom_comp_toBase)
    (degreeStableMap_mapId_inv_curve_comp_fst Y (n + 1) β)
    Obub wbub hmark_bub hunit_bub hlift_bub hnat_bub
    pt hpt_sec hpt_mor hpt_pull (fun T g η α => hpt_mark T g η a α) hpt_arr hpt_surj

end HodgeAtoms.Stack
