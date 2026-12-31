module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Stack.ValuativeCriterion
public import Mathlib.AlgebraicGeometry.Noetherian
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.dvr_lifting_iff
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic.api
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat.api
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_universally_closed
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.discrete_uniqueness
import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.ContainingSet
import StacksFrontier.AlgebraicGeometry.Stacks.ValuativeExistenceUniversallyClosed
import StacksFrontier.CategoryTheory.TwoYoneda.OverBase
import Mathlib.RingTheory.DiscreteValuationRing.Basic

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Universal closedness of a finite-type Deligne–Mumford stack with quasi-compact and
quasi-separated diagonal implies the valuative existence condition. -/
@[blueprint "def.stack_layer.users.dm_realization.stack_valuative_criteria.universally_closed_to_valuative_existence"]
theorem universallyClosed_to_valuative_existence {B : Scheme.{u}} [IsLocallyNoetherian B]
    (𝒳 : StackOver B)
    (hDM : dmFiniteTypeProperStacks.IsDeligneMumfordStack 𝒳.X)
    (hft : dmFiniteTypeProperStacks.IsFiniteTypeStack 𝒳)
    (hΔ : dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal 𝒳.X) :
    dmFiniteTypeProperStacks.IsUniversallyClosedStack 𝒳 →
      StackInGroupoids.Hom.DVRLiftingAfterExtension 𝒳.toBase := by
  intro huc
  rw [𝒳.dvrLiftingAfterExtension_iff]
  intro R _ _ _ K _ _ _ sR x hx
  -- Choose a big fppf site containing B, the smooth atlas and its diagonal's étale atlas,
  -- Spec R, and Spec K.
  obtain ⟨A⟩ := hft.isAlgebraicStack.nonempty_smoothAtlas
  obtain ⟨Rrep, -⟩ := (hft.isAlgebraicStack.diagonal A.U A.map).2.2 A.U A.map
  obtain ⟨V, a, ha⟩ := Rrep.isAlgebraicSpace.exists_etaleAtlas
  let πR : EtalePresentation Rrep.space := ⟨V, a, ha⟩
  let S₀ : Set Scheme.{u} :=
    Set.range (fun i : Fin 5 => match i with
      | 0 => B
      | 1 => A.U
      | 2 => πR.U
      | 3 => Spec (CommRingCat.of R)
      | 4 => Spec (CommRingCat.of K))
  obtain ⟨site, hsite⟩ := Stacks.AlgebraicGeometry.BigFppfSite.exists_containing S₀
  have hB : site.Contains B := hsite B ⟨0, rfl⟩
  have hAU : site.Contains A.U := hsite A.U ⟨1, rfl⟩
  have hπU : site.Contains πR.U := hsite πR.U ⟨2, rfl⟩
  have hRmem : site.Contains (Spec (CommRingCat.of R)) := hsite _ ⟨3, rfl⟩
  have hKmem : site.Contains (Spec (CommRingCat.of K)) := hsite _ ⟨4, rfl⟩
  have hA : ∃ (A' : SmoothAtlas 𝒳.X.toSchPseudofunctor) (R' : SpaceRep A'.map A'.map)
      (π' : EtalePresentation R'.space), site.Contains A'.U ∧ site.Contains π'.U :=
    ⟨A, Rrep, πR, hAU, hπU⟩
  let E : Stacks.CategoryTheory.CatFiberedInGroupoids.{u, u, u + 1, u + 1} (Stacks.AlgebraicGeometry.BigFppfOver site B hB) :=
    StacksBridge.toCatFiberedInGroupoids site B hB 𝒳
  let 𝒳st : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, u} site B hB :=
    ⟨E, StacksBridge.isAlgebraicStack_toCatFiberedInGroupoids.{u, u} site B hB 𝒳
      hft.isAlgebraicStack hA⟩
  let f := Stacks.AlgebraicGeometry.Stack.structureMorphism site B hB 𝒳st
  have hexist : Stacks.AlgebraicGeometry.Stack.ValuativeCriterion.Existence site B hB f := by
    have hqs := StacksBridge.isQuasiSeparated_toAlgebraicStack.{u, u} site B hB 𝒳
      hft.isAlgebraicStack hA hΔ
    have huc' := StacksBridge.isUniversallyClosed_toStacks.{u, u} site B hB 𝒳
      hft.isAlgebraicStack hA huc
    rw [StacksBridge.toAlgebraicStack_eq.{u, u} site B hB 𝒳 hft.isAlgebraicStack hA] at hqs huc'
    exact Stacks.AlgebraicGeometry.Stack.valuativeCriterionExistence_of_universallyClosed
      site B hB hqs huc'
  -- Build the ValuativeSquare q for f from (R, K, sR, x, hx).
  let T : Stacks.AlgebraicGeometry.BigFppfOver site B hB := Over.mk (𝟙 (site.obj hB))
  let Robj : Stacks.AlgebraicGeometry.BigFppfOver site B hB :=
    Stacks.AlgebraicGeometry.siteObject site B hB hRmem sR
  let Kobj : Stacks.AlgebraicGeometry.BigFppfOver site B hB :=
    Stacks.AlgebraicGeometry.siteObject site B hB hKmem
      (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ sR)
  let genericMap : Kobj ⟶ Robj :=
    Over.homMk (ObjectProperty.homMk (Spec.map (CommRingCat.ofHom (algebraMap R K))))
      (ObjectProperty.hom_ext _ rfl)
  let qj : Stacks.AlgebraicGeometry.Stack.schemeFibredCategory site B hB Kobj ⟶
      Stacks.AlgebraicGeometry.Stack.schemeFibredCategory site B hB Robj :=
    Stacks.AlgebraicGeometry.Stack.schemeFibredCategoryMap site B hB genericMap
  let xObj : StacksBridge.ToBigFppfObj site B hB 𝒳 := ⟨⟨Kobj, x⟩, hx⟩
  let xFib : E.val.p.Fiber Kobj :=
    ⟨StacksBridge.toCatFiberedInGroupoidsObj site B hB xObj,
      StacksBridge.toCatFiberedInGroupoids_p_obj site B hB xObj⟩
  let qx : Stacks.AlgebraicGeometry.Stack.schemeFibredCategory site B hB Kobj ⟶ 𝒳st.val :=
    Bicategory.InducedBicategory.mkHom (Stacks.CategoryTheory.Functor.TwoYoneda.liftBased E.val.p E.property Kobj xFib)
  let qy : Stacks.AlgebraicGeometry.Stack.schemeFibredCategory site B hB Robj ⟶
      (Stacks.AlgebraicGeometry.Stack.schemeStack.{u, u} site B hB T).val :=
    Stacks.AlgebraicGeometry.Stack.schemeFibredCategoryMap site B hB (Over.mkIdTerminal.from Robj)
  have hpγ1 : (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory site B hB T).val.p.obj
      ((qj ≫ qy).hom.toFunctor.obj (Over.mk (𝟙 Kobj))) = Kobj :=
    congrArg (fun F : (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory site B hB Kobj).val.obj ⥤
        Stacks.AlgebraicGeometry.BigFppfOver site B hB => F.obj (Over.mk (𝟙 Kobj))) (qj ≫ qy).hom.w
  have hpγ2 : (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory site B hB T).val.p.obj
      ((qx ≫ f.hom).hom.toFunctor.obj (Over.mk (𝟙 Kobj))) = Kobj :=
    congrArg (fun F : (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory site B hB Kobj).val.obj ⥤
        Stacks.AlgebraicGeometry.BigFppfOver site B hB => F.obj (Over.mk (𝟙 Kobj))) (qx ≫ f.hom).hom.w
  let mγ : (qj ≫ qy).hom.toFunctor.obj (Over.mk (𝟙 Kobj)) ⟶
      (qx ≫ f.hom).hom.toFunctor.obj (Over.mk (𝟙 Kobj)) :=
    Over.homMk (eqToHom (hpγ1.trans hpγ2.symm))
      (Limits.IsTerminal.hom_ext Over.mkIdTerminal _ _)
  have hmγ : (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory site B hB T).val.p.IsHomLift
      (𝟙 Kobj) mγ := by
    refine CategoryTheory.IsHomLift.of_fac' _ (𝟙 Kobj) mγ hpγ1 hpγ2 ?_
    show mγ.left = eqToHom hpγ1 ≫ 𝟙 Kobj ≫ eqToHom hpγ2.symm
    rw [show mγ.left = eqToHom (hpγ1.trans hpγ2.symm) from rfl]
    simp only [Category.id_comp, eqToHom_trans]
    rfl
  let qγ : (qj ≫ qy) ⟶ (qx ≫ f.hom) :=
    Bicategory.InducedBicategory.mkHom₂
      (Stacks.CategoryTheory.Functor.TwoYoneda.homOfUnitHom
        (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory site B hB T).val.p
        (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory site B hB T).property mγ hmγ)
  let q : Stacks.AlgebraicGeometry.Stack.ValuativeSquare site B hB f :=
    { R := R
      K := K
      ring_mem := hRmem
      field_mem := hKmem
      base := sR
      genericMap := genericMap
      genericMap_left := rfl
      j := qj
      j_canonical := rfl
      x := qx
      y := qy
      γ := qγ }
  -- Apply Stacks 0CLX existence to q.
  obtain ⟨e, ⟨d⟩⟩ := hexist q
  let : Algebra R e.R' := e.ringMap.toAlgebra
  let : Algebra K e.K' := e.fieldMap.toAlgebra
  let : Algebra R e.K' := ((algebraMap e.R' e.K').comp e.ringMap).toAlgebra
  have : IsScalarTower R e.R' e.K' := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower R K e.K' := IsScalarTower.of_algebraMap_eq' e.fraction_comm
  have : IsLocalHom (algebraMap R e.R') := e.isLocalHom
  let R'obj : Stacks.AlgebraicGeometry.BigFppfOver site B hB :=
    Stacks.AlgebraicGeometry.siteObject site B hB e.ring_mem
      (Spec.map (CommRingCat.ofHom e.ringMap) ≫ sR)
  let K'obj : Stacks.AlgebraicGeometry.BigFppfOver site B hB :=
    Stacks.AlgebraicGeometry.siteObject site B hB e.field_mem
      (Spec.map (CommRingCat.ofHom (algebraMap e.R' e.K')) ≫
        Spec.map (CommRingCat.ofHom e.ringMap) ≫ sR)
  -- Helper: any morphism in E lifting g : U ⟶ V gives a fibre isomorphism over U.
  have iso_of_isHomLift :
      ∀ {U V : Stacks.AlgebraicGeometry.BigFppfOver site B hB} (g : U ⟶ V)
        {A B' : E.val.obj} (φ : A ⟶ B') (_ : E.val.p.IsHomLift g φ)
        {a : 𝒳.X.toSchPseudofunctor.obj ⟨op U.left.obj⟩} {ha : 𝒳.str a = U.hom.hom}
        {b : 𝒳.X.toSchPseudofunctor.obj ⟨op V.left.obj⟩} {hb : 𝒳.str b = V.hom.hom},
        (StacksBridge.toCatFiberedInGroupoidsToObj site B hB 𝒳).obj A = ⟨⟨U, a⟩, ha⟩ →
        (StacksBridge.toCatFiberedInGroupoidsToObj site B hB 𝒳).obj B' = ⟨⟨V, b⟩, hb⟩ →
        Nonempty (a ≅ (𝒳.X.toSchPseudofunctor.map g.left.hom.op.toLoc).toFunctor.obj b) := by
    intro U V g A B' φ hφ a ha b hb hAeq hBeq
    have hAbase : ((StacksBridge.toCatFiberedInGroupoidsToObj site B hB 𝒳).obj A).base = U := by
      rw [hAeq]
    have hBbase : ((StacksBridge.toCatFiberedInGroupoidsToObj site B hB 𝒳).obj B').base = V := by
      rw [hBeq]
    have hlift2 : ((StacksBridge.toCatFiberedInGroupoidsToObj site B hB 𝒳) ⋙
        (StacksBridge.toBigFppfProj site B hB 𝒳)).IsHomLift g φ :=
      (StacksBridge.toCatFiberedInGroupoidsToObj_comp_proj site B hB 𝒳).symm ▸ hφ
    have hGtbasefac : (StacksBridge.toBigFppfProj site B hB 𝒳).map
          ((StacksBridge.toCatFiberedInGroupoidsToObj site B hB 𝒳).map φ) =
        eqToHom ((StacksBridge.toBigFppfProj_obj site B hB 𝒳
          ((StacksBridge.toCatFiberedInGroupoidsToObj site B hB 𝒳).obj A)).trans hAbase) ≫ g ≫
          eqToHom (((StacksBridge.toBigFppfProj_obj site B hB 𝒳
            ((StacksBridge.toCatFiberedInGroupoidsToObj site B hB 𝒳).obj B')).trans hBbase).symm) := by
      have := hlift2
      exact CategoryTheory.IsHomLift.fac'
        ((StacksBridge.toCatFiberedInGroupoidsToObj site B hB 𝒳) ⋙
          (StacksBridge.toBigFppfProj site B hB 𝒳)) g φ
    have hGtbase : ((StacksBridge.toCatFiberedInGroupoidsToObj site B hB 𝒳).map φ).base =
        eqToHom hAbase ≫ g ≫ eqToHom hBbase.symm := by
      have h2 : eqToHom (StacksBridge.toBigFppfProj_obj site B hB 𝒳
            ((StacksBridge.toCatFiberedInGroupoidsToObj site B hB 𝒳).obj A)) ≫
            ((StacksBridge.toCatFiberedInGroupoidsToObj site B hB 𝒳).map φ).base ≫
            eqToHom (StacksBridge.toBigFppfProj_obj site B hB 𝒳
              ((StacksBridge.toCatFiberedInGroupoidsToObj site B hB 𝒳).obj B')).symm =
          eqToHom ((StacksBridge.toBigFppfProj_obj site B hB 𝒳
            ((StacksBridge.toCatFiberedInGroupoidsToObj site B hB 𝒳).obj A)).trans hAbase) ≫ g ≫
            eqToHom (((StacksBridge.toBigFppfProj_obj site B hB 𝒳
              ((StacksBridge.toCatFiberedInGroupoidsToObj site B hB 𝒳).obj B')).trans hBbase).symm) :=
        (StacksBridge.toBigFppfProj_map site B hB 𝒳
          ((StacksBridge.toCatFiberedInGroupoidsToObj site B hB 𝒳).map φ)).symm.trans hGtbasefac
      have h3 := congrArg (fun t => eqToHom (StacksBridge.toBigFppfProj_obj site B hB 𝒳
          ((StacksBridge.toCatFiberedInGroupoidsToObj site B hB 𝒳).obj A)).symm ≫ t ≫
        eqToHom (StacksBridge.toBigFppfProj_obj site B hB 𝒳
          ((StacksBridge.toCatFiberedInGroupoidsToObj site B hB 𝒳).obj B'))) h2
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at h3
      simp only [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp] at h3
      exact h3
    let φobj : StacksBridge.ToBigFppfHom ⟨⟨U, a⟩, ha⟩ ⟨⟨V, b⟩, hb⟩ :=
      eqToHom hAeq.symm ≫ (StacksBridge.toCatFiberedInGroupoidsToObj site B hB 𝒳).map φ ≫
        eqToHom hBeq
    have hφbase : φobj.base = g := by
      show (eqToHom hAeq.symm ≫ (StacksBridge.toCatFiberedInGroupoidsToObj site B hB 𝒳).map φ ≫
          eqToHom hBeq).base = g
      rw [StacksBridge.toBigFppfObj_comp_base, StacksBridge.toBigFppfObj_comp_base,
        StacksBridge.toBigFppfHom_eqToHom_base, hGtbase, StacksBridge.toBigFppfHom_eqToHom_base]
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
      simp only [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
    let φfiber : a ⟶ (𝒳.X.toSchPseudofunctor.map g.left.hom.op.toLoc).toFunctor.obj b :=
      φobj.fiber ≫ eqToHom (congrArg (fun k : U ⟶ V =>
        (𝒳.X.toSchPseudofunctor.map k.left.hom.op.toLoc).toFunctor.obj b) hφbase)
    have : IsGroupoid (𝒳.X.toSchPseudofunctor.obj ⟨op U.left.obj⟩) :=
      𝒳.X.isGroupoid U.left.obj
    have : IsIso φfiber := IsGroupoid.all_isIso φfiber
    exact ⟨asIso φfiber⟩
  -- Extract x' by evaluating d.a at the identity of Spec R'.
  let Ztotal : E.val.obj := d.a.hom.toFunctor.obj (Over.mk (𝟙 R'obj))
  set Zobj : StacksBridge.ToBigFppfObj site B hB 𝒳 :=
    (StacksBridge.toCatFiberedInGroupoidsToObj site B hB 𝒳).obj Ztotal with hZdef
  have hpZ : E.val.p.obj Ztotal = R'obj :=
    congrArg (fun F : (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory site B hB R'obj).val.obj ⥤
        Stacks.AlgebraicGeometry.BigFppfOver site B hB => F.obj (Over.mk (𝟙 R'obj))) d.a.hom.w
  have hZbase : Zobj.base = R'obj := by
    have h := congrArg (fun F => F.obj Ztotal)
      (StacksBridge.toCatFiberedInGroupoidsToObj_comp_proj site B hB 𝒳)
    simp only [Functor.comp_obj, StacksBridge.toBigFppfProj_obj] at h
    exact h.trans hpZ
  obtain ⟨⟨bZ, x'⟩, hx'⟩ := Zobj
  have hbZ : bZ = R'obj := hZbase
  subst hbZ
  -- Evaluate (e.j ≫ d.a) at the identity of Spec K'.
  let Ltotal : E.val.obj := (e.j ≫ d.a).hom.toFunctor.obj (Over.mk (𝟙 K'obj))
  set Lobj : StacksBridge.ToBigFppfObj site B hB 𝒳 :=
    (StacksBridge.toCatFiberedInGroupoidsToObj site B hB 𝒳).obj Ltotal with hLdef
  have hpL : E.val.p.obj Ltotal = K'obj :=
    congrArg (fun F : (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory site B hB K'obj).val.obj ⥤
        Stacks.AlgebraicGeometry.BigFppfOver site B hB => F.obj (Over.mk (𝟙 K'obj))) (e.j ≫ d.a).hom.w
  have hLbase : Lobj.base = K'obj := by
    have h := congrArg (fun F => F.obj Ltotal)
      (StacksBridge.toCatFiberedInGroupoidsToObj_comp_proj site B hB 𝒳)
    simp only [Functor.comp_obj, StacksBridge.toBigFppfProj_obj] at h
    exact h.trans hpL
  obtain ⟨⟨bL, xL⟩, hxL⟩ := Lobj
  have hbL : bL = K'obj := hLbase
  subst hbL
  -- Left arrow: Ltotal ⟶ Ztotal lifting e.genericMap.
  let vL : e.j.hom.toFunctor.obj (Over.mk (𝟙 K'obj)) ⟶ Over.mk (𝟙 R'obj) :=
    Over.mkIdTerminal.from _
  let φL : Ltotal ⟶ Ztotal := d.a.hom.toFunctor.map vL
  have hφL : E.val.p.IsHomLift e.genericMap φL := by
    have : E.val.p.IsHomLift vL.left φL :=
      Stacks.CategoryTheory.Functor.TwoYoneda.isHomLift_map_slice E.val.p (G := d.a.hom) vL
    have hfac := CategoryTheory.IsHomLift.fac' E.val.p vL.left φL
    have hdomL : (e.j.hom.toFunctor.obj (Over.mk (𝟙 K'obj))).left = K'obj :=
      congrArg (fun G : Over K'obj ⥤ Over R'obj =>
        (G.obj (Over.mk (𝟙 K'obj))).left) e.j_canonical
    have hauxL : ∀ (F : Over K'obj ⥤ Over R'obj) (hF : F = Over.map e.genericMap),
        eqToHom (congrArg (fun G : Over K'obj ⥤ Over R'obj =>
          (G.obj (Over.mk (𝟙 K'obj))).left) hF).symm ≫
          (F.obj (Over.mk (𝟙 K'obj))).hom = e.genericMap := by
      rintro F rfl
      exact (Category.id_comp _).trans (Category.id_comp _)
    have hleft : eqToHom hdomL.symm ≫ vL.left = e.genericMap :=
      (congrArg (eqToHom hdomL.symm ≫ ·)
        (Over.mkIdTerminal_from_left (e.j.hom.toFunctor.obj (Over.mk (𝟙 K'obj))))).trans
        (hauxL e.j.hom.toFunctor e.j_canonical)
    refine CategoryTheory.IsHomLift.of_fac' E.val.p e.genericMap φL hpL hpZ ?_
    rw [hfac, ← hleft, Category.assoc (eqToHom hdomL.symm), ← Category.assoc (eqToHom hpL),
      eqToHom_trans]
  obtain ⟨isoL0⟩ := iso_of_isHomLift e.genericMap φL hφL hLdef.symm hZdef.symm
  have hgenMap : e.genericMap.left.hom = Spec.map (CommRingCat.ofHom (algebraMap e.R' e.K')) :=
    e.genericMap_left
  let isoL : xL ≅ (𝒳.X.toSchPseudofunctor.map
      (Spec.map (CommRingCat.ofHom (algebraMap e.R' e.K'))).op.toLoc).toFunctor.obj x' :=
    isoL0 ≪≫ eqToIso (congrArg (fun k =>
      (𝒳.X.toSchPseudofunctor.map k.op.toLoc).toFunctor.obj x') hgenMap)
  -- Right arrow: Ltotal ⟶ xFib.val lifting e.genericOver, via d.α and chosenLift.
  let α0 : Ltotal ⟶ (e.k ≫ q.x).hom.toFunctor.obj (Over.mk (𝟙 K'obj)) :=
    d.α.hom.toNatTrans.app (Over.mk (𝟙 K'obj))
  have hα0 : E.val.p.IsHomLift (𝟙 K'obj) α0 :=
    Stacks.CategoryTheory.CatFiberedInGroupoids.isHomLift_app d.α (Over.mk (𝟙 K'obj))
  let φR : (e.k ≫ q.x).hom.toFunctor.obj (Over.mk (𝟙 K'obj)) ⟶ xFib.val :=
    (Stacks.CategoryTheory.Functor.TwoYoneda.chosenLift E.val.p E.property Kobj xFib
      (e.k.hom.toFunctor.obj (Over.mk (𝟙 K'obj)))).φ
  have hφR : E.val.p.IsHomLift e.genericOver φR := by
    have : E.val.p.IsHomLift (e.k.hom.toFunctor.obj (Over.mk (𝟙 K'obj))).hom φR :=
      (Stacks.CategoryTheory.Functor.TwoYoneda.chosenLift E.val.p E.property Kobj xFib
        (e.k.hom.toFunctor.obj (Over.mk (𝟙 K'obj)))).isStronglyCartesian.toIsHomLift
    have hfac := CategoryTheory.IsHomLift.fac' E.val.p
      (e.k.hom.toFunctor.obj (Over.mk (𝟙 K'obj))).hom φR
    have hpRdom : E.val.p.obj ((e.k ≫ q.x).hom.toFunctor.obj (Over.mk (𝟙 K'obj))) = K'obj :=
      congrArg (fun F : (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory site B hB K'obj).val.obj ⥤
          Stacks.AlgebraicGeometry.BigFppfOver site B hB => F.obj (Over.mk (𝟙 K'obj))) (e.k ≫ q.x).hom.w
    have hdomR : (e.k.hom.toFunctor.obj (Over.mk (𝟙 K'obj))).left = K'obj :=
      congrArg (fun G : Over K'obj ⥤ Over Kobj =>
        (G.obj (Over.mk (𝟙 K'obj))).left) e.k_canonical
    have hauxR : ∀ (F : Over K'obj ⥤ Over Kobj) (hF : F = Over.map e.genericOver),
        eqToHom (congrArg (fun G : Over K'obj ⥤ Over Kobj =>
          (G.obj (Over.mk (𝟙 K'obj))).left) hF).symm ≫
          (F.obj (Over.mk (𝟙 K'obj))).hom = e.genericOver := by
      rintro F rfl
      exact (Category.id_comp _).trans (Category.id_comp _)
    have hright : eqToHom hdomR.symm ≫ (e.k.hom.toFunctor.obj (Over.mk (𝟙 K'obj))).hom =
        e.genericOver :=
      hauxR e.k.hom.toFunctor e.k_canonical
    refine CategoryTheory.IsHomLift.of_fac' E.val.p e.genericOver φR hpRdom xFib.property ?_
    rw [hfac, ← hright, Category.assoc (eqToHom hdomR.symm), ← Category.assoc (eqToHom hpRdom),
      eqToHom_trans]
  have hαR : E.val.p.IsHomLift e.genericOver (α0 ≫ φR) := by
    have := hα0
    have := hφR
    exact CategoryTheory.IsHomLift.comp_lift_id_left E.val.p e.genericOver φR α0
  obtain ⟨isoR0⟩ := iso_of_isHomLift e.genericOver (α0 ≫ φR) hαR hLdef.symm
    (StacksBridge.toCatFiberedInGroupoidsToObj_obj site B hB xObj)
  have hgenOver : e.genericOver.left.hom = Spec.map (CommRingCat.ofHom (algebraMap K e.K')) :=
    e.genericOver_left
  let isoR : xL ≅ (𝒳.X.toSchPseudofunctor.map
      (Spec.map (CommRingCat.ofHom (algebraMap K e.K'))).op.toLoc).toFunctor.obj x :=
    isoR0 ≪≫ eqToIso (congrArg (fun k =>
      (𝒳.X.toSchPseudofunctor.map k.op.toLoc).toFunctor.obj x) hgenOver)
  exact ⟨e.K', inferInstance, inferInstance, e.R', inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, x', hx', ⟨isoL.symm ≪≫ isoR⟩⟩

end HodgeAtoms.Stack
