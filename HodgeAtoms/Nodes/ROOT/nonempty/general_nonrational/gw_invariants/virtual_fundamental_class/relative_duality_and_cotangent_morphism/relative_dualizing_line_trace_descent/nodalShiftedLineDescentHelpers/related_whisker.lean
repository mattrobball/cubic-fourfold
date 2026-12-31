module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.nodalLineTests
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.schemeTransition

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.schemeTransition.api

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
  TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Sheaf TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u v u₁ v₁
local notation "Oet[" X "]" => structureSheafCommRing
  (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "P(" m ")" => Sheaf.modulePullback _ _ m
local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g


variable {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}

attribute [local instance] CategoryTheory.uliftCategory
set_option backward.isDefEq.respectTransparency false
local notation "pt[" k "]" => ULift.up (Discrete.mk k)
private theorem nodalBaseTransport (U V : NodalSchemeChart f) (R : Scheme.{u})
    (a a' x : R ⟶ U.curve) (b b' y : R ⟶ V.curve)
    (c c' : R ⟶ U.base) (d d' : R ⟶ V.base)
    (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d')
    (du : pt[a'] ⟶ pt[a]) (dv : pt[b] ⟶ pt[b'])
    (p : pt[a ≫ U.family] ⟶ pt[c]) (p' : pt[a' ≫ U.family] ⟶ pt[c'])
    (q : pt[b ≫ V.family] ⟶ pt[d]) (q' : pt[b' ≫ V.family] ⟶ pt[d'])
    (i : (U.toCurve.app ⟨op R⟩).toFunctor.obj pt[x] ⟶ (V.toCurve.app ⟨op R⟩).toFunctor.obj pt[y])
    (e : (U.toCurve.app ⟨op R⟩).toFunctor.obj pt[a] ⟶ (V.toCurve.app ⟨op R⟩).toFunctor.obj pt[b])
    (α : (U.toBase.app ⟨op R⟩).toFunctor.obj pt[c] ⟶ (V.toBase.app ⟨op R⟩).toFunctor.obj pt[d])
    (β : (U.toBase.app ⟨op R⟩).toFunctor.obj pt[c'] ⟶ (V.toBase.app ⟨op R⟩).toFunctor.obj pt[d'])
    (pu : pt[x ≫ U.family] ⟶ pt[c]) (pu' : pt[x ≫ U.family] ⟶ pt[c'])
    (pv : pt[y ≫ V.family] ⟶ pt[d]) (pv' : pt[y ≫ V.family] ⟶ pt[d'])
    (h : ((U.cartesian.comm.hom.as.app ⟨op R⟩).toNatTrans.app pt[a]) ≫ (U.toBase.app ⟨op R⟩).toFunctor.map p ≫ α =
      (f.app ⟨op R⟩).toFunctor.map e ≫ ((V.cartesian.comm.hom.as.app ⟨op R⟩).toNatTrans.app pt[b]) ≫ (V.toBase.app ⟨op R⟩).toFunctor.map q)
    (h' : ((U.cartesian.comm.hom.as.app ⟨op R⟩).toNatTrans.app pt[a']) ≫ (U.toBase.app ⟨op R⟩).toFunctor.map p' ≫ β =
      (f.app ⟨op R⟩).toFunctor.map ((U.toCurve.app ⟨op R⟩).toFunctor.map du ≫ e ≫ (V.toCurve.app ⟨op R⟩).toFunctor.map dv) ≫
        ((V.cartesian.comm.hom.as.app ⟨op R⟩).toNatTrans.app pt[b']) ≫ (V.toBase.app ⟨op R⟩).toFunctor.map q')
    (hi : (f.app ⟨op R⟩).toFunctor.map i ≫ ((V.cartesian.comm.hom.as.app ⟨op R⟩).toNatTrans.app pt[y]) ≫ (V.toBase.app ⟨op R⟩).toFunctor.map pv =
      ((U.cartesian.comm.hom.as.app ⟨op R⟩).toNatTrans.app pt[x]) ≫ (U.toBase.app ⟨op R⟩).toFunctor.map pu ≫ α) :
    (f.app ⟨op R⟩).toFunctor.map i ≫ ((V.cartesian.comm.hom.as.app ⟨op R⟩).toNatTrans.app pt[y]) ≫ (V.toBase.app ⟨op R⟩).toFunctor.map pv' =
      ((U.cartesian.comm.hom.as.app ⟨op R⟩).toNatTrans.app pt[x]) ≫ (U.toBase.app ⟨op R⟩).toFunctor.map pu' ≫ β := by
  subst a' b' c' d'
  rw [show du = 𝟙 _ from Discrete.hom_eq, show dv = 𝟙 _ from Discrete.hom_eq,
    CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id,
    show p' = p from Discrete.hom_eq, show q' = q from Discrete.hom_eq] at h'
  have he : α = β := by
    apply (cancel_epi ((U.toBase.app ⟨op R⟩).toFunctor.map p)).mp
    apply (cancel_epi ((U.cartesian.comm.hom.as.app ⟨op R⟩).toNatTrans.app pt[a])).mp
    exact h.trans h'.symm
  rw [show pu' = pu from Discrete.hom_eq, show pv' = pv from Discrete.hom_eq, ← he]
  exact hi

private theorem nodalWhiskerCell_app (U V : NodalSchemeChart f)
    {T T' : Scheme.{u}} (h : T' ⟶ T) (k_U : T ⟶ U.curve) (k_V : T ⟶ V.curve)
    (e : Cell(schemeStack T, X; (schemeStackMap k_U).vcomp U.toCurve,
      (schemeStackMap k_V).vcomp V.toCurve))
    {R : Scheme.{u}} (q : R ⟶ T') :
    ∀ (hu : Cell(schemeStack T', schemeStack U.curve;
        schemeStackMap (h ≫ k_U), (schemeStackMap h).vcomp (schemeStackMap k_U))),
    ∀ (hv : Cell(schemeStack T', schemeStack V.curve;
        schemeStackMap (h ≫ k_V), (schemeStackMap h).vcomp (schemeStackMap k_V))),
    let du := (hu.hom.as.app ⟨op R⟩).toNatTrans.app pt[q]
    let dv := (hv.inv.as.app ⟨op R⟩).toNatTrans.app pt[q]
    let e' := Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) hu U.toCurve ≪≫
      Pseudofunctor.StrongTrans.associator (schemeStackMap h) (schemeStackMap k_U) U.toCurve ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (schemeStackMap h) e ≪≫
      (Pseudofunctor.StrongTrans.associator (schemeStackMap h) (schemeStackMap k_V) V.toCurve).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) hv.symm V.toCurve
    (e'.hom.as.app ⟨op R⟩).toNatTrans.app pt[q] =
        (U.toCurve.app ⟨op R⟩).toFunctor.map du ≫ (e.hom.as.app ⟨op R⟩).toNatTrans.app (((schemeStackMap h).app ⟨op R⟩).toFunctor.obj pt[q]) ≫
          (V.toCurve.app ⟨op R⟩).toFunctor.map dv := by
    intro hu hv du dv e'
    change (U.toCurve.app ⟨op R⟩).toFunctor.map du ≫ 𝟙 _ ≫
      (e.hom.as.app ⟨op R⟩).toNatTrans.app (((schemeStackMap h).app ⟨op R⟩).toFunctor.obj pt[q]) ≫ 𝟙 _ ≫ (V.toCurve.app ⟨op R⟩).toFunctor.map dv = _
    simp only [Category.id_comp]

theorem nodalChartRelated_whisker (U V : NodalSchemeChart f)
    {T T' : Scheme.{u}} (h : T' ⟶ T) (k_U : T ⟶ U.curve) (k_V : T ⟶ V.curve)
    (e : Cell(schemeStack T, X; (schemeStackMap k_U).vcomp U.toCurve,
      (schemeStackMap k_V).vcomp V.toCurve))
    {R : Scheme.{u}} (q : R ⟶ T') (x : R ⟶ U.curve) (y : R ⟶ V.curve)
    (hr : nodalChartRelated U V (baseCellOfCurveCell U V k_U k_V e) (q ≫ h) x y) :
    ∀ (hcellU : Cell(schemeStack T', schemeStack U.curve;
        schemeStackMap (h ≫ k_U), (schemeStackMap h).vcomp (schemeStackMap k_U))),
    ∀ (hcellV : Cell(schemeStack T', schemeStack V.curve;
        schemeStackMap (h ≫ k_V), (schemeStackMap h).vcomp (schemeStackMap k_V))),
    nodalChartRelated U V (baseCellOfCurveCell U V (h ≫ k_U) (h ≫ k_V)
        (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) hcellU U.toCurve ≪≫
          Pseudofunctor.StrongTrans.associator (schemeStackMap h) (schemeStackMap k_U) U.toCurve ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (schemeStackMap h) e ≪≫
          (Pseudofunctor.StrongTrans.associator (schemeStackMap h) (schemeStackMap k_V) V.toCurve).symm ≪≫
          Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) hcellV.symm V.toCurve)) q x y := by
  intro hu hv
  rw [nodalChartRelated_iff] at hr ⊢
  obtain ⟨hx, hy, i, hi⟩ := hr
  have hc : (q ≫ h) ≫ k_U ≫ U.family = q ≫ (h ≫ k_U) ≫ U.family := by simp
  have hd : (q ≫ h) ≫ k_V ≫ V.family = q ≫ (h ≫ k_V) ≫ V.family := by simp
  refine ⟨hx.trans hc, hy.trans hd, i, ?_⟩
  let du := (hu.hom.as.app ⟨op R⟩).toNatTrans.app pt[q]
  let dv := (hv.inv.as.app ⟨op R⟩).toNatTrans.app pt[q]
  let e' := Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) hu U.toCurve ≪≫
    Pseudofunctor.StrongTrans.associator (schemeStackMap h) (schemeStackMap k_U) U.toCurve ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (schemeStackMap h) e ≪≫
    (Pseudofunctor.StrongTrans.associator (schemeStackMap h) (schemeStackMap k_V) V.toCurve).symm ≪≫
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) hv.symm V.toCurve
  have he := nodalWhiskerCell_app U V h k_U k_V e q hu hv
  have h2 := baseCellOfCurveCell_app U V (h ≫ k_U) (h ≫ k_V) e' R q
  rw [he] at h2
  exact nodalBaseTransport U V R _ _ x _ _ y _ _ _ _ (Category.assoc q h k_U)
    (Category.assoc q h k_V) hc hd du dv _ _ _ _ i.hom _ _ _ _ _ _ _
    (baseCellOfCurveCell_app U V k_U k_V e R (q ≫ h)) h2 hi
end HodgeAtoms
