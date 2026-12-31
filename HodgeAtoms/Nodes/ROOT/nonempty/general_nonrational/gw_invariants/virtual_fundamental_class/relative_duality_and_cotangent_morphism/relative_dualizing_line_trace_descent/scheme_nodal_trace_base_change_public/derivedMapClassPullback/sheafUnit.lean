module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.derivedMapClass
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.pieces
public import HodgeAtoms.Nodes.«def».SchemeDerivedStructureSheafUnit
public import TauCeti.AlgebraicGeometry.Modules.Pullback.ToSheaf
public import TauCeti.CategoryTheory.Sites.ConstantSheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalTraceRigidity.api
import HodgeAtoms.Nodes.«def».SchemeDerivedStructureSheafUnit.api.derivedPullbackStructureSheafIso_hom
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.Algebra.Category.Grp.ForgetCorepresentable
import StacksFrontier.CategoryTheory.Sites.Cohomology.DegreeZeroTerminal

public section

open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry Opposite TopologicalSpace
open scoped MonoidalCategory
open _root_.AlgebraicGeometry.Scheme.Modules (pullbackObjUnitIso pullbackPushforwardAdjunction)
open CategoryTheory.Limits (IsTerminal isTerminalTop)

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

/-- The affine pullback comparison of the structure sheaf in degree zero is the canonical
identification of the derived pullback of the structure sheaf with the structure sheaf. -/
theorem isSchemeAffinePullSingle_unit {P P' : Scheme.{u}} (h : P' ⟶ P) :
    isSchemeAffinePullSingle h 0 (_root_.AlgebraicGeometry.Scheme.Modules.pullbackObjUnitIso h) =
      (_root_.AlgebraicGeometry.Scheme.Modules.derivedPullbackStructureSheafIso h).hom := by
  rw [HodgeAtoms.isSchemeAffinePullSingle_eq,
    _root_.AlgebraicGeometry.Scheme.Modules.derivedPullbackStructureSheafIso_hom]
  rfl

/-- Pulling back the constant unit section along a morphism of schemes is the constant unit
section of the target, combined with the comparison from the inverse image of the structure
sheaf to the structure sheaf. -/
theorem constantUnitSection_pullback {P P' : Scheme.{u}} (h : P' ⟶ P) :
    constantUnitSection P' =
      ((Opens.map h.base).sheafPullbackConstantSheafIso AddCommGrpCat.{u}
          (Opens.grothendieckTopology P) (Opens.grothendieckTopology P')
          (AddCommGrpCat.of (ULift.{u} ℤ))).inv ≫
        ((Opens.map h.base).sheafPullback AddCommGrpCat.{u}
          (Opens.grothendieckTopology P) (Opens.grothendieckTopology P')).map
            (constantUnitSection P) ≫
        (_root_.AlgebraicGeometry.Scheme.Hom.toSheafPullbackComparison h).app
            (SheafOfModules.unit P.ringCatSheaf) ≫
        (SheafOfModules.toSheaf P'.ringCatSheaf).map
          (_root_.AlgebraicGeometry.Scheme.Modules.pullbackObjUnitIso h).hom := by
  let X : AddCommGrpCat.{u} := AddCommGrpCat.of (ULift.{u} ℤ)
  let J := Opens.grothendieckTopology P
  let J' := Opens.grothendieckTopology P'
  let u : Opens P ⥤ Opens P' := Opens.map h.base
  let pb := u.sheafPullback AddCommGrpCat.{u} J J'
  let su := u.sheafPushforwardContinuous AddCommGrpCat.{u} J J'
  let O : P.Modules := 𝟙_ P.Modules
  let O' : P'.Modules := 𝟙_ P'.Modules
  let FP := TauCeti.AlgebraicGeometry.Scheme.Modules.toSheaf P
  let FP' := TauCeti.AlgebraicGeometry.Scheme.Modules.toSheaf P'
  let PBM := _root_.AlgebraicGeometry.Scheme.Modules.pullback h
  let c0 := (u.sheafPullbackConstantSheafIso AddCommGrpCat.{u} J J' X).inv
  let e0 := _root_.AlgebraicGeometry.Scheme.Modules.pullbackObjUnitIso h
  let cmp := (_root_.AlgebraicGeometry.Scheme.Hom.toSheafPullbackComparison h).app O
  let comp0 := cmp ≫ FP'.map e0.hom
  let adj := constantSheafAdj J' AddCommGrpCat.{u} isTerminalTop
  let usunit := (u.sheafAdjunctionContinuous AddCommGrpCat.{u} J J').unit.app (FP.obj O)
  let oneP : (FP.obj O).obj.obj (op ⊤) := by
    change (P.presheaf.obj (op ⊤) : Type u)
    exact 1
  let oneP' : (FP'.obj O').obj.obj (op ⊤) := by
    change (P'.presheaf.obj (op ⊤) : Type u)
    exact 1
  change constantUnitSection P' = c0 ≫ pb.map (constantUnitSection P) ≫ comp0
  have hbase (Q : Scheme.{u}) :
      (((sheafSections (Opens.grothendieckTopology Q) AddCommGrpCat.{u}).obj (op ⊤)).obj
        ((SheafOfModules.toSheaf Q.ringCatSheaf).obj (SheafOfModules.unit Q.ringCatSheaf))).uliftZMultiplesAddEquiv
        ((constantSheafAdj (Opens.grothendieckTopology Q) AddCommGrpCat.{u} isTerminalTop).homEquiv
          (AddCommGrpCat.of (ULift.{u} ℤ))
          ((SheafOfModules.toSheaf Q.ringCatSheaf).obj (SheafOfModules.unit Q.ringCatSheaf))
          (constantUnitSection Q)) = (show (Q.presheaf.obj (op ⊤) : Type u) from 1) := by
    let FQO := (SheafOfModules.toSheaf Q.ringCatSheaf).obj (SheafOfModules.unit Q.ringCatSheaf)
    let s : (Q.presheaf.obj (op ⊤) : Type u) := 1
    have hcu : constantUnitSection Q =
        CategoryTheory.Abelian.Ext.homEquiv₀
          ((CategoryTheory.Sheaf.H.equiv₀ FQO isTerminalTop).symm s) :=
      constantUnitSection_eq Q
    rw [hcu]
    have hmk := CategoryTheory.Abelian.Ext.mk₀_homEquiv₀_apply
      ((CategoryTheory.Sheaf.H.equiv₀ FQO isTerminalTop).symm s)
    have heq := Stacks.CategoryTheory.Sheaf.H.equiv₀_mk₀ (F := FQO) isTerminalTop
      (CategoryTheory.Abelian.Ext.homEquiv₀
        ((CategoryTheory.Sheaf.H.equiv₀ FQO isTerminalTop).symm s))
    rw [hmk] at heq
    rw [← heq]
    exact (CategoryTheory.Sheaf.H.equiv₀ FQO isTerminalTop).apply_symm_apply s
  have hunit (x : (FP.obj O).obj.obj (op ⊤)) :
      (FP.map ((_root_.AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction h).unit.app O)).hom.app (op ⊤) x =
        cmp.hom.app (op ⊤) (usunit.hom.app (op ⊤) x) := by
    have h1 := congrArg (fun φ : FP.obj O ⟶ su.obj (FP'.obj (PBM.obj O)) =>
        φ.hom.app (op ⊤) x)
      (_root_.AlgebraicGeometry.Scheme.Hom.toSheafPullbackComparison_unit h O)
    dsimp only [FP, FP', su, u, PBM, O, cmp, usunit] at h1 ⊢
    rw [ObjectProperty.FullSubcategory.comp_hom] at h1
    rw [NatTrans.comp_app] at h1
    refine h1.trans ?_
    rw [ConcreteCategory.comp_apply]
    rw [Functor.sheafPushforwardContinuous_map_hom_app]
    rfl
  have hcancel : e0.hom.app (⊤ : P'.Opens)
      (_root_.AlgebraicGeometry.Scheme.Hom.pullbackSections h O ⊤ oneP) = oneP' := by
    have h0 := congr($(_root_.AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitIso_hom h).val.app (op ⊤) oneP)
    rw [Adjunction.homEquiv_unit] at h0
    refine (congrArg (fun x => e0.hom.app (⊤ : P'.Opens) x)
      (_root_.AlgebraicGeometry.Scheme.Hom.pullbackSections_apply h O ⊤ oneP)).trans ?_
    exact h0.trans (map_one h.appTop.hom)
  have hstep := CategoryTheory.Functor.constantSheafAdj_homEquiv_sheafPullbackConstantSheafIso_inv_comp_map
    (u := u) (A := AddCommGrpCat.{u}) (J := J) (K := J')
    (T := (⊤ : Opens P)) (hT := isTerminalTop) (huT := isTerminalTop)
    (X := X) (F := FP.obj O) (a := constantUnitSection P)
  have hsec : ((sheafSections J' AddCommGrpCat.{u}).obj (op ⊤)).map comp0
      (usunit.hom.app (op ⊤) oneP) = oneP' := by
    change (FP'.map e0.hom).hom.app (op ⊤)
      (cmp.hom.app (op ⊤) (usunit.hom.app (op ⊤) oneP)) = oneP'
    rw [← hunit oneP]
    have hfp : (FP.map ((_root_.AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction h).unit.app O)).hom.app (op ⊤) oneP =
        _root_.AlgebraicGeometry.Scheme.Hom.pullbackSections h O ⊤ oneP := by
      have hx := _root_.AlgebraicGeometry.Scheme.Hom.pullbackSections_apply h O ⊤ oneP
      have hA : (FP.map ((_root_.AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction h).unit.app O)).hom.app (op ⊤) oneP =
          ((_root_.AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction h).unit.app O).app (⊤ : P.Opens) oneP := by
        rfl
      exact hA.trans hx.symm
    have hfp' : (FP'.map e0.hom).hom.app (op ⊤)
        (_root_.AlgebraicGeometry.Scheme.Hom.pullbackSections h O ⊤ oneP) =
        e0.hom.app (⊤ : P'.Opens)
          (_root_.AlgebraicGeometry.Scheme.Hom.pullbackSections h O ⊤ oneP) := by
      rfl
    rw [hfp, hfp']
    exact hcancel
  have hL : (((sheafSections J' AddCommGrpCat.{u}).obj (op ⊤)).obj (FP'.obj O')).uliftZMultiplesAddEquiv
      ((adj.homEquiv X (FP'.obj O')) (constantUnitSection P')) = oneP' := by
    change (((sheafSections J' AddCommGrpCat.{u}).obj (op ⊤)).obj
        ((SheafOfModules.toSheaf P'.ringCatSheaf).obj (SheafOfModules.unit P'.ringCatSheaf))).uliftZMultiplesAddEquiv
      ((constantSheafAdj J' AddCommGrpCat.{u} isTerminalTop).homEquiv X
        ((SheafOfModules.toSheaf P'.ringCatSheaf).obj (SheafOfModules.unit P'.ringCatSheaf))
        (constantUnitSection P')) = (show (P'.presheaf.obj (op ⊤) : Type u) from 1)
    exact hbase P'
  have hR : (((sheafSections J' AddCommGrpCat.{u}).obj (op ⊤)).obj (FP'.obj O')).uliftZMultiplesAddEquiv
      ((adj.homEquiv X (FP'.obj O')) (c0 ≫ pb.map (constantUnitSection P) ≫ comp0)) =
      oneP' := by
    change (((sheafSections J' AddCommGrpCat.{u}).obj (op ⊤)).obj (FP'.obj O')).uliftZMultiplesAddEquiv
      ((adj.homEquiv X (FP'.obj O')) ((c0 ≫ pb.map (constantUnitSection P)) ≫ comp0)) = oneP'
    rw [Adjunction.homEquiv_naturality_right (adj := adj)
      (f := c0 ≫ pb.map (constantUnitSection P)) (g := comp0)]
    rw [AddCommGrpCat.uliftZMultiplesAddEquiv_comp]
    change ((sheafSections J' AddCommGrpCat.{u}).obj (op ⊤)).map comp0
      ((((sheafSections J' AddCommGrpCat.{u}).obj (op ⊤)).obj (pb.obj (FP.obj O))).uliftZMultiplesAddEquiv
        ((adj.homEquiv X (pb.obj (FP.obj O))) (c0 ≫ pb.map (constantUnitSection P)))) = oneP'
    dsimp only [adj, pb, c0, usunit, cmp, comp0, X] at hstep ⊢
    have hval :
        (((sheafSections J' AddCommGrpCat.{u}).obj (op ⊤)).obj
          ((u.sheafPullback AddCommGrpCat.{u} J J').obj (FP.obj O))).uliftZMultiplesAddEquiv
          (((constantSheafAdj J' AddCommGrpCat.{u} isTerminalTop).homEquiv X
            ((u.sheafPullback AddCommGrpCat.{u} J J').obj (FP.obj O)))
            ((u.sheafPullbackConstantSheafIso AddCommGrpCat.{u} J J' X).inv ≫
              (u.sheafPullback AddCommGrpCat.{u} J J').map (constantUnitSection P))) =
        ((u.sheafAdjunctionContinuous AddCommGrpCat.{u} J J').unit.app (FP.obj O)).hom.app (op ⊤)
          ((((sheafSections J AddCommGrpCat.{u}).obj (op ⊤)).obj (FP.obj O)).uliftZMultiplesAddEquiv
            ((constantSheafAdj J AddCommGrpCat.{u} isTerminalTop).homEquiv X (FP.obj O)
              (constantUnitSection P))) := by
      have hc := congrArg (fun f => (((sheafSections J' AddCommGrpCat.{u}).obj (op ⊤)).obj
        ((u.sheafPullback AddCommGrpCat.{u} J J').obj (FP.obj O))).uliftZMultiplesAddEquiv f) hstep
      have hcomp := AddCommGrpCat.uliftZMultiplesAddEquiv_comp
        (f := ((constantSheafAdj J AddCommGrpCat.{u} isTerminalTop).homEquiv
          (AddCommGrpCat.of (ULift.{u} ℤ)) (FP.obj O)) (constantUnitSection P))
        (g := ((u.sheafAdjunctionContinuous AddCommGrpCat.{u} J J').unit.app
          (FP.obj O)).hom.app (op ⊤))
      exact hc.trans hcomp
    rw [hval]
    have hbP : (((sheafSections J AddCommGrpCat.{u}).obj (op ⊤)).obj (FP.obj O)).uliftZMultiplesAddEquiv
        ((constantSheafAdj J AddCommGrpCat.{u} isTerminalTop).homEquiv X (FP.obj O)
          (constantUnitSection P)) = oneP := by
      change (((sheafSections (Opens.grothendieckTopology P) AddCommGrpCat.{u}).obj (op ⊤)).obj
          ((SheafOfModules.toSheaf P.ringCatSheaf).obj (SheafOfModules.unit P.ringCatSheaf))).uliftZMultiplesAddEquiv
        ((constantSheafAdj (Opens.grothendieckTopology P) AddCommGrpCat.{u} isTerminalTop).homEquiv
          (AddCommGrpCat.of (ULift.{u} ℤ))
          ((SheafOfModules.toSheaf P.ringCatSheaf).obj (SheafOfModules.unit P.ringCatSheaf))
          (constantUnitSection P)) = (show (P.presheaf.obj (op ⊤) : Type u) from 1)
      exact hbase P
    rw [hbP]
    exact hsec
  apply (adj.homEquiv X (FP'.obj O')).injective
  apply ((((sheafSections J' AddCommGrpCat.{u}).obj (op ⊤)).obj (FP'.obj O')).uliftZMultiplesAddEquiv).injective
  exact hL.trans hR.symm

end HodgeAtoms
