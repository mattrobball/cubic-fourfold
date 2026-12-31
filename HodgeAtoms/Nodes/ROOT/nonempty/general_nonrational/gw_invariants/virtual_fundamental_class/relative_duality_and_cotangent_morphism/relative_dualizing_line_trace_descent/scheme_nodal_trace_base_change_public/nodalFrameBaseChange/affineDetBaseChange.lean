module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace.koszulChart.frame.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.restrict
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.chartBaseChangeDefs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace.koszulChart.frame.chain
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace.koszulChart.frame.dual
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.restrict.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.koszulTraceBaseChange.pullbackSquareTransport.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.nodalFrameBaseChange.transport.api
import TauCeti.AlgebraicGeometry.Modules.Pullback.InternalHom.Coherence

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.Scheme.Modules (pullback pullbackComp pullbackCongr pullbackObjUnitIso)
open scoped MonoidalCategory

namespace HodgeAtoms

universe u

/-- Compatibility of the square-transport comparison with the tensor comparison `δ` of module
pullback. -/
theorem squareTransport_δ {W W' X X' : Scheme.{u}} {g' : W' ⟶ W} {k : X ⟶ W} {k' : X' ⟶ W'}
    {Q : X' ⟶ X} (ek : k' ≫ g' = Q ≫ k)
    {M N : W.Modules} {M' N' : W'.Modules}
    (φM : (pullback g').obj M ⟶ M') (φN : (pullback g').obj N ⟶ N') :
    let c {A : W.Modules} {A' : W'.Modules} (φ : (pullback g').obj A ⟶ A') :
        (pullback Q).obj ((pullback k).obj A) ⟶ (pullback k').obj A' :=
      (pullbackComp Q k).hom.app A ≫ (pullbackCongr ek).inv.app A ≫
        (pullbackComp k' g').inv.app A ≫ (pullback k').map φ
    c (Functor.OplaxMonoidal.δ (pullback g') M N ≫ (φM ⊗ₘ φN)) ≫
        Functor.OplaxMonoidal.δ (pullback k') M' N' =
      (pullback Q).map (Functor.OplaxMonoidal.δ (pullback k) M N) ≫
        Functor.OplaxMonoidal.δ (pullback Q) _ _ ≫ (c φM ⊗ₘ c φN) := by
  intro c
  have hcongr : ∀ {a b : X' ⟶ W} (e : a = b),
      (pullbackCongr e).inv.app (M ⊗ N) ≫ Functor.OplaxMonoidal.δ (pullback a) M N =
        Functor.OplaxMonoidal.δ (pullback b) M N ≫
          ((pullbackCongr e).inv.app M ⊗ₘ (pullbackCongr e).inv.app N) := by
    intro a b e
    subst e
    simp [pullbackCongr]
  have h1 := Functor.OplaxMonoidal.δ_natural (pullback k') φM φN
  have h2 := Scheme.Modules.pullback_comp_δ k' g' M N
  have h2' : (pullbackComp k' g').inv.app (M ⊗ N) ≫
      (pullback k').map (Functor.OplaxMonoidal.δ (pullback g') M N) ≫
      Functor.OplaxMonoidal.δ (pullback k') _ _ =
      Functor.OplaxMonoidal.δ (pullback (k' ≫ g')) M N ≫
        ((pullbackComp k' g').inv.app M ⊗ₘ (pullbackComp k' g').inv.app N) := by
    have ha := congrArg (· ≫ ((pullbackComp k' g').inv.app M ⊗ₘ (pullbackComp k' g').inv.app N))
      h2.symm
    simp only [Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom,
      Iso.hom_inv_id_app] at ha
    have hid : (𝟙 ((pullback g' ⋙ pullback k').obj M) ⊗ₘ
        𝟙 ((pullback g' ⋙ pullback k').obj N)) =
        𝟙 ((pullback k').obj ((pullback g').obj M) ⊗ (pullback k').obj ((pullback g').obj N)) :=
      MonoidalCategory.id_tensorHom_id _ _
    rw [hid, Category.comp_id] at ha
    exact ha
  have h3 := hcongr ek
  have h4 := pullbackComp_hom_comp_δ Q k M N
  dsimp only [c]
  simp only [(pullback k').map_comp, Category.assoc]
  rw [← h1]
  rw [reassoc_of% h2']
  rw [reassoc_of% h3]
  rw [reassoc_of% h4]
  simp only [MonoidalCategory.tensorHom_comp_tensorHom]

/-- Internal-Hom comparison coherence along a commuting square of schemes. -/
theorem squareTransport_ihomComparison {W W' X X' : Scheme.{u}} {g' : W' ⟶ W} {k : X ⟶ W}
    {k' : X' ⟶ W'} {Q : X' ⟶ X} (ek : k' ≫ g' = Q ≫ k)
    {C : W.Modules} {C' : W'.Modules}
    (detC : (pullback g').obj C ≅ C') :
    let dual : (pullback g').obj ((ihom C).obj (𝟙_ W.Modules)) ⟶
        (ihom C').obj (𝟙_ W'.Modules) :=
      ((pullback g').ihomComparison C).app (𝟙_ W.Modules) ≫
        (ihom ((pullback g').obj C)).map (pullbackObjUnitIso g').hom ≫
        (MonoidalClosed.pre detC.inv).app (𝟙_ W'.Modules)
    let cV : (pullback Q).obj ((pullback k).obj ((ihom C).obj (𝟙_ W.Modules))) ⟶
        (pullback k').obj ((ihom C').obj (𝟙_ W'.Modules)) :=
      (pullbackComp Q k).hom.app ((ihom C).obj (𝟙_ W.Modules)) ≫
        (pullbackCongr ek).inv.app ((ihom C).obj (𝟙_ W.Modules)) ≫
        (pullbackComp k' g').inv.app ((ihom C).obj (𝟙_ W.Modules)) ≫
        (pullback k').map dual
    let cK : (pullback Q).obj ((pullback k).obj C) ≅ (pullback k').obj C' :=
      (pullbackComp Q k).app C ≪≫ (pullbackSquareTransport ek detC).symm
    let cN : (pullback Q).obj ((pullback k).obj (𝟙_ W.Modules)) ⟶
        (pullback k').obj (𝟙_ W'.Modules) :=
      (pullbackComp Q k).hom.app (𝟙_ W.Modules) ≫
        (pullbackCongr ek).inv.app (𝟙_ W.Modules) ≫
        (pullbackComp k' g').inv.app (𝟙_ W.Modules) ≫
        (pullback k').map (pullbackObjUnitIso g').hom
    (pullback Q).map (((pullback k).ihomComparison C).app (𝟙_ W.Modules)) ≫
        ((pullback Q).ihomComparison ((pullback k).obj C)).app ((pullback k).obj (𝟙_ W.Modules)) ≫
        (ihom ((pullback Q).obj ((pullback k).obj C))).map cN =
      cV ≫ ((pullback k').ihomComparison C').app (𝟙_ W'.Modules) ≫
        (MonoidalClosed.pre cK.hom).app ((pullback k').obj (𝟙_ W'.Modules)) := by
  intro dual cV cK cN
  let pQkC : (pullback Q).obj ((pullback k).obj C) ⟶ (pullback (Q ≫ k)).obj C :=
    (pullbackComp Q k).hom.app C
  let pConC : (pullback (Q ≫ k)).obj C ⟶ (pullback (k' ≫ g')).obj C :=
    (pullbackCongr ek).inv.app C
  let pk'g'C_inv : (pullback (k' ≫ g')).obj C ⟶ (pullback k').obj ((pullback g').obj C) :=
    (pullbackComp k' g').inv.app C
  let pk'g'C_hom : (pullback k').obj ((pullback g').obj C) ⟶ (pullback (k' ≫ g')).obj C :=
    (pullbackComp k' g').hom.app C
  have hcomp1 : (pullback Q).map (((pullback k).ihomComparison C).app (𝟙_ W.Modules)) ≫
      ((pullback Q).ihomComparison ((pullback k).obj C)).app ((pullback k).obj (𝟙_ W.Modules)) ≫
      (ihom ((pullback Q).obj ((pullback k).obj C))).map ((pullbackComp Q k).hom.app (𝟙_ W.Modules)) =
      (pullbackComp Q k).hom.app ((ihom C).obj (𝟙_ W.Modules)) ≫
      ((pullback (Q ≫ k)).ihomComparison C).app (𝟙_ W.Modules) ≫
      (MonoidalClosed.pre pQkC).app ((pullback (Q ≫ k)).obj (𝟙_ W.Modules)) :=
    TauCeti.AlgebraicGeometry.pullback_ihomComparison_comp Q k C (𝟙_ W.Modules)
  have hcomp2 : (pullback k').map (((pullback g').ihomComparison C).app (𝟙_ W.Modules)) ≫
      ((pullback k').ihomComparison ((pullback g').obj C)).app ((pullback g').obj (𝟙_ W.Modules)) ≫
      (ihom ((pullback k').obj ((pullback g').obj C))).map ((pullbackComp k' g').hom.app (𝟙_ W.Modules)) =
      (pullbackComp k' g').hom.app ((ihom C).obj (𝟙_ W.Modules)) ≫
      ((pullback (k' ≫ g')).ihomComparison C).app (𝟙_ W.Modules) ≫
      (MonoidalClosed.pre pk'g'C_hom).app ((pullback (k' ≫ g')).obj (𝟙_ W.Modules)) :=
    TauCeti.AlgebraicGeometry.pullback_ihomComparison_comp k' g' C (𝟙_ W.Modules)
  have hcongr : ∀ {a b : X' ⟶ W} (e : a = b),
      (pullbackCongr e).inv.app ((ihom C).obj (𝟙_ W.Modules)) ≫
        ((pullback a).ihomComparison C).app (𝟙_ W.Modules) ≫
        (MonoidalClosed.pre ((pullbackCongr e).inv.app C)).app ((pullback a).obj (𝟙_ W.Modules)) =
      ((pullback b).ihomComparison C).app (𝟙_ W.Modules) ≫
        (ihom ((pullback b).obj C)).map ((pullbackCongr e).inv.app (𝟙_ W.Modules)) := by
    intro a b e
    subst e
    have h1 : (pullbackCongr (rfl : a = a)).inv.app ((ihom C).obj (𝟙_ W.Modules)) = 𝟙 _ := by
      simp [pullbackCongr]
    have h2 : (pullbackCongr (rfl : a = a)).inv.app C = 𝟙 _ := by
      simp [pullbackCongr]
    have h3 : (pullbackCongr (rfl : a = a)).inv.app (𝟙_ W.Modules) = 𝟙 _ := by
      simp [pullbackCongr]
    rw [h1, h2, h3, Category.id_comp, MonoidalClosed.pre_id, NatTrans.id_app,
      (ihom ((pullback a).obj C)).map_id]
  have hwl : ((pullback k').ihomComparison ((pullback g').obj C)).app (𝟙_ W'.Modules) ≫
      (MonoidalClosed.pre ((pullback k').map detC.inv)).app ((pullback k').obj (𝟙_ W'.Modules)) =
      (pullback k').map ((MonoidalClosed.pre detC.inv).app (𝟙_ W'.Modules)) ≫
        ((pullback k').ihomComparison C').app (𝟙_ W'.Modules) := by
    have h := congrArg (fun t => t.app (𝟙_ W'.Modules))
      ((pullback k').ihomComparison_whiskerLeft detC.inv)
    simpa [TwoSquare.whiskerBottom, TwoSquare.whiskerTop] using h
  have hwl' : (pullback k').map ((MonoidalClosed.pre detC.inv).app (𝟙_ W'.Modules)) ≫
      ((pullback k').ihomComparison C').app (𝟙_ W'.Modules) ≫
      (MonoidalClosed.pre ((pullback k').map detC.hom)).app ((pullback k').obj (𝟙_ W'.Modules)) =
      ((pullback k').ihomComparison ((pullback g').obj C)).app (𝟙_ W'.Modules) := by
    rw [← reassoc_of% hwl]
    have hpre : (MonoidalClosed.pre ((pullback k').map detC.inv)).app
        ((pullback k').obj (𝟙_ W'.Modules)) ≫
        (MonoidalClosed.pre ((pullback k').map detC.hom)).app
          ((pullback k').obj (𝟙_ W'.Modules)) = 𝟙 _ := by
      rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, ← (pullback k').map_comp, Iso.hom_inv_id,
        (pullback k').map_id, MonoidalClosed.pre_id, NatTrans.id_app]
    rw [hpre, Category.comp_id]
  have hnat_u := ((pullback k').ihomComparison ((pullback g').obj C)).naturality
    (pullbackObjUnitIso g').hom
  simp only [Functor.comp_map] at hnat_u
  have hcK : cK.hom = pQkC ≫ pConC ≫ pk'g'C_inv ≫ (pullback k').map detC.hom := by
    dsimp only [cK, pQkC, pConC, pk'g'C_inv]
    rw [Iso.trans_hom, Iso.app_hom, pullbackSquareTransport_symm_hom]
  have hpre_split : (MonoidalClosed.pre cK.hom).app ((pullback k').obj (𝟙_ W'.Modules)) =
      (MonoidalClosed.pre ((pullback k').map detC.hom)).app ((pullback k').obj (𝟙_ W'.Modules)) ≫
      (MonoidalClosed.pre pk'g'C_inv).app ((pullback k').obj (𝟙_ W'.Modules)) ≫
      (MonoidalClosed.pre pConC).app ((pullback k').obj (𝟙_ W'.Modules)) ≫
      (MonoidalClosed.pre pQkC).app ((pullback k').obj (𝟙_ W'.Modules)) := by
    rw [hcK]
    simp only [MonoidalClosed.pre_map, NatTrans.comp_app, Category.assoc]
  have hcomp2' : (pullbackComp k' g').inv.app ((ihom C).obj (𝟙_ W.Modules)) ≫
      (pullback k').map (((pullback g').ihomComparison C).app (𝟙_ W.Modules)) ≫
      ((pullback k').ihomComparison ((pullback g').obj C)).app ((pullback g').obj (𝟙_ W.Modules)) ≫
      (ihom ((pullback k').obj ((pullback g').obj C))).map ((pullbackComp k' g').hom.app (𝟙_ W.Modules)) =
      ((pullback (k' ≫ g')).ihomComparison C).app (𝟙_ W.Modules) ≫
        (MonoidalClosed.pre pk'g'C_hom).app ((pullback (k' ≫ g')).obj (𝟙_ W.Modules)) := by
    have ha := congrArg ((pullbackComp k' g').inv.app ((ihom C).obj (𝟙_ W.Modules)) ≫ ·) hcomp2
    simpa only [Category.assoc, Iso.inv_hom_id_app_assoc] using ha
  have hcomp2'' : (pullbackComp k' g').inv.app ((ihom C).obj (𝟙_ W.Modules)) ≫
      (pullback k').map (((pullback g').ihomComparison C).app (𝟙_ W.Modules)) ≫
      ((pullback k').ihomComparison ((pullback g').obj C)).app ((pullback g').obj (𝟙_ W.Modules)) ≫
      (MonoidalClosed.pre pk'g'C_inv).app ((pullback k').obj ((pullback g').obj (𝟙_ W.Modules))) =
      ((pullback (k' ≫ g')).ihomComparison C).app (𝟙_ W.Modules) ≫
        (ihom ((pullback (k' ≫ g')).obj C)).map ((pullbackComp k' g').inv.app (𝟙_ W.Modules)) := by
    have hnat_pre := (MonoidalClosed.pre pk'g'C_inv).naturality
      ((pullbackComp k' g').hom.app (𝟙_ W.Modules))
    have hpre_id : (MonoidalClosed.pre pk'g'C_hom).app ((pullback (k' ≫ g')).obj (𝟙_ W.Modules)) ≫
        (MonoidalClosed.pre pk'g'C_inv).app ((pullback (k' ≫ g')).obj (𝟙_ W.Modules)) = 𝟙 _ := by
      rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map]
      have hinv : pk'g'C_inv ≫ pk'g'C_hom = 𝟙 _ := Iso.inv_hom_id_app (pullbackComp k' g') C
      rw [hinv, MonoidalClosed.pre_id, NatTrans.id_app]
    have ha := congrArg (· ≫ (MonoidalClosed.pre pk'g'C_inv).app
        ((pullback (k' ≫ g')).obj (𝟙_ W.Modules)) ≫
        (ihom ((pullback (k' ≫ g')).obj C)).map ((pullbackComp k' g').inv.app (𝟙_ W.Modules)))
      hcomp2'
    simp only [Category.assoc, reassoc_of% hpre_id] at ha
    rw [reassoc_of% hnat_pre, ← (ihom ((pullback (k' ≫ g')).obj C)).map_comp,
      Iso.hom_inv_id_app] at ha
    have htail : (MonoidalClosed.pre pk'g'C_inv).app
        ((pullback k').obj ((pullback g').obj (𝟙_ W.Modules))) ≫
        (ihom ((pullback (k' ≫ g')).obj C)).map
          (𝟙 ((pullback g' ⋙ pullback k').obj (𝟙_ W.Modules))) =
        (MonoidalClosed.pre pk'g'C_inv).app
          ((pullback k').obj ((pullback g').obj (𝟙_ W.Modules))) :=
      (congrArg (_ ≫ ·) ((ihom ((pullback (k' ≫ g')).obj C)).map_id _)).trans (Category.comp_id _)
    rw [htail] at ha
    exact ha
  have hnat_pre1 := (MonoidalClosed.pre pk'g'C_inv).naturality
    ((pullback k').map (pullbackObjUnitIso g').hom)
  have hnat_pre2 := (MonoidalClosed.pre pConC).naturality
    ((pullbackComp k' g').inv.app (𝟙_ W.Modules) ≫ (pullback k').map (pullbackObjUnitIso g').hom)
  have hnat_pre3 := (MonoidalClosed.pre pQkC).naturality
    ((pullbackCongr ek).inv.app (𝟙_ W.Modules) ≫ (pullbackComp k' g').inv.app (𝟙_ W.Modules) ≫
      (pullback k').map (pullbackObjUnitIso g').hom)
  symm
  dsimp only [cV, dual, cN]
  simp only [(pullback k').map_comp, Category.assoc]
  rw [hpre_split, reassoc_of% hwl', reassoc_of% hnat_u, reassoc_of% hnat_pre1]
  rw [reassoc_of% hcomp2'', ← (ihom ((pullback (k' ≫ g')).obj C)).map_comp_assoc]
  rw [reassoc_of% hnat_pre2]
  rw [reassoc_of% (hcongr ek), ← (ihom ((pullback (Q ≫ k)).obj C)).map_comp_assoc]
  rw [hnat_pre3]
  rw [← reassoc_of% hcomp1, ← (ihom ((pullback Q).obj ((pullback k).obj C))).map_comp]

/-- Compatibility of the dual determinant factor with base change along a commuting square of
schemes. -/
theorem squareTransport_dualFrame {W W' X X' : Scheme.{u}} {g' : W' ⟶ W} {k : X ⟶ W}
    {k' : X' ⟶ W'} {Q : X' ⟶ X} (ek : k' ≫ g' = Q ≫ k)
    {C : W.Modules} {C' : W'.Modules}
    (detC : (pullback g').obj C ≅ C')
    (eC : (pullback k).obj C ≅ 𝟙_ X.Modules) :
    let eC' : (pullback k').obj C' ≅ 𝟙_ X'.Modules :=
      pullbackSquareTransport ek detC ≪≫ pullbackFrameRestrict Q k eC
    let dual : (pullback g').obj ((ihom C).obj (𝟙_ W.Modules)) ⟶
        (ihom C').obj (𝟙_ W'.Modules) :=
      ((pullback g').ihomComparison C).app (𝟙_ W.Modules) ≫
        (ihom ((pullback g').obj C)).map (pullbackObjUnitIso g').hom ≫
        (MonoidalClosed.pre detC.inv).app (𝟙_ W'.Modules)
    ((pullbackComp Q k).hom.app ((ihom C).obj (𝟙_ W.Modules)) ≫
        (pullbackCongr ek).inv.app ((ihom C).obj (𝟙_ W.Modules)) ≫
        (pullbackComp k' g').inv.app ((ihom C).obj (𝟙_ W.Modules)) ≫
        (pullback k').map dual) ≫
      ((pullback k').ihomComparison C').app (𝟙_ W'.Modules) ≫
      (ihom ((pullback k').obj C')).map (pullbackObjUnitIso k').hom ≫
      (MonoidalClosed.pre eC'.inv).app (𝟙_ X'.Modules) =
    (pullback Q).map (((pullback k).ihomComparison C).app (𝟙_ W.Modules) ≫
        (ihom ((pullback k).obj C)).map (pullbackObjUnitIso k).hom ≫
        (MonoidalClosed.pre eC.inv).app (𝟙_ X.Modules)) ≫
      (pullbackDualUnitComparison Q).hom := by
  intro eC' dual
  let cV : (pullback Q).obj ((pullback k).obj ((ihom C).obj (𝟙_ W.Modules))) ⟶
      (pullback k').obj ((ihom C').obj (𝟙_ W'.Modules)) :=
    (pullbackComp Q k).hom.app ((ihom C).obj (𝟙_ W.Modules)) ≫
      (pullbackCongr ek).inv.app ((ihom C).obj (𝟙_ W.Modules)) ≫
      (pullbackComp k' g').inv.app ((ihom C).obj (𝟙_ W.Modules)) ≫
      (pullback k').map dual
  let cK : (pullback Q).obj ((pullback k).obj C) ≅ (pullback k').obj C' :=
    (pullbackComp Q k).app C ≪≫ (pullbackSquareTransport ek detC).symm
  let cN : (pullback Q).obj ((pullback k).obj (𝟙_ W.Modules)) ⟶
      (pullback k').obj (𝟙_ W'.Modules) :=
    (pullbackComp Q k).hom.app (𝟙_ W.Modules) ≫
      (pullbackCongr ek).inv.app (𝟙_ W.Modules) ≫
      (pullbackComp k' g').inv.app (𝟙_ W.Modules) ≫
      (pullback k').map (pullbackObjUnitIso g').hom
  have heC'_inv : eC'.inv =
      (pullbackObjUnitIso Q).inv ≫ (pullback Q).map eC.inv ≫ cK.hom := by
    dsimp only [eC', cK]
    rw [Iso.trans_inv, pullbackFrameRestrict_inv, Iso.trans_hom, Iso.app_hom,
      Iso.symm_hom, Category.assoc, Category.assoc]
  have hu : cN ≫ (pullbackObjUnitIso k').hom =
      (pullback Q).map (pullbackObjUnitIso k).hom ≫ (pullbackObjUnitIso Q).hom := by
    have h1 := pullbackComp_congr_unit k' g' ek
    have h2 := pullbackComp_congr_unit Q k rfl
    have hr : pullbackCongr (rfl : Q ≫ k = Q ≫ k) = Iso.refl _ := by simp [pullbackCongr]
    rw [hr, Iso.trans_refl] at h2
    simp only [Iso.trans_hom, NatTrans.comp_app] at h1
    dsimp only [cN]
    rw [Category.assoc, Category.assoc, Category.assoc, ← h1]
    rw [← Category.assoc ((pullbackComp k' g').inv.app (𝟙_ W.Modules)),
      ← Category.assoc ((pullbackComp k' g').inv.app (𝟙_ W.Modules)),
      Iso.inv_hom_id_app, Category.id_comp]
    rw [← Category.assoc ((pullbackCongr ek).inv.app (𝟙_ W.Modules)),
      Iso.inv_hom_id_app, Category.id_comp, h2]
  have hc := squareTransport_ihomComparison ek detC
  rw [pullbackDualUnitComparison_hom_eq, heC'_inv]
  exact dualFrame_chase (pullback Q) _ _ eC cV cK cN _ _ (pullbackObjUnitIso Q) hc hu

/-- Base change of `affineLocalDeterminantIdentification` along a commuting square of schemes
and a normalized determinant-line base-change isomorphism `θ`. -/
theorem affineLocalDeterminantIdentification_baseChange
    {S W P X S' W' P' X' : Scheme.{u}}
    (p : P ⟶ S) (i : W ⟶ P) (d : ℕ)
    (hsmooth : SmoothOfRelativeDimension d p) (hd : 1 ≤ d)
    (hi : HodgeAtoms.IsRegularClosedImmersion i)
    (hconormalRank : ∀ w : W, ∃ U : W.Opens, w ∈ U ∧ Nonempty
        (SheafOfModules.free (R := W.ringCatSheaf.over U) (ULift.{u} (Fin (d - 1))) ≅
          ((@Scheme.Hom.conormal _ _ i (@IsImmersion.instOfIsClosedImmersion _ _ _ hi.1)).obj).over U))
    (p' : P' ⟶ S') (i' : W' ⟶ P')
    (hsmooth' : SmoothOfRelativeDimension d p')
    (hi' : HodgeAtoms.IsRegularClosedImmersion i')
    (hconormalRank' : ∀ w : W', ∃ U : W'.Opens, w ∈ U ∧ Nonempty
        (SheafOfModules.free (R := W'.ringCatSheaf.over U) (ULift.{u} (Fin (d - 1))) ≅
          ((@Scheme.Hom.conormal _ _ i' (@IsImmersion.instOfIsClosedImmersion _ _ _ hi'.1)).obj).over U))
    (g' : W' ⟶ W) (k : X ⟶ W) [Flat k] (k' : X' ⟶ W') [Flat k'] (Q : X' ⟶ X)
    (ek : k' ≫ g' = Q ≫ k) :
    letI : IsClosedImmersion i := hi.1
    letI : IsClosedImmersion i' := hi'.1
    let Ω {A B : Scheme.{u}} (q : A ⟶ B) : A.Modules :=
      (PresheafOfModules.sheafification (𝟙 A.ringCatSheaf.obj)).obj
        (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials'
          (((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat q.base).homEquiv
            B.sheaf A.sheaf).symm ⟨q.c⟩).hom)
    let D : W.Modules := (SheafOfModules.exteriorPower W.sheaf d).obj ((pullback i).obj (Ω p))
    let C : W.Modules := (SheafOfModules.exteriorPower W.sheaf (d - 1)).obj i.conormal.obj
    let D' : W'.Modules := (SheafOfModules.exteriorPower W'.sheaf d).obj ((pullback i').obj (Ω p'))
    let C' : W'.Modules := (SheafOfModules.exteriorPower W'.sheaf (d - 1)).obj i'.conormal.obj
    let K := HodgeAtoms.localDeterminantLine p i d hsmooth hd hi hconormalRank
    let K' := HodgeAtoms.localDeterminantLine p' i' d hsmooth' hd hi' hconormalRank'
    ∀ [D.IsQuasicoherent] [D'.IsQuasicoherent]
      (θ : (pullback g').obj K ≅ K')
      (detD : (pullback g').obj D ≅ D')
      (detC : (pullback g').obj C ≅ C')
      (hθ :
        letI : Closed (show W.Modules from C) := MonoidalClosed.closed C
        (pullback g').map (eqToHom (localDeterminantLine_eq p i d hsmooth hd hi hconormalRank).symm) ≫
          θ.hom ≫ eqToHom (localDeterminantLine_eq p' i' d hsmooth' hd hi' hconormalRank') =
        Functor.OplaxMonoidal.δ (pullback g') D ((ihom C).obj (𝟙_ W.Modules)) ≫
          (detD.hom ⊗ₘ
            (((pullback g').ihomComparison C).app (𝟙_ W.Modules) ≫
              (ihom ((pullback g').obj C)).map (pullbackObjUnitIso g').hom ≫
              ((MonoidalClosed.internalHom.mapIso detC.symm.op).app (𝟙_ W'.Modules)).hom)))
      (eD : (pullback k).obj D ≅ 𝟙_ X.Modules)
      (eC : (pullback k).obj C ≅ 𝟙_ X.Modules)
      (eD' : (pullback k').obj D' ≅ 𝟙_ X'.Modules)
      (eC' : (pullback k').obj C' ≅ 𝟙_ X'.Modules)
      (heD : eD' = pullbackSquareTransport ek detD ≪≫ pullbackFrameRestrict Q k eD)
      (heC : eC' = pullbackSquareTransport ek detC ≪≫ pullbackFrameRestrict Q k eC),
      ((pullbackComp Q k).app K ≪≫ (pullbackSquareTransport ek θ).symm) ≪≫
        HodgeAtoms.affineLocalDeterminantIdentification p' i' d hsmooth' hd hi' hconormalRank'
          k' (𝟙_ X'.Modules) (𝟙_ X'.Modules) eD' eC' =
      (pullback Q).mapIso
        (HodgeAtoms.affineLocalDeterminantIdentification p i d hsmooth hd hi hconormalRank
          k (𝟙_ X.Modules) (𝟙_ X.Modules) eD eC) ≪≫
        pullbackTargetComparison Q := by
  intro Ω D C D' C' K K' _ _ θ detD detC hθ eD eC eD' eC' heD heC
  have hCfp : C.IsFinitePresentation := by
    classical
    have hcr := hconormalRank
    choose U hmem hbasis using hcr
    have hcover : (Opens.grothendieckTopology W).CoversTop U := by
      rw [Opens.coversTop_iff, TopologicalSpace.IsOpenCover]
      exact top_unique fun w _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨w, hmem w⟩
    have hlocal (w : W) : (C.over (U w)).IsFinitePresentation := by
      let e := SheafOfModules.overExteriorPowerIso (d - 1)
          ((@Scheme.Hom.conormal _ _ i (@IsImmersion.instOfIsClosedImmersion _ _ _ hi.1)).obj) (U w) ≪≫
        (SheafOfModules.exteriorPower (W.sheaf.over (U w)) (d - 1)).mapIso
          (hbasis w).some.symm ≪≫
        SheafOfModules.exteriorPowerFreeIso (R := W.sheaf.over (U w))
          (ULift.{u} (Fin (d - 1))) (d - 1)
      exact (SheafOfModules.isFinitePresentation (W.ringCatSheaf.over (U w))).prop_of_iso
        e.symm (TauCeti.SheafOfModules.isFinitePresentation_free
          (R := W.ringCatSheaf.over (U w)) (Set.powersetCard (ULift.{u} (Fin (d - 1))) (d - 1)))
    exact SheafOfModules.IsFinitePresentation.of_coversTop C U hcover
  have hC'fp : C'.IsFinitePresentation := by
    classical
    have hcr' := hconormalRank'
    choose U hmem hbasis using hcr'
    have hcover : (Opens.grothendieckTopology W').CoversTop U := by
      rw [Opens.coversTop_iff, TopologicalSpace.IsOpenCover]
      exact top_unique fun w _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨w, hmem w⟩
    have hlocal (w : W') : (C'.over (U w)).IsFinitePresentation := by
      let e := SheafOfModules.overExteriorPowerIso (d - 1)
          ((@Scheme.Hom.conormal _ _ i' (@IsImmersion.instOfIsClosedImmersion _ _ _ hi'.1)).obj) (U w) ≪≫
        (SheafOfModules.exteriorPower (W'.sheaf.over (U w)) (d - 1)).mapIso
          (hbasis w).some.symm ≪≫
        SheafOfModules.exteriorPowerFreeIso (R := W'.sheaf.over (U w))
          (ULift.{u} (Fin (d - 1))) (d - 1)
      exact (SheafOfModules.isFinitePresentation (W'.ringCatSheaf.over (U w))).prop_of_iso
        e.symm (TauCeti.SheafOfModules.isFinitePresentation_free
          (R := W'.ringCatSheaf.over (U w)) (Set.powersetCard (ULift.{u} (Fin (d - 1))) (d - 1)))
    exact SheafOfModules.IsFinitePresentation.of_coversTop C' U hcover
  have : C.IsFinitePresentation := hCfp
  have : C'.IsFinitePresentation := hC'fp
  have : C.IsQuasicoherent := SheafOfModules.instIsQuasicoherentOfIsFinitePresentation C
  have : C'.IsQuasicoherent := SheafOfModules.instIsQuasicoherentOfIsFinitePresentation C'
  have h1 := affineLocalDeterminantIdentification_eq p i d hsmooth hd hi hconormalRank
    k (𝟙_ X.Modules) (𝟙_ X.Modules) eD eC
  have h2 := affineLocalDeterminantIdentification_eq p' i' d hsmooth' hd hi' hconormalRank'
    k' (𝟙_ X'.Modules) (𝟙_ X'.Modules) eD' eC'
  let dual : (pullback g').obj ((ihom C).obj (𝟙_ W.Modules)) ⟶ (ihom C').obj (𝟙_ W'.Modules) :=
    ((pullback g').ihomComparison C).app (𝟙_ W.Modules) ≫
      (ihom ((pullback g').obj C)).map (pullbackObjUnitIso g').hom ≫
      (MonoidalClosed.pre detC.inv).app (𝟙_ W'.Modules)
  have heqK : K = D ⊗ (ihom C).obj (𝟙_ W.Modules) :=
    localDeterminantLine_eq p i d hsmooth hd hi hconormalRank
  have heqK' : K' = D' ⊗ (ihom C').obj (𝟙_ W'.Modules) :=
    localDeterminantLine_eq p' i' d hsmooth' hd hi' hconormalRank'
  have hθ' : (pullback g').map (eqToHom heqK.symm) ≫ θ.hom ≫ eqToHom heqK' =
      Functor.OplaxMonoidal.δ (pullback g') D ((ihom C).obj (𝟙_ W.Modules)) ≫
        (detD.hom ⊗ₘ dual) := hθ
  let l : K ⟶ D ⊗ (ihom C).obj (𝟙_ W.Modules) := eqToHom heqK
  let lInv : D ⊗ (ihom C).obj (𝟙_ W.Modules) ⟶ K := eqToHom heqK.symm
  let l' : K' ⟶ D' ⊗ (ihom C').obj (𝟙_ W'.Modules) := eqToHom heqK'
  have hθ'' : θ.hom ≫ l' =
      (pullback g').map l ≫
        Functor.OplaxMonoidal.δ (pullback g') D ((ihom C).obj (𝟙_ W.Modules)) ≫
        (detD.hom ⊗ₘ dual) := by
    have ha := congrArg ((pullback g').map l ≫ ·) hθ'
    have hll : (pullback g').map l ≫ (pullback g').map lInv = 𝟙 ((pullback g').obj K) := by
      rw [← (pullback g').map_comp]
      dsimp only [l, lInv]
      rw [eqToHom_trans, eqToHom_refl, (pullback g').map_id]
    change (pullback g').map l ≫ (pullback g').map lInv ≫ θ.hom ≫ l' = _ at ha
    rw [← Category.assoc ((pullback g').map l), hll, Category.id_comp] at ha
    exact ha
  let c {A : W.Modules} {A' : W'.Modules} (φ : (pullback g').obj A ⟶ A') :
      (pullback Q).obj ((pullback k).obj A) ⟶ (pullback k').obj A' :=
    (pullbackComp Q k).hom.app A ≫ (pullbackCongr ek).inv.app A ≫
      (pullbackComp k' g').inv.app A ≫ (pullback k').map φ
  have hl : c θ.hom ≫ (pullback k').map l' =
      (pullback Q).map ((pullback k).map l) ≫
        c (Functor.OplaxMonoidal.δ (pullback g') D ((ihom C).obj (𝟙_ W.Modules)) ≫
          (detD.hom ⊗ₘ dual)) := by
    dsimp only [c]
    simp only [Category.assoc]
    rw [← (pullback k').map_comp, hθ'', (pullback k').map_comp]
    have n1 := (pullbackComp k' g').inv.naturality l
    have n2 := (pullbackCongr ek).inv.naturality l
    have n3 := (pullbackComp Q k).hom.naturality l
    simp only [Functor.comp_map] at n1 n2 n3
    rw [← reassoc_of% n1, ← reassoc_of% n2, ← reassoc_of% n3]
  have hδ := squareTransport_δ ek detD.hom dual
  have hx : c detD.hom ≫ eD'.hom =
      (pullback Q).map eD.hom ≫ (pullbackObjUnitIso Q).hom := by
    subst heD
    dsimp only [c]
    rw [Iso.trans_hom, pullbackSquareTransport_eq]
    simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Iso.app_hom, Category.assoc]
    rw [← (pullback k').map_comp_assoc, Iso.hom_inv_id, (pullback k').map_id, Category.id_comp,
      Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app_assoc]
    exact pullbackComp_comp_frameRestrict Q k eD
  have hy : c dual ≫ ((pullback k').ihomComparison C').app (𝟙_ W'.Modules) ≫
      (ihom ((pullback k').obj C')).map (pullbackObjUnitIso k').hom ≫
      (MonoidalClosed.pre eC'.inv).app (𝟙_ X'.Modules) =
      (pullback Q).map (((pullback k).ihomComparison C).app (𝟙_ W.Modules) ≫
        (ihom ((pullback k).obj C)).map (pullbackObjUnitIso k).hom ≫
        (MonoidalClosed.pre eC.inv).app (𝟙_ X.Modules)) ≫
      (pullbackDualUnitComparison Q).hom := by
    subst heC
    exact squareTransport_dualFrame ek detC eC
  have hmain := detFrame_chase (pullback Q)
    ((pullback k).map l) (Functor.OplaxMonoidal.δ (pullback k) D ((ihom C).obj (𝟙_ W.Modules)))
    eD.hom (((pullback k).ihomComparison C).app (𝟙_ W.Modules) ≫
      (ihom ((pullback k).obj C)).map (pullbackObjUnitIso k).hom ≫
      (MonoidalClosed.pre eC.inv).app (𝟙_ X.Modules))
    (c θ.hom) (c (Functor.OplaxMonoidal.δ (pullback g') D ((ihom C).obj (𝟙_ W.Modules)) ≫ (detD.hom ⊗ₘ dual)))
    (c detD.hom) (c dual)
    ((pullback k').map l') (Functor.OplaxMonoidal.δ (pullback k') D' ((ihom C').obj (𝟙_ W'.Modules)))
    eD'.hom (((pullback k').ihomComparison C').app (𝟙_ W'.Modules) ≫
      (ihom ((pullback k').obj C')).map (pullbackObjUnitIso k').hom ≫
      (MonoidalClosed.pre eC'.inv).app (𝟙_ X'.Modules))
    (pullbackObjUnitIso Q).hom (pullbackDualUnitComparison Q).hom
    hl hδ hx hy
  apply Iso.ext
  have hcK : ((pullbackComp Q k).app K ≪≫ (pullbackSquareTransport ek θ).symm).hom = c θ.hom := by
    rw [Iso.trans_hom, Iso.app_hom, pullbackSquareTransport_symm_hom]
  have h1hom : (HodgeAtoms.affineLocalDeterminantIdentification p i d hsmooth hd hi hconormalRank
      k (𝟙_ X.Modules) (𝟙_ X.Modules) eD eC).hom =
      (pullback k).map l ≫
        Functor.OplaxMonoidal.δ (pullback k) D ((ihom C).obj (𝟙_ W.Modules)) ≫
        (eD.hom ⊗ₘ (((pullback k).ihomComparison C).app (𝟙_ W.Modules) ≫
          (ihom ((pullback k).obj C)).map (pullbackObjUnitIso k).hom ≫
          (MonoidalClosed.pre eC.inv).app (𝟙_ X.Modules))) := by
    exact congrArg Iso.hom h1
  have h2hom : (HodgeAtoms.affineLocalDeterminantIdentification p' i' d hsmooth' hd hi' hconormalRank'
      k' (𝟙_ X'.Modules) (𝟙_ X'.Modules) eD' eC').hom =
      (pullback k').map l' ≫
        Functor.OplaxMonoidal.δ (pullback k') D' ((ihom C').obj (𝟙_ W'.Modules)) ≫
        (eD'.hom ⊗ₘ (((pullback k').ihomComparison C').app (𝟙_ W'.Modules) ≫
          (ihom ((pullback k').obj C')).map (pullbackObjUnitIso k').hom ≫
          (MonoidalClosed.pre eC'.inv).app (𝟙_ X'.Modules))) := by
    exact congrArg Iso.hom h2
  change ((pullbackComp Q k).app K ≪≫ (pullbackSquareTransport ek θ).symm).hom ≫
      (HodgeAtoms.affineLocalDeterminantIdentification p' i' d hsmooth' hd hi' hconormalRank'
        k' (𝟙_ X'.Modules) (𝟙_ X'.Modules) eD' eC').hom =
      (pullback Q).map (HodgeAtoms.affineLocalDeterminantIdentification p i d hsmooth hd hi hconormalRank
        k (𝟙_ X.Modules) (𝟙_ X.Modules) eD eC).hom ≫
      (pullbackTargetComparison Q).hom
  rw [hcK, h1hom, h2hom, pullbackTargetComparison_hom]
  exact hmain

end HodgeAtoms
