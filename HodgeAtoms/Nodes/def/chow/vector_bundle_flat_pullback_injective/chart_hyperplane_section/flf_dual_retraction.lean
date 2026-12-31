module

public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Bidual
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- The dual of the unit object in `FiniteLocallyFreeSheaf Y` is canonically isomorphic to the
unit object. -/
private def flf_unit_dual_iso (Y : Scheme.{u}) :
    (FiniteLocallyFreeSheaf.dualFunctor (X := Y)).obj (op (𝟙_ (FiniteLocallyFreeSheaf Y))) ≅
      𝟙_ (FiniteLocallyFreeSheaf Y) :=
  ObjectProperty.isoMk (Scheme.Modules.isFiniteLocallyFree Y)
    (eqToIso (FiniteLocallyFreeSheaf.dual_obj (𝟙_ (FiniteLocallyFreeSheaf Y))) ≪≫
      ((MonoidalClosed.unitNatIso (C := Y.Modules)).app (𝟙_ Y.Modules)).symm)

/-- If the dual of a finite locally free sheaf `W` is trivial, then `W` is trivial. -/
private def flf_iso_unit_of_dual_iso_unit {Y : Scheme.{u}} {W : FiniteLocallyFreeSheaf Y}
    (eD : FiniteLocallyFreeSheaf.dual W ≅ 𝟙_ (FiniteLocallyFreeSheaf Y)) :
    W.obj ≅ 𝟙_ Y.Modules :=
  let e1 : W ≅ FiniteLocallyFreeSheaf.dual (FiniteLocallyFreeSheaf.dual W) :=
    FiniteLocallyFreeSheaf.evalIso W
  let e2 : FiniteLocallyFreeSheaf.dualFunctor.obj (op (FiniteLocallyFreeSheaf.dual W)) ≅
      FiniteLocallyFreeSheaf.dualFunctor.obj (op (𝟙_ (FiniteLocallyFreeSheaf Y))) :=
    FiniteLocallyFreeSheaf.dualFunctor.mapIso eD.symm.op
  (Scheme.Modules.isFiniteLocallyFree Y).ι.mapIso (e1 ≪≫ e2 ≪≫ flf_unit_dual_iso Y)

/-- If the dual of `g : W ⟶ X` admits a right inverse `s`, then `g` admits a left inverse. -/
private theorem flf_retraction_of_dual_section {Y : Scheme.{u}} {W X : FiniteLocallyFreeSheaf Y}
    (g : W ⟶ X)
    (s : FiniteLocallyFreeSheaf.dual W ⟶ FiniteLocallyFreeSheaf.dual X)
    (hs : s ≫ FiniteLocallyFreeSheaf.dualFunctor.map g.op = 𝟙 (FiniteLocallyFreeSheaf.dual W)) :
    ∃ r : X ⟶ W, g ≫ r = 𝟙 W := by
  let dualF := FiniteLocallyFreeSheaf.dualFunctor (X := Y)
  let ds : dualF.obj (op (FiniteLocallyFreeSheaf.dual X)) ⟶
      dualF.obj (op (FiniteLocallyFreeSheaf.dual W)) :=
    dualF.map s.op
  let dg : dualF.obj (op (FiniteLocallyFreeSheaf.dual W)) ⟶
      dualF.obj (op (FiniteLocallyFreeSheaf.dual X)) :=
    dualF.map (dualF.map g.op).op
  have hcomp : dg ≫ ds = 𝟙 (dualF.obj (op (FiniteLocallyFreeSheaf.dual W))) := by
    have h1 : dg ≫ ds = dualF.map (s ≫ dualF.map g.op).op :=
      (dualF.map_comp (dualF.map g.op).op s.op).symm
    have h2 : dualF.map (s ≫ dualF.map g.op).op =
        dualF.map (𝟙 (op (FiniteLocallyFreeSheaf.dual W))) := by
      rw [hs]
      rfl
    exact h1.trans (h2.trans (dualF.map_id (op (FiniteLocallyFreeSheaf.dual W))))
  let eW : W ≅ dualF.obj (op (FiniteLocallyFreeSheaf.dual W)) := FiniteLocallyFreeSheaf.evalIso W
  let eX : X ≅ dualF.obj (op (FiniteLocallyFreeSheaf.dual X)) := FiniteLocallyFreeSheaf.evalIso X
  refine ⟨eX.hom ≫ ds ≫ eW.inv, ?_⟩
  have hnat : g ≫ eX.hom = eW.hom ≫ dg := FiniteLocallyFreeSheaf.evalIso_naturality g
  calc g ≫ eX.hom ≫ ds ≫ eW.inv
      = (g ≫ eX.hom) ≫ ds ≫ eW.inv := (Category.assoc _ _ _).symm
    _ = (eW.hom ≫ dg) ≫ ds ≫ eW.inv := congrArg (· ≫ ds ≫ eW.inv) hnat
    _ = eW.hom ≫ (dg ≫ ds) ≫ eW.inv := by
          rw [Category.assoc eW.hom dg, Category.assoc dg ds]
    _ = eW.hom ≫ 𝟙 _ ≫ eW.inv := by rw [hcomp]
    _ = 𝟙 W := by rw [Category.id_comp, eW.hom_inv_id]

/-- Abstract dualization lemma for finite locally free sheaves: if `Qf : D ⟶ O1` is identified
with the dual of `inclf : L ⟶ M` via `α : D ≅ M.dual` and `codIso : L.dual ≅ O1`, and
`f^* Qf` admits a right inverse `wSec` (and `f^* O1` is trivial), then `f^* inclf` admits a
left inverse `wRet` (and `f^* L` is trivial). -/
theorem flf_pullback_retraction_of_dual_section {Y Z : Scheme.{u}} (f : Y ⟶ Z)
    {L M D O1 : FiniteLocallyFreeSheaf Z}
    (inclf : L ⟶ M) (Qf : D ⟶ O1)
    (α : D ≅ FiniteLocallyFreeSheaf.dualFunctor.obj (op M))
    (codIso : FiniteLocallyFreeSheaf.dualFunctor.obj (op L) ≅ O1)
    (hdual : α.hom ≫ FiniteLocallyFreeSheaf.dualFunctor.map inclf.op ≫ codIso.hom = Qf)
    (wSec : (FiniteLocallyFreeSheaf.pullback f).obj O1 ⟶ (FiniteLocallyFreeSheaf.pullback f).obj D)
    (hwSec : wSec ≫ (FiniteLocallyFreeSheaf.pullback f).map Qf = 𝟙 _)
    (eO1 : ((FiniteLocallyFreeSheaf.pullback f).obj O1).obj ≅ 𝟙_ Y.Modules) :
    ∃ (_eL : ((FiniteLocallyFreeSheaf.pullback f).obj L).obj ≅ 𝟙_ Y.Modules)
      (wRet : (FiniteLocallyFreeSheaf.pullback f).obj M ⟶ (FiniteLocallyFreeSheaf.pullback f).obj L),
      (FiniteLocallyFreeSheaf.pullback f).map inclf ≫ wRet = 𝟙 _ := by
  let P := FiniteLocallyFreeSheaf.pullback f
  let dualF := FiniteLocallyFreeSheaf.dualFunctor (X := Y)
  let δL : P.obj (FiniteLocallyFreeSheaf.dualFunctor.obj (op L)) ≅ dualF.obj (op (P.obj L)) :=
    FiniteLocallyFreeSheaf.pullbackDualIso f L
  let δM : P.obj (FiniteLocallyFreeSheaf.dualFunctor.obj (op M)) ≅ dualF.obj (op (P.obj M)) :=
    FiniteLocallyFreeSheaf.pullbackDualIso f M
  let α' : P.obj D ≅ dualF.obj (op (P.obj M)) := P.mapIso α ≪≫ δM
  let β : dualF.obj (op (P.obj L)) ≅ P.obj O1 := δL.symm ≪≫ P.mapIso codIso
  have hnatD : P.map (FiniteLocallyFreeSheaf.dualFunctor.map inclf.op) =
      δM.hom ≫ dualF.map (P.map inclf).op ≫ δL.inv := by
    have h0 : P.map (FiniteLocallyFreeSheaf.dualFunctor.map inclf.op) ≫ δL.hom =
        δM.hom ≫ dualF.map (P.map inclf).op :=
      FiniteLocallyFreeSheaf.pullbackDualIso_naturality f inclf
    exact (Category.comp_id _).symm.trans <|
      (congrArg (P.map (FiniteLocallyFreeSheaf.dualFunctor.map inclf.op) ≫ ·) δL.hom_inv_id.symm).trans <|
      (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ δL.inv) h0).trans (Category.assoc _ _ _)
  have hQ_eq : P.map Qf = α'.hom ≫ dualF.map (P.map inclf).op ≫ β.hom := by
    calc P.map Qf
        = P.map (α.hom ≫ (FiniteLocallyFreeSheaf.dualFunctor.map inclf.op ≫ codIso.hom)) :=
            congrArg P.map hdual.symm
      _ = P.map α.hom ≫ P.map (FiniteLocallyFreeSheaf.dualFunctor.map inclf.op ≫ codIso.hom) :=
            P.map_comp _ _
      _ = P.map α.hom ≫ P.map (FiniteLocallyFreeSheaf.dualFunctor.map inclf.op) ≫ P.map codIso.hom :=
            congrArg (P.map α.hom ≫ ·) (P.map_comp _ _)
      _ = P.map α.hom ≫ (δM.hom ≫ dualF.map (P.map inclf).op ≫ δL.inv) ≫ P.map codIso.hom :=
            congrArg (P.map α.hom ≫ ·) (congrArg (· ≫ P.map codIso.hom) hnatD)
      _ = (P.map α.hom ≫ δM.hom) ≫ dualF.map (P.map inclf).op ≫ (δL.inv ≫ P.map codIso.hom) :=
            (congrArg (P.map α.hom ≫ ·) (Category.assoc _ _ _)).trans <|
              (Category.assoc _ _ _).symm.trans <|
              congrArg (· ≫ _) rfl
      _ = α'.hom ≫ dualF.map (P.map inclf).op ≫ β.hom := rfl
  let wSec' : dualF.obj (op (P.obj L)) ⟶ dualF.obj (op (P.obj M)) := β.hom ≫ wSec ≫ α'.hom
  have hwSec' : wSec' ≫ dualF.map (P.map inclf).op = 𝟙 (dualF.obj (op (P.obj L))) := by
    have h1 : β.hom ≫ wSec ≫ P.map Qf ≫ β.inv = 𝟙 (dualF.obj (op (P.obj L))) := by
      rw [← Category.assoc wSec, hwSec, Category.id_comp, β.hom_inv_id]
    calc wSec' ≫ dualF.map (P.map inclf).op
        = β.hom ≫ wSec ≫ α'.hom ≫ dualF.map (P.map inclf).op := by
            simp only [wSec', Category.assoc]
      _ = β.hom ≫ wSec ≫ α'.hom ≫ dualF.map (P.map inclf).op ≫ (β.hom ≫ β.inv) := by
            rw [β.hom_inv_id, Category.comp_id]
      _ = β.hom ≫ wSec ≫ (α'.hom ≫ dualF.map (P.map inclf).op ≫ β.hom) ≫ β.inv := by
            simp only [Category.assoc]
      _ = β.hom ≫ wSec ≫ P.map Qf ≫ β.inv := by rw [← hQ_eq]
      _ = 𝟙 (dualF.obj (op (P.obj L))) := h1
  obtain ⟨wRet, hwRet⟩ := flf_retraction_of_dual_section (P.map inclf) wSec' hwSec'
  let eD : dualF.obj (op (P.obj L)) ≅ 𝟙_ (FiniteLocallyFreeSheaf Y) :=
    ObjectProperty.isoMk (Scheme.Modules.isFiniteLocallyFree Y)
      ((Scheme.Modules.isFiniteLocallyFree Y).ι.mapIso β ≪≫ eO1)
  exact ⟨flf_iso_unit_of_dual_iso_unit eD, wRet, hwRet⟩

end HodgeAtoms.Stack
