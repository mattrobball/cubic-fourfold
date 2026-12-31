module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.VectorBundle.Free.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackFreeComp
import StacksFrontier.AlgebraicGeometry.Descent.OpenSubsetFpqc
import StacksFrontier.AlgebraicGeometry.Descent.QuasiCoherent.FpqcEffectiveUnconditional
import StacksFrontier.AlgebraicGeometry.Modules.FiniteLocallyFreeDescent.Fpqc

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

abbrev rankOneIdx : Type u := ULift.{u} (Fin 1)

def unitMat {Y : Scheme.{u}} (a : Γ(Y, ⊤)) :
    Matrix rankOneIdx rankOneIdx Γ(Y, ⊤) :=
  fun _ _ => a

/-- Every entry of the rank-one matrix is the unit itself. -/
theorem unitMat_apply {Y : Scheme.{u}} (a : Γ(Y, ⊤)) (i j : rankOneIdx) :
    unitMat a i j = a := by
  rfl

theorem unitMat_mul {Y : Scheme.{u}} (a b : Γ(Y, ⊤)) :
    unitMat b * unitMat a = unitMat (a * b) := by
  ext i j
  simp [unitMat, Matrix.mul_apply, Fintype.sum_unique, mul_comm]

theorem unitMat_one {Y : Scheme.{u}} :
    unitMat (1 : Γ(Y, ⊤)) = (1 : Matrix rankOneIdx rankOneIdx Γ(Y, ⊤)) := by
  ext i j
  simp [unitMat, Matrix.one_apply, Subsingleton.elim i j]

/-- Rank-one descent along fpqc covers with a unit cocycle. -/
theorem rankOneDescent_exists {X P : Scheme.{u}} (π : P ⟶ X)
    [IsAffineHom π] [Flat π] [Surjective π]
    (c : ∀ {Y : Scheme.{u}} (f₁ f₂ : Y ⟶ P), f₁ ≫ π = f₂ ≫ π → Γ(Y, ⊤)ˣ)
    (hcoc : ∀ {Y : Scheme.{u}} (f₁ f₂ f₃ : Y ⟶ P) (h₁₂ : f₁ ≫ π = f₂ ≫ π)
      (h₂₃ : f₂ ≫ π = f₃ ≫ π),
      c f₁ f₂ h₁₂ * c f₂ f₃ h₂₃ = c f₁ f₃ (h₁₂.trans h₂₃))
    (cpull : ∀ {Y' Y : Scheme.{u}} (u : Y' ⟶ Y) (f₁ f₂ : Y ⟶ P) (h : f₁ ≫ π = f₂ ≫ π),
      (c (u ≫ f₁) (u ≫ f₂) (by rw [Category.assoc, Category.assoc, h])).val =
        u.appTop.hom (c f₁ f₂ h).val) :
    ∃ (L : FiniteLocallyFreeSheaf X)
      (triv : (Scheme.Modules.pullback π).obj L.obj ≅
        (FiniteLocallyFreeSheaf.free P rankOneIdx).obj),
      (∀ x : X, L.rank x = 1) ∧
      (∀ {Y : Scheme.{u}} {q : Y ⟶ X} (f₁ f₂ : Y ⟶ P)
        (hf₁ : f₁ ≫ π = q) (hf₂ : f₂ ≫ π = q),
        (Scheme.Modules.pullbackCongr hf₁).inv.app L.obj ≫
          (Scheme.Modules.pullbackComp f₁ π).inv.app L.obj ≫
          (Scheme.Modules.pullback f₁).map triv.hom ≫
          (SheafOfModules.pullbackObjFreeIso f₁.toRingCatSheafHom rankOneIdx).hom ≫
          (FiniteLocallyFreeSheaf.freeMatrixHom
            (unitMat (c f₁ f₂ (hf₁.trans hf₂.symm)).val)).hom =
        (Scheme.Modules.pullbackCongr hf₂).inv.app L.obj ≫
          (Scheme.Modules.pullbackComp f₂ π).inv.app L.obj ≫
          (Scheme.Modules.pullback f₂).map triv.hom ≫
          (SheafOfModules.pullbackObjFreeIso f₂.toRingCatSheafHom rankOneIdx).hom) := by
  classical
  have hcself : ∀ {Y : Scheme.{u}} (f : Y ⟶ P) (h : f ≫ π = f ≫ π), c f f h = 1 := by
    intro Y f h
    have h2 : c f f h * c f f h = c f f h * 1 := by
      rw [mul_one]
      exact hcoc f f f h h
    exact mul_left_cancel h2
  let fam : PUnit.{1} → Scheme.{u} := fun _ => P
  let cov : ∀ i : PUnit.{1}, fam i ⟶ X := fun _ => π
  let isoFree {Y₁ Y₂ : Scheme.{u}} (f : Y₁ ⟶ Y₂) :
      (Scheme.Modules.pullback f).obj (FiniteLocallyFreeSheaf.free Y₂ rankOneIdx).obj ≅
        (FiniteLocallyFreeSheaf.free Y₁ rankOneIdx).obj :=
    SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom rankOneIdx
  let D_raw : Stacks.AlgebraicGeometry.modulePullbackPseudofunctor.DescentData cov :=
    { obj := fun _ => (FiniteLocallyFreeSheaf.free P rankOneIdx).obj
      hom := fun {Y} q {_ _} f₁ f₂ hf₁ hf₂ =>
        (isoFree f₁).hom ≫
          (FiniteLocallyFreeSheaf.freeMatrixHom
            (unitMat (c f₁ f₂ (hf₁.trans hf₂.symm)).val)).hom ≫
          (isoFree f₂).inv
      hom_self := fun {Y} q {_} g hg => by
        dsimp only [fam, cov] at g hg
        change (isoFree g).hom ≫
            (FiniteLocallyFreeSheaf.freeMatrixHom
              (unitMat (c g g (hg.trans hg.symm)).val)).hom ≫
            (isoFree g).inv =
          𝟙 ((Scheme.Modules.pullback g).obj
            (FiniteLocallyFreeSheaf.free P rankOneIdx).obj)
        rw [hcself g (hg.trans hg.symm)]
        simp only [Units.val_one, unitMat_one, FiniteLocallyFreeSheaf.freeMatrixHom_one]
        change (isoFree g).hom ≫ 𝟙 _ ≫ (isoFree g).inv = 𝟙 _
        rw [Category.id_comp, Iso.hom_inv_id]
      hom_comp := fun {Y} q {_ _ _} f₁ f₂ f₃ hf₁ hf₂ hf₃ => by
        dsimp only [fam, cov] at f₁ f₂ f₃ hf₁ hf₂ hf₃
        change ((isoFree f₁).hom ≫
            (FiniteLocallyFreeSheaf.freeMatrixHom
              (unitMat (c f₁ f₂ (hf₁.trans hf₂.symm)).val)).hom ≫
            (isoFree f₂).inv) ≫
          ((isoFree f₂).hom ≫
            (FiniteLocallyFreeSheaf.freeMatrixHom
              (unitMat (c f₂ f₃ (hf₂.trans hf₃.symm)).val)).hom ≫
            (isoFree f₃).inv) =
          (isoFree f₁).hom ≫
            (FiniteLocallyFreeSheaf.freeMatrixHom
              (unitMat (c f₁ f₃ (hf₁.trans hf₃.symm)).val)).hom ≫
            (isoFree f₃).inv
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
        rw [← Category.assoc (FiniteLocallyFreeSheaf.freeMatrixHom _).hom,
          show (FiniteLocallyFreeSheaf.freeMatrixHom
                (unitMat (c f₁ f₂ (hf₁.trans hf₂.symm)).val)).hom ≫
              (FiniteLocallyFreeSheaf.freeMatrixHom
                (unitMat (c f₂ f₃ (hf₂.trans hf₃.symm)).val)).hom =
              (FiniteLocallyFreeSheaf.freeMatrixHom
                (unitMat (c f₂ f₃ (hf₂.trans hf₃.symm)).val *
                  unitMat (c f₁ f₂ (hf₁.trans hf₂.symm)).val)).hom from
            congrArg (fun φ : FiniteLocallyFreeSheaf.free Y rankOneIdx ⟶
                FiniteLocallyFreeSheaf.free Y rankOneIdx => φ.hom)
              (FiniteLocallyFreeSheaf.freeMatrixHom_mul
                (unitMat (c f₂ f₃ (hf₂.trans hf₃.symm)).val)
                (unitMat (c f₁ f₂ (hf₁.trans hf₂.symm)).val)).symm,
          unitMat_mul, ← Units.val_mul, hcoc f₁ f₂ f₃ _ _]
      pullHom_hom := fun {Y' Y} g q q' hq {_ _} f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂ => by
        dsimp only [fam, cov] at f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂
        subst hgf₁ hgf₂ hq
        change (Scheme.Modules.pullbackComp g f₁).inv.app
              (FiniteLocallyFreeSheaf.free P rankOneIdx).obj ≫
            (Scheme.Modules.pullback g).map
              ((isoFree f₁).hom ≫
                (FiniteLocallyFreeSheaf.freeMatrixHom
                  (unitMat (c f₁ f₂ (hf₁.trans hf₂.symm)).val)).hom ≫
                (isoFree f₂).inv) ≫
            (Scheme.Modules.pullbackComp g f₂).hom.app
              (FiniteLocallyFreeSheaf.free P rankOneIdx).obj =
          (isoFree (g ≫ f₁)).hom ≫
            (FiniteLocallyFreeSheaf.freeMatrixHom
              (unitMat (c (g ≫ f₁) (g ≫ f₂)
                ((show (g ≫ f₁) ≫ π = g ≫ q by rw [Category.assoc, hf₁]).trans
                  (show (g ≫ f₂) ≫ π = g ≫ q by rw [Category.assoc, hf₂]).symm)).val)).hom ≫
            (isoFree (g ≫ f₂)).inv
        have hcomp1 : (Scheme.Modules.pullbackComp g f₁).inv.app
            (FiniteLocallyFreeSheaf.free P rankOneIdx).obj ≫
            (Scheme.Modules.pullback g).map (isoFree f₁).hom ≫
            (isoFree g).hom = (isoFree (g ≫ f₁)).hom := by
          exact (((Scheme.Modules.pullbackComp g f₁).app
            (FiniteLocallyFreeSheaf.free P rankOneIdx).obj).inv_comp_eq).mpr
            (Stacks.SheafOfModules.pullbackComp_hom_app_free_comp_pullbackObjFreeIso_hom
              f₁.toRingCatSheafHom g.toRingCatSheafHom rankOneIdx).symm
        have hcomp2 : (isoFree g).inv ≫
            (Scheme.Modules.pullback g).map (isoFree f₂).inv ≫
            (Scheme.Modules.pullbackComp g f₂).hom.app
              (FiniteLocallyFreeSheaf.free P rankOneIdx).obj =
            (isoFree (g ≫ f₂)).inv := by
          rw [← Category.id_comp (isoFree (g ≫ f₂)).inv, Iso.eq_comp_inv]
          have h := Stacks.SheafOfModules.pullbackComp_hom_app_free_comp_pullbackObjFreeIso_hom
            f₂.toRingCatSheafHom g.toRingCatSheafHom rankOneIdx
          change (Scheme.Modules.pullbackComp g f₂).hom.app
              (FiniteLocallyFreeSheaf.free P rankOneIdx).obj ≫
            (isoFree (g ≫ f₂)).hom =
            (Scheme.Modules.pullback g).map (isoFree f₂).hom ≫ (isoFree g).hom at h
          simp only [Category.assoc]
          rw [h, ← Functor.map_comp_assoc, Iso.inv_hom_id, (Scheme.Modules.pullback g).map_id,
            Category.id_comp, Iso.inv_hom_id]
        have hmat' : (Scheme.Modules.pullback g).map
            (FiniteLocallyFreeSheaf.freeMatrixHom
              (unitMat (c f₁ f₂ (hf₁.trans hf₂.symm)).val)).hom =
            (isoFree g).hom ≫
              (FiniteLocallyFreeSheaf.freeMatrixHom
                ((unitMat (c f₁ f₂ (hf₁.trans hf₂.symm)).val).map g.appTop)).hom ≫
              (isoFree g).inv := by
          rw [← Category.assoc, Iso.eq_comp_inv]
          exact FiniteLocallyFreeSheaf.pullback_map_freeMatrixHom_comp_pullbackObjFreeIso_hom g
            (unitMat (c f₁ f₂ (hf₁.trans hf₂.symm)).val)
        have hpullMat : (unitMat (c f₁ f₂ (hf₁.trans hf₂.symm)).val).map g.appTop =
            unitMat (c (g ≫ f₁) (g ≫ f₂)
              ((show (g ≫ f₁) ≫ π = g ≫ q by rw [Category.assoc, hf₁]).trans
                (show (g ≫ f₂) ≫ π = g ≫ q by rw [Category.assoc, hf₂]).symm)).val := by
          ext i j
          exact (cpull g f₁ f₂ (hf₁.trans hf₂.symm)).symm
        simp only [Functor.map_comp, hmat', Category.assoc]
        rw [← Category.assoc ((Scheme.Modules.pullback g).map _),
          ← Category.assoc ((Scheme.Modules.pullbackComp g f₁).inv.app _),
          hcomp1, hpullMat]
        simp only [hcomp2] }
  have hFreeQC : ((FiniteLocallyFreeSheaf.free P rankOneIdx).obj).IsQuasicoherent :=
    inferInstance
  let D : Stacks.AlgebraicGeometry.QuasicoherentDescentData cov := ⟨D_raw, fun _ => hFreeQC⟩
  have hfpqc : Presieve.ofArrows fam cov ∈ Scheme.fpqcPrecoverage.{u} X :=
    Stacks.AlgebraicGeometry.ofArrows_unit_mem_fpqcPrecoverage π
  have heff : D.IsEffective :=
    Stacks.AlgebraicGeometry.QuasicoherentDescentData.isEffective_fpqcPrecoverage
      ⟨PUnit.{1}, fam, cov⟩ hfpqc D
  obtain ⟨M, φ, hφ⟩ := (Stacks.AlgebraicGeometry.QuasicoherentDescentData.isEffective_iff_exists_iso
    D).mp heff
  have _ : M.obj.IsQuasicoherent := M.property
  let triv : (Scheme.Modules.pullback π).obj M.obj ≅
      (FiniteLocallyFreeSheaf.free P rankOneIdx).obj := φ PUnit.unit
  have hflf_sf : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} M.obj := by
    let 𝒰 : X.Cover.{0} Scheme.fpqcPrecoverage :=
      { I₀ := PUnit.{1}, X := fam, f := cov, mem₀ := hfpqc }
    refine Stacks.AlgebraicGeometry.isFiniteLocallyFree_of_pullback_fpqcCover M.obj 𝒰 fun _ => ?_
    refine Stacks.AlgebraicGeometry.SheafOfModules.isFiniteLocallyFree_of_forall_exists_iso_free_over _
      fun _ => ⟨⊤, trivial, rankOneIdx, inferInstance, ⟨?_⟩⟩
    exact _root_.SheafOfModules.mapFreeIso
        (_root_.SheafOfModules.overFunctor P.ringCatSheaf ⊤) rankOneIdx (Iso.refl _) ≪≫
      (_root_.SheafOfModules.overFunctor P.ringCatSheaf ⊤).mapIso triv.symm
  have hflf : Scheme.Modules.isFiniteLocallyFree X M.obj :=
    ⟨inferInstance,
      (Stacks.AlgebraicGeometry.SheafOfModules.isFiniteLocallyFree_iff_isFlat_and_isFinitePresentation
        M.obj).mp hflf_sf |>.2⟩
  let L : FiniteLocallyFreeSheaf X := ⟨M.obj, hflf⟩
  have hrank : ∀ x : X, L.rank x = 1 := by
    intro x
    obtain ⟨y, hy⟩ := π.surjective x
    have h1 : ((FiniteLocallyFreeSheaf.pullback π).obj L).rank y =
        L.rank (π.base y) :=
      congrFun (congrArg DFunLike.coe (FiniteLocallyFreeSheaf.rank_pullback π L)) y
    have h2 : ((FiniteLocallyFreeSheaf.pullback π).obj L).rank y =
        (FiniteLocallyFreeSheaf.free P rankOneIdx).rank y :=
      congrFun (congrArg DFunLike.coe (FiniteLocallyFreeSheaf.rank_eq_of_iso
        (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj π L) ≪≫ triv))) y
    rw [← hy, ← h1, h2, FiniteLocallyFreeSheaf.rank_free_apply]
    simp [rankOneIdx]
  refine ⟨L, triv, hrank, ?_⟩
  intro Y q f₁ f₂ hf₁ hf₂
  have htrans := @hφ Y q PUnit.unit PUnit.unit f₁ f₂ hf₁ hf₂
  let trivF : (Scheme.Modules.pullback π).obj L.obj ≅
      (FiniteLocallyFreeSheaf.free P rankOneIdx).obj := triv
  let c₁ : (Scheme.Modules.pullback q).obj L.obj ⟶
      (FiniteLocallyFreeSheaf.free Y rankOneIdx).obj :=
    (Scheme.Modules.pullbackCongr hf₁).inv.app L.obj ≫
    (Scheme.Modules.pullbackComp f₁ π).inv.app L.obj ≫
    (Scheme.Modules.pullback f₁).map trivF.hom ≫
    (isoFree f₁).hom
  let c₂ : (Scheme.Modules.pullback q).obj L.obj ⟶
      (FiniteLocallyFreeSheaf.free Y rankOneIdx).obj :=
    (Scheme.Modules.pullbackCongr hf₂).inv.app L.obj ≫
    (Scheme.Modules.pullbackComp f₂ π).inv.app L.obj ≫
    (Scheme.Modules.pullback f₂).map trivF.hom ≫
    (isoFree f₂).hom
  have hcanon : ((Stacks.AlgebraicGeometry.canonicalDescentFunctor cov).obj M).obj.hom
        (i₁ := PUnit.unit) (i₂ := PUnit.unit) q f₁ f₂ hf₁ hf₂ =
      (Scheme.Modules.pullbackComp f₁ π).hom.app L.obj ≫
      (Scheme.Modules.pullbackCongr hf₁).hom.app L.obj ≫
      (Scheme.Modules.pullbackCongr hf₂).inv.app L.obj ≫
      (Scheme.Modules.pullbackComp f₂ π).inv.app L.obj := by
    have hmap : ∀ {f : Y ⟶ P} (hf : f ≫ π = q),
        (Cat.Hom.toNatIso (Stacks.AlgebraicGeometry.modulePullbackPseudofunctor.mapComp'
            π.op.toLoc f.op.toLoc q.op.toLoc (by rw [← hf]; rfl))).app L.obj =
          (Scheme.Modules.pullbackCongr hf).symm.app L.obj ≪≫
            (Scheme.Modules.pullbackComp f π).symm.app L.obj := by
      intro f hf
      subst hf
      apply Iso.ext
      change ((Scheme.Modules.pullbackComp f π).symm.app L.obj).hom =
        ((Scheme.Modules.pullbackCongr rfl).symm.app L.obj ≪≫
          (Scheme.Modules.pullbackComp f π).symm.app L.obj).hom
      simp [Scheme.Modules.pullbackCongr]
    change ((Cat.Hom.toNatIso (Stacks.AlgebraicGeometry.modulePullbackPseudofunctor.mapComp'
        π.op.toLoc f₁.op.toLoc q.op.toLoc (by rw [← hf₁]; rfl))).app L.obj).inv ≫
      ((Cat.Hom.toNatIso (Stacks.AlgebraicGeometry.modulePullbackPseudofunctor.mapComp'
        π.op.toLoc f₂.op.toLoc q.op.toLoc (by rw [← hf₂]; rfl))).app L.obj).hom = _
    rw [hmap hf₁, hmap hf₂]
    dsimp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.app_hom, Iso.app_inv]
    exact Category.assoc _ _ _
  have hc_rel : c₁ ≫ (FiniteLocallyFreeSheaf.freeMatrixHom
        (unitMat (c f₁ f₂ (hf₁.trans hf₂.symm)).val)).hom = c₂ := by
    have hD : (isoFree f₁).hom ≫
        (FiniteLocallyFreeSheaf.freeMatrixHom
          (unitMat (c f₁ f₂ (hf₁.trans hf₂.symm)).val)).hom =
        (Scheme.Modules.pullback f₁).map trivF.inv ≫
          ((Stacks.AlgebraicGeometry.canonicalDescentFunctor cov).obj M).obj.hom
            (i₁ := PUnit.unit) (i₂ := PUnit.unit) q f₁ f₂ hf₁ hf₂ ≫
          (Scheme.Modules.pullback f₂).map trivF.hom ≫
          (isoFree f₂).hom := by
      have h1 : ((isoFree f₁).hom ≫
            (FiniteLocallyFreeSheaf.freeMatrixHom
              (unitMat (c f₁ f₂ (hf₁.trans hf₂.symm)).val)).hom ≫
            (isoFree f₂).inv) ≫ (isoFree f₂).hom =
          ((Scheme.Modules.pullback f₁).map trivF.inv ≫
            ((Stacks.AlgebraicGeometry.canonicalDescentFunctor cov).obj M).obj.hom
              (i₁ := PUnit.unit) (i₂ := PUnit.unit) q f₁ f₂ hf₁ hf₂ ≫
            (Scheme.Modules.pullback f₂).map trivF.hom) ≫ (isoFree f₂).hom :=
        congrArg (· ≫ (isoFree f₂).hom) htrans
      rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
        Category.assoc] at h1
      exact h1.trans (congrArg ((Scheme.Modules.pullback f₁).map trivF.inv ≫ ·)
        (Category.assoc _ _ _))
    dsimp only [c₁, c₂]
    rw [Category.assoc, Category.assoc, Category.assoc, hD, hcanon]
    have h1 : (Scheme.Modules.pullback f₁).map trivF.hom ≫
        (Scheme.Modules.pullback f₁).map trivF.inv = 𝟙 _ := by
      rw [← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
    rw [← Category.assoc ((Scheme.Modules.pullback f₁).map trivF.hom), h1, Category.id_comp]
    have hcancel : ∀ {C : Type _} [Category C] {W X Y Z₁ Z₂ U : C}
        (a : W ⟶ X) (b : X ⟶ Y) (b' : Y ⟶ X) (a' : X ⟶ W)
        (r₁ : W ⟶ Z₁) (r₂ : Z₁ ⟶ Z₂) (t : Z₂ ⟶ U),
        b ≫ b' = 𝟙 X → a ≫ a' = 𝟙 W →
        a ≫ b ≫ (b' ≫ a' ≫ r₁ ≫ r₂) ≫ t = r₁ ≫ r₂ ≫ t := by
      intro C _ W X Y Z₁ Z₂ U a b b' a' r₁ r₂ t hb ha
      simp only [Category.assoc]
      rw [← Category.assoc b, hb, Category.id_comp, ← Category.assoc a, ha, Category.id_comp]
    exact hcancel _ _ _ _ _ _ _
      ((Scheme.Modules.pullbackComp f₁ π).inv_hom_id_app L.obj)
      ((Scheme.Modules.pullbackCongr hf₁).inv_hom_id_app L.obj)
  exact hc_rel

end HodgeAtoms.Stack
