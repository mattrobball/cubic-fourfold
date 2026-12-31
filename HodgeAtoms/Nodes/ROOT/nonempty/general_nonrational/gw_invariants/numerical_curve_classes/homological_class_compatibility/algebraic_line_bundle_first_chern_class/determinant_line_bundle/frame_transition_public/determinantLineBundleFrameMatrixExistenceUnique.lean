module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.ExteriorPower
import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import TauCeti.Algebra.Category.ModuleCat.Presheaf.ExteriorPower.Basic
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
import TauCeti.LinearAlgebra.ExteriorPower.Basis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.determinant_line_bundle.frame_transition_private.helpers_0

public section

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace
open CategoryTheory.Limits

namespace HodgeAtoms


@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.determinant_line_bundle.frame_transition.frame_matrix_existence_unique"]
theorem determinantLineBundleFrameMatrixExistenceUnique (Y : Scheme.{u}) (r : ℕ)
    (E : Y.Modules) (ι : Type u) (U : ι → Y.Opens)
    (e : ∀ i, SheafOfModules.free (R := Y.ringCatSheaf.over (U i))
      (ULift.{u} (Fin r)) ≅ E.over (U i)) :
    let (V : Y.Opens) : CommRing (↑(Y.ringCatSheaf.obj.obj (.op V))) :=
      (Y.sheaf.obj.obj (.op V)).commRing
    let E' : PresheafOfModulesOfCommRing.{u} Y.presheaf :=
      (Scheme.Modules.toPresheafOfModules Y).obj E
    let frameVector (i : ι) (V : Y.Opens) (f : V ⟶ U i) (k : Fin r) :
        E'.obj (.op V) :=
      (e i).hom.val.app (.op (Over.mk f))
        ((SheafOfModules.ιFree (R := Y.ringCatSheaf.over (U i)) (ULift.up k)).val.app
          (.op (Over.mk f))
          (1 : (Y.ringCatSheaf.over (U i)).obj.obj (.op (Over.mk f))))
    let frameRelation (i j : ι) (V : Y.Opens) (fi : V ⟶ U i) (fj : V ⟶ U j)
        (G : Matrix (Fin r) (Fin r) (Y.presheaf.obj (.op V))) : Prop :=
      ∀ k, frameVector i V fi k = ∑ l, G l k • frameVector j V fj l
    ∀ i j (V : Y.Opens) (fi : V ⟶ U i) (fj : V ⟶ U j),
      ∃ G0 : Matrix (Fin r) (Fin r) (Y.presheaf.obj (.op V)),
        (frameRelation i j V fi fj G0 ∧ IsUnit G0) ∧
        ∀ G : Matrix (Fin r) (Fin r) (Y.presheaf.obj (.op V)),
          frameRelation i j V fi fj G → G = G0 := by
  classical
  intro Vring E' frameVector frameRelation i j V fi fj
  have frameData (a : ι) (f : V ⟶ U a) :
      {b : Module.Basis (Fin r) (Y.presheaf.obj (.op V)) (E'.obj (.op V)) //
        ∀ k, b k = frameVector a V f k} := by
    let h := determinantLineBundleFrameVectorsFormBasis Y r E (U a) V f (e a)
    exact ⟨Classical.choose h, Classical.choose_spec h⟩
  obtain ⟨bi, hbi⟩ := frameData i fi
  obtain ⟨bj, hbj⟩ := frameData j fj
  let G0 : Matrix (Fin r) (Fin r) (Y.presheaf.obj (.op V)) :=
    fun l k => bj.repr (bi k) l
  let H : Matrix (Fin r) (Fin r) (Y.presheaf.obj (.op V)) :=
    fun k l => bi.repr (bj l) k
  have hrelation : frameRelation i j V fi fj G0 := by
    intro k
    calc
      frameVector i V fi k = bi k := (hbi k).symm
      _ = ∑ l, G0 l k • bj l := (bj.sum_repr (bi k)).symm
      _ = ∑ l, G0 l k • frameVector j V fj l := by simp [← hbj]
  have hleft : H * G0 = 1 := by
    ext m n
    have hcoords := congrArg (fun x => bi.repr x m) (bj.sum_repr (bi n))
    have hcoords' :
        (∑ l, G0 l n * H m l) = if m = n then 1 else 0 := by
      change bi.repr (∑ l, G0 l n • bj l) m = bi.repr (bi n) m at hcoords
      calc
        (∑ l, G0 l n * H m l) = (bi.repr (∑ l, G0 l n • bj l)) m := by
          rw [map_sum]
          simp [H, smul_eq_mul]
        _ = (bi.repr (bi n)) m := hcoords
        _ = if m = n then 1 else 0 := by simp [Finsupp.single_apply, eq_comm]
    simpa [Matrix.mul_apply, Matrix.one_apply, mul_comm] using hcoords'
  have hGunit : IsUnit G0 := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact Matrix.isUnit_det_of_left_inverse hleft
  refine ⟨G0, ⟨hrelation, hGunit⟩, ?_⟩
  intro G hG
  apply Matrix.ext
  intro l k
  have hsum :
      (∑ q, G q k • bj q) = (∑ q, G0 q k • bj q) := by
    calc
      (∑ q, G q k • bj q) = ∑ q, G q k • frameVector j V fj q := by
        simp [← hbj]
      _ = frameVector i V fi k := (hG k).symm
      _ = ∑ q, G0 q k • frameVector j V fj q := hrelation k
      _ = ∑ q, G0 q k • bj q := by simp [← hbj]
  have hcoord := congrArg (fun x => bj.repr x l) hsum
  simpa [G0, smul_eq_mul, Finsupp.single_apply] using hcoord


@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.determinant_line_bundle.frame_transition.frame_matrix_cocycle"]
theorem determinantLineBundleFrameMatrixCocycle (Y : Scheme.{u}) (r : ℕ)
    (E : Y.Modules) (ι : Type u) (U : ι → Y.Opens)
    (e : ∀ i, SheafOfModules.free (R := Y.ringCatSheaf.over (U i))
      (ULift.{u} (Fin r)) ≅ E.over (U i)) :
    let (V : Y.Opens) : CommRing (↑(Y.ringCatSheaf.obj.obj (.op V))) :=
      (Y.sheaf.obj.obj (.op V)).commRing
    let E' : PresheafOfModulesOfCommRing.{u} Y.presheaf :=
      (Scheme.Modules.toPresheafOfModules Y).obj E
    let frameVector (i : ι) (V : Y.Opens) (f : V ⟶ U i) (k : Fin r) :
        E'.obj (.op V) :=
      (e i).hom.val.app (.op (Over.mk f))
        ((SheafOfModules.ιFree (R := Y.ringCatSheaf.over (U i)) (ULift.up k)).val.app
          (.op (Over.mk f))
          (1 : (Y.ringCatSheaf.over (U i)).obj.obj (.op (Over.mk f))))
    let frameRelation (i j : ι) (V : Y.Opens) (fi : V ⟶ U i) (fj : V ⟶ U j)
        (G : Matrix (Fin r) (Fin r) (Y.presheaf.obj (.op V))) : Prop :=
      ∀ k, frameVector i V fi k = ∑ l, G l k • frameVector j V fj l
    ∀ i j k (V : Y.Opens) (fi : V ⟶ U i) (fj : V ⟶ U j) (fk : V ⟶ U k)
      (Gij Gjk Gik : Matrix (Fin r) (Fin r) (Y.presheaf.obj (.op V))),
      frameRelation i j V fi fj Gij → frameRelation j k V fj fk Gjk →
      frameRelation i k V fi fk Gik →
        Gik = Gjk * Gij ∧ Gik.det = Gjk.det * Gij.det := by
  classical
  intro Vring E' frameVector frameRelation i j k V fi fj fk Gij Gjk Gik hij hjk hik
  have hcomp : frameRelation i k V fi fk (Gjk * Gij) := by
    intro a
    calc
      frameVector i V fi a = ∑ l, Gij l a • frameVector j V fj l := hij a
      _ = ∑ l, Gij l a • (∑ b, Gjk b l • frameVector k V fk b) := by
        apply Finset.sum_congr rfl
        intro l hl
        exact congrArg (fun x => Gij l a • x) (hjk l)
      _ = ∑ l, ∑ b, Gij l a • (Gjk b l • frameVector k V fk b) := by
        simp only [Finset.smul_sum]
      _ = ∑ b, ∑ l, Gij l a • (Gjk b l • frameVector k V fk b) := by
        rw [Finset.sum_comm]
      _ = ∑ b, ∑ l, (Gjk b l * Gij l a) • frameVector k V fk b := by
        apply Finset.sum_congr rfl
        intro b hb
        apply Finset.sum_congr rfl
        intro l hl
        rw [smul_smul, mul_comm]
      _ = ∑ b, (Gjk * Gij) b a • frameVector k V fk b := by
        apply Finset.sum_congr rfl
        intro b hb
        rw [Matrix.mul_apply, Finset.sum_smul]
  obtain ⟨G0, ⟨_, _⟩, hunique⟩ :=
    determinantLineBundleFrameMatrixExistenceUnique Y r E ι U e i k V fi fk
  have hmatrix : Gik = Gjk * Gij := by
    exact (hunique Gik hik).trans (hunique (Gjk * Gij) hcomp).symm
  exact ⟨hmatrix, by rw [hmatrix, Matrix.det_mul]⟩

@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.determinant_line_bundle.frame_transition.frame_identity_transition"]
theorem determinantLineBundleFrameIdentityTransition (Y : Scheme.{u}) (r : ℕ)
    (E : Y.Modules) (ι : Type u) (U : ι → Y.Opens)
    (e : ∀ i, SheafOfModules.free (R := Y.ringCatSheaf.over (U i))
      (ULift.{u} (Fin r)) ≅ E.over (U i)) :
    let (V : Y.Opens) : CommRing (↑(Y.ringCatSheaf.obj.obj (.op V))) :=
      (Y.sheaf.obj.obj (.op V)).commRing
    let E' : PresheafOfModulesOfCommRing.{u} Y.presheaf :=
      (Scheme.Modules.toPresheafOfModules Y).obj E
    let frameVector (i : ι) (V : Y.Opens) (f : V ⟶ U i) (k : Fin r) :
        E'.obj (.op V) :=
      (e i).hom.val.app (.op (Over.mk f))
        ((SheafOfModules.ιFree (R := Y.ringCatSheaf.over (U i)) (ULift.up k)).val.app
          (.op (Over.mk f))
          (1 : (Y.ringCatSheaf.over (U i)).obj.obj (.op (Over.mk f))))
    let frameRelation (i j : ι) (V : Y.Opens) (fi : V ⟶ U i) (fj : V ⟶ U j)
        (G : Matrix (Fin r) (Fin r) (Y.presheaf.obj (.op V))) : Prop :=
      ∀ k, frameVector i V fi k = ∑ l, G l k • frameVector j V fj l
    ∀ i (V : Y.Opens) (fi : V ⟶ U i)
      (G : Matrix (Fin r) (Fin r) (Y.presheaf.obj (.op V))),
      frameRelation i i V fi fi G → G = 1 := by
  classical
  intro Vring E' frameVector frameRelation i V fi G hG
  have hone : frameRelation i i V fi fi
      (1 : Matrix (Fin r) (Fin r) (Y.presheaf.obj (.op V))) := by
    intro k
    simp [Matrix.one_apply]
  obtain ⟨_, _, hunique⟩ :=
    determinantLineBundleFrameMatrixExistenceUnique Y r E ι U e i i V fi fi
  exact (hunique G hG).trans (hunique 1 hone).symm

@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.determinant_line_bundle.frame_transition.frame_restriction_compatibility"]
theorem determinantLineBundleFrameRestrictionCompatibility (Y : Scheme.{u}) (r : ℕ)
    (E : Y.Modules) (ι : Type u) (U : ι → Y.Opens)
    (e : ∀ i, SheafOfModules.free (R := Y.ringCatSheaf.over (U i))
      (ULift.{u} (Fin r)) ≅ E.over (U i)) :
    let (V : Y.Opens) : CommRing (↑(Y.ringCatSheaf.obj.obj (.op V))) :=
      (Y.sheaf.obj.obj (.op V)).commRing
    let E' : PresheafOfModulesOfCommRing.{u} Y.presheaf :=
      (Scheme.Modules.toPresheafOfModules Y).obj E
    let frameVector (i : ι) (V : Y.Opens) (f : V ⟶ U i) (k : Fin r) :
        E'.obj (.op V) :=
      (e i).hom.val.app (.op (Over.mk f))
        ((SheafOfModules.ιFree (R := Y.ringCatSheaf.over (U i)) (ULift.up k)).val.app
          (.op (Over.mk f))
          (1 : (Y.ringCatSheaf.over (U i)).obj.obj (.op (Over.mk f))))
    let frameRelation (i j : ι) (V : Y.Opens) (fi : V ⟶ U i) (fj : V ⟶ U j)
        (G : Matrix (Fin r) (Fin r) (Y.presheaf.obj (.op V))) : Prop :=
      ∀ k, frameVector i V fi k = ∑ l, G l k • frameVector j V fj l
    ∀ i j (V W : Y.Opens) (g : W ⟶ V) (fi : V ⟶ U i) (fj : V ⟶ U j)
      (GV : Matrix (Fin r) (Fin r) (Y.presheaf.obj (.op V)))
      (GW : Matrix (Fin r) (Fin r) (Y.presheaf.obj (.op W))),
      frameRelation i j V fi fj GV →
      frameRelation i j W (g ≫ fi) (g ≫ fj) GW →
        ∀ a b, GW a b = (Y.presheaf.map g.op).hom (GV a b) := by
  classical
  intro Vring E' frameVector frameRelation i j V W g fi fj GV GW hV hW a b
  let ρ := (Y.presheaf.map g.op).hom
  let m : E'.obj (.op V) →ₛₗ[ρ] E'.obj (.op W) := {
    toFun := fun x => (E'.map g.op).hom x
    map_add' := fun x y => map_add (E'.map g.op).hom x y
    map_smul' := fun c x => PresheafOfModules.map_smul E' g.op c x }
  have hframe (c : ι) (fc : V ⟶ U c) (k : Fin r) :
      m (frameVector c V fc k) = frameVector c W (g ≫ fc) k := by
    let α : Over.mk (g ≫ fc) ⟶ Over.mk fc := Over.homMk g
    have h := PresheafOfModules.naturality_apply
      (SheafOfModules.ιFree (R := Y.ringCatSheaf.over (U c)) (ULift.up k) ≫
        (e c).hom).val α.op
      (1 : (Y.ringCatSheaf.over (U c)).obj.obj (.op (Over.mk fc)))
    have h1 : (SheafOfModules.unit (Y.ringCatSheaf.over (U c))).val.map
        α.op (1 : (Y.ringCatSheaf.over (U c)).obj.obj
          (.op (Over.mk fc))) =
        (1 : (Y.ringCatSheaf.over (U c)).obj.obj (.op (Over.mk (g ≫ fc)))) :=
      PresheafOfModules.unit_map_one _ _
    rw [h1] at h
    change (E'.map g.op).hom (frameVector c V fc k) = _
    exact h.symm
  have hW' : frameRelation i j W (g ≫ fi) (g ≫ fj) (GV.map ρ) := by
    intro k
    dsimp [frameRelation] at hV ⊢
    calc
      frameVector i W (g ≫ fi) k = m (frameVector i V fi k) := (hframe i fi k).symm
      _ = m (∑ l, GV l k • frameVector j V fj l) := by rw [hV k]
      _ = ∑ l, m (GV l k • frameVector j V fj l) := by rw [map_sum]
      _ = ∑ l, ρ (GV l k) • m (frameVector j V fj l) := by
        apply Finset.sum_congr rfl
        intro l hl
        exact map_smulₛₗ m (GV l k) (frameVector j V fj l)
      _ = ∑ l, ρ (GV l k) • frameVector j W (g ≫ fj) l := by
        apply Finset.sum_congr rfl
        intro l hl
        exact congrArg (fun x => ρ (GV l k) • x) (hframe j fj l)
  obtain ⟨_, _, hunique⟩ :=
    determinantLineBundleFrameMatrixExistenceUnique Y r E ι U e i j W
      (g ≫ fi) (g ≫ fj)
  have hmatrix := hunique GW hW
  have hmatrix' := hunique (GV.map ρ) hW'
  have := hmatrix.trans hmatrix'.symm
  exact congrFun (congrFun this a) b


end HodgeAtoms
