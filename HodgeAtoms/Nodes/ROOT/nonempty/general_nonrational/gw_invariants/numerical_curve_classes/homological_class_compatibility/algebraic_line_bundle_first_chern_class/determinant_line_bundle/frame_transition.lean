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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.determinant_line_bundle.frame_transition_public.determinantLineBundleFrameMatrixExistenceUnique

public section

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace
open CategoryTheory.Limits

namespace HodgeAtoms



@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.determinant_line_bundle.frame_transition.frame_wedge_transition"]
theorem determinantLineBundleFrameWedgeTransition (Y : Scheme.{u}) (r : ℕ)
    (E : Y.Modules) (ι : Type u) (U : ι → Y.Opens)
    (e : ∀ i, SheafOfModules.free (R := Y.ringCatSheaf.over (U i))
      (ULift.{u} (Fin r)) ≅ E.over (U i)) :
    let P := (Scheme.Modules.toPresheafOfModules Y ⋙ PresheafOfModulesOfCommRing.exteriorPower (R := Y.presheaf) r :
        Y.Modules ⥤ Y.PresheafOfModules).obj E
    let D : Y.Modules := (PresheafOfModules.sheafification (R := Y.ringCatSheaf)
      (𝟙 Y.ringCatSheaf.obj)).obj P
    let D' : PresheafOfModulesOfCommRing.{u} Y.presheaf :=
      (Scheme.Modules.toPresheafOfModules Y).obj D
    let η := (PresheafOfModules.sheafificationAdjunction
      (R := Y.ringCatSheaf) (𝟙 Y.ringCatSheaf.obj)).unit.app P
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
    ∀ i j (V : Y.Opens) (fi : V ⟶ U i) (fj : V ⟶ U j)
      (G : Matrix (Fin r) (Fin r) (Y.presheaf.obj (.op V))),
      frameRelation i j V fi fj G →
        (show D'.obj (.op V) from η.app (.op V)
          (exteriorPower.ιMulti (Y.presheaf.obj (.op V)) r
            (fun k => frameVector i V fi k))) =
        G.det • (show D'.obj (.op V) from η.app (.op V)
          (exteriorPower.ιMulti (Y.presheaf.obj (.op V)) r
            (fun k => frameVector j V fj k))) := by
  classical
  intro P D D' η Vring E' frameVector frameRelation i j V fi fj G hG
  obtain ⟨b, hb⟩ := determinantLineBundleFrameVectorsFormBasis Y r E (U j) V fj (e j)
  have hb' (k : Fin r) : b k = frameVector j V fj k := by
    exact hb k
  have hcoord (k l : Fin r) : b.repr (frameVector i V fi k) l = G l k := by
    calc
      b.repr (frameVector i V fi k) l = b.repr (∑ q, G q k • b q) l := by
        rw [hG k]
        have hsum : (∑ q, G q k • frameVector j V fj q) =
            ∑ q, G q k • b q := by
          apply Finset.sum_congr rfl
          intro q hq
          rw [← hb' q]
        exact congrArg (fun x => b.repr x l) hsum
      _ = G l k := by
        rw [map_sum]
        simp [smul_eq_mul, Finsupp.single_apply]
  have hmatrix : b.toMatrix (fun k => frameVector i V fi k) = G := by
    ext l k
    exact hcoord k l
  have hdet : b.det (fun k => frameVector i V fi k) = G.det := by
    rw [Module.Basis.det_apply, hmatrix]
  have hb_fun : (fun k => frameVector j V fj k) = ⇑b := funext fun k => (hb' k).symm
  have hmodule := Module.Basis.exteriorPower_ιMulti_eq_det_smul b
    (fun k => frameVector i V fi k)
  rw [hdet, ← hb_fun] at hmodule
  have hsheaf := congrArg (η.app (.op V)) hmodule
  exact hsheaf.trans ((η.app (.op V)).hom.map_smul G.det _)




@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.determinant_line_bundle.frame_transition"]
theorem determinantLineBundleFrameTransition (Y : Scheme.{u}) (r : ℕ)
    (E : Y.Modules) (ι : Type u) (U : ι → Y.Opens)
    (_hU : ⨆ i, U i = ⊤)
    (e : ∀ i, SheafOfModules.free (R := Y.ringCatSheaf.over (U i))
      (ULift.{u} (Fin r)) ≅ E.over (U i)) :
    let P := (Scheme.Modules.toPresheafOfModules Y ⋙ PresheafOfModulesOfCommRing.exteriorPower (R := Y.presheaf) r :
        Y.Modules ⥤ Y.PresheafOfModules).obj E
    let D : Y.Modules := (PresheafOfModules.sheafification (R := Y.ringCatSheaf)
      (𝟙 Y.ringCatSheaf.obj)).obj P
    let D' : PresheafOfModulesOfCommRing.{u} Y.presheaf :=
      (Scheme.Modules.toPresheafOfModules Y).obj D
    let η := (PresheafOfModules.sheafificationAdjunction
      (R := Y.ringCatSheaf) (𝟙 Y.ringCatSheaf.obj)).unit.app P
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
    (∀ i j (V : Y.Opens) (fi : V ⟶ U i) (fj : V ⟶ U j),
      ∃! G : Matrix (Fin r) (Fin r) (Y.presheaf.obj (.op V)),
        frameRelation i j V fi fj G ∧ IsUnit G) ∧
    (∀ i j (V : Y.Opens) (fi : V ⟶ U i) (fj : V ⟶ U j)
      (G : Matrix (Fin r) (Fin r) (Y.presheaf.obj (.op V))),
      frameRelation i j V fi fj G → IsUnit G.det) ∧
    (∀ i j (V : Y.Opens) (fi : V ⟶ U i) (fj : V ⟶ U j)
      (G : Matrix (Fin r) (Fin r) (Y.presheaf.obj (.op V))),
      frameRelation i j V fi fj G →
        (show D'.obj (.op V) from η.app (.op V)
          (exteriorPower.ιMulti (Y.presheaf.obj (.op V)) r
            (fun k => frameVector i V fi k))) =
        G.det • (show D'.obj (.op V) from η.app (.op V)
          (exteriorPower.ιMulti (Y.presheaf.obj (.op V)) r
            (fun k => frameVector j V fj k)))) ∧
    (∀ i j k (V : Y.Opens) (fi : V ⟶ U i) (fj : V ⟶ U j) (fk : V ⟶ U k)
      (Gij Gjk Gik : Matrix (Fin r) (Fin r) (Y.presheaf.obj (.op V))),
      frameRelation i j V fi fj Gij → frameRelation j k V fj fk Gjk →
      frameRelation i k V fi fk Gik →
        Gik = Gjk * Gij ∧ Gik.det = Gjk.det * Gij.det) ∧
    (∀ i (V : Y.Opens) (fi : V ⟶ U i)
      (G : Matrix (Fin r) (Fin r) (Y.presheaf.obj (.op V))),
      frameRelation i i V fi fi G → G = 1) ∧
    (∀ i j (V W : Y.Opens) (g : W ⟶ V) (fi : V ⟶ U i) (fj : V ⟶ U j)
      (GV : Matrix (Fin r) (Fin r) (Y.presheaf.obj (.op V)))
      (GW : Matrix (Fin r) (Fin r) (Y.presheaf.obj (.op W))),
      frameRelation i j V fi fj GV →
      frameRelation i j W (g ≫ fi) (g ≫ fj) GW →
        ∀ a b, GW a b = (Y.presheaf.map g.op).hom (GV a b)) ∧
    (∀ (θ : ∀ i, SheafOfModules.unit (Y.ringCatSheaf.over (U i)) ≅ D.over (U i)),
      (∀ i (W : Over (U i)),
        (θ i).hom.val.app (.op W) (1 : Y.ringCatSheaf.obj.obj (.op W.left)) =
          η.app (.op W.left)
            (exteriorPower.ιMulti (Y.presheaf.obj (.op W.left)) r
              (fun k => frameVector i W.left W.hom k))) →
      ∀ i j (V : Y.Opens) (fi : V ⟶ U i) (fj : V ⟶ U j)
        (G : Matrix (Fin r) (Fin r) (Y.presheaf.obj (.op V))),
      frameRelation i j V fi fj G →
      ∃ m : SheafOfModules.unit (Y.ringCatSheaf.over V) ⟶
          SheafOfModules.unit (Y.ringCatSheaf.over V),
        (∀ (W : Over V) (a : Y.ringCatSheaf.obj.obj (.op W.left)),
          m.val.app (.op W) a = (show Y.ringCatSheaf.obj.obj (.op W.left) from
            (Y.presheaf.map W.hom.op).hom G.det) * a) ∧
        (SheafOfModules.overMapUnitIso (R := Y.ringCatSheaf) fi).inv ≫
            (SheafOfModules.overMap Y.ringCatSheaf fi).map (θ i).hom ≫
            (SheafOfModules.overFunctorMap Y.ringCatSheaf fi).hom.app D =
          m ≫ (SheafOfModules.overMapUnitIso (R := Y.ringCatSheaf) fj).inv ≫
            (SheafOfModules.overMap Y.ringCatSheaf fj).map (θ j).hom ≫
            (SheafOfModules.overFunctorMap Y.ringCatSheaf fj).hom.app D) := by
  classical
  intro P D D' η inst
  let (V : Y.Opens) : CommRing (↑(Y.ringCatSheaf.obj.obj (.op V))) := inst V
  intro E' frameVector frameRelation
  have hex : ∀ i j (V : Y.Opens) (fi : V ⟶ U i) (fj : V ⟶ U j),
      ∃ G0 : Matrix (Fin r) (Fin r) (Y.presheaf.obj (.op V)),
        (frameRelation i j V fi fj G0 ∧ IsUnit G0) ∧
        ∀ G : Matrix (Fin r) (Fin r) (Y.presheaf.obj (.op V)),
          frameRelation i j V fi fj G → G = G0 := by
    exact determinantLineBundleFrameMatrixExistenceUnique Y r E ι U e
  have hmat : ∀ i j (V : Y.Opens) (fi : V ⟶ U i) (fj : V ⟶ U j),
      ∃! G : Matrix (Fin r) (Fin r) (Y.presheaf.obj (.op V)),
        frameRelation i j V fi fj G ∧ IsUnit G := by
    intro i j V fi fj
    obtain ⟨G0, hG0, hEq⟩ := hex i j V fi fj
    exact ⟨G0, hG0, fun G hG => hEq G hG.1⟩
  -- Determinant-unit needs no separate mint: the witness from existence is
  -- invertible, and Mathlib turns that into a unit determinant.
  have hunit : ∀ i j (V : Y.Opens) (fi : V ⟶ U i) (fj : V ⟶ U j)
      (G : Matrix (Fin r) (Fin r) (Y.presheaf.obj (.op V))),
      frameRelation i j V fi fj G → IsUnit G.det := by
    intro i j V fi fj G hG
    obtain ⟨G0, ⟨-, hu0⟩, hEq⟩ := hex i j V fi fj
    rw [hEq G hG]
    exact (Matrix.isUnit_iff_isUnit_det _).mp hu0
  have hwedge : ∀ i j (V : Y.Opens) (fi : V ⟶ U i) (fj : V ⟶ U j)
      (G : Matrix (Fin r) (Fin r) (Y.presheaf.obj (.op V))),
      frameRelation i j V fi fj G →
        (show D'.obj (.op V) from η.app (.op V)
          (exteriorPower.ιMulti (Y.presheaf.obj (.op V)) r
            (fun k => frameVector i V fi k))) =
        G.det • (show D'.obj (.op V) from η.app (.op V)
          (exteriorPower.ιMulti (Y.presheaf.obj (.op V)) r
            (fun k => frameVector j V fj k))) := by
    exact determinantLineBundleFrameWedgeTransition Y r E ι U e
  have hcocycle : ∀ i j k (V : Y.Opens) (fi : V ⟶ U i) (fj : V ⟶ U j) (fk : V ⟶ U k)
      (Gij Gjk Gik : Matrix (Fin r) (Fin r) (Y.presheaf.obj (.op V))),
      frameRelation i j V fi fj Gij → frameRelation j k V fj fk Gjk →
      frameRelation i k V fi fk Gik →
        Gik = Gjk * Gij ∧ Gik.det = Gjk.det * Gij.det := by
    exact determinantLineBundleFrameMatrixCocycle Y r E ι U e
  have hdiag : ∀ i (V : Y.Opens) (fi : V ⟶ U i)
      (G : Matrix (Fin r) (Fin r) (Y.presheaf.obj (.op V))),
      frameRelation i i V fi fi G → G = 1 := by
    exact determinantLineBundleFrameIdentityTransition Y r E ι U e
  have hrestrict : ∀ i j (V W : Y.Opens) (g : W ⟶ V) (fi : V ⟶ U i) (fj : V ⟶ U j)
      (GV : Matrix (Fin r) (Fin r) (Y.presheaf.obj (.op V)))
      (GW : Matrix (Fin r) (Fin r) (Y.presheaf.obj (.op W))),
      frameRelation i j V fi fj GV →
      frameRelation i j W (g ≫ fi) (g ≫ fj) GW →
        ∀ a b, GW a b = (Y.presheaf.map g.op).hom (GV a b) := by
    exact determinantLineBundleFrameRestrictionCompatibility Y r E ι U e
  refine ⟨hmat, hunit, hwedge, hcocycle, hdiag, hrestrict, ?_⟩
  intro θ hθ i j V fi fj G hG
  let R := Y.ringCatSheaf.over V
  let s : (SheafOfModules.unit R).sections :=
    PresheafOfModules.sectionsMk
      (fun W => (Y.presheaf.map W.unop.hom.op).hom G.det)
      (fun W Z f => by
        change (Y.presheaf.map f.unop.left.op).hom
          ((Y.presheaf.map W.unop.hom.op).hom G.det) =
            (Y.presheaf.map Z.unop.hom.op).hom G.det
        rw [← CommRingCat.comp_apply, ← Y.presheaf.map_comp]
        rfl)
  -- The existing unit-to-sections equivalence constructs multiplication by det(G).
  let m := (SheafOfModules.unit R).unitHomEquiv.symm s
  have hm1 (W : Over V) : m.val.app (.op W) (1 : R.obj.obj (.op W)) =
      (show R.obj.obj (.op W) from (Y.presheaf.map W.hom.op).hom G.det) :=
    congrArg (fun t : (SheafOfModules.unit R).sections => t.val (.op W))
      ((SheafOfModules.unit R).unitHomEquiv.apply_symm_apply s)
  have hm (W : Over V) (a : R.obj.obj (.op W)) :
      m.val.app (.op W) a = (show R.obj.obj (.op W) from
        (Y.presheaf.map W.hom.op).hom G.det) * a := by
    let : CommRing (R.obj.obj (.op W)) := (Y.sheaf.obj.obj (.op W.left)).commRing
    change a * (show R.obj.obj (.op W) from (Y.presheaf.map W.hom.op).hom G.det) =
      (show R.obj.obj (.op W) from (Y.presheaf.map W.hom.op).hom G.det) * a
    exact mul_comm _ _
  refine ⟨m, hm, ?_⟩
  -- This equivalence determines a linear morphism from its image of one.
  apply (D.over V).unitHomEquiv.injective
  apply PresheafOfModules.sections_ext
  intro W
  obtain ⟨W⟩ := W
  change (θ i).hom.val.app (.op (Over.mk (W.hom ≫ fi)))
      (1 : Y.ringCatSheaf.obj.obj (.op W.left)) =
    (θ j).hom.val.app (.op (Over.mk (W.hom ≫ fj)))
      (m.val.app (.op W) (1 : Y.ringCatSheaf.obj.obj (.op W.left)))
  have h1 : (θ i).hom.val.app (.op (Over.mk (W.hom ≫ fi)))
        (1 : Y.ringCatSheaf.obj.obj (.op W.left)) =
      (show (Y.ringCatSheaf.over (U j)).obj.obj
          (.op (Over.mk (W.hom ≫ fj))) from
          (Y.presheaf.map W.hom.op).hom G.det) •
        (θ j).hom.val.app (.op (Over.mk (W.hom ≫ fj)))
          (1 : Y.ringCatSheaf.obj.obj (.op W.left)) := by
    obtain ⟨GW, hGW, _⟩ := hmat i j W.left (W.hom ≫ fi) (W.hom ≫ fj)
    have heq : GW = G.map (Y.presheaf.map W.hom.op).hom :=
      Matrix.ext (hrestrict i j V W.left W.hom fi fj G GW hG hGW.1)
    rw [hθ, hθ]
    have hd : GW.det = (Y.presheaf.map W.hom.op).hom G.det := by
      rw [heq]
      exact (RingHom.map_det (Y.presheaf.map W.hom.op).hom G).symm
    exact (hwedge i j W.left (W.hom ≫ fi) (W.hom ≫ fj) GW hGW.1).trans
      (congrArg (fun c => c • (show D'.obj (.op W.left) from η.app (.op W.left)
        (exteriorPower.ιMulti (Y.presheaf.obj (.op W.left)) r
          (fun k => frameVector j W.left (W.hom ≫ fj) k)))) hd)
  erw [hm1]
  have hj := ((θ j).hom.val.app (.op (Over.mk (W.hom ≫ fj)))).hom.map_smul
    (show (Y.ringCatSheaf.over (U j)).obj.obj (.op (Over.mk (W.hom ≫ fj))) from
      (Y.presheaf.map W.hom.op).hom G.det)
    (1 : Y.ringCatSheaf.obj.obj (.op W.left))
  have ha : (show (Y.ringCatSheaf.over (U j)).obj.obj (.op (Over.mk (W.hom ≫ fj))) from
      (Y.presheaf.map W.hom.op).hom G.det) •
      (show (SheafOfModules.unit (Y.ringCatSheaf.over (U j))).val.obj
        (.op (Over.mk (W.hom ≫ fj))) from
          (1 : Y.ringCatSheaf.obj.obj (.op W.left))) =
      (show (Y.ringCatSheaf.over (U j)).obj.obj (.op (Over.mk (W.hom ≫ fj))) from
        (Y.presheaf.map W.hom.op).hom G.det) := by
    change (show Y.ringCatSheaf.obj.obj (.op W.left) from
      (Y.presheaf.map W.hom.op).hom G.det) * 1 = _
    exact mul_one _
  rw [ha] at hj
  exact h1.trans hj.symm

end HodgeAtoms
