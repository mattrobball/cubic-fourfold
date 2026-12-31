module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import TauCeti.Algebra.Category.ModuleCat.Presheaf.ExteriorPower.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.determinant_line_bundle.frame_transition

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Hom
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocalIsomorphism
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free

public section

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace HodgeAtoms

/-- Compatible local isomorphisms descend through the existing linear Hom sheaf. -/
theorem determinantAtlasGluingOfCompatible {C : Type u} [SmallCategory C]
    {J : GrothendieckTopology C} (R : Sheaf J RingCat.{u})
    (L D : SheafOfModules.{u} R) (ι : Type u) (U : ι → C)
    (hcover : J.CoversTop U)
    (φ : ∀ i, L.over (U i) ≅ D.over (U i))
    (hcompat : (show Presheaf.FamilyOfElementsOnObjects (L.val.linearHom D).obj U from
      fun i => (L.linearHomObjEquiv D (U i)).symm (φ i).hom).IsCompatible) :
    ∃! Φ : L ≅ D, ∀ i, Φ.hom.over (U i) = (φ i).hom := by
  classical
  obtain ⟨s, hs, _⟩ := hcompat.existsUnique_section hcover (L.val.linearHom D).property
  let f : L ⟶ D := L.linearHomSectionsEquiv D s
  have hf (i : ι) : f.over (U i) = (φ i).hom := by
    apply (L.linearHomObjEquiv D (U i)).symm.injective
    have heq := congrArg (fun t => t.val (.op (U i)))
      ((L.linearHomSectionsEquiv D).symm_apply_apply s)
    exact (SheafOfModules.linearHomSectionsEquiv_symm_apply L D f (.op (U i))).symm.trans
      (heq.trans (hs i))
  have : IsIso f := SheafOfModules.isIso_of_coversTop hcover (f := f) (fun i => by
    rw [hf i]
    infer_instance)
  refine ⟨asIso f, hf, ?_⟩
  intro Ψ hΨ
  apply Iso.ext
  apply (L.linearHomSectionsEquiv D).symm.injective
  apply hcover.sections_ext (L.val.linearHom D)
  intro i
  rw [SheafOfModules.linearHomSectionsEquiv_symm_apply,
    SheafOfModules.linearHomSectionsEquiv_symm_apply]
  change (L.linearHomObjEquiv D (U i)).symm (Ψ.hom.over (U i)) =
    (L.linearHomObjEquiv D (U i)).symm (f.over (U i))
  rw [hΨ i, hf i]

/-- Equal invertible transition factors give equal maps between trivialized lines. -/
private theorem determinantAtlasLinearCompatibility
    {R : Type u} [CommRing R] {M N : Type u}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (li lj : R ≃ₗ[R] M) (ti tj : R ≃ₗ[R] N) (d : R) (hd : IsUnit d)
    (hl : li 1 = d • lj 1) (ht : ti 1 = d • tj 1) (x : M) :
    ti (li.symm x) = tj (lj.symm x) := by
  have hgen : ti (li.symm (lj 1)) = tj 1 := by
    apply hd.smul_left_cancel.mp
    calc
      d • ti (li.symm (lj 1)) = ti (li.symm (d • lj 1)) := by
        rw [map_smul, map_smul]
      _ = ti 1 := by rw [← hl, li.symm_apply_apply]
      _ = d • tj 1 := ht
  have hx : x = lj.symm x • lj 1 := by
    rw [← lj.map_smul]
    simp
  rw [hx, map_smul, map_smul, map_smul, map_smul, hgen, lj.symm_apply_apply]

/-- A determinant-line trivialization with the prescribed transition law glues uniquely. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.determinant_line_bundle.cover_frame_independence.atlas_gluing"]
theorem determinantLineBundleAtlasGluing (Y : Scheme.{u}) (r : ℕ)
    (E : Y.Modules) (ι : Type u) (U : ι → Y.Opens)
    (hcover : (Opens.grothendieckTopology Y).CoversTop U)
    (e : ∀ i, SheafOfModules.free (R := Y.ringCatSheaf.over (U i))
      (ULift.{u} (Fin r)) ≅ E.over (U i))
    (L : Y.Modules)
    (lam : ∀ i, SheafOfModules.unit (Y.ringCatSheaf.over (U i)) ≅ L.over (U i))
    (θ : ∀ i, SheafOfModules.unit (Y.ringCatSheaf.over (U i)) ≅
      ((PresheafOfModules.sheafification (R := Y.ringCatSheaf)
        (𝟙 Y.ringCatSheaf.obj)).obj ((Scheme.Modules.toPresheafOfModules Y ⋙ PresheafOfModulesOfCommRing.exteriorPower (R := Y.presheaf) r :
        Y.Modules ⥤ Y.PresheafOfModules).obj E)).over (U i))
    (hθwedge : ∀ (i : ι) (W : Over (U i)),
      (θ i).hom.val.app (.op W)
          (1 : (Y.ringCatSheaf.over (U i)).obj.obj (.op W)) =
        ((PresheafOfModules.sheafificationAdjunction (R := Y.ringCatSheaf)
          (𝟙 Y.ringCatSheaf.obj)).unit.app ((Scheme.Modules.toPresheafOfModules Y ⋙ PresheafOfModulesOfCommRing.exteriorPower (R := Y.presheaf) r :
        Y.Modules ⥤ Y.PresheafOfModules).obj E)).app
          (.op W.left)
          (exteriorPower.ιMulti (Y.presheaf.obj (.op W.left)) r
            (fun k => (e i).hom.val.app (.op W)
              ((SheafOfModules.ιFree (R := Y.ringCatSheaf.over (U i)) (ULift.up k)).val.app
                (.op W)
                (1 : (Y.ringCatSheaf.over (U i)).obj.obj (.op W))))))
    (G : ∀ (i j : ι) (V : Y.Opens), (fi : V ⟶ U i) → (fj : V ⟶ U j) →
      Matrix (Fin r) (Fin r) (Y.presheaf.obj (.op V)))
    (hG : ∀ (i j : ι) (V : Y.Opens) (fi : V ⟶ U i) (fj : V ⟶ U j),
      let : CommRing (↑(Y.ringCatSheaf.obj.obj (.op V))) :=
        (Y.sheaf.obj.obj (.op V)).commRing
      let : Module (Y.presheaf.obj (.op V))
          ((E.over (U j)).val.obj (.op (Over.mk fj))) :=
        (((Scheme.Modules.toPresheafOfModules Y).obj E).obj (.op V)).isModule
      ∀ k : Fin r,
      (e i).hom.val.app (.op (Over.mk fi))
          ((SheafOfModules.ιFree (R := Y.ringCatSheaf.over (U i)) (ULift.up k)).val.app
            (.op (Over.mk fi))
            (1 : (Y.ringCatSheaf.over (U i)).obj.obj (.op (Over.mk fi)))) =
        ∑ l, G i j V fi fj l k •
          (e j).hom.val.app (.op (Over.mk fj))
            ((SheafOfModules.ιFree (R := Y.ringCatSheaf.over (U j)) (ULift.up l)).val.app
              (.op (Over.mk fj))
              (1 : (Y.ringCatSheaf.over (U j)).obj.obj (.op (Over.mk fj)))))
    (hGunit : ∀ (i j : ι) (V : Y.Opens) (fi : V ⟶ U i) (fj : V ⟶ U j),
      let : CommRing (↑(Y.ringCatSheaf.obj.obj (.op V))) :=
        (Y.sheaf.obj.obj (.op V)).commRing
      IsUnit (G i j V fi fj))
    (hLam : ∀ (i j : ι) (V : Y.Opens) (fi : V ⟶ U i) (fj : V ⟶ U j),
      let : CommRing (↑(Y.ringCatSheaf.obj.obj (.op V))) :=
        (Y.sheaf.obj.obj (.op V)).commRing
      let : Module (Y.presheaf.obj (.op V))
          ((L.over (U j)).val.obj (.op (Over.mk fj))) :=
        (((Scheme.Modules.toPresheafOfModules Y).obj L).obj (.op V)).isModule
      (lam i).hom.val.app (.op (Over.mk fi))
          (1 : (Y.ringCatSheaf.over (U i)).obj.obj (.op (Over.mk fi))) =
        (G i j V fi fj).det •
          (lam j).hom.val.app (.op (Over.mk fj))
            (1 : (Y.ringCatSheaf.over (U j)).obj.obj (.op (Over.mk fj)))) :
    ∃! Φ : L ≅ ((PresheafOfModules.sheafification (R := Y.ringCatSheaf)
      (𝟙 Y.ringCatSheaf.obj)).obj ((Scheme.Modules.toPresheafOfModules Y ⋙ PresheafOfModulesOfCommRing.exteriorPower (R := Y.presheaf) r :
        Y.Modules ⥤ Y.PresheafOfModules).obj E)),
      ∀ i, (SheafOfModules.overFunctor (Y.ringCatSheaf) (U i)).map Φ.hom =
        ((lam i).symm ≪≫ θ i).hom := by
  apply determinantAtlasGluingOfCompatible Y.ringCatSheaf L _ ι U hcover
    (fun i => (lam i).symm ≪≫ θ i)
  intro V i j fi fj
  apply (L.linearHomObjEquiv _ V).injective
  ext W x
  obtain ⟨W⟩ := W
  change ((L.linearHomObjEquiv _ V
    ((L.val.linearHom _).obj.map fi.op
      ((L.linearHomObjEquiv _ (U i)).symm ((lam i).symm ≪≫ θ i).hom))).val.app
      (.op (Over.mk W.hom))) x =
    ((L.linearHomObjEquiv _ V
    ((L.val.linearHom _).obj.map fj.op
      ((L.linearHomObjEquiv _ (U j)).symm ((lam j).symm ≪≫ θ j).hom))).val.app
      (.op (Over.mk W.hom))) x
  erw [SheafOfModules.linearHomObjEquiv_map_app,
    SheafOfModules.linearHomObjEquiv_map_app, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]
  change (θ i).hom.val.app (.op (Over.mk (W.hom ≫ fi)))
      ((lam i).inv.val.app (.op (Over.mk (W.hom ≫ fi))) x) =
    (θ j).hom.val.app (.op (Over.mk (W.hom ≫ fj)))
      ((lam j).inv.val.app (.op (Over.mk (W.hom ≫ fj))) x)
  let fi' := W.hom ≫ fi
  let fj' := W.hom ≫ fj
  let (V : Y.Opens) : CommRing (↑(Y.ringCatSheaf.obj.obj (.op V))) :=
    (Y.sheaf.obj.obj (.op V)).commRing
  let L' : PresheafOfModulesOfCommRing.{u} Y.presheaf :=
    (Scheme.Modules.toPresheafOfModules Y).obj L
  let D : Y.Modules := (PresheafOfModules.sheafification (R := Y.ringCatSheaf)
    (𝟙 Y.ringCatSheaf.obj)).obj ((Scheme.Modules.toPresheafOfModules Y ⋙ PresheafOfModulesOfCommRing.exteriorPower (R := Y.presheaf) r :
        Y.Modules ⥤ Y.PresheafOfModules).obj E)
  let D' : PresheafOfModulesOfCommRing.{u} Y.presheaf :=
    (Scheme.Modules.toPresheafOfModules Y).obj D
  let li : (Y.presheaf.obj (.op W.left)) ≃ₗ[Y.presheaf.obj (.op W.left)]
      L'.obj (.op W.left) := ((SheafOfModules.evaluation (Y.ringCatSheaf.over (U i))
    (.op (Over.mk fi'))).mapIso (lam i)).toLinearEquiv
  let lj : (Y.presheaf.obj (.op W.left)) ≃ₗ[Y.presheaf.obj (.op W.left)]
      L'.obj (.op W.left) := ((SheafOfModules.evaluation (Y.ringCatSheaf.over (U j))
    (.op (Over.mk fj'))).mapIso (lam j)).toLinearEquiv
  let ti : (Y.presheaf.obj (.op W.left)) ≃ₗ[Y.presheaf.obj (.op W.left)]
      D'.obj (.op W.left) := ((SheafOfModules.evaluation (Y.ringCatSheaf.over (U i))
    (.op (Over.mk fi'))).mapIso (θ i)).toLinearEquiv
  let tj : (Y.presheaf.obj (.op W.left)) ≃ₗ[Y.presheaf.obj (.op W.left)]
      D'.obj (.op W.left) := ((SheafOfModules.evaluation (Y.ringCatSheaf.over (U j))
    (.op (Over.mk fj'))).mapIso (θ j)).toLinearEquiv
  have ht : ti 1 = (G i j W.left fi' fj').det • tj 1 := by
    change (θ i).hom.val.app (.op (Over.mk fi')) (1 : Y.presheaf.obj (.op W.left)) =
      (G i j W.left fi' fj').det • (show D'.obj (.op W.left) from
        (θ j).hom.val.app (.op (Over.mk fj')) (1 : Y.presheaf.obj (.op W.left)))
    erw [hθwedge, hθwedge]
    exact determinantLineBundleFrameWedgeTransition Y r E ι U e i j W.left fi' fj'
      (G i j W.left fi' fj')
      (hG i j W.left fi' fj')
  exact determinantAtlasLinearCompatibility li lj ti tj (G i j W.left fi' fj').det
    ((Matrix.isUnit_iff_isUnit_det _).mp (hGunit i j W.left fi' fj'))
    (hLam i j W.left fi' fj') ht x

end HodgeAtoms
