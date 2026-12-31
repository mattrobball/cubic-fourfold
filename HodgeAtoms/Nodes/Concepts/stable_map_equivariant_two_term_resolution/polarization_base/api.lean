module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.stableMapPolarizationPullbackIso
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.stableMapPolarizationPullbackIso

public noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory MonoidalClosed TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
namespace HodgeAtoms

/-- Under a tensor factorization of a family of modules, a commuting square on the second factors induces the commuting square for transport on the entire family, provided the first factor has a common base change map. -/
theorem framePolarizationSquare {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] (F : C ⥤ D) [F.OplaxMonoidal]
    {A X Y P Q : C} {B X' Y' P' Q' : D}
    (e : P ≅ A ⊗ X) (f : Q ≅ A ⊗ Y) (e' : P' ≅ B ⊗ X') (f' : Q' ≅ B ⊗ Y')
    (a : F.obj A ⟶ B) (x : F.obj X ⟶ X') (y : F.obj Y ⟶ Y')
    (u : X ⟶ Y) (v : X' ⟶ Y') (h : F.map u ≫ y = x ≫ v) :
    F.map (e.hom ≫ (A ◁ u) ≫ f.inv) ≫
      (F.map f.hom ≫ Functor.OplaxMonoidal.δ F A Y ≫ (a ⊗ₘ y) ≫ f'.inv) =
    (F.map e.hom ≫ Functor.OplaxMonoidal.δ F A X ≫ (a ⊗ₘ x) ≫ e'.inv) ≫
      (e'.hom ≫ (B ◁ v) ≫ f'.inv) := by
  simp only [F.map_comp, Category.assoc, Iso.inv_hom_id_assoc, Iso.map_inv_hom_id_assoc]
  rw [← Functor.OplaxMonoidal.δ_natural_right_assoc, ← id_tensorHom, ← id_tensorHom,
    tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, Category.id_comp,
    Category.comp_id, h]

/-- The canonical comparisons for stable map polarizations factor into a common map on the log dualizing modules of the marked families and the composition comparison on the target cube, simultaneously for all target maps. -/
theorem framePolarizationBaseChange {Y : Scheme} (H : InvertibleSheaf Y) (n : ℕ) :
    let H₃ := InvertibleSheaf.tensorProduct (InvertibleSheaf.tensorProduct H H) H
    let log := fun {S : Scheme} (C : PointedPrestableFamily S n) =>
      let ω := (schemeNodalDualizingDescent (𝟙 S) C.toBase C.toBase (Category.comp_id _)).1
      let I := ∏ i, (C.marking i).ker
      ω.obj ⊗ I.sheaf.dual
    ∃ e : ∀ {S : Scheme} (C : PointedPrestableFamily S n) (f : C.total ⟶ Y),
        (stableMapPolarization C f H).obj ≅ log C ⊗ (Scheme.Modules.pullback f).obj H₃.obj,
      ∀ {S T : Scheme} (C : PointedPrestableFamily S n) (C' : PointedPrestableFamily T n)
        {g : T ⟶ S} {k : C'.total ⟶ C.total} (sq : IsPullback k C'.toBase C.toBase g)
        (hmark : ∀ i, C'.marking i ≫ k = g ≫ C.marking i),
      ∃ a : (Scheme.Modules.pullback k).obj (log C) ⟶ log C',
      ∀ (f : C.total ⟶ Y) (f' : C'.total ⟶ Y) (hf : k ≫ f = f'),
        (stableMapPolarizationPullbackIso C C' sq hmark hf H).hom.hom =
          eqToHom (InvertibleSheaf.pullback_obj_obj k (stableMapPolarization C f H)) ≫
          (Scheme.Modules.pullback k).map (e C f).hom ≫
          Functor.OplaxMonoidal.δ (Scheme.Modules.pullback k) (log C)
            ((Scheme.Modules.pullback f).obj H₃.obj) ≫
          (a ⊗ₘ ((Scheme.Modules.pullbackComp k f).hom.app H₃.obj ≫
            eqToHom (congrArg (fun j => (Scheme.Modules.pullback j).obj H₃.obj) hf))) ≫
          (e C' f').inv := by
  intro H₃ log
  let e {S : Scheme} (C : PointedPrestableFamily S n) (f : C.total ⟶ Y) :
      (stableMapPolarization C f H).obj ≅ log C ⊗ (Scheme.Modules.pullback f).obj H₃.obj :=
    let ω := (schemeNodalDualizingDescent (𝟙 S) C.toBase C.toBase (Category.comp_id _)).1
    let h := C.isRelativeEffectiveCartier_prod_ker_marking.isEffectiveCartier
    let D := InvertibleSheaf.dual h.toInvertibleSheaf
    let A := (InvertibleSheaf.pullback f).obj H₃
    InvertibleSheaf.tensorProductObjIso (InvertibleSheaf.tensorProduct ω D) A ≪≫
      ((InvertibleSheaf.tensorProductObjIso ω D ≪≫
        (Iso.refl ω.obj ⊗ᵢ eqToIso ((InvertibleSheaf.dual_obj h.toInvertibleSheaf).trans
          (congrArg (fun M : C.total.Modules => M.dual) h.toInvertibleSheaf_obj)))) ⊗ᵢ
          eqToIso (InvertibleSheaf.pullback_obj_obj f H₃))
  refine ⟨@e, ?_⟩
  intro S T C C' g k sq hmark
  let I := ∏ i, (C.marking i).ker
  let I' := ∏ i, (C'.marking i).ker
  have hI : I.comap k = I' := by
    dsimp only [I, I']
    rw [Scheme.IdealSheafData.comap_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    apply (Scheme.IdealSheafData.ker_eq_comap_of_isPullback (g := g) (C.marking i) ?_).symm
    refine IsPullback.of_right ?_ (hmark i) sq.flip
    simpa only [PointedPrestableFamily.marking_comp_toBase] using IsPullback.id_horiz g
  have hCartier : I.IsEffectiveCartier :=
    C.isRelativeEffectiveCartier_prod_ker_marking.isEffectiveCartier
  have hCartier' : I'.IsEffectiveCartier :=
    C'.isRelativeEffectiveCartier_prod_ker_marking.isEffectiveCartier
  haveI := Scheme.IdealSheafData.isIso_pullbackSheafHom I k hCartier (hI.symm ▸ hCartier')
  let idealIso := asIso (I.pullbackSheafHom k) ≪≫
    eqToIso (congrArg Scheme.IdealSheafData.sheaf hI)
  let ω := (schemeNodalDualizingDescent (𝟙 S) C.toBase C.toBase (Category.comp_id _)).1
  let ideal : FiniteLocallyFreeSheaf C.total := ⟨I.sheaf, by
    rw [← hCartier.toInvertibleSheaf_obj]
    exact ((InvertibleSheaf.toFiniteLocallyFree C.total).obj
      hCartier.toInvertibleSheaf).property⟩
  let dualizing := schemeNodalDualizingLineBaseChangeIso C.prestableFamily sq
  let divisor := (FiniteLocallyFreeSheaf.pullbackIhomIso ideal k).app (𝟙_ C.total.Modules) ≪≫
    (ihom ((Scheme.Modules.pullback k).obj I.sheaf)).mapIso
      (Scheme.Modules.pullbackObjUnitIso k) ≪≫
    (MonoidalClosed.internalHom.mapIso idealIso.symm.op).app (𝟙_ C'.total.Modules)
  refine ⟨Functor.OplaxMonoidal.δ (Scheme.Modules.pullback k) ω.obj I.sheaf.dual ≫
    (dualizing.hom ⊗ₘ divisor.hom), ?_⟩
  intro f f' hf
  rfl

end HodgeAtoms
