module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.stableMapPolarizationPullbackIso
import TauCeti.AlgebraicGeometry.LineBundle.Pullback.Dual
public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- The logarithmic dualizing line commutes with a Cartesian comparison
preserving all the marked sections. -/
theorem qrrFlowGRRLogPullback {S T : Scheme.{0}} {n : ℕ} (C : PointedPrestableFamily S n)
    (C' : PointedPrestableFamily T n) {g : T ⟶ S} {k : C'.total ⟶ C.total}
    (sq : IsPullback k C'.toBase C.toBase g)
    (hmark : ∀ i, C'.marking i ≫ k = g ≫ C.marking i) :
    let ω := (schemeNodalDualizingDescent (𝟙 S) C.toBase C.toBase (Category.comp_id _)).1
    let ω' := (schemeNodalDualizingDescent (𝟙 T) C'.toBase C'.toBase (Category.comp_id _)).1
    let I := C.isRelativeEffectiveCartier_prod_ker_marking.isEffectiveCartier.toInvertibleSheaf
    let I' := C'.isRelativeEffectiveCartier_prod_ker_marking.isEffectiveCartier.toInvertibleSheaf
    Nonempty ((InvertibleSheaf.pullback k).obj
      (InvertibleSheaf.tensorProduct ω (InvertibleSheaf.dual I)) ≅
        InvertibleSheaf.tensorProduct ω' (InvertibleSheaf.dual I')) := by
  intro ω ω' J J'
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
  let j : (InvertibleSheaf.pullback k).obj J ≅ J' :=
    ObjectProperty.isoMk _ (eqToIso (InvertibleSheaf.pullback_obj_obj k J) ≪≫
      (Scheme.Modules.pullback k).mapIso (eqToIso hCartier.toInvertibleSheaf_obj) ≪≫
      idealIso ≪≫ eqToIso hCartier'.toInvertibleSheaf_obj.symm)
  let w : (InvertibleSheaf.pullback k).obj ω ≅ ω' :=
    ObjectProperty.isoMk _ (eqToIso (InvertibleSheaf.pullback_obj_obj k ω) ≪≫
      schemeNodalDualizingLineBaseChangeIso C.prestableFamily sq)
  exact ⟨InvertibleSheaf.pullbackTensorProductIso k ω _ ≪≫
    InvertibleSheaf.tensorProductCongrLeft w ≪≫
    InvertibleSheaf.tensorProductCongrRight
      (InvertibleSheaf.pullbackDualIso k J ≪≫ InvertibleSheaf.dualCongr j)⟩

end HodgeAtoms.Stack
