module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».concept.stable_map_polarization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line_base_change_iso
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
public import Mathlib.AlgebraicGeometry.IdealSheaf.IrreducibleComponent
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Affine
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Points
public import TauCeti.RingTheory.Node.Branches
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.InternalHom.Pullback
public import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Bicategory
open TauCeti TauCeti.AlgebraicGeometry
open MonoidalCategory MonoidalClosed

namespace HodgeAtoms.Stack








/-- The comparison of the stable-map polarizations along a Cartesian map preserving the
markings and the map to the target. It tensors the normalized dualizing comparison, the dual
of the comparison of the marking ideals, and the pullback-composition comparison. -/
noncomputable def stableMapPolarizationPullbackIso
    {S T Y : Scheme.{u}} {n : ℕ} (C : PointedPrestableFamily S n)
    (C' : PointedPrestableFamily T n) {g : T ⟶ S} {k : C'.total ⟶ C.total}
    (sq : IsPullback k C'.toBase C.toBase g)
    (hmark : ∀ i, C'.marking i ≫ k = g ≫ C.marking i)
    {f : C.total ⟶ Y} {f' : C'.total ⟶ Y} (hf : k ≫ f = f')
    (H : InvertibleSheaf Y) :
    (InvertibleSheaf.pullback k).obj (stableMapPolarization C f H) ≅
      stableMapPolarization C' f' H := by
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
  let D := InvertibleSheaf.dual hCartier.toInvertibleSheaf
  let H₃ := InvertibleSheaf.tensorProduct (InvertibleSheaf.tensorProduct H H) H
  let A := (InvertibleSheaf.pullback f).obj H₃
  let ideal : FiniteLocallyFreeSheaf C.total := ⟨I.sheaf, by
    rw [← hCartier.toInvertibleSheaf_obj]
    exact ((InvertibleSheaf.toFiniteLocallyFree C.total).obj
      hCartier.toInvertibleSheaf).property⟩
  let dualizing := schemeNodalDualizingLineBaseChangeIso C.prestableFamily sq
  let divisor := (FiniteLocallyFreeSheaf.pullbackIhomIso ideal k).app (𝟙_ C.total.Modules) ≪≫
    (ihom ((Scheme.Modules.pullback k).obj I.sheaf)).mapIso
      (Scheme.Modules.pullbackObjUnitIso k) ≪≫
    (MonoidalClosed.internalHom.mapIso idealIso.symm.op).app (𝟙_ C'.total.Modules)
  let hyperplane := (Scheme.Modules.pullbackComp k f).app H₃.obj ≪≫
    eqToIso (congrArg (fun j => (Scheme.Modules.pullback j).obj H₃.obj) hf)
  let ω' := (schemeNodalDualizingDescent (𝟙 T) C'.toBase C'.toBase (Category.comp_id _)).1
  let D' := InvertibleSheaf.dual hCartier'.toInvertibleSheaf
  let A' := (InvertibleSheaf.pullback f').obj H₃
  let sourceFactors := InvertibleSheaf.tensorProductObjIso
      (InvertibleSheaf.tensorProduct ω D) A ≪≫
    ((InvertibleSheaf.tensorProductObjIso ω D ≪≫
      (Iso.refl ω.obj ⊗ᵢ eqToIso ((InvertibleSheaf.dual_obj hCartier.toInvertibleSheaf).trans
        (congrArg (fun M : C.total.Modules => M.dual) hCartier.toInvertibleSheaf_obj)))) ⊗ᵢ
        eqToIso (InvertibleSheaf.pullback_obj_obj f H₃))
  let targetFactors := InvertibleSheaf.tensorProductObjIso
      (InvertibleSheaf.tensorProduct ω' D') A' ≪≫
    ((InvertibleSheaf.tensorProductObjIso ω' D' ≪≫
      (Iso.refl ω'.obj ⊗ᵢ eqToIso ((InvertibleSheaf.dual_obj hCartier'.toInvertibleSheaf).trans
        (congrArg (fun M : C'.total.Modules => M.dual) hCartier'.toInvertibleSheaf_obj)))) ⊗ᵢ
        eqToIso (InvertibleSheaf.pullback_obj_obj f' H₃))
  letI : ((Scheme.Modules.pullback f).obj H₃.obj).IsQuasicoherent :=
    (InvertibleSheaf.pullback_obj_obj f H₃) ▸ InvertibleSheaf.isQuasicoherent_obj A
  exact ObjectProperty.isoMk _ (
    eqToIso (InvertibleSheaf.pullback_obj_obj k _) ≪≫
      (Scheme.Modules.pullback k).mapIso sourceFactors ≪≫
      asIso (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback k)
        (ω.obj ⊗ I.sheaf.dual) ((Scheme.Modules.pullback f).obj H₃.obj)) ≪≫
      ((@asIso _ _ _ _ (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback k) ω.obj I.sheaf.dual)
          (Scheme.Modules.isIso_pullback_δ k ω.obj I.sheaf.dual) ≪≫
        (dualizing ⊗ᵢ divisor)) ⊗ᵢ hyperplane) ≪≫
      targetFactors.symm)

end HodgeAtoms.Stack
