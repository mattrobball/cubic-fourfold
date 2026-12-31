module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_determinant_line
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_determinant_line.api
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.LineBundle.Monoidal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_determinant_line_invertible.relative_cotangent_determinant_invertible
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.determinant_line_bundle.invertible

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace HodgeAtoms

@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_determinant_line_invertible"]
theorem localDeterminantLine_invertible
    {S P W : Scheme.{u}} (p : P ⟶ S) (i : W ⟶ P) (d : ℕ)
    [SmoothOfRelativeDimension d p]
    (hregular : HodgeAtoms.IsRegularClosedImmersion i)
    (hpositive : 1 ≤ d)
    (hconormalRank : ∀ w : W, ∃ U : W.Opens, w ∈ U ∧
      Nonempty
        (SheafOfModules.free (R := W.ringCatSheaf.over U) (ULift.{u} (Fin (d - 1))) ≅
          ((@Scheme.Hom.conormal _ _ i (@IsImmersion.instOfIsClosedImmersion _ _ _ hregular.1)).obj).over U)) :
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible W
      (HodgeAtoms.localDeterminantLine p i d (inferInstance : SmoothOfRelativeDimension d p) hpositive hregular hconormalRank) := by
  rw [HodgeAtoms.localDeterminantLine_eq]
  letI : IsClosedImmersion i := hregular.1
  let α : (TopCat.Sheaf.pullback CommRingCat p.base).obj S.sheaf ⟶ P.sheaf :=
    ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat p.base).homEquiv
      S.sheaf P.sheaf).symm ⟨p.c⟩
  let Ω : P.Modules :=
    (PresheafOfModules.sheafification (𝟙 P.ringCatSheaf.obj)).obj
      (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' α.hom)
  have htop := HodgeAtoms.relativeCotangentDeterminant_invertible p i d
  have hcon : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible W
      ((SheafOfModules.exteriorPower W.sheaf (d - 1)).obj i.conormal.obj) := by
    classical
    let U : W → W.Opens := fun w => (hconormalRank w).choose
    have hframe : ∀ w : W,
        Nonempty
          (SheafOfModules.free (R := W.ringCatSheaf.over (U w)) (ULift.{u} (Fin (d - 1))) ≅
            i.conormal.obj.over (U w)) := fun w =>
      ((hconormalRank w).choose_spec).2
    have hcover : (Opens.grothendieckTopology W).CoversTop U := by
      exact (Opens.coversTop_iff (W : Type u) U).mpr
        (TopologicalSpace.IsOpenCover.of_sets
          (fun w => (U w).2)
          (by
            ext w
            simp only [Set.mem_iUnion, Set.mem_univ]
            constructor
            · intro _
              trivial
            · intro _
              exact ⟨w, (hconormalRank w).choose_spec.1⟩))
    have hRaw := (HodgeAtoms.determinant_line_bundle_invertible W (d - 1)
      i.conormal.obj).2 ⟨W, U, hcover, hframe⟩ |>.1
    exact (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible W).prop_of_iso
      (SheafOfModules.exteriorPowerIso (d - 1) i.conormal.obj).symm hRaw
  haveI : TauCeti.SheafOfModules.IsInvertible (R := W.ringCatSheaf)
      ((SheafOfModules.exteriorPower W.sheaf d).obj ((Scheme.Modules.pullback i).obj Ω)) := htop
  haveI : TauCeti.SheafOfModules.IsInvertible (R := W.ringCatSheaf)
      ((SheafOfModules.exteriorPower W.sheaf (d - 1)).obj i.conormal.obj) := hcon
  let C := (SheafOfModules.exteriorPower W.sheaf (d - 1)).obj i.conormal.obj
  haveI : TauCeti.SheafOfModules.IsInvertible (R := W.ringCatSheaf) C.dual := by
    infer_instance
  have hdual : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible W
      C.dual := inferInstance
  exact (TauCeti.AlgebraicGeometry.SheafOfModules.isMonoidal_isInvertible W).prop_tensor _ _
    htop hdual

end HodgeAtoms
