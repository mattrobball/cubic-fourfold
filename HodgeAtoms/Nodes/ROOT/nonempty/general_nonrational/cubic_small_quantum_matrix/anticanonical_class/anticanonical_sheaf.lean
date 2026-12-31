module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_classChild3
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.anticanonical_sheaf.canonical_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.anticanonical_sheaf.twist_addition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.anticanonical_sheaf.canonical_sheaf.invertible_tensor_cancel
import TauCeti.AlgebraicGeometry.LineBundle.Dual
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurface_smoothOfRelativeDimension_four

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti
open scoped AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

local notation "A" => MvPolynomial.homogeneousSubmodule (Fin 6) ℂ

/-- The dual canonical sheaf of a smooth cubic fourfold is the degree-three twist,
which is the tensor cube of the degree-one twist. -/
@[blueprint "ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.anticanonical_sheaf"]
theorem «ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.anticanonical_sheaf»
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ A 3)
    (hX : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2) :
    let H_F := («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1
    let X : Scheme := H_F.left
    let i : X ⟶ Proj A := HodgeAtoms.cubicHypersurfaceInclusion F hF hhom
    let O_X : ℤ → X.Modules := fun k =>
      (Scheme.Modules.pullback i).obj (Proj.twistingSheaf A k)
    let Ω_X : X.Modules :=
      (letI : X.Over (Spec (CommRingCat.of ℂ)) := ⟨H_F.hom⟩; X.relativeDifferentials ℂ)
    letI : SmoothOfRelativeDimension 4 H_F.hom :=
      HodgeAtoms.cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hX
    let ω_X : X.Modules := HodgeAtoms.canonicalSheaf H_F 4
    Nonempty (ω_X.dual ≅ O_X 3) ∧
      Nonempty
        (O_X 3 ≅
          SheafOfModules.tensorProduct X.sheaf
            (SheafOfModules.tensorProduct X.sheaf (O_X 1) (O_X 1))
            (O_X 1)) := by
  intro H_F X i O_X Ω_X ω_X
  obtain ⟨hInv, hZero, hTens, hCube⟩ :=
    «ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.anticanonical_sheaf.twist_addition»
      F hF hhom
  refine ⟨?_, hCube⟩
  obtain ⟨hCan⟩ := canonical_sheaf F hF hhom hX
  let L : X.Modules := O_X (-3)
  have hL : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X L := hInv (-3)
  let L' : TauCeti.AlgebraicGeometry.InvertibleSheaf X := ⟨L, hL⟩
  obtain ⟨hAdd⟩ := (hTens (-3) 3).2.2.2
  obtain ⟨hUnit⟩ := hZero
  let eInv : TauCeti.SheafOfModules.tensorProduct X.sheaf L L.dual ≅
      _root_.SheafOfModules.unit X.ringCatSheaf :=
    TauCeti.SheafOfModules.tensorProductCongrRight X.sheaf
        (eqToIso (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj L')).symm ≪≫
      (eqToIso (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct_obj L'
        (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual L'))).symm ≪≫
      TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorDualIsoSheaf L' ≪≫
      TauCeti.AlgebraicGeometry.InvertibleSheaf.trivialObjIsoUnit X
  let eAdd : TauCeti.SheafOfModules.tensorProduct X.sheaf L (O_X 3) ≅
      _root_.SheafOfModules.unit X.ringCatSheaf :=
    hAdd ≪≫ hUnit
  obtain ⟨eDual⟩ := invertible_tensor_cancel L L.dual (O_X 3) hL ⟨eInv ≪≫ eAdd.symm⟩
  exact ⟨(_root_.SheafOfModules.dualIso hCan).trans eDual⟩

end HodgeAtoms
