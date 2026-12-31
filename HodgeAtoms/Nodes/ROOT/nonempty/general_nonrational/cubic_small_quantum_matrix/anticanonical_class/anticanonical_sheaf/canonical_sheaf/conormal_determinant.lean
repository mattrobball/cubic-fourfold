module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.anticanonical_sheaf.twist_addition
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.anticanonical_sheaf.canonical_sheaf.conormal_determinant.det_formula
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.anticanonical_sheaf.canonical_sheaf.invertible_tensor_cancel
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

local notation "A" => MvPolynomial.homogeneousSubmodule (Fin 6) ℂ

@[blueprint "ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.anticanonical_sheaf.canonical_sheaf.conormal_determinant"]
theorem cubicConormalDeterminant
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ A 3)
    (hX : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2) :
    let H_F := («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1
    let X : Scheme := H_F.left
    let P : Scheme := Proj A
    let i : X ⟶ P := HodgeAtoms.cubicHypersurfaceInclusion F hF hhom
    let pP : P ⟶ Spec (CommRingCat.of ℂ) :=
      (relativeProjOverComplex (MvPolynomial (Fin 6) ℂ) A).hom
    let Ω_P : P.Modules :=
      (letI : P.Over (Spec (CommRingCat.of ℂ)) := ⟨pP⟩; P.relativeDifferentials ℂ)
    let B : X.Modules := (Scheme.Modules.pullback i).obj Ω_P
    let O_X : ℤ → X.Modules := fun k =>
      (Scheme.Modules.pullback i).obj (Proj.twistingSheaf A k)
    let Ω_X : X.Modules :=
      (letI : X.Over (Spec (CommRingCat.of ℂ)) := ⟨H_F.hom⟩; X.relativeDifferentials ℂ)
    Nonempty ((SheafOfModules.exteriorPower X.sheaf 5).obj B ≅ O_X (-6)) →
      Nonempty ((SheafOfModules.exteriorPower X.sheaf 4).obj Ω_X ≅ O_X (-3)) := by
  intro H_F X P i pP Ω_P B O_X Ω_X hB
  -- Step 1: the determinant of the conormal sequence (child lemma `conormal_determinant_formula`):
  -- `O_X (-3) ⊗ ∧^4 Ω_X ≅ ∧^5 B`.
  obtain ⟨hdet⟩ := conormal_determinant_formula F hF hhom hX
  obtain ⟨hB'⟩ := hB
  -- Step 2: the twist comparison `O_X (-3) ⊗ O_X (-3) ≅ O_X (-6)` from `twist_addition`.
  obtain ⟨hInv, _, htens, _⟩ :=
    HodgeAtoms.«ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.anticanonical_sheaf.twist_addition»
      F hF hhom
  obtain ⟨htw3⟩ := (htens (-3 : ℤ) (-3 : ℤ)).2.2.2
  -- Step 3: assemble `O_X (-3) ⊗ ∧^4 Ω_X ≅ O_X (-3) ⊗ O_X (-3)` and cancel the twist
  -- (child lemma `invertible_tensor_cancel`).
  have hcomb : Nonempty (TauCeti.SheafOfModules.tensorProduct X.sheaf (O_X (-3 : ℤ))
      ((SheafOfModules.exteriorPower X.sheaf 4).obj Ω_X) ≅
      TauCeti.SheafOfModules.tensorProduct X.sheaf (O_X (-3 : ℤ)) (O_X (-3 : ℤ))) :=
    ⟨hdet ≪≫ hB' ≪≫ htw3.symm⟩
  exact invertible_tensor_cancel (O_X (-3 : ℤ)) _ _ (hInv (-3 : ℤ)) hcomb

end HodgeAtoms
