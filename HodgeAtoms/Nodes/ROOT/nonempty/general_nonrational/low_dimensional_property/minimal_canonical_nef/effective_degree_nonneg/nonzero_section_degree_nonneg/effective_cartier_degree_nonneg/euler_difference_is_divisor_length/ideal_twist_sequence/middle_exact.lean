module
public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.Modules.IdealSheaf
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import TauCeti.AlgebraicGeometry.IdealSheaf.TensorSequence
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Dual
import TauCeti.AlgebraicGeometry.VectorBundle.ProjectionFormula
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_section_degree_nonneg.effective_cartier_degree_nonneg.euler_difference_is_divisor_length.ideal_twist_sequence.first_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_section_degree_nonneg.effective_cartier_degree_nonneg.euler_difference_is_divisor_length.ideal_twist_sequence.second_square



public section

open AlgebraicGeometry CategoryTheory MonoidalCategory MonoidalClosed

namespace HodgeAtoms

/-- For a scheme `X` and an invertible ideal sheaf `I ⊆ O_X`, let `O_X` be the unit
module, let `O_X(D)` be the internal module Hom of
`I.toModules` into `O_X`, let `i` be the closed immersion defined by `I`, let `inclusion` be the
canonical map `I.toModules ⟶ O_X`, and define `first` as the curry of `(ρ_ I).hom ≫ inclusion`
and `second` as the unit map `O_X(D) ⟶ i_* i^* O_X(D)` from the pullback-pushforward adjunction.
If the composite is zero, the sequence is exact at `O_X(D)`. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_section_degree_nonneg.effective_cartier_degree_nonneg.euler_difference_is_divisor_length.ideal_twist_sequence.middle_exact"]
theorem «ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_section_degree_nonneg.effective_cartier_degree_nonneg.euler_difference_is_divisor_length.ideal_twist_sequence.middle_exact»
    {X : Scheme} (I : X.IdealSheafData)
    (hI : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X I.toModules) :
    let OX : X.Modules := SheafOfModules.unit X.ringCatSheaf
    let O_D : X.Modules := (ihom I.toModules).obj OX
    let i : I.subscheme ⟶ X := I.subschemeι
    let inclusion : I.toModules ⟶ OX :=
      Scheme.Modules.fullyFaithfulToPresheafOfModules.preimage I.toSubmodule.ι
    let first : OX ⟶ O_D :=
      MonoidalClosed.curry ((ρ_ I.toModules).hom ≫ inclusion)
    let second : O_D ⟶
        (Scheme.Modules.pushforward i).obj ((Scheme.Modules.pullback i).obj O_D) :=
      (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app O_D
    ∀ hzero : first ≫ second = 0, (ShortComplex.mk first second hzero).Exact := by
  intro OX O_D i inclusion first second hzero
  let E : X.Modules := O_D
  have : TauCeti.SheafOfModules.IsInvertible (R := X.ringCatSheaf) I.toModules := hI
  have hInvE : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X E :=
    _root_.SheafOfModules.IsInvertible.dual (R := X.sheaf) I.toModules
  letI : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X E := hInvE
  have hSeq :
      ((ShortComplex.mk _ _ I.sheafι_toPushforwardSubscheme).map
        (tensorLeft E)).ShortExact := by
    exact I.shortExact_tensor_toPushforwardSubscheme E
  let F : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf X :=
    ⟨E, ⟨inferInstance, inferInstance⟩⟩
  have hEval : IsIso ((ihom.ev I.toModules).app OX) :=
    _root_.SheafOfModules.isIso_evaluation_dual_of_isInvertible
      (R := X.sheaf) I.toModules
  let e₁ : E ⊗ I.sheaf ≅ OX :=
    (tensorLeft E).mapIso (HodgeAtoms.sheafToModulesIso I) ≪≫
      (β_ E I.toModules) ≪≫ asIso ((ihom.ev I.toModules).app OX)
  let e₂ : E ⊗ OX ≅ E := ρ_ E
  let e₃ : E ⊗ (Scheme.Modules.pushforward i).obj (𝟙_ I.subscheme.Modules) ≅
      (Scheme.Modules.pushforward i).obj ((Scheme.Modules.pullback i).obj E) :=
    TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.tensorPushforwardUnitIso i F ≪≫
      (Scheme.Modules.pushforward i).mapIso
        (eqToIso (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj i F))
  let T : ShortComplex X.Modules :=
    (ShortComplex.mk _ _ I.sheafι_toPushforwardSubscheme).map (tensorLeft E)
  let C : ShortComplex X.Modules := ShortComplex.mk first second hzero
  have e : T ≅ C :=
    ShortComplex.isoMk e₁ e₂ e₃
      (by
        exact
          HodgeAtoms.«ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_section_degree_nonneg.effective_cartier_degree_nonneg.euler_difference_is_divisor_length.ideal_twist_sequence.middle_exact.first_square» I hI)
      (by
        exact
          HodgeAtoms.«ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_section_degree_nonneg.effective_cartier_degree_nonneg.euler_difference_is_divisor_length.ideal_twist_sequence.middle_exact.second_square»
            I F)
  exact ShortComplex.exact_of_iso e hSeq.exact

end HodgeAtoms
