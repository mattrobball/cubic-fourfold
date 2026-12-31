module
public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.Modules.IdealSheaf
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
import TauCeti.AlgebraicGeometry.LineBundle.Dual



public section

open AlgebraicGeometry CategoryTheory MonoidalCategory MonoidalClosed

namespace HodgeAtoms

/-- For an invertible ideal sheaf `I` on a scheme `X`, the map from the structure sheaf
to the dual of `I` sending a local section to multiplication on `I` is a monomorphism. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_section_degree_nonneg.effective_cartier_degree_nonneg.euler_difference_is_divisor_length.ideal_twist_sequence.first_mono"]
theorem «ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_section_degree_nonneg.effective_cartier_degree_nonneg.euler_difference_is_divisor_length.ideal_twist_sequence.first_mono»
    {X : Scheme} (I : X.IdealSheafData)
    (hI : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X I.toModules) :
    let OX : X.Modules := SheafOfModules.unit X.ringCatSheaf
    let O_D : X.Modules := SheafOfModules.dual I.toModules
    let inclusion : I.toModules ⟶ OX :=
      Scheme.Modules.fullyFaithfulToPresheafOfModules.preimage I.toSubmodule.ι
    let first : OX ⟶ O_D :=
      MonoidalClosed.curry' inclusion
    Mono first := by
  intro OX O_D inclusion first
  letI : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X I.toModules := hI
  letI : TauCeti.SheafOfModules.IsInvertible (R := X.ringCatSheaf) I.toModules := hI
  let L : TauCeti.AlgebraicGeometry.InvertibleSheaf X := ⟨I.toModules, hI⟩
  let E := TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorRightDualEquivalence L
  let e : O_D ⊗ I.toModules ≅ 𝟙_ X.Modules :=
    (β_ O_D I.toModules) ≪≫
      TauCeti.AlgebraicGeometry.InvertibleSheaf.evaluationDualIsoSheaf L
  have hE : E.inverse = MonoidalCategory.tensorRight I.toModules := by
    change (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorRightDualEquivalence L).inverse = _
    rw [TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorRightDualEquivalence_inverse]
  have hinc : Mono inclusion := by
    dsimp [inclusion]
    exact (SheafOfModules.forget X.ringCatSheaf).mono_of_mono_map
      (inferInstanceAs (Mono I.toSubmodule.ι))
  let evOD : I.toModules ⊗ O_D ⟶ OX :=
    (ihom.ev I.toModules).app OX
  have he : e.hom = (β_ O_D I.toModules).hom ≫ evOD := by
    simp [e, evOD, OX,
      TauCeti.AlgebraicGeometry.InvertibleSheaf.evaluationDualIsoSheaf_hom, L]
  have hcomp : (λ_ I.toModules).inv ≫ (first ▷ I.toModules) ≫ e.hom = inclusion := by
    rw [he]
    rw [← Category.assoc (first ▷ I.toModules) (β_ O_D I.toModules).hom evOD]
    rw [BraidedCategory.braiding_naturality_left first I.toModules]
    rw [Category.assoc (β_ OX I.toModules).hom (I.toModules ◁ first) evOD]
    rw [← Category.assoc (λ_ I.toModules).inv (β_ OX I.toModules).hom
      ((I.toModules ◁ first) ≫ evOD)]
    erw [leftUnitor_inv_braiding]
    dsimp [first]
    erw [MonoidalClosed.whiskerLeft_curry'_ihom_ev_app inclusion]
    simp
  have hpost : Mono (first ▷ I.toModules ≫ e.hom) := by
    apply (CategoryTheory.mono_comp_iff_of_isIso (λ_ I.toModules).inv _).mp
    simpa [hcomp] using hinc
  have hmapTensor : Mono (first ▷ I.toModules) := by
    exact (CategoryTheory.mono_comp_iff_of_mono (first ▷ I.toModules) e.hom).mp hpost
  have hmap : Mono (E.inverse.map first) := by
    rw [hE]
    simpa using hmapTensor
  exact E.inverse.mono_of_mono_map hmap

end HodgeAtoms
