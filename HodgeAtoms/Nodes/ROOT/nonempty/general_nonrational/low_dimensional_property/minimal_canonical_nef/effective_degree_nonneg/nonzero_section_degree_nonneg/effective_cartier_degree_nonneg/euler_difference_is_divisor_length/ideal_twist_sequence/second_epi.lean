module

public meta import HodgeAtoms.Blueprint.Attr

public import Hironaka.Scheme.Modules.IdealSheaf
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.Basic.Complex.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.TensorSequence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_section_degree_nonneg.effective_cartier_degree_nonneg.euler_difference_is_divisor_length.ideal_twist_sequence.child2
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.line_bundle_cohomology.cubic_hypersurface_twist_exact_sequence.projection_unit_square

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory MonoidalClosed

namespace HodgeAtoms

/-- For every proper scheme `X` over `ℂ` of dimension at most one and invertible ideal sheaf
`I ⊆ O_X`, let `O_X` be the unit module, let `O_X(D)` be the internal module Hom of
`I.toModules` into `O_X`, let `i` be the closed immersion defined by `I`, let `inclusion` be the
canonical map `I.toModules ⟶ O_X`, and define `first` as the curry of `(ρ_ I).hom ≫ inclusion`
and `second` as the unit map `O_X(D) ⟶ i_* i^* O_X(D)` from the pullback-pushforward adjunction.
The indicated property of this sequence holds. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_section_degree_nonneg.effective_cartier_degree_nonneg.euler_difference_is_divisor_length.ideal_twist_sequence.second_epi"]
theorem «ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_section_degree_nonneg.effective_cartier_degree_nonneg.euler_difference_is_divisor_length.ideal_twist_sequence.second_epi»
    {X : Scheme.{0}} (π : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper π]
    (hdim : topologicalKrullDim X ≤ 1) (I : X.IdealSheafData)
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
    Epi second := by
  show Epi ((Scheme.Modules.pullbackPushforwardAdjunction I.subschemeι).unit.app
    ((ihom I.toModules).obj (SheafOfModules.unit X.ringCatSheaf)))
  letI : X.Over (Spec (CommRingCat.of ℂ)) := ⟨π⟩
  letI : IsProper (X ↘ Spec (CommRingCat.of ℂ)) := by
    change IsProper π
    infer_instance
  set L := (ihom I.toModules).obj (SheafOfModules.unit X.ringCatSheaf) with hL
  haveI hInv : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X L :=
    HodgeAtoms.«ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_section_degree_nonneg.effective_cartier_degree_nonneg.euler_difference_is_divisor_length.ideal_twist_sequence.child2» X hdim I hI
  obtain ⟨e, hsq⟩ := HodgeAtoms.tensorPushforwardUnit_comorphism_square I.subschemeι L
  haveI : IsIso e.hom := e.isIso_hom
  have hBig : Epi (L ◁ I.toPushforwardSubscheme) :=
    (I.shortExact_tensor_toPushforwardSubscheme L).epi_g
  rw [I.toPushforwardSubscheme_def] at hBig
  have h3 : Epi ((ρ_ L).hom ≫ (Scheme.Modules.pullbackPushforwardAdjunction
      I.subschemeι).unit.app L) := by
    rw [← hsq]
    exact (epi_comp_iff_of_isIso _ _).mpr hBig
  exact (epi_comp_iff_of_epi (ρ_ L).hom _).mp h3

end HodgeAtoms
