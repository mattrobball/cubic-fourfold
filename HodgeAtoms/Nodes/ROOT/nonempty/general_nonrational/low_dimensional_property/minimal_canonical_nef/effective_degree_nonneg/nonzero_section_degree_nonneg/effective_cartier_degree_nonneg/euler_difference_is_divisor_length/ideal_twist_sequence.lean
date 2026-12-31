module
public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.Modules.IdealSheaf
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.Basic.Complex.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.TensorSequence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_section_degree_nonneg.effective_cartier_degree_nonneg.euler_difference_is_divisor_length.ideal_twist_sequence.child2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_section_degree_nonneg.effective_cartier_degree_nonneg.euler_difference_is_divisor_length.ideal_twist_sequence.child3
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_section_degree_nonneg.effective_cartier_degree_nonneg.euler_difference_is_divisor_length.ideal_twist_sequence.middle_exact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_section_degree_nonneg.effective_cartier_degree_nonneg.euler_difference_is_divisor_length.ideal_twist_sequence.second_epi
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_section_degree_nonneg.effective_cartier_degree_nonneg.euler_difference_is_divisor_length.ideal_twist_sequence.first_mono



public section

open AlgebraicGeometry CategoryTheory MonoidalCategory MonoidalClosed

namespace HodgeAtoms

/-- On a proper complex scheme of dimension at most one, let the ideal of the closed
subscheme be invertible as an `O_X`-module. The twist `O_X(D)` is the actual internal
`O_X`-module Hom from `I.toModules` to `O_X`. The first arrow is the adjoint of the ideal
inclusion, so after uncurrying it is the map `I ⊗ O_X → O_X` given by multiplication. The second
arrow is the canonical restriction map to the closed subscheme, followed by pushforward. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_section_degree_nonneg.effective_cartier_degree_nonneg.euler_difference_is_divisor_length.ideal_twist_sequence"]
theorem «ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_section_degree_nonneg.effective_cartier_degree_nonneg.euler_difference_is_divisor_length.ideal_twist_sequence»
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
    MonoidalClosed.uncurry first = (ρ_ I.toModules).hom ≫ inclusion ∧
      TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X O_D ∧
      ∃ hzero : first ≫ second = 0,
        (ShortComplex.mk first second hzero).ShortExact := by
  letI : X.Over (Spec (CommRingCat.of ℂ)) := ⟨π⟩
  letI : IsProper (X ↘ Spec (CommRingCat.of ℂ)) := by
    change IsProper π
    infer_instance
  refine ⟨MonoidalClosed.uncurry_curry _, ?_, ?_⟩
  · exact HodgeAtoms.«ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_section_degree_nonneg.effective_cartier_degree_nonneg.euler_difference_is_divisor_length.ideal_twist_sequence.child2» X hdim I hI
  · have _hIdeal := I.shortExact_toPushforwardSubscheme
    exact ⟨HodgeAtoms.«ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_section_degree_nonneg.effective_cartier_degree_nonneg.euler_difference_is_divisor_length.ideal_twist_sequence.child3» π hdim I hI, by
      apply ShortComplex.ShortExact.mk'
      · exact HodgeAtoms.«ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_section_degree_nonneg.effective_cartier_degree_nonneg.euler_difference_is_divisor_length.ideal_twist_sequence.middle_exact» I hI _
      · exact HodgeAtoms.«ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_section_degree_nonneg.effective_cartier_degree_nonneg.euler_difference_is_divisor_length.ideal_twist_sequence.first_mono» I hI
      · exact HodgeAtoms.«ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_section_degree_nonneg.effective_cartier_degree_nonneg.euler_difference_is_divisor_length.ideal_twist_sequence.second_epi» π hdim I hI⟩

end HodgeAtoms
