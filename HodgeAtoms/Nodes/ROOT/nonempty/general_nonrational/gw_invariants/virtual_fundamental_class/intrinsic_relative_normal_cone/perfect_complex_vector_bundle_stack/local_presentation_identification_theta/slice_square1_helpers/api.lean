module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.slice_square1_helpers
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.slice_square1_helpers

public noncomputable section

open CategoryTheory CategoryTheory.Limits
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

set_option backward.isDefEq.respectTransparency false

/-- Unfolding equation for `projDerivedIso`, with the same coherence choices as its
definition. -/
theorem projDerivedIso_def
    {C D B : Type w} [Category.{w} C] [Category.{w} D] [Category.{w} B]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} {H : GrothendieckTopology B}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [H.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify H AddCommGrpCat.{w}] [H.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    {T : Sheaf H CommRingCat.{w}}
    (f : Sheaf.RingedToposMorphism R S) (g : Sheaf.RingedToposMorphism S T)
    (h : Sheaf.RingedToposMorphism R T)
    (e : Sheaf.RingedToposMorphism.Iso (Sheaf.RingedToposMorphism.comp f g) h)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T))] :
    let hf := Sheaf.ringedToposTotalLeftPullback_coherence.{w}.2.1 f
    let hg := Sheaf.ringedToposTotalLeftPullback_coherence.{w}.2.1 g
    let hfg := Sheaf.ringedToposTotalLeftPullback_coherence.{w}.2.1
      (Sheaf.RingedToposMorphism.comp f g)
    let hh := Sheaf.ringedToposTotalLeftPullback_coherence.{w}.2.1 h
    letI := hf.choose
    letI := hg.choose
    letI := hfg.choose
    letI := hh.choose
    letI := hf.choose_spec
    letI := hg.choose_spec
    letI := hfg.choose_spec
    letI := hh.choose_spec
    projDerivedIso f g h e =
      (Sheaf.totalPullbackCompositionComparison f g).symm ≪≫
        Sheaf.totalPullbackTwoMorphismComparison e := by
  unfold projDerivedIso
  rfl

end HodgeAtoms.Stack
