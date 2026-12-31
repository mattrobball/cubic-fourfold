module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.slice_square1_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.slice_square1_helpers.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence

public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

set_option backward.isDefEq.respectTransparency false

/-- The composite derived pullback comparison of `projDerivedIso` is monoidal. -/
theorem projDerivedIso_isMonoidal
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
    letI := derived_monoidal_structure R
    letI := derived_monoidal_structure S
    letI := derived_monoidal_structure T
    letI := derived_symmetric_monoidal_tensor R
    letI := derived_symmetric_monoidal_tensor S
    letI := derived_symmetric_monoidal_tensor T
    letI : (Sheaf.ringedToposTotalLeftPullback R S f).LaxMonoidal :=
      (Sheaf.pullback_symmetric_monoidal R S f).toLaxMonoidal
    letI : (Sheaf.ringedToposTotalLeftPullback S T g).LaxMonoidal :=
      (Sheaf.pullback_symmetric_monoidal S T g).toLaxMonoidal
    letI : (Sheaf.ringedToposTotalLeftPullback R T
        (Sheaf.RingedToposMorphism.comp f g)).LaxMonoidal :=
      (Sheaf.pullback_symmetric_monoidal R T
        (Sheaf.RingedToposMorphism.comp f g)).toLaxMonoidal
    letI : (Sheaf.ringedToposTotalLeftPullback R T h).LaxMonoidal :=
      (Sheaf.pullback_symmetric_monoidal R T h).toLaxMonoidal
    NatTrans.IsMonoidal (projDerivedIso f g h e).hom := by
  letI := derived_monoidal_structure R
  letI := derived_monoidal_structure S
  letI := derived_monoidal_structure T
  letI := derived_symmetric_monoidal_tensor R
  letI := derived_symmetric_monoidal_tensor S
  letI := derived_symmetric_monoidal_tensor T
  letI : (Sheaf.ringedToposTotalLeftPullback R S f).LaxMonoidal :=
    (Sheaf.pullback_symmetric_monoidal R S f).toLaxMonoidal
  letI : (Sheaf.ringedToposTotalLeftPullback S T g).LaxMonoidal :=
    (Sheaf.pullback_symmetric_monoidal S T g).toLaxMonoidal
  letI : (Sheaf.ringedToposTotalLeftPullback R T
      (Sheaf.RingedToposMorphism.comp f g)).LaxMonoidal :=
    (Sheaf.pullback_symmetric_monoidal R T
      (Sheaf.RingedToposMorphism.comp f g)).toLaxMonoidal
  letI : (Sheaf.ringedToposTotalLeftPullback R T h).LaxMonoidal :=
    (Sheaf.pullback_symmetric_monoidal R T h).toLaxMonoidal
  have hf := Sheaf.ringedToposTotalLeftPullback_coherence.{w}.2.1 (R := R) (S := S) f
  have hg := Sheaf.ringedToposTotalLeftPullback_coherence.{w}.2.1 (R := S) (S := T) g
  have hfg := Sheaf.ringedToposTotalLeftPullback_coherence.{w}.2.1
    (R := R) (S := T) (Sheaf.RingedToposMorphism.comp f g)
  have hh := Sheaf.ringedToposTotalLeftPullback_coherence.{w}.2.1 (R := R) (S := T) h
  letI := hf.choose
  letI := hg.choose
  letI := hfg.choose
  letI := hh.choose
  letI := hf.choose_spec
  letI := hg.choose_spec
  letI := hfg.choose_spec
  letI := hh.choose_spec
  let e1 : Sheaf.ringedToposTotalLeftPullback R T
      (Sheaf.RingedToposMorphism.comp f g) ≅
      Sheaf.ringedToposTotalLeftPullback R S f ⋙
        Sheaf.ringedToposTotalLeftPullback S T g :=
    Sheaf.totalPullbackCompositionComparison f g
  let e2 : Sheaf.ringedToposTotalLeftPullback R T
      (Sheaf.RingedToposMorphism.comp f g) ≅
      Sheaf.ringedToposTotalLeftPullback R T h :=
    Sheaf.totalPullbackTwoMorphismComparison e
  haveI : NatTrans.IsMonoidal e1.hom :=
    Sheaf.pullback_monoidal_coherence.{w}.2.1 f g
  haveI : NatTrans.IsMonoidal e2.hom :=
    Sheaf.pullback_monoidal_coherence.{w}.2.2 e
  rw [projDerivedIso_def (f := f) (g := g) (h := h) (e := e)]
  change NatTrans.IsMonoidal (e1.symm ≪≫ e2).hom
  dsimp only [Iso.trans_hom, Iso.symm_hom]
  infer_instance

end HodgeAtoms.Stack
