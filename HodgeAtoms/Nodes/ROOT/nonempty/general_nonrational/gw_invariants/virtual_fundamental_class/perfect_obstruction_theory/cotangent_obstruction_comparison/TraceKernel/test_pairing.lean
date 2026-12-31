module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification_public.dmModulePullbackObj
public import TauCeti.CategoryTheory.Monoidal.Rigid.Functor
import TauCeti.CategoryTheory.Monoidal.Rigid.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.trace_property_shift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.isFiniteLocallyFree_flat

public section
namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
set_option backward.isDefEq.respectTransparency false
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "S₀[" X "]" => DerivedCategory.singleFunctor (DifferentialStackModules X) 0

/-- Transport one pairing on the target to every test curve, recording the coevaluation. -/
theorem traceKernel_test_pairing
    {Y U P : StackInGroupoids.{0}} (F : StackInGroupoids.Hom U Y)
    (r : StackInGroupoids.Hom P U) (hY : IsDeligneMumford Y)
    (hU : IsDeligneMumford U) (hP : IsDeligneMumford P)
    (Ω TY : DifferentialStackModules Y)
    (hΩ : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[Y])) Ω)
    (hTY : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[Y])) TY)
    [pair : ExactPairing ((S₀[Y]).obj TY) ((S₀[Y]).obj Ω)] :
    let f := r.vcomp F
    let L := dmStackDerivedPullback f hY hP
    let Lr := dmStackDerivedPullback r hU hP
    let V := (S₀[P]).obj (dmModulePullbackObj hY hP f TY)
    let A := (S₀[U]).obj (dmModulePullbackObj hY hU F Ω)
    let T := (S₀[Y]).obj TY
    let D := (S₀[Y]).obj Ω
    letI : L.Braided := pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism f hY hP)
    letI := L.mapExactPairing T D
    let v : L.obj T ⟶ V := ringedToposSinglePullbackComparison
      (inducedEtaleRingedToposMorphism f hY hP) 0 TY
    let d : L.obj D ⟶ Lr.obj A :=
      (dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose hY hU hP F r).hom.app D ≫
        Lr.map (ringedToposSinglePullbackComparison
          (inducedEtaleRingedToposMorphism F hY hU) 0 Ω)
    ∃ p : ExactPairing V (Lr.obj A), @ExactPairing.coevaluation _ _ _ V (Lr.obj A) p =
      η_ (L.obj T) (L.obj D) ≫ (L.obj T) ◁ d ≫ v ▷ (Lr.obj A) := by
  intro f L Lr V A T D v d
  have hv : IsIso v := singlePullbackIsIsoOfFlat (Ret[Y]) (Ret[P])
    (inducedEtaleRingedToposMorphism f hY hP) TY (isFiniteLocallyFree_flat (Ret[Y]) TY hTY) 0
  have ho : IsIso (ringedToposSinglePullbackComparison
      (inducedEtaleRingedToposMorphism F hY hU) 0 Ω) :=
    singlePullbackIsIsoOfFlat (Ret[Y]) (Ret[U])
      (inducedEtaleRingedToposMorphism F hY hU) Ω (isFiniteLocallyFree_flat (Ret[Y]) Ω hΩ) 0
  have hd : IsIso d := by
    dsimp only [d]
    infer_instance
  letI : L.Braided := pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism f hY hP)
  letI := L.mapExactPairing T D
  exact ⟨exactPairingCongr (asIso v).symm (asIso d).symm,
    TauCeti.exactPairingCongr_coevaluation (asIso v).symm (asIso d).symm⟩

end HodgeAtoms.Stack
