module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.test_pairing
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

@[blueprint "HodgeAtoms.Stack.dmTraceKernel_test_coevaluation"]
theorem dmTraceKernel_test_coevaluation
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
    letI : ExactPairing V (Lr.obj A) :=
      (@traceKernel_test_pairing Y U P F r hY hU hP Ω TY hΩ hTY pair).choose
    η_ V (Lr.obj A) = Functor.LaxMonoidal.ε L ≫ L.map (η_ T D) ≫
      Functor.OplaxMonoidal.δ L T D ≫ (v ⊗ₘ d) := by
  intro f L Lr V A T D v d
  letI : L.Braided := pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism f hY hP)
  refine (@traceKernel_test_pairing Y U P F r hY hU hP Ω TY hΩ hTY pair).choose_spec.trans ?_
  rw [Functor.mapExactPairing_coevaluation, Category.assoc, Category.assoc, tensorHom_def']

end HodgeAtoms.Stack
