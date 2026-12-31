module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.recovered_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.trace_property_shift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.isFiniteLocallyFree_flat
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] HasDerivedCategory.standard _root_.Child1 derived_monoidal_structure derived_symmetric_monoidal_tensor
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false


local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Der[" X "]" => DerivedCategory (DifferentialStackModules X)



open TauCeti.SheafOfModules (ringCatSheaf)

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
/-- The degree-zero test composite before tensor contraction represents a unique
ordinary map from the pulled-back differentials into the pulled-back ideal. -/
theorem dmTraceKernel_zero_map
    {Y U P T : StackInGroupoids.{0}}
    (hY : IsDeligneMumford Y) (hU : IsDeligneMumford U)
    (hP : IsDeligneMumford P) (hT : IsDeligneMumford T)
    (F : StackInGroupoids.Hom U Y) (r : StackInGroupoids.Hom P U)
    (t : StackInGroupoids.Hom P T)
    (Ω : DifferentialStackModules Y) (J : DifferentialStackModules T)
    (hΩ : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[Y])) Ω) :
    let f := r.vcomp F
    let L := dmStackDerivedPullback f hY hP
    let Lr := dmStackDerivedPullback r hU hP
    let Lt := dmStackDerivedPullback t hT hP
    let S := DerivedCategory.singleFunctor (DifferentialStackModules P) 0
    let D := (DerivedCategory.singleFunctor (DifferentialStackModules Y) 0).obj Ω
    let A := (DerivedCategory.singleFunctor (DifferentialStackModules U) 0).obj
      (dmModulePullbackObj hY hU F Ω)
    let B := (DerivedCategory.singleFunctor (DifferentialStackModules T) 0).obj J
    let d : L.obj D ⟶ Lr.obj A :=
      (dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose hY hU hP F r).hom.app D ≫
        Lr.map (ringedToposSinglePullbackComparison
          (inducedEtaleRingedToposMorphism F hY hU) 0 Ω)
    ∀ β : Lr.obj A ⟶ Lt.obj B,
      ∃! φ : dmModulePullbackObj hY hP f Ω ⟶ dmModulePullbackObj hT hP t J,
        ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism f hY hP) 0 Ω ≫
          S.map φ = d ≫ β ≫
            ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism t hT hP) 0 J := by
  intro f L Lr Lt S D A B d β
  let m := ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism f hY hP) 0 Ω
  have hm : IsIso m := singlePullbackIsIsoOfFlat (Ret[Y]) (Ret[P])
    (inducedEtaleRingedToposMorphism f hY hP) Ω (isFiniteLocallyFree_flat (Ret[Y]) Ω hΩ) 0
  let b : L.obj D ⟶ S.obj (dmModulePullbackObj hT hP t J) := d ≫ β ≫
    ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism t hT hP) 0 J
  refine ⟨S.preimage (inv m ≫ b), ?_, ?_⟩
  · change m ≫ S.map (S.preimage (inv m ≫ b)) = b
    rw [Functor.map_preimage, IsIso.hom_inv_id_assoc]
  · intro φ h
    apply S.map_injective
    apply (cancel_epi m).mp
    rw [Functor.map_preimage, IsIso.hom_inv_id_assoc]
    exact h

end HodgeAtoms.Stack
