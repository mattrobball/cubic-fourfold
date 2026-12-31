module

public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
import HodgeAtoms.Nodes.«def».chow.equivariant_chern_operations_compatible.padding
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_euler_cap_independent.foundations
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_test_point_arrow_public.projectiveBundlePoint
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_to_etale_pullback_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback
import Mathlib.AlgebraicGeometry.ResidueField

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Compare ranks over the residue field of a test point, so no global
constant-rank hypotheses are needed to lift the étale isomorphism. -/
theorem stackFiniteLocallyFree_rank_eq_of_commEtaleIso
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (M N : StackFiniteLocallyFreeModule X)
    (i : (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
          (stackFiniteLocallyFree_toEtale M) ≅
        (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
          (stackFiniteLocallyFree_toEtale N))
    (x : X.toSchPseudofunctor.CoGrothendieck) (t : x.base) :
    (M.pullback x).rank t = (N.pullback x).rank t := by
  let S := Spec (x.base.residueField t)
  let a : X.toSchPseudofunctor.CoGrothendieck :=
    ⟨S, (X.toSchPseudofunctor.map (x.base.fromSpecResidueField t).op.toLoc).toFunctor.obj x.fiber⟩
  let f : a ⟶ x := ⟨x.base.fromSpecResidueField t, 𝟙 _⟩
  let g := projectiveBundlePoint a
  let Y : StackOver S := ⟨schemeStack S, schemeStackMap (𝟙 S)⟩
  have hY : IsDeligneMumford Y.X := schemeStack_isDeligneMumford S
  have hr (F : StackFiniteLocallyFreeModule X) (y : Y.X.toSchPseudofunctor.CoGrothendieck)
      (u : y.base) : ((stackFiniteLocallyFree_pullback g F).pullback y).rank u =
        (F.pullback x).rank t := by
    let q : y.base ⟶ S := y.fiber.down.as
    let b : (Pseudofunctor.CoGrothendieck.map g).obj y ⟶ a := ⟨q, 𝟙 _⟩
    exact (stackFiniteLocallyFree_rank_hom F b u).trans
      ((stackFiniteLocallyFree_rank_hom F f (q u)).trans
        (congrArg (F.pullback x).rank (Scheme.fromSpecResidueField_apply t (q u))))
  let pull := Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
    (structureSheafCommRing Y.X.toSchPseudofunctor) (inducedEtaleRingedToposMorphism g hX hY)
  let back := SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y.X).inv
  let iso := (stackFiniteLocallyFree_toEtale_pullback_iso g hX hY M).some.symm ≪≫
    back.mapIso (pull.mapIso i) ≪≫ (stackFiniteLocallyFree_toEtale_pullback_iso g hX hY N).some
  let e := etaleIso_carrierIsoVar Y hY (stackFiniteLocallyFree_pullback g M)
    (stackFiniteLocallyFree_pullback g N) (hr M) (hr N) iso
  let y : Y.X.toSchPseudofunctor.CoGrothendieck := ⟨S, ULift.up (Discrete.mk (𝟙 S))⟩
  let u₀ : S := default
  exact (hr M y u₀).symm.trans ((stackFiniteLocallyFree_rank_eq_of_iso
    (F := stackFiniteLocallyFree_pullback g M) (G := stackFiniteLocallyFree_pullback g N)
    e y u₀).trans (hr N y u₀))

end HodgeAtoms.Stack
