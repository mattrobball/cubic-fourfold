module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.square_iso
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.equality_iso_refl.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.split_transpose
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.pullback_top_homology

open CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- For a section i of a, factorization of d after identifying Li*La* with
the identity gives a factorization of every evaluation of La*d into i_*N. -/
public theorem affineObstruction_section_transpose
    {U T : StackInGroupoids.{u}} (hU : IsDeligneMumford U) (hT : IsDeligneMumford T)
    [HasDerivedCategory.{u + 1} (DifferentialStackModules U)]
    [HasDerivedCategory.{u + 1} (DifferentialStackModules T)]
    (i : StackInGroupoids.Hom U T) (a : StackInGroupoids.Hom T U)
    (ha : i.vcomp a = Pseudofunctor.StrongTrans.id U.toSchPseudofunctor)
    {L : DerivedCategory (DifferentialStackModules U)}
    {B : DerivedCategory (DifferentialStackModules T)}
    (hL : L.IsLE 0) (hB : B.IsLE 0)
    (f : (dmStackDerivedPullback a hU hT).obj L ⟶ B)
    {N : DifferentialStackModules U}
    (d : L ⟶ (DerivedCategory.singleFunctor _ 0).obj N)
    (b : (dmStackDerivedPullback i hT hU).obj B ⟶ (DerivedCategory.singleFunctor _ 0).obj N)
    (h : (dmDerivedPullbackSectionIso hU hT (d := i) (g := a) ha L).hom ≫ d =
      (dmStackDerivedPullback i hT hU).map f ≫ b) :
    let φ := inducedEtaleRingedToposMorphism a hU hT
    let ψ := inducedEtaleRingedToposMorphism i hT hU
    ∀ v : (modulePullback _ _ φ).obj N ⟶ (moduleDirectImage ψ).obj N,
      ∃ ω : B ⟶ (DerivedCategory.singleFunctor _ 0).obj ((moduleDirectImage ψ).obj N),
        (dmStackDerivedPullback a hU hT).map d ≫ ringedToposSinglePullbackComparison φ 0 N ≫
          (DerivedCategory.singleFunctor _ 0).map v = f ≫ ω := by
  intro φ ψ v
  let P := dmStackDerivedPullback a hU hT
  let Q := dmStackDerivedPullback i hT hU
  let E := (DerivedCategory.singleFunctor (DifferentialStackModules U) 0).obj N
  let e := dmDerivedPullbackSectionIso hU hT (d := i) (g := a) ha E
  have hn : Q.map (P.map d) ≫ e.hom = Q.map f ≫ b := by
    rw [← h]
    let c := dmDerivedPullbackCompIso a i hU hT hU
    apply (cancel_epi (c.hom.app L)).mp
    have hc : c.hom.app L ≫ Q.map (P.map d) =
        (dmStackDerivedPullback (i.vcomp a) hU hU).map d ≫ c.hom.app E :=
      (c.hom.naturality d).symm
    dsimp only [e, E, c] at hc ⊢
    rw [← Category.assoc, hc, Category.assoc, dmDerivedPullbackSectionIso_hom,
      ← Category.assoc (dmDerivedPullbackCompIso a i hU hT hU |>.hom.app L),
      dmDerivedPullbackSectionIso_hom, ← Category.assoc,
      dmStackDerivedPullbackEqualityAppIso_naturality, Category.assoc, Category.assoc,
      (dmDerivedPullbackIdentityIso U hU).hom.naturality d]
    rfl
  let k := ringedToposSinglePullbackComparison φ 0 N
  let m := ringedToposSinglePullbackComparison ψ 0 ((modulePullback _ _ φ).obj N)
  have hP := (derivedPullbackTopHomology_isIso φ L 0 hL).choose
  rw [← Category.assoc]
  refine affineObstruction_transpose ψ hP hB f (P.map d ≫ k)
    (b ≫ e.inv ≫ Q.map k ≫ m) ?_ v
  change Q.map (P.map d ≫ k) ≫ m = Q.map f ≫ b ≫ e.inv ≫ Q.map k ≫ m
  rw [Q.map_comp, Category.assoc, ← Category.assoc (Q.map f), ← hn,
    Category.assoc, Iso.hom_inv_id_assoc]

end HodgeAtoms.Stack
