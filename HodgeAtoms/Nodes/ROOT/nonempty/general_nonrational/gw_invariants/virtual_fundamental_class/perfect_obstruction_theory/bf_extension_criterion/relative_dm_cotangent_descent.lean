module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_refinement_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_affine
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement_public.relativeDmCotangentCommonRefinement
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmDerivedPullbackIdentityIso
public import Mathlib.Algebra.Category.Grp.Zero
public import TauCeti.CategoryTheory.Sites.CommRingCat

@[expose] public noncomputable section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory Bicategory TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "EtaleRing" Z:max =>
  ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor Z))

set_option maxHeartbeats 2400000 in
set_option backward.isDefEq.respectTransparency false in
/-- The full relative cotangent complexes of the two maps and their comparison
over an invertibly commuting square. The complexes are descended from the
polynomial resolutions on the total Čech sites. Compute the comparison on a
compatible refinement, then transport back by the refinement isomorphism. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent"]
def RelativeDmCotangentDescent
    {X S X' S' : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S')
    (f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor) (f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor)
    (g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor) (h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (e : g ≫ f ≅ f' ≫ h)
    (A : RelativeDmCotangentPresentation f) (A' : RelativeDmCotangentPresentation f')
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing X))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing X'))] :
    let L := A.cotangentObject hX hS
    let L' := A'.cotangentObject hX' hS'
    { _comparison : (dmStackDerivedPullback g hX hX').obj L ⟶ L' //
        HasCotangentAffineRestrictions f hX L ∧ HasCotangentAffineRestrictions f' hX' L' } := by
  let H := relativeDmCotangentCommonRefinement A A' g h e
  let B := H.choose
  let P := H.choose_spec.1.some
  let Q := H.choose_spec.2.choose
  letI : AlgebraicGeometry.Flat Q.baseMap := H.choose_spec.2.choose_spec.1
  let i := (dmDerivedPullbackIdentityIso X' hX').inv.app (A'.cotangentObject hX' hS')
  letI : IsIso (Q.cotangentMap hX' hX' hS' hS') :=
    relativeDmCotangentRefinement_isIso Q H.choose_spec.2.choose_spec.2 hX' hS'
  let r : A'.cotangentObject hX' hS' ⟶ B.cotangentObject hX' hS' :=
    i ≫ Q.cotangentMap hX' hX' hS' hS'
  letI : IsIso r := by dsimp only [r, i]; infer_instance
  exact ⟨P.cotangentMap hX hX' hS hS' ≫ inv r,
    relativeDmCotangent_hasAffineRestrictions A hX hS,
    relativeDmCotangent_hasAffineRestrictions A' hX' hS'⟩

end HodgeAtoms.Stack
