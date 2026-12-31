module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.smooth_derived_restriction_composition_public.smoothDerivedRestrictionComposition
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.qc_derived_subcategory

import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.smooth_restriction_modules
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.smooth_restriction_derived_reduction

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

variable {P X Z : StackInGroupoids.{u}}
  (p : P.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
  (q : X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
  (hq : IsRepresentableWith (HoldsViaSome @Smooth) q)
  (hpq : IsRepresentableWith (HoldsViaSome @Smooth) (p ≫ q))
  (hX : IsDeligneMumford X) (hP : IsDeligneMumford P)
  [HasDerivedCategory.{u + 1} (DifferentialStackModules X)]
  [HasDerivedCategory.{u + 1} (DifferentialStackModules P)]


/-- The section-pair comparison is invertible for complexes with
quasi-coherent cohomology when the first map is representable smooth. -/
@[blueprint "smooth_derived_restriction_composition_is_iso"]
theorem smoothDerivedRestrictionComposition_isIso
    (_hp : IsRepresentableWith (HoldsViaSome @Smooth) p)
    (E : (chartQcDerivedSubcategory Z.toSchPseudofunctor @Smooth).FullSubcategory) :
    IsIso ((smoothDerivedRestrictionComposition p q hq hpq hX hP).app E.obj) := by
  exact smoothDerivedRestrictionComposition_of_modules p q hq hpq hX hP
    (smoothRestrictionComposition_eta_isIso_of_isQuasicoherent p q hq hpq hX hP) _hp E

end HodgeAtoms.Stack
