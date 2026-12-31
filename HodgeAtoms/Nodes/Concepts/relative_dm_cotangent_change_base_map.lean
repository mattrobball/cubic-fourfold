module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmDerivedPullbackIdentityIso

public noncomputable section

open CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The canonical morphism of relative cotangent complexes for a change of
base with identity on the Deligne–Mumford source, on compatible presentations. -/
@[blueprint "relative_dm_cotangent_change_base_map"]
def relativeDmCotangentChangeBaseMap {X B S : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom X S} {g : StackInGroupoids.Hom X B}
    {A : RelativeDmCotangentPresentation f} {G : RelativeDmCotangentPresentation g}
    (h : StackInGroupoids.Hom B S) (e : (𝟙 X.toSchPseudofunctor) ≫ f ≅ g ≫ h)
    (P : RelativeDmCotangentPresentationMap (X := X) (S := S) (X' := X) (S' := B)
      A G (𝟙 X.toSchPseudofunctor) h e)
    (hX : IsDeligneMumford X) (hB : IsAlgebraicStack B) (hS : IsAlgebraicStack S)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))] :
    A.cotangentObject hX hS ⟶ G.cotangentObject hX hB :=
  (dmDerivedPullbackIdentityIso X hX).inv.app (A.cotangentObject hX hS) ≫
    P.cotangentMap hX hX hS hB

end HodgeAtoms.Stack
