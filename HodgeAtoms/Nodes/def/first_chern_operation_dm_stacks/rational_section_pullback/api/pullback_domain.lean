module
import all HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_public.pullback
public section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

theorem rationalSectionRepresentative.pullback_domain
    {X Y : StackInGroupoids.{u}}
    (φ : StackInGroupoids.Hom X Y)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (L : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor))
    (fPts : dmFiniteTypeProperStacks.points X → dmFiniteTypeProperStacks.points Y)
    (hfPts : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology X)
      (dmFiniteTypeProperStacks.pointsTopology Y) fPts)
    (hfPtsEq : ∀ (T : AlgebraicGeometry.Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) X) (s : T),
      fPts (dmFiniteTypeProperStacks.pointOfScheme X T t s) =
        dmFiniteTypeProperStacks.pointOfScheme Y T (Pseudofunctor.StrongTrans.vcomp t φ) s)
    (hPullDense : ∀ A : Set (dmFiniteTypeProperStacks.points Y),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology Y) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology Y) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology X) (fPts ⁻¹' A))
    (r : rationalSectionRepresentative Y L) :
    (rationalSectionRepresentative.pullback φ hX hY L fPts hfPts hfPtsEq hPullDense r).1.1 =
      fPts ⁻¹' r.1.1 := by
  rfl

end HodgeAtoms.Stack
