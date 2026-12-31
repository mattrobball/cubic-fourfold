module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_total_test
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_etale_total

@[expose] public section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory Bicategory TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "EtaleRing" Z:max =>
  ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor Z))

/-- Étale pullback of the full relative cotangent complex is the full cotangent
complex of the étale chart over the same base. -/
@[blueprint "relative_dm_cotangent_etale"]
theorem relativeDmCotangent_etale_isIso
    {X Y S : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (hS : IsAlgebraicStack S) (f : StackInGroupoids.Hom X S)
    (g : StackInGroupoids.Hom Y X) (_ : IsRepresentableWith (HoldsViaSome @Etale) g)
    (A : RelativeDmCotangentPresentation f) (B : RelativeDmCotangentPresentation (g.vcomp f))
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing X))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing Y))] :
    IsIso (RelativeDmCotangentDescent (X := X) (S := S) (X' := Y) (S' := S)
      hX hY hS hS f (g.vcomp f) g (𝟙 S.toSchPseudofunctor)
      (Bicategory.rightUnitor (a := Y.toSchPseudofunctor) (b := S.toSchPseudofunctor)
        (g.vcomp f)).symm A B).val := by
  unfold RelativeDmCotangentDescent
  dsimp only
  have hP := fun (B' : RelativeDmCotangentPresentation (g.vcomp f))
      (P : RelativeDmCotangentPresentationMap A B' g (𝟙 S.toSchPseudofunctor)
      (Bicategory.rightUnitor (a := Y.toSchPseudofunctor) (b := S.toSchPseudofunctor)
        (g.vcomp f)).symm) =>
    RelativeDmCotangentPresentationMap.cotangentMap_isIso_of_totalBaseChangeIsIso P hX hY hS hS
      (RelativeDmCotangentPresentationMap.totalBaseChangeIsIso_of_etale hX hY hS f g ‹_› P)
  infer_instance

end HodgeAtoms.Stack
