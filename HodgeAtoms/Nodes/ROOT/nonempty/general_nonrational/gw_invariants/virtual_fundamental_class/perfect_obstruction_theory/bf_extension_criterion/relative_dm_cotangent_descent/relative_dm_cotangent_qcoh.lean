module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_object
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_qcoh_affine_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_qcoh_affine_descent
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent

@[expose] public section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

universe u

/-- Every cohomology sheaf of the descended full cotangent complex of a compatible
presentation is quasi-coherent. On each scheme chart, compare the small-étale
cotangent complex with the pullback of the Zariski scheme cotangent complex
(Stacks Project, Lemma 92.26.3), whose cohomology is quasi-coherent by affine
comparison (Lemma 92.24.2). Quasi-coherent modules on a scheme's small étale
site correspond to quasi-coherent sheaves on the scheme (Proposition 35.8.9),
compatibly with pullback (Proposition 35.9.4). Flatness makes pullback commute
with cohomology. For a smooth surjective chart cover, descend those
quasi-coherent sheaves with their canonical overlap data (Proposition 35.5.2),
then recover the original
small-étale module by geometric-stalk detection (Theorem 59.29.10) after
lifting geometric points through the smooth cover. This uses fpqc descent only
for quasi-coherent sheaves on schemes. Applying étale locality gives the result
on X_et. -/
@[blueprint "relative_dm_cotangent_qcoh"]
theorem relativeDmCotangent_cohomology_isQuasicoherent
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    (P : RelativeDmCotangentPresentation f) (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))]
    (i : ℤ) :
    SheafOfModules.isQuasicoherent (ringCatSheaf
        (structureSheafCommRing X.toSchPseudofunctor))
      ((HomologicalComplexUpToQuasiIso.homologyFunctor _ (ComplexShape.up ℤ) i).obj
        (RelativeDmCotangentPresentation.cotangentObject hX hS P)) := by
  have hqc : SheafOfModules.isQuasicoherent (ringCatSheaf
      (structureSheafCommRing X.toSchPseudofunctor))
    ((HomologicalComplexUpToQuasiIso.homologyFunctor _ (ComplexShape.up ℤ) i).obj
      (RelativeDmCotangentPresentation.cotangentObject hX hS P)) := by
    let M := ((HomologicalComplexUpToQuasiIso.homologyFunctor _ (ComplexShape.up ℤ) i).obj
      (RelativeDmCotangentPresentation.cotangentObject hX hS P))
    have hLoc : ∀ U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
        IsAffineEtaleObject U → (M.over U).IsQuasicoherent := by
      intro U hU
      exact relativeDmCotangent_affineRestriction_isQuasicoherent P hX hS i U hU
    exact relativeDmCotangent_qcoherent_of_affineEtaleRestrictions X hX M hLoc
  exact hqc

end HodgeAtoms.Stack
