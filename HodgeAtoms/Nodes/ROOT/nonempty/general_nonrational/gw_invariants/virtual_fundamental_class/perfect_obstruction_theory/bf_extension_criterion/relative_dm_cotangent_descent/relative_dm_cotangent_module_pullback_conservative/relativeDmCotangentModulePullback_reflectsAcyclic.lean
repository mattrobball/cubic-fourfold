module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child4_mu_comm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.stack_identity_representable
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_descent_object
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_module_pullback_conservative.relativeDmCotangentModulePullback_faithful
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts

public section

namespace HodgeAtoms.Stack

open CategoryTheory Bicategory TauCeti.AlgebraicGeometry HomologicalComplex Limits MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "EtaleRing" X:max =>
  ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X))

/-- The degreewise module pullback along the augmentation of the Cech presentation
detects acyclicity of complexes with flat terms: a complex is acyclic as soon as its
degreewise pullback is. -/
@[blueprint "relative_dm_cotangent_module_pullback_conservative.reflects_acyclic"]
theorem relativeDmCotangentModulePullback_reflectsAcyclic
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (a : SmoothAtlas X.toSchPseudofunctor)
    (M : CochainComplex (SheafOfModules.{u + 1} (EtaleRing X)) ℤ)
    (hMflat : ∀ i, Flat.{u + 1} (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X))
      (M.X i)) :
    letI : (Sheaf.modulePullback _ _
        (relativeCotangentAugmentation hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
          (stackIdentity_isRepresentable X) a hX)).Additive :=
      (CategoryTheory.Sheaf.flatKFlatCochainPullbackMuCommAdditiveAux _ _
        (relativeCotangentAugmentation hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
          (stackIdentity_isRepresentable X) a hX))
    (((Sheaf.modulePullback _ _
      (relativeCotangentAugmentation hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
        (stackIdentity_isRepresentable X) a hX)).mapHomologicalComplex (ComplexShape.up ℤ)).obj M).Acyclic →
      M.Acyclic := by
  intro hM
  let F := Sheaf.modulePullback
    (R := structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)) _
    (relativeCotangentAugmentation hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
      (stackIdentity_isRepresentable X) a hX)
  letI : F.Additive :=
    CategoryTheory.Sheaf.flatKFlatCochainPullbackMuCommAdditiveAux.{u + 1} _ _ _
  letI : F.Faithful := relativeDmCotangentModulePullback_faithful hX a
  rw [HomologicalComplex.acyclic_iff]
  intro i
  have hi := hM i
  change ((M.sc i).map F).Exact at hi
  exact Functor.reflects_exact_of_faithful F _ hi

end HodgeAtoms.Stack
