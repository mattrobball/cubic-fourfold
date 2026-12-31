module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_restricted_action_groupoid_iso
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition_public.EquivariantVectorBundlePresentation
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands_public.SplitTorusWeightSummandsObjData
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_equivariant_inclusion_public.coordinateIsogeny
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_equivariant_inclusion_public.underlyingInclusion
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

set_option quotPrecheck false in
local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2

/-- A two-term equivariant presentation of the moving part of a complex `K` on a stack `F` with
the trivial action of a rank-one split torus: descent of `K` along the trivial action, its weight
summands, descent of the moving summand for which its inclusion is equivariant, and an equivariant
presentation of the moving summand by linearized bundles in degrees `-1` and `0` with no zero
weight. -/
@[blueprint "moving_two_term_presentation"]
structure MovingTwoTermPresentation {k : Type u} [Field k]
    (F : FppfSliceStack (Spec (CommRingCat.of k))) (hF : IsSeparatedDMFiniteType (OnBase F))
    (K : DerivedCategory (DifferentialStackModules (OnBase F).X)) where
  /-- The descent of `K` along the trivial action. -/
  descent : EquivariantActionGroupoidDescent (Spec (CommRingCat.of k)) (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin 1))).X
    hF.1 (trivialDmStackGroupAction (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin 1))) F) K
    (groupSchemeActionProduct_isDeligneMumford (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin 1))) (OnBase F) hF.1)
    (smallEtaleHasDerivedCategory _)
    (groupSchemeActionTriple_isDeligneMumford (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin 1))) (OnBase F) hF.1)
    (smallEtaleHasDerivedCategory _)
  /-- The weight summands of `K`. -/
  weights : SplitTorusWeightSummandsObjData 1 F hF.1 K descent
  /-- The descent of the moving summand. -/
  movingDescent : EquivariantActionGroupoidDescent (Spec (CommRingCat.of k)) (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin 1))).X
    hF.1 (trivialDmStackGroupAction (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin 1))) F) weights.movingCoproduct.cocone.pt
    (groupSchemeActionProduct_isDeligneMumford (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin 1))) (OnBase F) hF.1)
    (smallEtaleHasDerivedCategory _)
    (groupSchemeActionTriple_isDeligneMumford (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin 1))) (OnBase F) hF.1)
    (smallEtaleHasDerivedCategory _)
  /-- The inclusion of the moving summand is equivariant. -/
  movingIncl_equivariant : IsEquivariantDerivedHom hF.1
    (trivialDmStackGroupAction (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin 1))) F) movingDescent descent weights.movingIncl
  /-- The equivariant presentation of the moving summand by bundles. -/
  bundles : EquivariantVectorBundlePresentation
    (hDerivedProd := smallEtaleHasDerivedCategory _)
    (hDerivedTriple := smallEtaleHasDerivedCategory _) hF.1
    (trivialDmStackGroupAction (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin 1))) F)
    (groupSchemeActionProduct_isDeligneMumford (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin 1))) (OnBase F) hF.1)
    (groupSchemeActionTriple_isDeligneMumford (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin 1))) (OnBase F) hF.1)
    weights.movingCoproduct.cocone.pt movingDescent
  /-- The presentation is in degrees `-1` and `0`. -/
  twoTerm : ∀ l : ℤ, l ≠ -1 → l ≠ 0 → Limits.IsZero (bundles.complex.X l)
  /-- The bundles have no zero weight. -/
  noZeroWeight : ∀ l : ℤ, Limits.IsZero (moduleWeightSubsheaf 1 F hF.1
    (bundles.complex.X l) (bundles.quasicoherent l) (bundles.lin l) 1)

namespace MovingTwoTermPresentation

variable {k : Type u} [Field k] {F : FppfSliceStack (Spec (CommRingCat.of k))}
  {hF : IsSeparatedDMFiniteType (OnBase F)}
  {K : DerivedCategory (DifferentialStackModules (OnBase F).X)}
  (R : MovingTwoTermPresentation F hF K)

/-- The inclusion of the degree-zero term `N_0^∨` in the complex `N_1^∨ ⟶ N_0^∨`. -/
def degreeZeroInclusion :
    (HomologicalComplex.single (DifferentialStackModules (OnBase F).X)
      (ComplexShape.up ℤ) 0).obj (R.bundles.complex.X 0) ⟶ R.bundles.complex :=
  HomologicalComplex.mkHomFromSingle (𝟙 _) (fun j hj => by
    have h : j = 1 := by simpa using hj.symm
    exact (R.twoTerm j (by omega) (by omega)).eq_of_tgt _ _)

/-- The degree-zero term `N_0^∨` maps to `K`: through the presentation to the moving summand,
and by the inclusion of the moving summand. -/
def degreeZeroToComplex : dmDegreeZero (R.bundles.complex.X 0) ⟶ K :=
  DerivedCategory.Q.map R.degreeZeroInclusion ≫ R.bundles.iso.hom ≫ R.weights.movingIncl

end MovingTwoTermPresentation

/-- The descent isomorphism for the moving presentation, transported to the
sealed definition of the restriction of the obstruction complex. -/
def MovingTwoTermPresentation.restrictedDescentIso {k : Type u} [Field k]
    (D : TorusObstructionFixedData k)
    (R : MovingTwoTermPresentation D.inclusion.stack D.inclusion.isDM D.restrictedComplex) :
    (dmStackDerivedPullback
      (groupSchemeActionProjectionPseudofunctor (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin 1))).X
        (OnBase D.inclusion.stack))
      D.inclusion.isDM.1
      (groupSchemeActionProduct_isDeligneMumford (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin 1))) (OnBase D.inclusion.stack)
        D.inclusion.isDM.1)).obj
        ((dmStackDerivedPullback D.underlyingInclusion.left D.space.isDM.1
          D.inclusion.isDM.1).obj D.theory.E) ≅
      (dmStackDerivedPullback
        (trivialDmStackGroupAction (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin 1))) D.inclusion.stack).smul
        D.inclusion.isDM.1
        (groupSchemeActionProduct_isDeligneMumford (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin 1))) (OnBase D.inclusion.stack)
          D.inclusion.isDM.1)).obj
          ((dmStackDerivedPullback D.underlyingInclusion.left D.space.isDM.1
            D.inclusion.isDM.1).obj D.theory.E) :=
  D.restrictedComplex_spec ▸ R.descent.descentIso

/-- A global `T'`-equivariant resolution of the moving part of `Li^*E` on the fixed stack `F`, in
the form dual to `N^vir ≃ [N_0 ⟶ N_1]`: an equivariant presentation of the moving part of `Li^*E`
by bundles `N_1^∨ ⟶ N_0^∨` in degrees `-1` and `0` with no zero weight, for the descent of `Li^*E`
restricted from the descent of `E` on `X`. -/
@[blueprint "moving_bundle_resolution"]
structure MovingBundleResolution {k : Type u} [Field k] (D : TorusObstructionFixedData k) where
  /-- The equivariant presentation of the moving part. -/
  moving : MovingTwoTermPresentation D.inclusion.stack D.inclusion.isDM D.restrictedComplex
  /-- The descent of `Li^*E` is the restriction of the descent of `E`. -/
  descent_restricted : IsRestrictedActionGroupoidIso D.underlyingInclusion.left
    D.coordinateIsogeny
    (actFst (G := D.torus.val.X) D.space.toStackOver.toBase)
    (actFst (G := (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin 1))).X) (OnBase D.inclusion.stack).toBase)
    (groupSchemeActionProjectionPseudofunctor D.torus.val.X D.space.toStackOver)
    D.action.smul
    (groupSchemeActionProjectionPseudofunctor (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin 1))).X (OnBase D.inclusion.stack))
    (trivialDmStackGroupAction (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin 1))) D.inclusion.stack).smul
    D.space.isDM.1 D.inclusion.isDM.1
    (groupSchemeActionProduct_isDeligneMumford D.torus.val D.space.toStackOver D.space.isDM.1)
    (groupSchemeActionProduct_isDeligneMumford (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin 1))) (OnBase D.inclusion.stack)
      D.inclusion.isDM.1)
    D.theory.E D.theory.descent.descentIso moving.restrictedDescentIso

end HodgeAtoms
