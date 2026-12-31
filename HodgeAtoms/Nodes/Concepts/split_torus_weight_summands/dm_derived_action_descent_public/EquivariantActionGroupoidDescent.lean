module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_derived_module_equivalence
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category_public.dmStackQcohDerivedCategory

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped MonObj Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{u}} {G : Over S} [GrpObj G]
variable (S G) {X : StackInGroupoids.{u}}
  {toBase : StackInGroupoids.Hom X (schemeStack S)}
variable (hX : IsDeligneMumford X)
  [HasDerivedCategory.{u + 1} (DifferentialStackModules X)]




/-- Ordinary action-groupoid descent on a fixed object of the quasi-coherent derived
subcategory, with explicit projection-to-action comparison, cocycle and unit equations. -/
structure EquivariantActionGroupoidDescent
    (action : DmStackGroupAction (S := S) (G := G) X toBase)
    (E : DerivedCategory (HodgeAtoms.Stack.DifferentialStackModules X))
    (hProd : IsDeligneMumford (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X)
    (hDerivedProd : HasDerivedCategory.{u + 1}
      (HodgeAtoms.Stack.DifferentialStackModules
        (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X))
    (hTriple : IsDeligneMumford (tripDom (G := G) toBase))
    (hDerivedTriple : HasDerivedCategory.{u + 1}
      (HodgeAtoms.Stack.DifferentialStackModules (tripDom (G := G) toBase))) where
  /-- The obstruction complex itself lies in `D_qc(X)` (as packaged by
  `dmStackQcohDerivedCategory`, whose underlying predicate is `qcDerivedSubcategory`)
  after transport along `etaleDerivedModuleEquivalence` and the canonical localization
  equivalence to its target derived category. -/
  quasicoherent :
    let R := structureSheafCommRing X.toSchPseudofunctor
    let A := HodgeAtoms.Stack.DifferentialStackModules X
    let hD : HasDerivedCategory.{u + 1} A := inferInstance
    letI := derivedSheafLocallySmall (ringCatSheaf R)
    let small : HasDerivedCategory.{u + 1} A :=
      MorphismProperty.hasLocalizationOfLocallySmall
        (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))
        (@DerivedCategory.Q A _ _ (HasDerivedCategory.standard A))
    let toSmall :
        @DerivedCategory.{u + 1} A _ _ hD ≌ @DerivedCategory.{u + 1} A _ _ small :=
      Localization.uniq
        (@DerivedCategory.Q A _ _ hD)
        (@DerivedCategory.Q A _ _ small)
        (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))
    (dmStackQcohDerivedCategory X hX).1.D_qc
      ((etaleDerivedModuleEquivalence X hX).inverse.obj (toSmall.functor.obj E))
  /-- The projection-to-action isomorphism of the underlying object. -/
  descentIso :
    letI := hDerivedProd
    (dmStackDerivedPullback (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩)
      hX hProd).obj E ≅ (dmStackDerivedPullback action.smul hX hProd).obj E
  /-- Applying the action after the outer-forgetting face agrees with projecting
  after acting on the inner factor. -/
  faceDropAction :
    Pseudofunctor.StrongTrans.vcomp action.faceDrop action.smul =
      Pseudofunctor.StrongTrans.vcomp
        (Pseudofunctor.StrongTrans.vcomp action.assoc action.actWhisker)
        (HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor
          (S := S) (G := G) ⟨X, toBase⟩)
  /-- The usual cocycle equation on `(G ×_S G) ×_S X`: the descent isomorphism
  pulled back along multiplication equals the two successive face pullbacks. -/
  descentCocycle :
    letI := hDerivedTriple
    let α := descentIso
    (dmStackDerivedPullback action.mulWhisker hProd hTriple).mapIso α =
      actionGroupoidCocycleIso S G hX action E hProd hDerivedProd hTriple
        hDerivedTriple faceDropAction α
  /-- The descent isomorphism pulled back along the unit section is the identity,
  after the two standard unit-comparison isomorphisms. -/
  descentUnit :
    letI := hDerivedProd
    let α := descentIso
    (dmStackDerivedPullback action.unitMap hProd hX).mapIso α =
      actionGroupoidUnitIso S G hX action E hProd hDerivedProd



end HodgeAtoms
