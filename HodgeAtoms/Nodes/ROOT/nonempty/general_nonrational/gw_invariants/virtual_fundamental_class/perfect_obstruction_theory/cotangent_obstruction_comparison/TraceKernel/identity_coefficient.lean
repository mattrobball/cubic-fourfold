module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_coefficients.open_values

public noncomputable section

open HodgeAtoms.SchemeEtaleZariski

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open HodgeAtoms.Nodes.«def».c.square_zero_thickening (IsSquareZeroThickening)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false in
local notation "SchemeDM" T:max =>
  algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)

set_option quotPrecheck false in
local notation "Jet" T:max => etaleTopology (StackInGroupoids.toSchPseudofunctor (schemeStack T))

set_option quotPrecheck false in
local notation "Morph" i:max =>
  inducedEtaleRingedToposMorphism (schemeStackMap i) (SchemeDM _) (SchemeDM _)

set_option quotPrecheck false in
local notation "Struct" T:max => structureSheafCommRing (schemeStack T).toSchPseudofunctor

attribute [local instance] HasDerivedCategory.standard

set_option quotPrecheck false in
local notation "OpenAt" P:arg W:arg =>
  let Y := (schemeStack P).toSchPseudofunctor
  let chart := ((schemeEtaleComparisonFunctor P).obj (Scheme.Etale.mk (𝟙 P))).object
  (zariskiRestrictionSiteFunctor Y P chart.v chart.isEtale).obj W

attribute [local instance] CategoryTheory.uliftCategory

set_option quotPrecheck false in
local notation "TopValue" P:arg z:arg =>
  ((moduleDirectImageRingMap (etaleZariskiRingedToposMorphism P)).hom.app
    (op (AsSmall.equiv.functor.obj (⊤ : (P).Opens)))).hom (ULift.up z)

set_option backward.isDefEq.respectTransparency false in
/-- The identity change of ideal fixes every top-open-chart ideal section whose
kernel inclusion is the pulled-back ring section of a global ambient function. -/
theorem traceKernel_identity_coefficient {T V : Scheme.{u}} {i : T ⟶ V}
    (hi : IsSquareZeroThickening i)
    (p : ((Morph i).geometric.L.obj
      ((presheafToSheaf (Jet V) (Type (u+1))).obj
        (yoneda.obj (OpenAt V ⊤)))).obj.obj (op (OpenAt T ⊤)))
    (z : Γ(V, ⊤)) :
    let U := OpenAt T ⊤
    let m := (cotangentSquareZeroKernel_existsUnique (Morph i).structureMap
      (squareZeroEtaleQuotient i hi).1 (squareZeroEtaleQuotient i hi).2).exists.choose
    ∀ (x : (comparisonIdeal i).val.obj (op U)),
      m.val.app (op U) x = cotangentPulledBackRingSections (Morph i).geometric
        (A := Struct V) (𝟙 _) p (TopValue V z) →
      (squareZeroIdealChangeMap hi hi (Category.comp_id i)).val.app (op U) x = x := by
  intro U m x hx
  refine squareZeroIdealChangeMap_of_open_values hi hi (Category.comp_id i) p p z x x hx ?_
  simpa [Scheme.Hom.id_appTop] using hx

end HodgeAtoms.Stack
