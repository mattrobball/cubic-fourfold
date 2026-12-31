module


public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.ulift_module_presheaf
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.scheme_etale_zariski_module_presheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.normalChartEtaleModule
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness

public noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

section

variable {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {A B : Sheaf J CommRingCat.{w}} (φ : A ⟶ B)
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]


end

universe u

open HodgeAtoms.SchemeEtaleZariski MonoidalCategory

local notation "EtaleRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))



set_option backward.isDefEq.respectTransparency false in
/-- A Zariski model agrees on sections with a given map on lifted opens. -/
def chartEtaleSectionModel (P : Scheme.{u}) (N : P.Modules)
    (E : SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing P))) :
    let R := (zariskiLiftedCommRingSheaf.{u,u+1} P).1
    let ε := etaleZariskiRingedToposMorphism P
    let Z := (Sheaf.moduleDirectImage ε).obj E
    let P₀ := (nativeZariskiPresheafLift P).obj N
    (P₀ ⟶ (SheafOfModules.forget (ringCatSheaf R) ⋙
      PresheafOfModules.restrictScalars (𝟙 (ringCatSheaf R).obj)).obj Z) →
    (uliftModulePresheaf.{u+1} P.ringCatSheaf.obj N.val ≅ schemeEtaleZariskiModulePresheaf P E) →
      Prop := by
  intro R ε Z P₀ toPresheaf model
  let opens : P.Opens ≌ AsSmall.{u+1} P.Opens := AsSmall.equiv
  exact ∀ (W : P.Opens) (s : N.val.obj (op W)),
    toPresheaf.app (op (opens.functor.obj W)) (ULift.up s) = model.hom.app (op W) (ULift.up s)

set_option backward.isDefEq.respectTransparency false in
/-- The lifted presheaf map obtained from an étale realization map by both adjunctions. -/
def chartEtaleAdjointMap (P : Scheme.{u}) (N : P.Modules)
    (E : SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing P)))
    (comparison : (normalChartEtaleModule P).obj N ⟶ E) :=
  ((PresheafOfModules.sheafificationAdjunction.{u+1}
      (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u,u+1} P).1).obj)).homEquiv
      ((nativeZariskiPresheafLift P).obj N)
      ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism P)).obj E))
    (((Sheaf.modulePullbackDirectImageAdjunction _ _
      (etaleZariskiRingedToposMorphism P)).homEquiv ((nativeZariskiModuleLift P).obj N) E)
      comparison)

set_option backward.isDefEq.respectTransparency false in
/-- The adjoint of the étale realization map agrees on each open with the specified
map of Zariski module presheaves. -/
def isChartEtaleModuleComparison (P : Scheme.{u}) (N : P.Modules)
    (E : SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing P)))
    (model : uliftModulePresheaf.{u + 1} P.ringCatSheaf.obj N.val ≅
      schemeEtaleZariskiModulePresheaf P E)
    (comparison : (normalChartEtaleModule P).obj N ⟶ E) : Prop :=
  chartEtaleSectionModel P N E (chartEtaleAdjointMap P N E comparison) model

end HodgeAtoms.Stack
