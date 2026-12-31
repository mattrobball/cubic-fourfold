module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.dmCohomClassInFixedSource
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.Chart.dmCohomGroupToSchemeCharts_bijective.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.Chart.shefHMap_bijective_of_isIso
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.dmCohomClassInFixedSource

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] _root_.Child1 derived_monoidal_structure derived_symmetric_monoidal_tensor

open CategoryTheory.Limits CategoryTheory.Abelian Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

set_option quotPrecheck false

local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor
local notation "O" X => (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ :
  Sheaf (Et X) RingCat)

/-- For a fiberwise equivalence `v` from the algebraic space `X` to the stack `P` and an
isomorphism of coefficient sheaves on the scheme-chart site of `X`, the transported
fixed-source cohomology class map is bijective in every degree. -/
theorem dmCohomClassInFixedSource_bijective
    {Y T P : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (hT : IsDeligneMumford T) (hP : IsDeligneMumford P)
    (f : StackInGroupoids.Hom P Y) (π : StackInGroupoids.Hom P T)
    (X : AlgSpace.{u}) (v : StackInGroupoids.Hom (ofAlgSpace X) P)
    (hv : v.IsFiberwiseEquiv)
    (A : DifferentialStackModules Y) (J : DifferentialStackModules T)
    {F : Sheaf (Et X) AddCommGrpCat.{u + 1}}
    (e : (SheafOfModules.toSheaf (O X)).obj
      (dmTensorCoefficientOnSchemeCharts hY hT hP f π X v A J) ≅ F)
    (n : ℕ) :
    Function.Bijective (fun x : dmCohomGroup hY hT hP f π A J n =>
      dmCohomClassInFixedSource hY hT hP f π X v A J e n x) := by
  have hclass : Function.Bijective
      (dmCohomClassInFixedSource hY hT hP f π X v A J e n) := by
    change Function.Bijective fun x : dmCohomGroup hY hT hP f π A J n =>
      Sheaf.H.map e.hom n (dmCohomGroupToSchemeCharts hY hT hP f π X v A J n x)
    exact (shefHMap_bijective_of_isIso e n).comp
      (dmCohomGroupToSchemeCharts_bijective hY hT hP f π X v hv A J n)
  exact hclass

/-- Composing the fixed-source class transport with an additive equivalence is bijective. -/
theorem dmCohomClassInFixedSource_comp_bijective
    {Y T M P : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (hT : IsDeligneMumford T) (hM : IsDeligneMumford M) (hP : IsDeligneMumford P)
    (f : StackInGroupoids.Hom P Y) (π : StackInGroupoids.Hom P T)
    (X : AlgSpace.{u}) (v : StackInGroupoids.Hom (ofAlgSpace X) P)
    (hv : v.IsFiberwiseEquiv)
    (A : DifferentialStackModules Y) (J : DifferentialStackModules T)
    (E : DerivedCategory (DifferentialStackModules M))
    (g : StackInGroupoids.Hom T M)
    {F : Sheaf (Et X) AddCommGrpCat.{u + 1}}
    (e : (SheafOfModules.toSheaf (O X)).obj
      (dmTensorCoefficientOnSchemeCharts hY hT hP f π X v A J) ≅ F)
    (n : ℕ) (φ : dmExtGroup hM hT g E J n ≃+ dmCohomGroup hY hT hP f π A J n) :
    Function.Bijective (fun x : dmExtGroup hM hT g E J n =>
      dmCohomClassInFixedSource hY hT hP f π X v A J e n (φ x)) :=
  (dmCohomClassInFixedSource_bijective hY hT hP f π X v hv A J e n).comp φ.bijective

end HodgeAtoms.Stack
