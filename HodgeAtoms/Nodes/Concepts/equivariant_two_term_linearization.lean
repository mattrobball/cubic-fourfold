module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_stack_module_linearization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.global_two_term_presentation
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import Mathlib.Algebra.Category.Grp.Zero

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

variable (S : Scheme.{u}) (G : Over S) [GrpObj G] {X : StackInGroupoids.{u}}
  {toBase : StackInGroupoids.Hom X (schemeStack S)}
  (hX : IsDeligneMumford X)
  [HasDerivedCategory.{u + 1}
    (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))]

/-- `G`-linearizations of the two terms of a global two-term presentation: a
`DmStackModuleLinearization` of each term, intertwined by the differential. -/
structure EquivariantTwoTermLinearization
    (action : DmStackGroupAction (S := S) (G := G) X toBase)
    (E : DerivedCategory (HodgeAtoms.Stack.DifferentialStackModules X))
    (pres : GlobalTwoTermPresentation X hX E)
    (hProd : IsDeligneMumford (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X) where
  /-- `(G ×_S G) ×_S X` is Deligne–Mumford, so the cocycle is a map of module sheaves. -/
  hTriple : IsDeligneMumford (tripDom (G := G) toBase)
  /-- `G`-linearization of the degree `-1` bundle. -/
  linNeg : DmStackModuleLinearization S G hX action hProd hTriple pres.neg
  /-- `G`-linearization of the degree `0` bundle. -/
  linZero : DmStackModuleLinearization S G hX action hProd hTriple pres.zero
  /-- The two linearizations commute with the differential of the presentation. -/
  lin_differential :
    (projectionModulePullback S G hX action hProd).map pres.differential ≫ linZero.lin.hom =
      linNeg.lin.hom ≫ (actionModulePullback S G hX action hProd).map pres.differential

/-- The projection and action pullbacks of the presentation differential are
isomorphic in the arrow category, via the two term linearizations. -/
noncomputable def EquivariantTwoTermLinearization.pullbackArrowIso
    {action : DmStackGroupAction (S := S) (G := G) X toBase}
    {E : DerivedCategory (DifferentialStackModules X)}
    {pres : GlobalTwoTermPresentation X hX E}
    {hProd : IsDeligneMumford (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X}
    (linearization : EquivariantTwoTermLinearization S G hX action E pres hProd) :
    (projectionModulePullback S G hX action hProd).mapArrow.obj
        (Arrow.mk pres.differential) ≅
      (actionModulePullback S G hX action hProd).mapArrow.obj
        (Arrow.mk pres.differential) :=
  Arrow.isoMk linearization.linNeg.lin linearization.linZero.lin
    linearization.lin_differential.symm

end HodgeAtoms
