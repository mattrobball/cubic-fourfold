module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.Concepts.equivariant_two_term_linearization
public import HodgeAtoms.Nodes.def.stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.unit_law.api
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.cocycle_trivial.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.cochain_double_functor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.cochain_double_functor_map_complex
public import Mathlib.Algebra.Homology.Double
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
public import TauCeti.Algebra.Homology.HomologicalComplex.Double

public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped MonObj Pseudofunctor.StrongTrans Bicategory ZeroObject

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option warn.classDefReducibility false in
attribute [local instance] HodgeAtoms.Stack.smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

variable {S : Scheme.{u}} {G : Over S} [GrpObj G]
variable {X : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom X (schemeStack S)}
variable {action : DmStackGroupAction (S := S) (G := G) X toBase}

/-- The zero sheaf of modules on a Deligne–Mumford stack
`X` carries the canonical `G`-linearization, for any zero sheaf of modules. -/
noncomputable def dmStackModuleLinearization_of_isZero
    (hX : IsDeligneMumford X)
    (hProd : IsDeligneMumford (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X)
    (hTriple : IsDeligneMumford (tripDom (S := S) (G := G) toBase))
    {M : DifferentialStackModules X} (hM : IsZero M) :
    DmStackModuleLinearization S G hX action hProd hTriple M :=
  letI : (dmModulePullback (Stack.groupSchemeActionProjectionPseudofunctor
      (S := S) (G := G) ⟨X, toBase⟩) hX hProd).Additive := by
    unfold dmModulePullback
    exact (Sheaf.modulePullback_preserves_kflat_and_quasi_iso
      (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism
        (Stack.groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩)
        hX hProd)).choose
  letI : (dmModulePullback action.smul hX hProd).Additive := by
    unfold dmModulePullback
    exact (Sheaf.modulePullback_preserves_kflat_and_quasi_iso
      (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism action.smul hX hProd)).choose
  letI : (dmModulePullback (Stack.groupSchemeActionProjectionPseudofunctor
      (S := S) (G := G) ⟨X, toBase⟩) hX hProd).PreservesZeroMorphisms := inferInstance
  letI : (dmModulePullback action.smul hX hProd).PreservesZeroMorphisms := inferInstance
  let lin := IsZero.iso (Functor.map_isZero _ hM) (Functor.map_isZero _ hM)
  { lin := lin
    unit := twoTermUnitLaw_of_isZero S G hX action hProd hM lin
    cocycle := twoTermCocycleLaw_of_isZero S G hX action hProd hTriple hM lin }

/-- Conjugation of a `G`-linearization along an equality of the underlying sheaf:
the linearization isomorphism composed with the two canonical identifications of the
pullbacks of the two sheaves obtained from the equality. -/
noncomputable def dmStackModuleLinearizationCast
    (hX : IsDeligneMumford X)
    (hProd : IsDeligneMumford (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X)
    (hTriple : IsDeligneMumford (tripDom (S := S) (G := G) toBase))
    {M M' : DifferentialStackModules X} (h : M = M')
    (l : DmStackModuleLinearization S G hX action hProd hTriple M) :
    DmStackModuleLinearization S G hX action hProd hTriple M' where
  lin := Iso.trans
    ((dmModulePullback (Stack.groupSchemeActionProjectionPseudofunctor
      (S := S) (G := G) ⟨X, toBase⟩) hX hProd).mapIso (eqToIso h)).symm
    (Iso.trans l.lin
      ((dmModulePullback action.smul hX hProd).mapIso (eqToIso h)))
  unit := by
    cases h
    simpa using l.unit
  cocycle := by
    cases h
    simpa using l.cocycle

/-- The two-term double complex of a presentation of `E`, together with the linearizations
of its two terms, admits an all-degrees linearization: the degrees `-1` and `0` carry the
linearizations of the presentation, and every other degree carries the canonical
linearization of its zero sheaf of modules. -/
noncomputable def twoTermDoubleLinearization
    (hX : IsDeligneMumford X)
    {E : DerivedCategory (DifferentialStackModules X)}
    {pres : GlobalTwoTermPresentation X hX E}
    {hProd : IsDeligneMumford (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X}
    (linearization : EquivariantTwoTermLinearization S G hX action E pres hProd) :
    ∀ n : ℤ, DmStackModuleLinearization S G hX action hProd linearization.hTriple
      (((cochainDoubleFunctor (DifferentialStackModules X) (-1)).obj
        (Arrow.mk pres.differential)).X n) :=
  fun n =>
    if h : n = -1 then
      by
        subst h
        exact dmStackModuleLinearizationCast hX hProd linearization.hTriple
          (cochainDoubleFunctor_obj_X_left (-1) (Arrow.mk pres.differential)).symm
          linearization.linNeg
    else if h' : n = 0 then
      by
        subst h'
        exact dmStackModuleLinearizationCast hX hProd linearization.hTriple
          (cochainDoubleFunctor_obj_X_right (-1) (Arrow.mk pres.differential)).symm
          linearization.linZero
    else
      by
        have hZ : IsZero (((cochainDoubleFunctor (DifferentialStackModules X) (-1)).obj
            (Arrow.mk pres.differential)).X n) := by
          show IsZero ((HomologicalComplex.double pres.differential (c := ComplexShape.up ℤ)
            (i₀ := -1) (i₁ := (-1 : ℤ) + 1) rfl).X n)
          apply isZero_double_X pres.differential rfl
          · exact h
          · intro hn
            exact h' (by omega)
        exact dmStackModuleLinearization_of_isZero hX hProd linearization.hTriple hZ

end HodgeAtoms
