module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cochain_correction.linearize_subquotient
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.source_site_binary_products
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.source_site_pullbacks
import Oka.Algebra.Category.ModuleCat.Sheaf.Generators
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Quasicoherent.Biprod

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory Limits TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

variable {X : StackInGroupoids.{0}}

local notation "Qc(" M ")" => SheafOfModules.isQuasicoherent
  (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X))) M

/-- A quotient of a module of finite type on a Deligne–Mumford stack is of finite type. -/
theorem isFiniteType_of_epi_stackModule (hX : IsDeligneMumford X) {M N : DifferentialStackModules X} (f : M ⟶ N) (hf : Epi f)
    (hM : M.IsFiniteType) : N.IsFiniteType := by
  haveI := etaleSite_hasBinaryProducts X hX
  haveI := hf
  haveI := hM
  exact SheafOfModules.IsFiniteType.of_epi.{1, 1, 1} (C := AlgebraicSpaceEtaleObject X.toSchPseudofunctor) f

/-- The direct sum of the cokernels of two maps of quasi-coherent modules with targets of finite type is
quasi-coherent of finite type. -/
theorem biprod_cokernel_quasicoherent_finiteType (hX : IsDeligneMumford X)
    {M N M' N' : DifferentialStackModules X} (f : M ⟶ N) (f' : M' ⟶ N')
    (hM : Qc(M)) (hN : Qc(N)) (hM' : Qc(M')) (hN' : Qc(N'))
    (tN : N.IsFiniteType) (tN' : N'.IsFiniteType) :
    Qc(cokernel f ⊞ cokernel f') ∧ (cokernel f ⊞ cokernel f' : DifferentialStackModules X).IsFiniteType := by
  have q : Qc(cokernel f) := HodgeAtoms.isQuasicoherent_of_isCokernel hX hM hN f (cokernel.π f)
    (cokernel.condition f) (cokernelIsCokernel f)
  have q' : Qc(cokernel f') := HodgeAtoms.isQuasicoherent_of_isCokernel hX hM' hN' f' (cokernel.π f')
    (cokernel.condition f') (cokernelIsCokernel f')
  have t : (cokernel f : DifferentialStackModules X).IsFiniteType :=
    isFiniteType_of_epi_stackModule hX (cokernel.π f) inferInstance tN
  have t' : (cokernel f' : DifferentialStackModules X).IsFiniteType :=
    isFiniteType_of_epi_stackModule hX (cokernel.π f') inferInstance tN'
  haveI := etaleSite_hasBinaryProducts X hX
  haveI := etaleSite_hasPullbacks X.toSchPseudofunctor
  haveI : (cokernel f : DifferentialStackModules X).IsQuasicoherent := q
  haveI : (cokernel f' : DifferentialStackModules X).IsQuasicoherent := q'
  constructor
  · exact TauCeti.SheafOfModules.isQuasicoherent_biprod.{1, 1, 1}
      (C := AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (M := cokernel f) (N := cokernel f')
  · exact TauCeti.SheafOfModules.isFiniteType_biprod.{1, 1, 1}
      (C := AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (M := cokernel f) (N := cokernel f')

end HodgeAtoms.Stack
