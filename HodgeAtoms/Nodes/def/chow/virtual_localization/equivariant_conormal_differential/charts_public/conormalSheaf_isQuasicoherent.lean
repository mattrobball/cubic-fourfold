module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Quasicoherent
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Category.Ring.Topology
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.AlgebraicTopology.SimplicialSet.Nonempty
public import Mathlib.CategoryTheory.Enriched.Ordinary.Basic
public import Mathlib.CategoryTheory.Groupoid.VertexGroup
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.Topology.Category.TopCat.Monoidal
public import Mathlib.Topology.Sheaves.Abelian
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import TauCeti.CategoryTheory.Sites.CommRingCat
public import TauCeti.CategoryTheory.Sites.Preadditive
public import TauCeti.GroupTheory.Finiteness

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms



/-- The conormal sheaf of a closed immersion of schemes is quasi-coherent. -/
theorem conormalSheaf_isQuasicoherent {U P : Scheme.{u}} (i : U ⟶ P) [IsClosedImmersion i] :
    i.conormal.obj.IsQuasicoherent :=
  i.conormal.property


section Charts














end Charts

end HodgeAtoms
