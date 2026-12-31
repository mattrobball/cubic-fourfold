module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.Topology.KrullDimension
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import TauCeti.Topology.KrullDimension.Basic

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

universe u

attribute [local instance] specializationPreorder in
/-- A dense open subscheme of a scheme locally of finite type over a field has the Krull dimension
of the whole scheme (Stacks Project, Varieties, Lemma 33.20.3). -/
@[blueprint "HodgeAtoms.scheme_denseOpen_dimension_eq"]
theorem scheme_denseOpen_dimension_eq {K : Type u} [Field K] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f] (W : X.Opens) (hW : Dense (W : Set X)) :
    topologicalKrullDim W = topologicalKrullDim X := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  refine le_antisymm W.isOpen.isOpenEmbedding_subtypeVal.isInducing.topologicalKrullDim_le ?_
  rw [TauCeti.topologicalKrullDim_eq_iSup_coheight X]
  refine iSup_le fun x => (Order.coheight_le_krullDim x).trans ?_
  rw [Order.krullDim_eq_iSup_height]
  refine iSup_le fun y => ?_
  have hZ : IsIrreducible (irreducibleComponent y) := isIrreducible_irreducibleComponent
  let η : X := hZ.genericPoint
  have hη : closure {η} = irreducibleComponent y :=
    hZ.closure_genericPoint isClosed_irreducibleComponent
  have hηW : η ∈ W := by
    refine Scheme.Opens.genericPoints_subset_of_dense W hW ?_
    show closure {η} ∈ irreducibleComponents X
    rw [hη]
    exact irreducibleComponent_mem_irreducibleComponents y
  have hyη : y ≤ η := by
    show η ⤳ y
    rw [specializes_iff_mem_closure, hη]
    exact mem_irreducibleComponent
  calc (Order.height y : WithBot ℕ∞) ≤ Order.height η := by
        exact_mod_cast Order.height_mono hyη
    _ = topologicalKrullDim (closure {η}) :=
        TauCeti.height_eq_topologicalKrullDim_closure_singleton η
    _ = topologicalKrullDim ↥(closure {η} ∩ (W : Set X)) :=
        (TauCeti.AlgebraicGeometry.topologicalKrullDim_inter_eq_of_locallyOfFiniteType f
          isIrreducible_singleton.closure isClosed_closure W.isOpen
          ⟨η, subset_closure rfl, hηW⟩).symm
    _ ≤ topologicalKrullDim W :=
        (Topology.IsEmbedding.inclusion Set.inter_subset_right).isInducing.topologicalKrullDim_le

end HodgeAtoms
