module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Topology.KrullDimension
public import StacksFrontier.Topology.Dimension.SpecializingSurjection

public section

open Topology

namespace HodgeAtoms.Stack

/-- A point over the generic point for a closed map between irreducible spaces
of the same finite Krull dimension is generic: a chain of irreducible closed
subsets of the target lifts along the closed map to a chain of specializations
of the point, so its closure has height at least the common dimension; if the
point were not generic its closure would have positive coheight and the source
dimension would exceed the common dimension. Step of
`flat_proper_atlas_fibre_generic_point`. -/
@[blueprint "closed_map_dim_eq_closure_univ"]
theorem closure_eq_univ_of_isClosedMap_of_dim_eq {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y}
    (hIrr : IrreducibleSpace X) (hQS : QuasiSober Y) (hT0 : T0Space Y)
    (hf : Continuous f) (hcl : IsClosedMap f) {d : ℕ}
    (hX : topologicalKrullDim X = (d : WithBot ℕ∞))
    (hY : topologicalKrullDim Y = (d : WithBot ℕ∞))
    {x : X} {η : Y} (hη : IsGenericPoint η Set.univ) (hfx : f x = η) :
    closure ({x} : Set X) = Set.univ := by
  haveI := hIrr
  haveI := hQS
  haveI := hT0
  by_contra hne
  set Q : TopologicalSpace.IrreducibleCloseds X :=
    Stacks.TopologicalSpace.IrreducibleCloseds.closureSingleton x with hQdef
  have hQne : (Q : Set X) ≠ Set.univ := hne
  have hnotmax : ¬ IsMax Q := by
    intro hmax
    refine hQne (Set.eq_univ_of_univ_subset ?_)
    exact (hmax (Set.subset_univ _) :
      (⟨Set.univ, IrreducibleSpace.isIrreducible_univ X, isClosed_univ⟩ :
        TopologicalSpace.IrreducibleCloseds X) ≤ Q)
  have hheight : topologicalKrullDim Y ≤ (Order.height Q : WithBot ℕ∞) :=
    Stacks.Topology.topologicalKrullDim_le_height_closureSingleton_of_specializingMap f hf
      hcl.specializingMap hη hfx
  have hco : (1 : ℕ∞) ≤ Order.coheight Q :=
    Order.one_le_iff_ne_zero.mpr (Order.coheight_ne_zero.mpr hnotmax)
  have hsum : (Order.height Q : WithBot ℕ∞) + (Order.coheight Q : WithBot ℕ∞) ≤
      topologicalKrullDim X := by
    have _ : Nonempty (TopologicalSpace.IrreducibleCloseds X) := ⟨Q⟩
    change _ ≤ Order.krullDim (TopologicalSpace.IrreducibleCloseds X)
    rw [Order.krullDim_eq_iSup_height_add_coheight_of_nonempty]
    exact WithBot.coe_mono
      (le_iSup (fun W : TopologicalSpace.IrreducibleCloseds X =>
        Order.height W + Order.coheight W) Q)
  rw [hY] at hheight
  rw [hX] at hsum
  have hheight' : (d : ℕ∞) ≤ Order.height Q := WithBot.coe_le_coe.mp hheight
  have hsum' : Order.height Q + Order.coheight Q ≤ (d : ℕ∞) := by
    rw [← WithBot.coe_add] at hsum
    exact WithBot.coe_le_coe.mp hsum
  have hfinal : ((d : ℕ∞) + 1) ≤ (d : ℕ∞) :=
    le_trans (add_le_add hheight' hco) hsum'
  have hd : d + 1 ≤ d := by exact_mod_cast hfinal
  omega

end HodgeAtoms.Stack
