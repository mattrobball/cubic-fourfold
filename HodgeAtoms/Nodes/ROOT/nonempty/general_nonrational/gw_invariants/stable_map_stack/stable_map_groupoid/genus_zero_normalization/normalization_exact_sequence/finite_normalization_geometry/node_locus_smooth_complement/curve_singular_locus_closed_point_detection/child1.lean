module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.IdealSheaf.IrreducibleComponent
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry

universe u

/-- On a reduced one-dimensional scheme of finite type over an algebraically closed field, every
nonclosed point is the generic point of an irreducible component. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.node_locus_smooth_complement.curve_singular_locus_closed_point_detection.child1"]
theorem nonclosed_point_is_genericPoint
    (k : Type u) [Field k] [IsAlgClosed k] (D : Scheme.{u})
    (ρ : D ⟶ Scheme.Spec.obj (op (CommRingCat.of k)))
    [LocallyOfFiniteType ρ] [QuasiCompact ρ] [IsReduced D]
    (hDim : topologicalKrullDim D = 1)
    (x : D) (hx : ¬ IsClosed ({x} : Set D)) :
    ∃ Z : {Z : Set D // Z ∈ irreducibleComponents D},
      x = IsIrreducible.genericPoint Z.property.1 := by
  have hcl_ne : closure ({x} : Set D) ≠ {x} := fun h => hx (closure_eq_iff_isClosed.mp h)
  obtain ⟨y, hy_mem, hy_not⟩ := Set.exists_of_ssubset (ssubset_iff_subset_ne.mpr ⟨subset_closure, hcl_ne.symm⟩)
  have hy_ne : y ≠ x := hy_not
  have hsub1 : closure ({y} : Set D) ⊆ closure ({x} : Set D) :=
    closure_minimal (Set.singleton_subset_iff.mpr hy_mem) isClosed_closure
  have hne1 : closure ({y} : Set D) ≠ closure ({x} : Set D) := fun h =>
    hy_ne (IsGenericPoint.eq (show IsGenericPoint y (closure {x}) from h) (show IsGenericPoint x (closure {x}) from rfl))
  obtain ⟨Z, hZ, hsub2⟩ :=
    exists_mem_irreducibleComponents_subset_of_isIrreducible (closure ({x} : Set D))
      isIrreducible_singleton.closure
  have hZ_closed : IsClosed Z := isClosed_of_mem_irreducibleComponents Z hZ
  have hcl_eq : closure ({x} : Set D) = Z := by
    by_contra hne2
    let cy : TopologicalSpace.IrreducibleCloseds D :=
      ⟨closure {y}, isIrreducible_singleton.closure, isClosed_closure⟩
    let cx : TopologicalSpace.IrreducibleCloseds D :=
      ⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩
    let cZ : TopologicalSpace.IrreducibleCloseds D := ⟨Z, hZ.1, hZ_closed⟩
    have hlt1 : cy < cx := lt_of_le_of_ne hsub1 (fun h => hne1 (congrArg SetLike.coe h))
    have hlt2 : cx < cZ := lt_of_le_of_ne hsub2 (fun h => hne2 (congrArg SetLike.coe h))
    let p : LTSeries (TopologicalSpace.IrreducibleCloseds D) :=
      { length := 2
        toFun := ![cy, cx, cZ]
        step := fun i => by fin_cases i <;> assumption }
    have hle : (2 : WithBot ℕ∞) ≤ topologicalKrullDim D := Order.LTSeries.length_le_krullDim p
    rw [hDim] at hle
    norm_num at hle
  refine ⟨⟨Z, hZ⟩, ?_⟩
  exact IsGenericPoint.eq (show IsGenericPoint x Z from hcl_eq)
    (hZ.1.isGenericPoint_genericPoint hZ_closed)

end
