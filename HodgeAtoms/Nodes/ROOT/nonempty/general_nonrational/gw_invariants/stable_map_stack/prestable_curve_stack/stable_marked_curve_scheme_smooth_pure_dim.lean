module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension
public import TauCeti.AlgebraicGeometry.Scheme.LocalDimension
public import TauCeti.AlgebraicGeometry.Morphisms.RelativeDimension
public import TauCeti.Topology.KrullDimension.Local
public import TauCeti.Topology.PureDimension

public section

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A scheme locally of finite type over a field whose local Krull dimension at every point
equals `d` is pure-dimensional of dimension `d`. -/
theorem isPureDimensional_of_forall_topologicalKrullDimAt_eq {k : Type u} [Field k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [AlgebraicGeometry.LocallyOfFiniteType (X ↘ Spec (.of k))]
    {d : ℕ} (hd : ∀ x : X, TauCeti.topologicalKrullDimAt X x = ((d : ℕ∞) : WithBot ℕ∞)) :
    TauCeti.IsPureDimensional d X := by
  rw [TauCeti.isPureDimensional_iff]
  intro Z hZ
  obtain ⟨hZirr, hZmax⟩ := hZ
  let η := hZirr.genericPoint
  have hcl : closure {η} = Z :=
    hZirr.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents Z ⟨hZirr, hZmax⟩)
  have hmemZ : η ∈ Z := hcl ▸ subset_closure rfl
  have hlocal := TauCeti.AlgebraicGeometry.topologicalKrullDimAt_eq_iSup_topologicalKrullDim_irreducibleComponents
    k η
  have honly : ∀ (V : Set X), V ∈ irreducibleComponents X → η ∈ V → V = Z := by
    intro V hV hηV
    have hZV : Z ⊆ V := by
      rw [← hcl]
      exact closure_minimal (Set.singleton_subset_iff.mpr hηV)
        (isClosed_of_mem_irreducibleComponents V hV)
    exact (hZV.antisymm (hZmax hV.1 hZV)).symm
  have hdη : TauCeti.topologicalKrullDimAt X η = ((d : ℕ∞) : WithBot ℕ∞) := hd η
  rw [hdη] at hlocal
  have h2 : (⨆ (Z : Set X) (_ : Z ∈ irreducibleComponents X) (_ : η ∈ Z),
      topologicalKrullDim Z) = topologicalKrullDim Z := by
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun V hV => iSup_le fun hηV => ?_
      rw [honly V hV hηV]
    · exact le_iSup₂_of_le Z ⟨hZirr, hZmax⟩ (le_iSup_of_le hmemZ le_rfl)
  exact h2.symm.trans hlocal.symm

/-- A smooth morphism to the spectrum of a field whose source has local Krull dimension `d` at
every point has pure relative dimension `d`. -/
theorem pureRelativeDimension_of_field_of_forall_topologicalKrullDimAt_eq {k : Type u} [Field k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [Smooth f]
    {d : ℕ} (hd : ∀ x : X, TauCeti.topologicalKrullDimAt X x = ((d : ℕ∞) : WithBot ℕ∞)) :
    TauCeti.AlgebraicGeometry.PureRelativeDimension d f := by
  let _instOver : X.Over (Spec (.of k) : Scheme.{u}) := ⟨f⟩
  have hlf : AlgebraicGeometry.LocallyOfFiniteType (X ↘ (Spec (.of k) : Scheme.{u})) := by
    change AlgebraicGeometry.LocallyOfFiniteType f
    infer_instance
  have _instLft := hlf
  rw [TauCeti.AlgebraicGeometry.pureRelativeDimension_iff_of_field]
  refine ⟨?_, @isPureDimensional_of_forall_topologicalKrullDimAt_eq k _ X _ hlf d hd⟩
  refine ⟨fun y => ?_⟩
  rw [(f.fiberHomeo y).isHomeomorph.topologicalKrullDim_eq]
  have hle : topologicalKrullDim (f ⁻¹' {y}) ≤ topologicalKrullDim X :=
    topologicalKrullDim_subspace_le X (f ⁻¹' {y})
  refine hle.trans ?_
  rw [TauCeti.iSup_topologicalKrullDimAt]
  refine iSup_le fun x => ?_
  rw [hd x]
  exact le_rfl

end HodgeAtoms.Stack
