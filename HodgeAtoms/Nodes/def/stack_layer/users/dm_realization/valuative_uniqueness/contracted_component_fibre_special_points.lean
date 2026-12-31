module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Contracted.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import Mathlib.AlgebraicGeometry.Normalization
public import Mathlib.Data.Set.Card
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.genus_zero_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.valuative_uniqueness.component_normalization_points
import StacksFrontier.AlgebraicGeometry.ComponentDegreeReduction.Basic

/-!
# Special points of a contracted component, counted on the fibre

Genus-zero stability counts special points on the normalization of a contracted component.
On a geometric fibre the normalization map is a bijection onto that component, so the same
points, read in the fibre, are at least three.
-/

public section

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

universe u

namespace HodgeAtoms.Stack

/-- Let `F` be a stable `n`-marked map of genus zero. On any geometric fibre, a contracted
irreducible component carries at least three points of that fibre which lie outside the smooth
locus or on a marking. -/
@[blueprint "def.stack_layer.users.dm_realization.valuative_uniqueness.contracted_component_fibre_special_points"]
theorem contractedComponent_fibre_specialPoint_ncard_ge_three
    {V S : Scheme.{u}} {q : V ⟶ S} {n : ℕ}
    (F : PrestableMap q n) (hF : GenusZero F.curve.toBase)
    (hstab : PrestableMap.IsStableMap F)
    (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S)
    {E : Set (F.pullback s).curve.total}
    (hE : (F.pullback s).IsContractedComponent E) :
    3 ≤ {x : (F.pullback s).curve.total | x ∈ E ∧
      (x ∉ (F.pullback s).curve.toBase.smoothLocus ∨
        ∃ i : Fin n, x ∈ Set.range ((F.pullback s).curve.marking i))}.ncard := by
  let C := (F.pullback s).curve
  have hX : Subsingleton (Scheme.Modules.Cohomology
      (SheafOfModules.unit C.total.ringCatSheaf) 1) := hF K s
  have hmem : E ∈ irreducibleComponents C.total := hE.mem_irreducibleComponents
  haveI : AlgebraicGeometry.IsNoetherian C.total := Stacks.AlgebraicGeometry.isNoetherian_of_isProper K C.toBase
  have hpts :=
    component_fromNormalization_injective_range K C.toBase hX hmem
  let f := C.total.fromSpecResidueField hmem.1.genericPoint
  let ν := f.fromNormalization
  let snorm : Set f.normalization :=
    {x | ν x ∉ C.toBase.smoothLocus ∨ ∃ i : Fin n, ν x ∈ Set.range (C.marking i)}
  let sfibre : Set C.total :=
    {x | x ∈ E ∧ (x ∉ C.toBase.smoothLocus ∨ ∃ i : Fin n, x ∈ Set.range (C.marking i))}
  have himage : ν '' snorm = sfibre := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(Set.ext_iff.mp hpts.2 (ν x)).mp ⟨x, rfl⟩, hx⟩
    · rintro ⟨hyE, hy⟩
      have hyRange : y ∈ Set.range ν := (Set.ext_iff.mp hpts.2 y).mpr hyE
      obtain ⟨x, rfl⟩ := hyRange
      exact ⟨x, hy, rfl⟩
  have hcard : sfibre.ncard = snorm.ncard := by
    rw [← himage]
    exact Set.ncard_image_of_injective snorm hpts.1
  have hge : 3 ≤ snorm.ncard :=
    (isStableMap_iff_of_genusZero F hF).mp hstab K s E hE
  have hgoal : 3 ≤ sfibre.ncard := hcard.symm ▸ hge
  exact hgoal

end HodgeAtoms.Stack
