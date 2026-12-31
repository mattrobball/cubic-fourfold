module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.Cycle.Support
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Support
import Mathlib.Topology.Sober
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public section

open AlgebraicGeometry CategoryTheory

universe u

namespace HodgeAtoms.Chow

/-- Every irreducible component of the source of a flat map to an integral scheme dominates the
target. -/
@[blueprint "flat_pullback_div_component_dominates"]
theorem cycleComponentι_comp_flat_isDominant {X W : Scheme.{u}} [IsIntegral W]
    (f : X ⟶ W) [Flat f] (η : {x : X // x ∈ genericPoints X}) :
    IsDominant (cycleComponentι X η.1 ≫ f) := by
  have hιind : Topology.IsInducing ⇑(cycleComponentι X η.1) :=
    (IsClosedImmersion.isClosedEmbedding (cycleComponentι X η.1)).isInducing
  have hrange : Set.range ⇑(cycleComponentι X η.1) = closure ({η.1} : Set X) :=
    range_cycleComponentι X η.1
  -- `genericPoint W` is a generic point of the integral target `W`
  have hq : genericPoint W ⤳
      f (cycleComponentι X η.1 (genericPoint (cycleComponent X η.1))) :=
    genericPoint_specializes _
  -- flat morphisms are generalizing, so the generic point lifts
  obtain ⟨a, ha_spec, ha_eq⟩ := Flat.generalizingMap f hq
  -- `closure {ι p}` contains `range ι = closure {η.1}` because `closure {p} = univ`
  have hsub : closure ({η.1} : Set X) ⊆
      closure
        ({cycleComponentι X η.1 (genericPoint (cycleComponent X η.1))} : Set X) := by
    rw [← hrange]
    have h1 := image_closure_subset_closure_image (cycleComponentι X η.1).continuous
      (s := {genericPoint (cycleComponent X η.1)})
    rwa [genericPoint_closure, Set.image_univ, Set.image_singleton] at h1
  -- `{η.1}` is an irreducible component, so `closure {a}` cannot be strictly bigger
  have ha_cl : closure
      ({cycleComponentι X η.1 (genericPoint (cycleComponent X η.1))} : Set X) ⊆
      closure ({a} : Set X) :=
    specializes_iff_closure_subset.mp ha_spec
  have hCa : closure ({η.1} : Set X) ⊆ closure ({a} : Set X) := hsub.trans ha_cl
  have hmem : closure ({η.1} : Set X) ∈ irreducibleComponents X := η.2
  have hmaxle : closure ({a} : Set X) ⊆ closure ({η.1} : Set X) :=
    hmem.2 isIrreducible_singleton.closure hCa
  have ha_mem : a ∈ closure ({η.1} : Set X) := by
    have h := subset_closure (by simp : a ∈ ({a} : Set X))
    rwa [subset_antisymm hmaxle hCa] at h
  rw [← hrange] at ha_mem
  obtain ⟨p', hp'⟩ := ha_mem
  -- reflect the specialization across the embedding `ι`
  have ha_spec' : cycleComponentι X η.1 p' ⤳
      cycleComponentι X η.1 (genericPoint (cycleComponent X η.1)) := by
    rw [hp']; exact ha_spec
  have hspec : p' ⤳ genericPoint (cycleComponent X η.1) := hιind.specializes_iff.mp ha_spec'
  have hp'_closure : closure ({p'} : Set (cycleComponent X η.1)) = Set.univ := by
    apply Set.Subset.antisymm (Set.subset_univ _)
    have h1 : ({genericPoint (cycleComponent X η.1)} : Set (cycleComponent X η.1)) ⊆
        closure {p'} :=
      Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp hspec)
    rw [← genericPoint_closure (α := cycleComponent X η.1)]
    exact (closure_closure (s := {p'})) ▸ closure_mono h1
  have hp'gp : p' = genericPoint (cycleComponent X η.1) :=
    ((genericPoint_spec _).eq hp'_closure).symm
  have hfin : ⇑(cycleComponentι X η.1 ≫ f)
      (genericPoint (cycleComponent X η.1)) = genericPoint W := by
    rw [Scheme.Hom.comp_apply, ← hp'gp, hp', ha_eq]
  rw [isDominant_iff, denseRange_iff_closure_range]
  apply Set.eq_univ_of_univ_subset
  rw [← genericPoint_closure (α := W)]
  exact closure_mono (Set.singleton_subset_iff.mpr
    ⟨genericPoint (cycleComponent X η.1), hfin⟩)

end HodgeAtoms.Chow
