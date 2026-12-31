module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.FunctionField
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal

/-!
# The closure of an integral closed subscheme of an open subscheme

Let `j : U ⟶ X` be an open immersion and `i : W ⟶ U` a closed immersion from an integral scheme.
The reduced induced closed subscheme `W̄` of `X` on the closure of the image of `W` is integral, and
`W` is an open subscheme of it: there is an open immersion `m : W ⟶ W̄` with `m ≫ (W̄ ⟶ X) = i ≫ j`.
Indeed `W` and `W̄ ∩ U` are reduced closed subschemes of `U` with the same support.

Proof adapted from AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit
c496df0d9beea9deaeabcea8492605f9a0a2313b,
StacksFrontier/AlgebraicGeometry/Scheme/ClosureOfOpenSubscheme.lean, Apache-2.0. Modified: stated for
a closed immersion from an integral scheme rather than an ideal sheaf on `U`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace HodgeAtoms

/-- **The closure of an integral closed subscheme of an open subscheme.** For an open immersion
`j : U ⟶ X` and a closed immersion `i : W ⟶ U` with `W` integral, there are an integral scheme `W̄`,
a closed immersion `ī : W̄ ⟶ X` and an open immersion `m : W ⟶ W̄` with `m ≫ ī = i ≫ j`. -/
@[blueprint "def.chow.open_closure"]
theorem exists_isOpenImmersion_isClosedImmersion_closure {X U W : Scheme.{u}} [IsIntegral W]
    (j : U ⟶ X) [IsOpenImmersion j] (i : W ⟶ U) [IsClosedImmersion i] :
    ∃ (Wb : Scheme.{u}) (_ : IsIntegral Wb) (ib : Wb ⟶ X) (_ : IsClosedImmersion ib)
      (m : W ⟶ Wb) (_ : IsOpenImmersion m), m ≫ ib = i ≫ j := by
  set η : X := j (i (genericPoint W)) with hη
  set I : X.IdealSheafData :=
    Scheme.IdealSheafData.vanishingIdeal (Closeds.closure {η}) with hI
  -- The image of `W` lies in the closure of `η`.
  have hrange : Set.range (i ≫ j) ⊆ (Closeds.closure {η} : Set X) := by
    rintro _ ⟨w, rfl⟩
    have hsp : genericPoint W ⤳ w := (genericPoint_spec W).specializes trivial
    rw [Closeds.coe_closure, ← specializes_iff_mem_closure]
    exact hsp.map (i ≫ j).continuous
  have hle : I.subschemeι.ker ≤ (i ≫ j).ker := by
    rw [Scheme.IdealSheafData.ker_subschemeι]
    exact Scheme.IdealSheafData.vanishingIdeal_le_ker_of_range_subset _ hrange
  let m : W ⟶ I.subscheme := IsClosedImmersion.lift I.subschemeι (i ≫ j) hle
  have hm : m ≫ I.subschemeι = i ≫ j := IsClosedImmersion.lift_fac _ _ _
  refine ⟨I.subscheme, Scheme.IdealSheafData.isIntegral_subscheme_vanishingIdeal_closure_singleton η, I.subschemeι, inferInstance, m, ?_, hm⟩
  set V : X.Opens := j.opensRange with hV
  let P : I.subscheme.Opens := I.subschemeι ⁻¹ᵁ V
  have hmP : Set.range m ⊆ Set.range P.ι := by
    rintro _ ⟨w, rfl⟩
    rw [Scheme.Opens.range_ι]
    change I.subschemeι (m w) ∈ (V : Set X)
    rw [← Scheme.Hom.comp_apply, hm, Scheme.Hom.comp_apply, hV, Scheme.Hom.coe_opensRange]
    exact ⟨_, rfl⟩
  let m' : W ⟶ P := IsOpenImmersion.lift P.ι m hmP
  have hm' : m' ≫ P.ι = m := IsOpenImmersion.lift_fac _ _ _
  let g : P.toScheme ⟶ U := (I.subschemeι ∣_ V) ≫ j.isoOpensRange.inv
  have hg : m' ≫ g = i := by
    rw [← cancel_mono j]
    simp only [g, Category.assoc, Scheme.Hom.isoOpensRange_inv_comp]
    rw [show I.subschemeι ∣_ V ≫ V.ι = P.ι ≫ I.subschemeι from morphismRestrict_ι _ _,
      reassoc_of% hm', hm]
  have : IsClosedImmersion (m' ≫ g) := hg ▸ inferInstance
  have : IsClosedImmersion m' := IsClosedImmersion.of_comp_isClosedImmersion m' g
  have : Surjective m' := by
    refine ⟨fun p ↦ ?_⟩
    have hpV : I.subschemeι (P.ι p) ∈ (V : Set X) := by
      have := p.2
      exact this
    rw [hV, Scheme.Hom.coe_opensRange] at hpV
    obtain ⟨u, hu⟩ := hpV
    have hcl : j u ∈ closure ({η} : Set X) := by
      rw [hu]
      have h := Set.mem_range_self (f := I.subschemeι) (P.ι p)
      rw [Scheme.IdealSheafData.range_subschemeι] at h
      simpa [I] using h
    have hui : u ∈ Set.range i := by
      have h1 : u ∈ closure (j ⁻¹' {η}) := by
        rw [← j.isOpenEmbedding.isOpenMap.preimage_closure_eq_closure_preimage j.continuous]
        exact hcl
      have h2 : j ⁻¹' {η} ⊆ Set.range i := fun u' hu' ↦
        ⟨genericPoint W, j.isOpenEmbedding.injective (hu'.symm ▸ hη ▸ rfl)⟩
      exact i.isClosedEmbedding.isClosed_range.closure_subset_iff.mpr h2 h1
    obtain ⟨w, rfl⟩ := hui
    refine ⟨w, P.ι.isOpenEmbedding.injective ?_⟩
    apply I.subschemeι.isClosedEmbedding.injective
    have hw : P.ι (m' w) = m w := by rw [← Scheme.Hom.comp_apply, hm']
    rw [hw, ← Scheme.Hom.comp_apply, hm, Scheme.Hom.comp_apply, hu]
  have : IsIso m' := isIso_of_isClosedImmersion_of_surjective m'
  rw [← hm']
  infer_instance

end HodgeAtoms
