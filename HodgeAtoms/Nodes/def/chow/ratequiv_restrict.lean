module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Chow.OpenRestriction
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic

/-!
# Restriction to an open subscheme preserves rational equivalence (Stacks 02S1, open case)

Let `k` be a field and `j : U ⟶ X` an open immersion of schemes locally of finite type over `k`.
Restriction of `n`-cycles along `j` (Tau Ceti's `Chow.cyclesRestrict`) sends cycles rationally
equivalent to zero on `X` to cycles rationally equivalent to zero on `U`: this is the case of an
open immersion of [Stacks, Lemma 42.20.2](https://stacks.math.columbia.edu/tag/02S1), flat
pullback along `j` being restriction.

A witnessing family `(W_c, r_c)` on `X` restricts to the family of the open subschemes
`W_c ∩ U` that are nonempty, with the restricted rational functions: they are integral closed
subschemes of `U` of the same dimension (over a field an open immersion keeps the dimension of
points), and the orders of vanishing agree (`TauCeti.AlgebraicGeometry.Scheme.ord_functionFieldMap`).

Proof adapted from AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit
c496df0d9beea9deaeabcea8492605f9a0a2313b,
StacksFrontier/AlgebraicGeometry/Chow/FlatPullback/OpenImmersionRationalEquivalence.lean,
Apache-2.0. Modified: restated on Tau Ceti's Chow carrier.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow

universe u

namespace HodgeAtoms.Chow

/-- **Stacks 02S1 for an open immersion.** Over a field `k`, restriction of `n`-cycles along an
open immersion `j : U ⟶ X` of schemes locally of finite type over `k` sends cycles rationally
equivalent to zero on `X` to cycles rationally equivalent to zero on `U`. -/
@[blueprint "def.chow.ratequiv_restrict"]
theorem cyclesRestrict_mem_ratEquiv (k : Type u) [Field k] {X U : Scheme.{u}}
    [X.Over (Spec (.of k))] [U.Over (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] [LocallyOfFiniteType (U ↘ Spec (.of k))]
    [IsLocallyNoetherian X] [IsLocallyNoetherian U]
    (j : U ⟶ X) [IsOpenImmersion j] [j.IsOver (Spec (.of k))] {n : ℤ}
    {α : cyclesOfDimension X n} (hα : α ∈ RatEquiv X n) :
    cyclesRestrict k j α ∈ RatEquiv U n := by
  classical
  obtain ⟨F, hF⟩ := mem_ratEquiv_iff.mp hα
  set V : X.Opens := j.opensRange with hV
  -- The members meeting `U`, and their parts over `U`.
  let ι' := {c : F.ι // Nonempty ((F.i c) ⁻¹ᵁ V)}
  have hne (c : ι') : Nonempty ((F.i c.1) ⁻¹ᵁ V) := c.2
  let W' (c : ι') : Scheme.{u} := ((F.i c.1) ⁻¹ᵁ V).toScheme
  let i' (c : ι') : W' c ⟶ U := (F.i c.1 ∣_ V) ≫ j.isoOpensRange.inv
  have hi'j (c : ι') : i' c ≫ j = ((F.i c.1) ⁻¹ᵁ V).ι ≫ F.i c.1 := by
    simp only [i', Category.assoc, Scheme.Hom.isoOpensRange_inv_comp]
    exact morphismRestrict_ι (F.i c.1) V
  have hint (c : ι') : AlgebraicGeometry.IsIntegral (W' c) :=
    haveI := hne c; isIntegral_of_isOpenImmersion ((F.i c.1) ⁻¹ᵁ V).ι
  have hdom (c : ι') : IsDominant ((F.i c.1) ⁻¹ᵁ V).ι := by
    have := hne c
    rw [isDominant_iff]
    exact (IsOpenImmersion.isOpen_range _).dense (Set.range_nonempty _)
  have hpt (c : ι') (w : W' c) : j (i' c w) = F.i c.1 (((F.i c.1) ⁻¹ᵁ V).ι w) := by
    rw [← Scheme.Hom.comp_apply, hi'j, Scheme.Hom.comp_apply]
  -- A point of `U` lies on the part of `W_c` over `U` exactly when its image lies on `W_c`.
  have hrange (c : ι') (u : U) : u ∈ Set.range (i' c) ↔ j u ∈ Set.range (F.i c.1) := by
    refine ⟨fun ⟨w, hw⟩ ↦ ⟨_, (hpt c w).symm.trans (congrArg j hw)⟩, fun ⟨w, hw⟩ ↦ ?_⟩
    have hwV : w ∈ (F.i c.1) ⁻¹ᵁ V := by
      change F.i c.1 w ∈ (V : Set X)
      rw [hw, hV, Scheme.Hom.coe_opensRange]
      exact ⟨u, rfl⟩
    exact ⟨⟨w, hwV⟩, j.isOpenEmbedding.injective ((hpt c ⟨w, hwV⟩).trans hw)⟩
  have hout (c : F.ι) (hc : ¬ Nonempty ((F.i c) ⁻¹ᵁ V)) (u : U) : j u ∉ Set.range (F.i c) := by
    rintro ⟨w, hw⟩
    refine hc ⟨⟨w, ?_⟩⟩
    change F.i c w ∈ (V : Set X)
    rw [hw, hV, Scheme.Hom.coe_opensRange]
    exact ⟨u, rfl⟩
  let G : RatEquivFamily U n :=
    { ι := ι'
      W := W'
      i := i'
      isClosedImmersion := fun _ ↦ inferInstance
      isIntegral := hint
      genericPoint_mem := fun c ↦ by
        have := hint c
        have := hne c
        obtain ⟨m, hm, hmn⟩ := mem_pointsOfDimension.mp (F.genericPoint_mem c.1)
        refine mem_pointsOfDimension.mpr ⟨m, ?_, hmn⟩
        rw [← Scheme.Hom.height_apply_eq_height (i' c), ← height_apply_of_isOpenImmersion k j,
          hpt, Scheme.Hom.height_apply_eq_height, genericPoint_eq_of_isOpenImmersion, hm]
      r := fun c ↦
        have := hint c
        have := hdom c
        Units.map (Scheme.Hom.functionFieldMap ((F.i c.1) ⁻¹ᵁ V).ι).hom.toMonoidHom (F.r c.1)
      locallyFinite := by
        have h := (F.locallyFinite.preimage_continuous j.continuous).comp_injective
          (Subtype.val_injective (p := fun c : F.ι ↦ Nonempty ((F.i c) ⁻¹ᵁ V)))
        convert h using 2 with c
        ext u
        exact hrange c u }
  refine mem_ratEquiv_iff.mpr ⟨G, ?_⟩
  ext u
  have hterm (c : ι') : G.component c u = F.component c.1 (j u) := by
    by_cases hu : u ∈ Set.range (i' c)
    · obtain ⟨w, rfl⟩ := hu
      have := hint c
      have := hdom c
      refine (G.component_apply c w).trans ?_
      rw [hpt, F.component_apply, ← TauCeti.AlgebraicGeometry.Scheme.ord_functionFieldMap]
      rfl
    · rw [G.component_apply_eq_zero_of_notMem_range c hu,
        F.component_apply_eq_zero_of_notMem_range c.1 fun h ↦ hu ((hrange c u).mpr h)]
  rw [RatEquivFamily.cycle_apply, cyclesRestrict_apply, ← hF, RatEquivFamily.cycle_apply,
    show (∑ᶠ c : G.ι, G.component c u) = ∑ᶠ c : ι', F.component c.1 (j u) from
      finsum_congr hterm]
  refine (finsum_subtype_eq_finsum_cond (f := fun c ↦ F.component c (j u))
    fun c : F.ι ↦ Nonempty ((F.i c) ⁻¹ᵁ V)).trans (finsum_congr fun c ↦ ?_)
  by_cases hc : Nonempty ((F.i c) ⁻¹ᵁ V)
  · simp only [finsum_eq_if, hc, ite_true]
  · simp only [finsum_eq_if, hc, ite_false, F.component_apply_eq_zero_of_notMem_range c (hout c hc u)]

end HodgeAtoms.Chow
