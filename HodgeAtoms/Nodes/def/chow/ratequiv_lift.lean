module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Chow.OpenRestriction
import HodgeAtoms.Nodes.«def».chow.open_closure
import HodgeAtoms.Nodes.«def».chow.ratequiv_family_cycle
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic

/-!
# Lifting a rational equivalence from an open subscheme (step of Stacks 02RX)

Let `k` be a field and `j : U ⟶ X` an open immersion of schemes locally of finite type over `k`.
Every `n`-cycle on `U` rationally equivalent to zero is the restriction of an `n`-cycle on `X`
rationally equivalent to zero: a witnessing family `(W_c, r_c)` on `U` extends to the family of the
closures `W̄_c` of the `W_c` in `X`, with the same rational functions
([Stacks, Lemma 42.19.3](https://stacks.math.columbia.edu/tag/02RX), proof).

Proof adapted from AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit
c496df0d9beea9deaeabcea8492605f9a0a2313b,
StacksFrontier/AlgebraicGeometry/Chow/RationalEquivalence/LocalizationSequence.lean
(`Stacks.Chow.exists_rationallyEquivalent_properPushforward_of_cycleGroupRestrict`), Apache-2.0.
Modified: restated on Tau Ceti's Chow carrier.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow

universe u

namespace HodgeAtoms.Chow

/-- Over a field `k`, every `n`-cycle on an open subscheme `j : U ⟶ X` that is rationally
equivalent to zero on `U` is the restriction of an `n`-cycle on `X` rationally equivalent to zero
on `X`. -/
@[blueprint "def.chow.ratequiv_lift"]
theorem exists_mem_ratEquiv_cyclesRestrict_eq (k : Type u) [Field k] {X U : Scheme.{u}}
    [X.Over (Spec (.of k))] [U.Over (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] [LocallyOfFiniteType (U ↘ Spec (.of k))]
    [IsLocallyNoetherian X] [IsLocallyNoetherian U]
    (j : U ⟶ X) [IsOpenImmersion j] [j.IsOver (Spec (.of k))] {n : ℤ}
    {β : cyclesOfDimension U n} (hβ : β ∈ RatEquiv U n) :
    ∃ γ ∈ RatEquiv X n, cyclesRestrict k j γ = β := by
  classical
  obtain ⟨F, hF⟩ := mem_ratEquiv_iff.mp hβ
  -- The closures of the members of the family.
  choose Wb hWb ib hib m hm hmib using fun c ↦
    exists_isOpenImmersion_isClosedImmersion_closure j (F.i c)
  have hdom (c : F.ι) : IsDominant (m c) := by
    rw [isDominant_iff]
    exact (IsOpenImmersion.isOpen_range _).dense (Set.range_nonempty _)
  -- Along the open immersion `m c`, the pullback of rational functions is an isomorphism.
  have hiso (c : F.ι) : IsIso (Scheme.Hom.functionFieldMap (m c)) := by
    have e := (m c).genericPoint_eq_of_isDominant
    have hφ : (Wb c).presheaf.stalkSpecializes (specializes_of_eq e) ≫
        (m c).stalkMap (genericPoint (F.W c)) = (Scheme.Hom.functionFieldMap (m c)) := by
      rw [Scheme.Hom.eq_functionFieldMap_iff, Spec.map_comp_assoc,
        Scheme.SpecMap_stalkSpecializes_fromSpecStalk, Scheme.SpecMap_stalkMap_fromSpecStalk]
    have : IsIso ((Wb c).presheaf.stalkSpecializes (specializes_of_eq e)) :=
      ((Wb c).presheaf.stalkCongr (Inseparable.of_eq e.symm)).isIso_hom
    rw [← hφ]
    infer_instance
  have hpt (c : F.ι) (w : F.W c) : ib c (m c w) = j (F.i c w) := by
    rw [← Scheme.Hom.comp_apply, hmib, Scheme.Hom.comp_apply]
  -- The image of the closure is the closure of the image.
  have hrange (c : F.ι) : Set.range (ib c) = closure (j '' Set.range (F.i c)) := by
    have hd : closure (Set.range (m c)) = Set.univ :=
      ((IsOpenImmersion.isOpen_range (m c)).dense (Set.range_nonempty _)).closure_eq
    have himg : j '' Set.range (F.i c) = ib c '' Set.range (m c) := by
      ext x
      constructor
      · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
        exact ⟨m c w, ⟨w, rfl⟩, hpt c w⟩
      · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
        exact ⟨F.i c w, ⟨w, rfl⟩, (hpt c w).symm⟩
    rw [himg, (ib c).isClosedEmbedding.closure_image_eq, hd, Set.image_univ]
  have hmemU (c : F.ι) (u : U) : j u ∈ Set.range (ib c) ↔ u ∈ Set.range (F.i c) := by
    refine ⟨fun h ↦ ?_, fun ⟨w, hw⟩ ↦ ⟨m c w, by rw [hpt, hw]⟩⟩
    rw [hrange] at h
    have h1 : u ∈ closure (j ⁻¹' (j '' Set.range (F.i c))) := by
      rw [← j.isOpenEmbedding.isOpenMap.preimage_closure_eq_closure_preimage j.continuous]
      exact h
    rwa [Set.preimage_image_eq _ j.isOpenEmbedding.injective,
      (F.i c).isClosedEmbedding.isClosed_range.closure_eq] at h1
  -- The family of closures, with the same rational functions.
  let G : RatEquivFamily X n :=
    { ι := F.ι
      W := Wb
      i := ib
      isClosedImmersion := hib
      isIntegral := hWb
      genericPoint_mem := fun c ↦ by
        obtain ⟨d, hd, hdn⟩ := mem_pointsOfDimension.mp (F.genericPoint_mem c)
        refine mem_pointsOfDimension.mpr ⟨d, ?_, hdn⟩
        rw [← genericPoint_eq_of_isOpenImmersion (m c), ← Scheme.Hom.height_apply_eq_height (ib c),
          hpt, height_apply_of_isOpenImmersion k j, Scheme.Hom.height_apply_eq_height, hd]
      r := fun c ↦
        have := hdom c
        have := hiso c
        Units.map (inv (Scheme.Hom.functionFieldMap (m c))).hom.toMonoidHom (F.r c)
      locallyFinite := by
        intro x
        obtain ⟨_, ⟨V, hVaff, rfl⟩, hxV, -⟩ :=
          X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
        have hK : IsCompact (j ⁻¹' (V : Set X)) := j.isCompact_preimage hVaff.isCompact
        refine ⟨V, V.2.mem_nhds hxV,
          (F.locallyFinite.finite_nonempty_inter_compact hK).subset fun c hc ↦ ?_⟩
        obtain ⟨y, hy, hyV⟩ := hc
        change y ∈ Set.range (ib c) at hy
        rw [hrange] at hy
        obtain ⟨_, hvV, u, hu, rfl⟩ := mem_closure_iff.mp hy V V.2 hyV
        exact ⟨u, hu, hvV⟩ }
  refine ⟨⟨G.cycle, RatEquivFamily.cycle_mem_cyclesOfDimension k G⟩,
    mem_ratEquiv_iff.mpr ⟨G, rfl⟩, ?_⟩
  refine Subtype.ext (Function.locallyFinsuppWithin.ext fun u ↦ ?_)
  rw [cyclesRestrict_apply]
  change G.cycle (j u) = (β : AlgebraicCycle U ℤ) u
  rw [← hF, RatEquivFamily.cycle_apply, RatEquivFamily.cycle_apply]
  refine finsum_congr fun c ↦ ?_
  by_cases hu : u ∈ Set.range (F.i c)
  · obtain ⟨w, rfl⟩ := hu
    have := hdom c
    have := hiso c
    have : IsLocallyNoetherian (Wb c) := LocallyOfFiniteType.isLocallyNoetherian (ib c)
    rw [← hpt, G.component_apply c (m c w), F.component_apply,
      ← TauCeti.AlgebraicGeometry.Scheme.ord_functionFieldMap (m c)]
    congr 1
    change (Scheme.Hom.functionFieldMap (m c)).hom ((inv (Scheme.Hom.functionFieldMap (m c))).hom (F.r c : _)) = _
    rw [← CommRingCat.comp_apply, IsIso.inv_hom_id, CommRingCat.id_apply]
  · rw [F.component_apply_eq_zero_of_notMem_range c hu,
      G.component_apply_eq_zero_of_notMem_range c fun h ↦ hu ((hmemU c u).mp h)]

end HodgeAtoms.Chow
