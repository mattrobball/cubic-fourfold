module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.genus_zero
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Descent
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Contracted.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Genus
public import Mathlib.AlgebraicGeometry.Normalization
public import TauCeti.AlgebraicGeometry.Curves.Normalization
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.iff_log_canonical
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.genus_zero_component_h1
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.fibre_iso.normalization_iso
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.fibre_iso.cohomology_iso
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.normalization_h1_finite

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms

/-- Stability forces a contracted rational component to have positive log-canonical degree. -/
@[blueprint "stable_contracted_component_log_degree"]
theorem stableContractedComponent_logDegree_pos
    {K : Type u} [Field K] [IsAlgClosed K] {Y : Scheme.{u}}
    [Y.Over (Spec (.of K))] (n : ℕ)
    (P : PointedPrestableFamily (Spec (.of K)) n)
    (f : P.total ⟶ Y)
    (hf : f ≫ (Y ↘ Spec (.of K)) = P.toBase)
    (hgenus : Stack.GenusZero P.toBase)
    (hstable : PrestableMap.IsStableMap ⟨P, f, hf⟩)
    (v : Set P.total) (hv : v ∈ irreducibleComponents P.total)
    (hcontracted : (⟨P, f, hf⟩ : PrestableMap (Y ↘ Spec (.of K)) n).IsContractedComponent v) :
    let g := P.total.fromSpecResidueField hv.1.genericPoint
    let ν := g.fromNormalization
    letI : g.normalization.Over (Spec (.of K)) := ⟨ν ≫ P.toBase⟩
    let s_v := {x : g.normalization | ν x ∉ P.toBase.smoothLocus ∨
      ∃ j : Fin n, ν x ∈ Set.range (P.marking j)}.ncard
    1 ≤ -2 + (s_v : ℤ) := by
  classical
  -- Over instances for the two normalizations, as in the statement.
  letI : (P.total.fromSpecResidueField hv.1.genericPoint).normalization.Over
      (Spec (.of K)) :=
    ⟨(P.total.fromSpecResidueField hv.1.genericPoint).fromNormalization ≫ P.toBase⟩
  haveI : FiniteDimensional K (Scheme.Modules.Cohomology
      (InvertibleSheaf.trivial
        (P.total.fromSpecResidueField hv.1.genericPoint).normalization).obj 1) :=
    finiteDimensional_cohomology_one_normalization_fromSpecResidueField K P.toBase
      hv.1.genericPoint
  -- The preimage of `v` under the first projection of the identity fibre.
  have hE'c : (Limits.pullback.fst P.toBase (𝟙 (Spec (.of K)))) ⁻¹' v ∈
      irreducibleComponents ↥(Limits.pullback P.toBase (𝟙 (Spec (.of K)))) :=
    preimage_mem_irreducibleComponents hv
      (Limits.pullback.fst P.toBase (𝟙 (Spec (.of K)))).isOpenEmbedding
      (by rw [Set.range_eq_univ.2 (Limits.pullback.fst P.toBase (𝟙 (Spec (.of K)))).surjective, Set.inter_univ]; exact hv.1.nonempty)
  have hE' : ((⟨P, f, hf⟩ : PrestableMap (Y ↘ Spec (.of K)) n).pullback
      (𝟙 (Spec (.of K)))).IsContractedComponent
      ((Limits.pullback.fst P.toBase (𝟙 (Spec (.of K)))) ⁻¹' v) := by
    refine (PrestableMap.isContractedComponent_iff _).2 ⟨hE'c, ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩
    apply (Limits.pullback.fst (Y ↘ Spec (.of K)) (𝟙 (Spec (.of K)))).isEmbedding.injective
    have hmap := (⟨P, f, hf⟩ : PrestableMap (Y ↘ Spec (.of K)) n).pullback_map_fst
      (𝟙 (Spec (.of K)))
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hmap]
    exact hcontracted.subsingleton_image ⟨_, hx, rfl⟩ ⟨_, hx', rfl⟩
  -- The stability inequality on the identity fibre at `v`.
  have hineq := (HodgeAtoms.isStableMap_iff
    (⟨P, f, hf⟩ : PrestableMap (Y ↘ Spec (.of K)) n)).mp hstable K
    (𝟙 (Spec (.of K))) _ hE'
  -- The generic point of the preimage maps to the generic point of `v`.
  have hpt : (Limits.pullback.fst P.toBase (𝟙 (Spec (.of K)))) hE'c.1.genericPoint =
      hv.1.genericPoint := by
    have h₁ := (hE'c.1.isGenericPoint_genericPoint_closure).image
      (Limits.pullback.fst P.toBase (𝟙 (Spec (.of K)))).continuous
    rw [(isClosed_of_mem_irreducibleComponents _ hE'c).closure_eq,
      Set.image_preimage_eq v
        (Limits.pullback.fst P.toBase (𝟙 (Spec (.of K)))).surjective,
      (isClosed_of_mem_irreducibleComponents _ hv).closure_eq] at h₁
    have h₂ := hv.1.isGenericPoint_genericPoint_closure
    rw [(isClosed_of_mem_irreducibleComponents _ hv).closure_eq] at h₂
    exact h₁.eq h₂
  obtain ⟨ψn, hψn⟩ := exists_normalization_fromSpecResidueField_iso
    (Limits.pullback.fst P.toBase (𝟙 (Spec (.of K)))) hE'c.1.genericPoint
  have hcomp : Limits.pullback.fst P.toBase (𝟙 (Spec (.of K))) ≫ P.toBase =
      Limits.pullback.snd P.toBase (𝟙 (Spec (.of K))) := by
    rw [← Category.comp_id (Limits.pullback.snd P.toBase (𝟙 (Spec (.of K))))]
    exact Limits.pullback.condition
  have hs : ∀ w, (Limits.pullback.fst P.toBase (𝟙 (Spec (.of K)))) w ∈
        P.toBase.smoothLocus ↔
      w ∈ (Limits.pullback.snd P.toBase (𝟙 (Spec (.of K)))).smoothLocus := by
    intro w
    rw [Scheme.Hom.mem_smoothLocus (f := Limits.pullback.snd P.toBase (𝟙 (Spec (.of K)))),
      ← hcomp, ← Scheme.Hom.mem_smoothLocus, ← Scheme.Hom.preimage_smoothLocus_eq]
    rfl
  have hm : ∀ w (i : Fin n), (Limits.pullback.fst P.toBase (𝟙 (Spec (.of K)))) w ∈
        Set.range (P.marking i) ↔
      w ∈ Set.range ((P.pullback (𝟙 (Spec (.of K)))).marking i) := by
    intro w i
    have hmi := P.pullback_marking_fst (𝟙 (Spec (.of K))) i
    simp only [Category.id_comp] at hmi
    rw [← hmi]
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨t, (Limits.pullback.fst P.toBase (𝟙 (Spec (.of K)))).isEmbedding.injective
        (by rw [← ht]; exact (Scheme.Hom.comp_apply _ _ _).symm)⟩
    · rintro ⟨t, rfl⟩
      exact ⟨t, Scheme.Hom.comp_apply _ _ _⟩
  have hset : {z : ((Limits.pullback P.toBase (𝟙 (Spec (.of K)))).fromSpecResidueField
        hE'c.1.genericPoint).normalization |
        ((Limits.pullback P.toBase (𝟙 (Spec (.of K)))).fromSpecResidueField
          hE'c.1.genericPoint).fromNormalization z ∉
          (Limits.pullback.snd P.toBase (𝟙 (Spec (.of K)))).smoothLocus ∨
        ∃ i : Fin n, ((Limits.pullback P.toBase (𝟙 (Spec (.of K)))).fromSpecResidueField
          hE'c.1.genericPoint).fromNormalization z ∈
          Set.range ((P.pullback (𝟙 (Spec (.of K)))).marking i)} =
      ψn.hom ⁻¹' {z : (P.total.fromSpecResidueField
        ((Limits.pullback.fst P.toBase (𝟙 (Spec (.of K)))) hE'c.1.genericPoint)).normalization |
        (P.total.fromSpecResidueField
          ((Limits.pullback.fst P.toBase (𝟙 (Spec (.of K)))) hE'c.1.genericPoint)).fromNormalization z ∉
          P.toBase.smoothLocus ∨
        ∃ i : Fin n, (P.total.fromSpecResidueField
          ((Limits.pullback.fst P.toBase (𝟙 (Spec (.of K)))) hE'c.1.genericPoint)).fromNormalization z ∈
          Set.range (P.marking i)} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    have hz : (P.total.fromSpecResidueField
        ((Limits.pullback.fst P.toBase (𝟙 (Spec (.of K)))) hE'c.1.genericPoint)).fromNormalization
        (ψn.hom z) =
        (Limits.pullback.fst P.toBase (𝟙 (Spec (.of K))))
          (((Limits.pullback P.toBase (𝟙 (Spec (.of K)))).fromSpecResidueField
            hE'c.1.genericPoint).fromNormalization z) := by
      rw [← Scheme.Hom.comp_apply, hψn, Scheme.Hom.comp_apply]
    rw [hz, hs]
    simp only [hm]
  have hN := Set.ncard_preimage_of_injective_subset_range ψn.hom.isEmbedding.injective
    (s := {z : (P.total.fromSpecResidueField
      ((Limits.pullback.fst P.toBase (𝟙 (Spec (.of K)))) hE'c.1.genericPoint)).normalization |
      (P.total.fromSpecResidueField
        ((Limits.pullback.fst P.toBase (𝟙 (Spec (.of K)))) hE'c.1.genericPoint)).fromNormalization z ∉
        P.toBase.smoothLocus ∨
      ∃ i : Fin n, (P.total.fromSpecResidueField
        ((Limits.pullback.fst P.toBase (𝟙 (Spec (.of K)))) hE'c.1.genericPoint)).fromNormalization z ∈
        Set.range (P.marking i)})
    (by rw [Set.range_eq_univ.2 ψn.hom.surjective]; exact Set.subset_univ _)
  rw [← hset] at hN
  -- The genus of the normalization of `v` is zero.
  have hX : Subsingleton (Scheme.Modules.Cohomology
      (SheafOfModules.unit P.total.ringCatSheaf) 1) := by
    letI : (Limits.pullback P.toBase (𝟙 (Spec (.of K)))).Over (Spec (.of K)) :=
      ⟨Limits.pullback.snd P.toBase (𝟙 (Spec (.of K)))⟩
    letI : P.total.Over (Spec (.of K)) := ⟨P.toBase⟩
    haveI : (asIso (Limits.pullback.fst P.toBase (𝟙 (Spec (.of K))))).hom.IsOver
        (Spec (.of K)) := ⟨by
      show (Limits.pullback.fst P.toBase (𝟙 (Spec (.of K)))) ≫ P.toBase =
        Limits.pullback.snd P.toBase (𝟙 (Spec (.of K)))
      exact hcomp⟩
    obtain ⟨e1⟩ := nonempty_cohomology_trivial_linearEquiv_of_iso K
      (asIso (Limits.pullback.fst P.toBase (𝟙 (Spec (.of K))))) 1
    rw [InvertibleSheaf.trivial_obj, InvertibleSheaf.trivial_obj] at e1
    letI := Scheme.Modules.cohomologyBaseModule K
      (Limits.pullback P.toBase (𝟙 (Spec (.of K)))) (SheafOfModules.free PUnit) 1
    letI := Scheme.Modules.cohomologyBaseModule K
      (Limits.pullback P.toBase (𝟙 (Spec (.of K))))
      (SheafOfModules.unit (Limits.pullback P.toBase (𝟙 (Spec (.of K)))).ringCatSheaf) 1
    letI := Scheme.Modules.cohomologyBaseModule K P.total
      (SheafOfModules.free PUnit) 1
    letI := Scheme.Modules.cohomologyBaseModule K P.total
      (SheafOfModules.unit P.total.ringCatSheaf) 1
    have eu1 := Scheme.Modules.cohomologyBaseLinearEquivOfIso K
      (TauCeti.SheafOfModules.freePUnitIsoUnit
        (Limits.pullback P.toBase (𝟙 (Spec (.of K)))).ringCatSheaf) 1
    have eu2 := Scheme.Modules.cohomologyBaseLinearEquivOfIso K
      (TauCeti.SheafOfModules.freePUnitIsoUnit P.total.ringCatSheaf) 1
    have transport : ∀ {A B : Type u} [AddCommGroup A] [AddCommGroup B]
        [Module K A] [Module K B] (e : A ≃ₗ[K] B),
        Subsingleton A → Subsingleton B := by
      intro A B _ _ _ _ e h
      haveI := h
      exact ⟨fun a b ↦ by
        have hh := congrArg e (Subsingleton.elim (e.symm a) (e.symm b))
        simpa using hh⟩
    exact transport eu2 (transport e1 (transport eu1.symm
      (hgenus K (𝟙 (Spec (.of K))))))
  have hsub := subsingleton_cohomology_one_normalization_of_irreducibleComponent
    K P.toBase hX hv
  -- The genus of the pullback normalization equals that of `v`'s normalization.
  letI : ((Limits.pullback P.toBase (𝟙 (Spec (.of K)))).fromSpecResidueField
      hE'c.1.genericPoint).normalization.Over (Spec (.of K)) :=
    ⟨((Limits.pullback P.toBase (𝟙 (Spec (.of K)))).fromSpecResidueField
      hE'c.1.genericPoint).fromNormalization ≫ (P.pullback (𝟙 (Spec (.of K)))).toBase⟩
  haveI : FiniteDimensional K (Scheme.Modules.Cohomology
      (InvertibleSheaf.trivial
        ((Limits.pullback P.toBase (𝟙 (Spec (.of K)))).fromSpecResidueField
          hE'c.1.genericPoint).normalization).obj 1) :=
    finiteDimensional_cohomology_one_normalization_fromSpecResidueField K
      (P.pullback (𝟙 (Spec (.of K)))).toBase hE'c.1.genericPoint
  letI : (P.total.fromSpecResidueField
      ((Limits.pullback.fst P.toBase (𝟙 (Spec (.of K)))) hE'c.1.genericPoint)).normalization.Over
      (Spec (.of K)) :=
    ⟨(P.total.fromSpecResidueField
      ((Limits.pullback.fst P.toBase (𝟙 (Spec (.of K)))) hE'c.1.genericPoint)).fromNormalization ≫
        P.toBase⟩
  haveI : FiniteDimensional K (Scheme.Modules.Cohomology
      (InvertibleSheaf.trivial (P.total.fromSpecResidueField
        ((Limits.pullback.fst P.toBase (𝟙 (Spec (.of K)))) hE'c.1.genericPoint)).normalization).obj 1) :=
    finiteDimensional_cohomology_one_normalization_fromSpecResidueField K P.toBase _
  have hg0' : (P.total.fromSpecResidueField
      ((Limits.pullback.fst P.toBase (𝟙 (Spec (.of K)))) hE'c.1.genericPoint)).normalization.genus K =
      0 := by
    have hsub' : Subsingleton (Scheme.Modules.Cohomology
        (SheafOfModules.unit (P.total.fromSpecResidueField
          ((Limits.pullback.fst P.toBase (𝟙 (Spec (.of K)))) hE'c.1.genericPoint)).normalization.ringCatSheaf) 1) :=
      hpt.symm ▸ hsub
    haveI := hsub'
    rw [Scheme.genus_def, InvertibleSheaf.trivial_obj,
      Scheme.Modules.finrank_cohomology_congr K
        (TauCeti.SheafOfModules.freePUnitIsoUnit _) 1]
    let := Scheme.Modules.cohomologyBaseModule K
      ((P.total.fromSpecResidueField
        ((Limits.pullback.fst P.toBase (𝟙 (Spec (.of K)))) hE'c.1.genericPoint)).normalization)
      (SheafOfModules.unit ((P.total.fromSpecResidueField
        ((Limits.pullback.fst P.toBase (𝟙 (Spec (.of K)))) hE'c.1.genericPoint)).normalization).ringCatSheaf) 1
    exact Module.finrank_zero_of_subsingleton
  haveI : ψn.hom.IsOver (Spec (.of K)) := ⟨by
    change ψn.hom ≫ (P.total.fromSpecResidueField
        ((Limits.pullback.fst P.toBase (𝟙 (Spec (.of K)))) hE'c.1.genericPoint)).fromNormalization ≫
        P.toBase =
      ((Limits.pullback P.toBase (𝟙 (Spec (.of K)))).fromSpecResidueField
        hE'c.1.genericPoint).fromNormalization ≫
          Limits.pullback.snd P.toBase (𝟙 (Spec (.of K)))
    rw [reassoc_of% hψn, hcomp]⟩
  have hg : ((Limits.pullback P.toBase (𝟙 (Spec (.of K)))).fromSpecResidueField
        hE'c.1.genericPoint).normalization.genus K =
      (P.total.fromSpecResidueField
        ((Limits.pullback.fst P.toBase (𝟙 (Spec (.of K)))) hE'c.1.genericPoint)).normalization.genus K :=
    genus_eq_of_isIso K ψn.hom
  -- Assemble the inequality.
  have hineq' : (0 : ℤ) <
      2 * (((Limits.pullback P.toBase (𝟙 (Spec (.of K)))).fromSpecResidueField
          hE'c.1.genericPoint).normalization.genus K : ℤ) - 2 +
        ({z : ((Limits.pullback P.toBase (𝟙 (Spec (.of K)))).fromSpecResidueField
            hE'c.1.genericPoint).normalization |
          ((Limits.pullback P.toBase (𝟙 (Spec (.of K)))).fromSpecResidueField
            hE'c.1.genericPoint).fromNormalization z ∉
            (Limits.pullback.snd P.toBase (𝟙 (Spec (.of K)))).smoothLocus ∨
          ∃ i : Fin n, ((Limits.pullback P.toBase (𝟙 (Spec (.of K)))).fromSpecResidueField
            hE'c.1.genericPoint).fromNormalization z ∈
            Set.range ((P.pullback (𝟙 (Spec (.of K)))).marking i)}.ncard : ℤ) := by
    unfold specialPointCount at hineq
    exact hineq
  rw [hg, hN, hg0'] at hineq'
  dsimp only
  rw [← hpt]
  omega

end HodgeAtoms
