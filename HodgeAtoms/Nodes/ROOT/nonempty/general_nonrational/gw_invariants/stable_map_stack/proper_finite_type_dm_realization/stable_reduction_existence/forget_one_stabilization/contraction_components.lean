module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
public import Mathlib.AlgebraicGeometry.Normalization
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
import TauCeti.AlgebraicGeometry.LineBundle.SectionDegree
import StacksFrontier.AlgebraicGeometry.Pullback.AffineOpens
import StacksFrontier.AlgebraicGeometry.LocalCohomology.CoherentPushforwardCriterion.NormalizationStalkDimension
import HodgeAtoms.Nodes.def.stack_layer.is_stable_map.normalization_point_finite
import HodgeAtoms.Nodes.def.stack_layer.is_stable_map.normalization_h1_finite
import HodgeAtoms.Nodes.def.stack_layer.is_stable_map.proper_coherent_finite

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms

private theorem range_fromNormalization_component {X : Scheme.{u}} {v : Set X}
    (hv : v ∈ irreducibleComponents X)
    [IsFinite (X.fromSpecResidueField hv.1.genericPoint).fromNormalization] :
    Set.range (X.fromSpecResidueField hv.1.genericPoint).fromNormalization = v := by
  set η := hv.1.genericPoint with hη
  set g := X.fromSpecResidueField η with hg
  have hgen : IsGenericPoint η v := by
    have := hv.1.isGenericPoint_genericPoint_closure
    rwa [(isClosed_of_mem_irreducibleComponents v hv).closure_eq] at this
  have hrg : Set.range g = {η} := Scheme.range_fromSpecResidueField η
  have hfac : g.toNormalization ≫ g.fromNormalization = g := g.toNormalization_fromNormalization
  have hcomp : ∀ z, g.fromNormalization (g.toNormalization z) = g z := by
    intro z
    rw [← Scheme.Hom.comp_apply, hfac]
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨n, rfl⟩
    have hn : n ∈ closure (Set.range g.toNormalization) := g.toNormalization.denseRange n
    have h2 := image_closure_subset_closure_image g.fromNormalization.continuous
      (Set.mem_image_of_mem g.fromNormalization hn)
    rw [← Set.range_comp, show g.fromNormalization ∘ g.toNormalization = g from funext hcomp,
      hrg, hgen.def] at h2
    exact h2
  · rw [← hgen.def]
    refine closure_minimal ?_ g.fromNormalization.isClosedMap.isClosed_range
    have : η ∈ Set.range g := by
      rw [hrg]
      rfl
    obtain ⟨z, hz⟩ := this
    exact Set.singleton_subset_iff.mpr ⟨g.toNormalization z, (hcomp z).trans hz⟩

/-- Let `X` be a proper curve over a field, `v` an irreducible component of `X`, `L` an invertible
sheaf on `X` and `t` a section of `L` over an open containing `v` which does not vanish at some
point of `v`. Then `L` has degree zero on `v` exactly when `t` vanishes nowhere on `v`. -/
theorem eulerDegree_component_eq_zero_iff_le_nonvanishingLocus (K : Type u) [Field K]
    {X : Scheme.{u}} (q : X ⟶ Spec (.of K)) [IsProper q] [RelativeDimensionLE 1 q]
    (L : InvertibleSheaf X) (v : Set X) (hv : v ∈ irreducibleComponents X) (W : X.Opens)
    (hvW : v ⊆ W) (t : Γ(L.obj, W)) (hne : (v ∩ (L.obj.nonvanishingLocus t : Set X)).Nonempty) :
    let g := X.fromSpecResidueField hv.1.genericPoint
    let ν := g.fromNormalization
    letI : g.normalization.Over (Spec (.of K)) := ⟨ν ≫ q⟩
    InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback ν).obj L) = 0 ↔
      v ⊆ L.obj.nonvanishingLocus t := by
  dsimp only
  set ν := (X.fromSpecResidueField hv.1.genericPoint).fromNormalization with hν
  let : (X.fromSpecResidueField hv.1.genericPoint).normalization.Over (Spec (.of K)) :=
    ⟨ν ≫ q⟩
  have : IsFinite ν := isFinite_fromNormalization_fromSpecResidueField K q hv.1.genericPoint
  have : IsProper ((X.fromSpecResidueField hv.1.genericPoint).normalization ↘ Spec (.of K)) :=
    inferInstanceAs (IsProper (ν ≫ q))
  have : RelativeDimensionLE 0 ν := inferInstance
  have : RelativeDimensionLE 1
      ((X.fromSpecResidueField hv.1.genericPoint).normalization ↘ Spec (.of K)) :=
    RelativeDimensionLE.comp (d := 0) (e := 1) ν q
  have : FiniteDimensional K (Scheme.Modules.Cohomology
      (InvertibleSheaf.trivial
        (X.fromSpecResidueField hv.1.genericPoint).normalization).obj 1) :=
    finiteDimensional_cohomology_one_normalization_fromSpecResidueField K q hv.1.genericPoint
  have : FiniteDimensional K (Scheme.Modules.Cohomology
      (InvertibleSheaf.trivial
        (X.fromSpecResidueField hv.1.genericPoint).normalization).obj 0) :=
    finiteDimensional_cohomology_of_isProper K _ _ 0
  have hr : Set.range ν = v := range_fromNormalization_component hv
  have hW : ⊤ ≤ ν ⁻¹ᵁ W := fun n _ => hvW (hr.le (Set.mem_range_self n))
  set M := (InvertibleSheaf.pullback ν).obj L with hM
  let t' : Γ(M.obj, ⊤) := ν.pullbackSectionsLE L.obj W ⊤ hW t
  have hnv : M.obj.nonvanishingLocus t' = ν ⁻¹ᵁ L.obj.nonvanishingLocus t :=
    (Scheme.Hom.nonvanishingLocus_pullbackSectionsLE ν hW t).trans (top_inf_eq _)
  obtain ⟨x, hxv, hxt⟩ := hne
  obtain ⟨n, rfl⟩ : x ∈ Set.range ν := hr.ge hxv
  have hn : n ∈ M.obj.nonvanishingLocus t' := by
    rw [hnv]
    exact hxt
  have ht : t' ≠ 0 := by
    intro h0
    rw [h0, Scheme.Modules.nonvanishingLocus_zero] at hn
    exact hn
  have hfield : IsField Γ((X.fromSpecResidueField hv.1.genericPoint).normalization, ⊤) :=
    isField_of_universallyClosed K (ν ≫ q)
  rw [InvertibleSheaf.eulerDegree_eq_zero_iff_of_ne_zero K M t' ht]
  have htop : LineBundleClass.mk M = 1 ↔ M.obj.nonvanishingLocus t' = ⊤ := by
    constructor
    · intro h
      rcases InvertibleSheaf.nonvanishingLocus_eq_bot_or_eq_top_of_isField_of_mk_eq_one hfield h t'
        with h' | h'
      · rw [h'] at hn
        exact hn.elim
      · exact h'
    · intro h
      exact LineBundleClass.mk_eq_one_of_top_le_nonvanishingLocus t' h.ge
  rw [htop, hnv]
  constructor
  · intro h y hy
    obtain ⟨m, rfl⟩ : y ∈ Set.range ν := hr.ge hy
    have : m ∈ ν ⁻¹ᵁ L.obj.nonvanishingLocus t := h ▸ trivial
    exact this
  · intro h
    exact eq_top_iff.2 fun m _ => h (hr.le (Set.mem_range_self m))

/-- Let `c : C ⟶ Y` be a morphism over `S` from a prestable family, with affine charts of `Y` over
the affine opens of `S` pulling back to the nonvanishing loci of a basis of sections of an
invertible sheaf `L`. Then on a fibre over a field, `c` sends an irreducible component to a point
exactly when `L` has degree zero on it. -/
theorem component_image_subsingleton_iff_eulerDegree_eq_zero {C Y S : Scheme.{u}} (π : C ⟶ S)
    [PrestableFamily π] (p : Y ⟶ S) (c : C ⟶ Y) (hc : c ≫ p = π) (L : InvertibleSheaf C)
    (hfree : ∀ s : S, ∃ (U : S.Opens), IsAffineOpen U ∧ s ∈ U ∧ ∃ r : ℕ,
      Nonempty (Module.Basis (Fin r) Γ(S, U) Γ((Scheme.Modules.pushforward π).obj L.obj, U)))
    (hchart : ∀ (U : S.Opens), IsAffineOpen U → ∀ (r : ℕ)
      (b : Module.Basis (Fin r) Γ(S, U) Γ((Scheme.Modules.pushforward π).obj L.obj, U)),
      ∃ O : Fin r → Y.Opens, p ⁻¹ᵁ U ≤ ⨆ i, O i ∧ ∀ i, IsAffineOpen (O i) ∧ O i ≤ p ⁻¹ᵁ U ∧
        c ⁻¹ᵁ O i = L.obj.nonvanishingLocus (show Γ(L.obj, π ⁻¹ᵁ U) from b i))
    (K : Type u) [Field K] (s : Spec (.of K) ⟶ S) (v : Set ↥(pullback π s))
    (hv : v ∈ irreducibleComponents ↥(pullback π s)) :
    ((pullback.map π s p s c (𝟙 _) (𝟙 _) (by simpa using hc.symm) (by simp)) '' v).Subsingleton ↔
      (let g := (pullback π s).fromSpecResidueField hv.1.genericPoint
       let ν := g.fromNormalization
       letI : g.normalization.Over (Spec (.of K)) := ⟨ν ≫ pullback.snd π s⟩
       InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback ν).obj
         ((InvertibleSheaf.pullback (pullback.fst π s)).obj L)) = 0) := by
  set cs := pullback.map π s p s c (𝟙 _) (𝟙 _) (by simpa using hc.symm) (by simp) with hcs
  have hfst : cs ≫ pullback.fst p s = pullback.fst π s ≫ c := by
    simp [hcs, pullback.map]
  have hfst' : ∀ x, pullback.fst p s (cs x) = c (pullback.fst π s x) := by
    intro x
    rw [← Scheme.Hom.comp_apply, hfst, Scheme.Hom.comp_apply]
  let z : Spec (.of K) := IsLocalRing.closedPoint K
  obtain ⟨U, hU, hsU, r, ⟨b⟩⟩ := hfree (s z)
  obtain ⟨O, hcov, hO⟩ := hchart U hU r b
  have hsz : ∀ w : Spec (.of K), s w ∈ U := by
    intro w
    rw [show w = z from Subsingleton.elim (α := PrimeSpectrum K) w z]
    exact hsU
  have hX : ⊤ ≤ pullback.fst π s ⁻¹ᵁ (π ⁻¹ᵁ U) := by
    intro x _
    change π (pullback.fst π s x) ∈ U
    rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
    exact hsz _
  have : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible C
      ((TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible C).ι.obj L) := L.property
  set L' := (InvertibleSheaf.pullback (pullback.fst π s)).obj L with hL'
  let t : Fin r → Γ(L'.obj, ⊤) := fun i =>
    (pullback.fst π s).pullbackSectionsLE L.obj (π ⁻¹ᵁ U) ⊤ hX (b i)
  have hnv : ∀ i x, x ∈ L'.obj.nonvanishingLocus (t i) ↔ pullback.fst π s x ∈ c ⁻¹ᵁ O i := by
    intro i x
    have h : L'.obj.nonvanishingLocus (t i) = pullback.fst π s ⁻¹ᵁ
        L.obj.nonvanishingLocus (show Γ(L.obj, π ⁻¹ᵁ U) from b i) :=
      (Scheme.Hom.nonvanishingLocus_pullbackSectionsLE (pullback.fst π s) hX _).trans (top_inf_eq _)
    rw [h, (hO i).2.2]
    rfl
  have hUcov : π ⁻¹ᵁ U ≤ ⨆ i, c ⁻¹ᵁ O i := by
    rw [← Scheme.Hom.preimage_iSup]
    intro y hy
    rw [← hc, Scheme.Hom.comp_preimage] at hy
    exact c.preimage_mono hcov hy
  have : RelativeDimensionLE 1 (pullback.snd π s) := inferInstance
  have key := fun i hne => eulerDegree_component_eq_zero_iff_le_nonvanishingLocus K
    (pullback.snd π s) L' v hv ⊤ (Set.subset_univ v) (t i) hne
  obtain ⟨x, hx⟩ := hv.1.nonempty
  constructor
  · intro hsub
    have hy : pullback.fst p s (cs x) ∈ p ⁻¹ᵁ U := by
      change p (pullback.fst p s (cs x)) ∈ U
      rw [hfst', ← Scheme.Hom.comp_apply, hc]
      exact hX (show x ∈ (⊤ : (pullback π s).Opens) from trivial)
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hcov hy)
    have hvt : v ⊆ L'.obj.nonvanishingLocus (t i) := by
      intro x' hx'
      refine (hnv i x').2 ?_
      change c (pullback.fst π s x') ∈ O i
      rw [← hfst', hsub (Set.mem_image_of_mem _ hx') (Set.mem_image_of_mem _ hx)]
      exact hi
    exact (key i ⟨x, hx, hvt hx⟩).2 hvt
  · intro hdeg
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1
      (hUcov (hX (show x ∈ (⊤ : (pullback π s).Opens) from trivial)))
    have hxt : x ∈ L'.obj.nonvanishingLocus (t i) := (hnv i x).2 hi
    have hvt : v ⊆ L'.obj.nonvanishingLocus (t i) := (key i ⟨x, hx, hxt⟩).1 hdeg
    set ν := ((pullback π s).fromSpecResidueField hv.1.genericPoint).fromNormalization with hν
    have : IsFinite ν := isFinite_fromNormalization_fromSpecResidueField K (pullback.snd π s)
      hv.1.genericPoint
    have hr : Set.range ν = v := range_fromNormalization_component hv
    set A := pullback.fst p s ⁻¹ᵁ O i ⊓ pullback.snd p s ⁻¹ᵁ ⊤ with hA
    have hAaff : IsAffineOpen A :=
      Stacks.AlgebraicGeometry.IsAffineOpen.inf_preimage_of_isPullback
        (IsPullback.of_hasPullback p s) hU (hO i).1 (hO i).2.1 (isAffineOpen_top _)
        (fun w _ => hsz w) rfl
    have hrange : Set.range (ν ≫ cs) ⊆ Set.range A.ι := by
      rintro _ ⟨n, rfl⟩
      rw [Scheme.Opens.range_ι, Scheme.Hom.comp_apply]
      refine ⟨?_, trivial⟩
      change pullback.fst p s (cs (ν n)) ∈ O i
      rw [hfst']
      exact (hnv i _).1 (hvt (hr.le (Set.mem_range_self n)))
    let h := IsOpenImmersion.lift A.ι (ν ≫ cs) hrange
    have hfac : h ≫ A.ι = ν ≫ cs := IsOpenImmersion.lift_fac _ _ _
    have : IsAffine (A : Scheme) := hAaff
    have hfield : IsField
        Γ(((pullback π s).fromSpecResidueField hv.1.genericPoint).normalization, ⊤) :=
      isField_of_universallyClosed K (ν ≫ pullback.snd π s)
    have hconst : ∀ n n', h n = h n' := by
      intro n n'
      have hsub : Subsingleton (PrimeSpectrum
          Γ(((pullback π s).fromSpecResidueField hv.1.genericPoint).normalization, ⊤)) := by
        let := hfield.toField
        infer_instance
      have h1 : (h ≫ (A : Scheme).toSpecΓ) n = (h ≫ (A : Scheme).toSpecΓ) n' := by
        rw [Scheme.toSpecΓ_naturality, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
        exact congrArg _ (hsub.elim _ _)
      rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at h1
      exact (A : Scheme).toSpecΓ.isOpenEmbedding.injective h1
    rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩
    obtain ⟨n₁, rfl⟩ : x₁ ∈ Set.range ν := hr.ge hx₁
    obtain ⟨n₂, rfl⟩ : x₂ ∈ Set.range ν := hr.ge hx₂
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← hfac, Scheme.Hom.comp_apply,
      Scheme.Hom.comp_apply, hconst n₁ n₂]

end HodgeAtoms
