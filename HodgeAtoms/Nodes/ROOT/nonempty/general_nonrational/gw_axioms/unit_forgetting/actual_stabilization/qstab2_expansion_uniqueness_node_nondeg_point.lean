module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_node_nondeg_aux
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_node_geom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_node_kpoint
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_mark_relation

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace HodgeAtoms

universe u

set_option quotPrecheck false in
local notation "kp[" K ", " a ", " U ", " e "]" =>
  RingHom.comp (CommRingCat.Hom.hom (Scheme.ΓSpecIso (CommRingCat.of K)).hom)
    (CommRingCat.Hom.hom (Scheme.Hom.appLE a U ⊤ e))

local notation "pb[" f ", " V ", " T ", " e "]" =>
  CommRingCat.Hom.hom (Scheme.Hom.appLE f V T e)

/-- The ring map of a point with values in a field only depends on the point. -/
theorem kpoint_congr {Y : Scheme.{u}} {K : Type u} [Field K] {V : Y.Opens}
    {g g' : Spec (.of K) ⟶ Y} (h : g = g') (e : ⊤ ≤ g ⁻¹ᵁ V) (e' : ⊤ ≤ g' ⁻¹ᵁ V)
    (x : Γ(Y, V)) : kp[K, g, V, e] x = kp[K, g', V, e'] x := by
  subst h
  rfl

/-- **A point with values in a field over a point of the section.** A ring map from the functions
on `V` to a field whose kernel is the prime of the point `δ s` comes from a point `t` of `S`
through `s`, composed with the section. -/
theorem exists_kpoint_of_ker_eq {S G : Scheme.{u}} (π : G ⟶ S) (δ : S ⟶ G) (hδ : δ ≫ π = 𝟙 S)
    {V : G.Opens} (hV : IsAffineOpen V) (hT : IsAffineOpen (δ ⁻¹ᵁ V))
    (hVT : V ≤ π ⁻¹ᵁ (δ ⁻¹ᵁ V)) (s : S) (hy : δ s ∈ V) {K : Type u} [Field K]
    (χ : Γ(G, V) →+* K) (hχ : ∀ x, χ x = 0 ↔ x ∈ (hV.primeIdealOf ⟨δ s, hy⟩).asIdeal) :
    ∃ t : Spec (.of K) ⟶ S, t (IsLocalRing.closedPoint K) = s ∧
      ∃ e : (⊤ : (Spec (.of K)).Opens) ≤ (t ≫ δ) ⁻¹ᵁ V,
        ∀ x, kp[K, t ≫ δ, V, e] x = χ x := by
  have hpt : ∀ x : Spec (.of K), x = IsLocalRing.closedPoint K := fun x =>
    Subsingleton.elim (α := PrimeSpectrum K) _ _
  let ψ : Γ(S, δ ⁻¹ᵁ V) →+* K := χ.comp (π.appLE (δ ⁻¹ᵁ V) V hVT).hom
  have hts : (Spec.map (CommRingCat.ofHom ψ) ≫ hT.fromSpec) (IsLocalRing.closedPoint K) = s := by
    have h1 : (Spec.map (CommRingCat.ofHom ψ)) (IsLocalRing.closedPoint K) =
        hT.primeIdealOf ⟨s, hy⟩ := by
      apply PrimeSpectrum.ext
      ext x
      change x ∈ Ideal.comap ψ (IsLocalRing.maximalIdeal K) ↔ _
      rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_ne_zero,
        not_not]
      exact (hχ _).trans (structure_map_mem_prime_iff π δ hδ hV hT hVT s hy x)
    exact (congrArg hT.fromSpec h1).trans (hT.fromSpec_primeIdealOf ⟨s, hy⟩)
  have e : (⊤ : (Spec (.of K)).Opens) ≤
      ((Spec.map (CommRingCat.ofHom ψ) ≫ hT.fromSpec) ≫ δ) ⁻¹ᵁ V := by
    intro z _
    change δ ((Spec.map (CommRingCat.ofHom ψ) ≫ hT.fromSpec) z) ∈ V
    rw [hpt z, hts]
    exact hy
  have e2 : (⊤ : (Spec (.of K)).Opens) ≤
      (Spec.map (CommRingCat.ofHom ψ) ≫ hT.fromSpec) ⁻¹ᵁ (δ ⁻¹ᵁ V) := fun z _ => by
    change δ ((Spec.map (CommRingCat.ofHom ψ) ≫ hT.fromSpec) z) ∈ V
    rw [hpt z, hts]
    exact hy
  refine ⟨Spec.map (CommRingCat.ofHom ψ) ≫ hT.fromSpec, hts, e, fun x => ?_⟩
  · have h1 := congrArg (fun φ => φ.hom x) (Scheme.Hom.appLE_comp_appLE
      (Spec.map (CommRingCat.ofHom ψ) ≫ hT.fromSpec) δ V (δ ⁻¹ᵁ V) ⊤ le_rfl e2)
    have h2 := kpoint_specMap_fromSpec hT ψ e2 ((δ.appLE V (δ ⁻¹ᵁ V) le_rfl).hom x)
    have h3 : (δ.appLE V (δ ⁻¹ᵁ V) le_rfl).hom x = (δ.app V).hom x := by
      rw [Scheme.Hom.app_eq_appLE]
    have h4 : x - (π.appLE (δ ⁻¹ᵁ V) V hVT).hom ((δ.app V).hom x) ∈
        (hV.primeIdealOf ⟨δ s, hy⟩).asIdeal := by
      refine mem_prime_of_section_eq_zero δ hV s hy _ ?_
      rw [map_sub, section_comp_structure_map π δ hδ hVT, sub_self]
    have h5 := (hχ _).mpr h4
    rw [map_sub, sub_eq_zero] at h5
    have h6 : (kp[K, (Spec.map (CommRingCat.ofHom ψ) ≫ hT.fromSpec) ≫ δ, V, e]) x =
        (CommRingCat.Hom.hom (Scheme.ΓSpecIso (CommRingCat.of K)).hom)
          (((Spec.map (CommRingCat.ofHom ψ) ≫ hT.fromSpec).appLE (δ ⁻¹ᵁ V) ⊤ e2).hom
            ((δ.appLE V (δ ⁻¹ᵁ V) le_rfl).hom x)) :=
      congrArg (fun z => (CommRingCat.Hom.hom (Scheme.ΓSpecIso (CommRingCat.of K)).hom) z)
        h1.symm
    rw [h6, h2, h3]
    exact h5.symm

/-- **The prime of a generization, over the point of the section.** Let `z` be a point of an
affine open `U` of `X` over `V`, which lies over `s` and is mapped by `r` to a point off the
section. Then its prime in the functions on `U` contains the functions pulled back from the prime
of `s`, and misses the pullback of some function in the ideal of the section. -/
theorem exists_notMem_prime_of_generization {X Y S : Scheme.{u}} (r : X ⟶ Y) (π : Y ⟶ S)
    (δ : S ⟶ Y) [IsClosedImmersion δ] {V : Y.Opens} (hV : IsAffineOpen V)
    (hT : IsAffineOpen (δ ⁻¹ᵁ V)) (hVT : V ≤ π ⁻¹ᵁ (δ ⁻¹ᵁ V)) (s : S) (hy : δ s ∈ V)
    {U : X.Opens} (hU : IsAffineOpen U) (hUV : U ≤ r ⁻¹ᵁ V) (z : X) (hz : z ∈ U)
    (hzs : π (r z) = s) (hzr : r z ∉ Set.range δ) :
    (∀ x ∈ (hT.primeIdealOf ⟨s, hy⟩).asIdeal,
      pb[r, V, U, hUV] ((π.appLE (δ ⁻¹ᵁ V) V hVT).hom x) ∈ (hU.primeIdealOf ⟨z, hz⟩).asIdeal) ∧
    ∃ f ∈ δ.ker.ideal ⟨V, hV⟩, pb[r, V, U, hUV] f ∉ (hU.primeIdealOf ⟨z, hz⟩).asIdeal := by
  have hrz : r z ∈ V := hUV hz
  refine ⟨fun x hx => ?_, ?_⟩
  · by_contra h
    have h1 := (mem_basicOpen_iff_notMem_prime hU z hz _).mpr h
    rw [Scheme.basicOpen_appLE] at h1
    have h2 : r z ∈ Y.basicOpen ((π.appLE (δ ⁻¹ᵁ V) V hVT).hom x) := h1.2
    rw [Scheme.basicOpen_appLE] at h2
    have h3 : π (r z) ∈ S.basicOpen x := h2.2
    rw [hzs] at h3
    exact ((mem_basicOpen_iff_notMem_prime hT s hy x).mp h3) hx
  · obtain ⟨f, hf, hfn⟩ := exists_mem_ker_notMem_prime δ hV (r z) hrz hzr
    refine ⟨f, hf, ?_⟩
    rw [← mem_basicOpen_iff_notMem_prime hU z hz, Scheme.basicOpen_appLE]
    exact ⟨hz, (mem_basicOpen_iff_notMem_prime hV (r z) hrz f).mpr hfn⟩

end HodgeAtoms
