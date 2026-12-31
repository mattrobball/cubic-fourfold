module

public import Hironaka.Scheme.BlowUp.UniversalProperty
public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
import Hironaka.Scheme.BlowUp.FlatBaseChange
import Hironaka.Scheme.IdealSheaf.StalkIdeal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.codimension_one_open.dvr_of_normal_stalk
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import StacksFrontier.AlgebraicGeometry.InvertiblePullbackFlat.NormalDomain
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.Scheme.Normal

/-!
# Invertible ideals with invariant support are invariant

An invertible ideal sheaf on a normal variety with an action of a connected group is determined by
its order along the divisors of its support, and a connected group preserves each of these.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

universe u

/-- On a normal noetherian integral scheme an ideal sheaf is contained in an invertible ideal sheaf
if this is so at all points of codimension one. -/
theorem idealSheaf_le_of_codimension_one {P : Scheme.{u}} [IsIntegral P] [IsLocallyNoetherian P]
    (normal : ∀ x : P, IsIntegrallyClosed (P.presheaf.stalk x)) {N₁ N₂ : P.IdealSheafData}
    (h₂ : N₂.IsInvertible)
    (h : ∀ ζ : P, ringKrullDim (P.presheaf.stalk ζ) = 1 → N₁.stalkIdeal ζ ≤ N₂.stalkIdeal ζ) :
    N₁ ≤ N₂ := by
  refine Scheme.IdealSheafData.le_iff_forall_stalkIdeal_le.mpr fun x => ?_
  obtain ⟨V, hxV, a, ha, hV⟩ := h₂ x
  suffices hle : N₁.ideal V ≤ N₂.ideal V by
    rw [Scheme.IdealSheafData.stalkIdeal_eq_map_germ N₁ V hxV,
      Scheme.IdealSheafData.stalkIdeal_eq_map_germ N₂ V hxV]
    exact Ideal.map_mono hle
  have : Nonempty V.1 := ⟨⟨x, hxV⟩⟩
  have i₂ : IsNoetherianRing Γ(P, V.1) := IsLocallyNoetherian.component_noetherian V
  have i₃ : TauCeti.AlgebraicGeometry.IsNormalScheme P := ⟨fun _ => inferInstance, normal⟩
  have i₄ : IsIntegrallyClosed Γ(P, V.1) :=
    TauCeti.AlgebraicGeometry.IsNormalScheme.isIntegrallyClosed_of_isAffineOpen V.2
  intro f hf
  rw [hV]
  have ha₀ : a ≠ 0 := nonZeroDivisors.ne_zero ha
  refine (Stacks.Ideal.mem_span_singleton_iff_forall_height_one ha₀).mpr fun p hp hp₁ => ?_
  let q : PrimeSpectrum Γ(P, V.1) := ⟨p, hp⟩
  have hq : V.2.fromSpec q ∈ V.1 := by
    have h1 : V.2.fromSpec q ∈ Set.range V.2.fromSpec := ⟨q, rfl⟩
    rwa [V.2.range_fromSpec] at h1
  let ζ : V.1 := ⟨V.2.fromSpec q, hq⟩
  have hζ : (V.2.primeIdealOf ζ).asIdeal = p :=
    congrArg PrimeSpectrum.asIdeal (IsAffineOpen.primeIdealOf_fromSpec V.2 q hq)
  let := P.presheaf.algebra_section_stalk ζ
  have loc : IsLocalization.AtPrime (P.presheaf.stalk ζ.1) (V.2.primeIdealOf ζ).asIdeal :=
    V.2.isLocalization_stalk ζ
  have hd : ringKrullDim (P.presheaf.stalk ζ.1) = 1 := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height (V.2.primeIdealOf ζ).asIdeal, hζ, hp₁]
    rfl
  have h2 : P.presheaf.germ V.1 ζ.1 ζ.2 f ∈ Ideal.span {P.presheaf.germ V.1 ζ.1 ζ.2 a} := by
    have h3 := h ζ.1 hd (by
      rw [Scheme.IdealSheafData.stalkIdeal_eq_map_germ N₁ V ζ.2]
      exact Ideal.mem_map_of_mem _ hf)
    rwa [Scheme.IdealSheafData.stalkIdeal_eq_map_germ N₂ V ζ.2, hV, Ideal.map_span,
      Set.image_singleton] at h3
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp h2
  obtain ⟨⟨y, s⟩, hys⟩ := IsLocalization.surj (V.2.primeIdealOf ζ).asIdeal.primeCompl c
  refine ⟨y, s, hζ ▸ s.2, ?_⟩
  refine IsLocalization.injective (P.presheaf.stalk ζ.1)
    (Ideal.primeCompl_le_nonZeroDivisors (V.2.primeIdealOf ζ).asIdeal) ?_
  have hg : algebraMap Γ(P, V.1) (P.presheaf.stalk ζ.1) = (P.presheaf.germ V.1 ζ.1 ζ.2).hom :=
    P.presheaf.stalk_open_algebraMap ζ
  have hf' : algebraMap Γ(P, V.1) (P.presheaf.stalk ζ.1) f =
      c * algebraMap Γ(P, V.1) (P.presheaf.stalk ζ.1) a := by
    rw [hg]
    exact hc.symm
  rw [map_mul, map_mul, hf', ← hys]
  ring

/-- Two invertible ideal sheaves on a normal noetherian integral scheme agree if they agree at all
points of codimension one. -/
theorem idealSheaf_eq_of_codimension_one {P : Scheme.{u}} [IsIntegral P] [IsLocallyNoetherian P]
    (normal : ∀ x : P, IsIntegrallyClosed (P.presheaf.stalk x)) {N₁ N₂ : P.IdealSheafData}
    (h₁ : N₁.IsInvertible) (h₂ : N₂.IsInvertible)
    (h : ∀ ζ : P, ringKrullDim (P.presheaf.stalk ζ) = 1 → N₁.stalkIdeal ζ = N₂.stalkIdeal ζ) :
    N₁ = N₂ :=
  le_antisymm (idealSheaf_le_of_codimension_one normal h₂ fun ζ hζ => (h ζ hζ).le)
    (idealSheaf_le_of_codimension_one normal h₁ fun ζ hζ => (h ζ hζ).ge)

/-- Let `pr : P ⟶ Z` be a continuous map such that preimages of irreducible sets are irreducible,
and `ψ` a homeomorphism of `P` that fixes the image of a section of `pr` and preserves the preimage
of a closed set `F`. Then `ψ` fixes the generic points of the preimage of `F`. -/
theorem homeomorph_fixes_generic_point {P Z : Type*} [TopologicalSpace P] [TopologicalSpace Z]
    [T0Space P] [QuasiSober P] {pr : P → Z} (hpr : Continuous pr)
    (hirr : ∀ s : Set Z, IsIrreducible s → IsIrreducible (pr ⁻¹' s)) (ψ : P ≃ₜ P) (e : Z → P)
    (he : ∀ z, pr (e z) = z) (hψe : ∀ z, ψ (e z) = e z) {F : Set Z} (hF : IsClosed F)
    (hψF : ∀ p, pr (ψ p) ∈ F ↔ pr p ∈ F) {ζ : P} (hζ : pr ζ ∈ F)
    (hmax : ∀ ζ', pr ζ' ∈ F → ζ' ⤳ ζ → ζ' = ζ) : ψ ζ = ζ := by
  have key : ∀ ξ : P, pr ξ ∈ F → (∀ ζ', pr ζ' ∈ F → ζ' ⤳ ξ → ζ' = ξ) →
      pr ⁻¹' closure {pr ξ} = closure {ξ} := by
    intro ξ hξ hm
    obtain ⟨g, hg⟩ := QuasiSober.sober (hirr _ isIrreducible_singleton.closure)
      (isClosed_closure.preimage hpr)
    have h1 : g ∈ pr ⁻¹' closure {pr ξ} := hg.mem
    have h2 : pr g ∈ F := closure_minimal (Set.singleton_subset_iff.mpr hξ) hF h1
    have h3 : g ⤳ ξ := specializes_iff_mem_closure.mpr (hg.def.symm ▸ subset_closure rfl)
    have h4 : IsGenericPoint ξ (pr ⁻¹' closure {pr ξ}) := by
      have h5 := hg
      rwa [hm g h2 h3] at h5
    exact h4.def.symm
  have h1 : ζ ⤳ e (pr ζ) := specializes_iff_mem_closure.mpr (by
    rw [← key ζ hζ hmax]
    change pr (e (pr ζ)) ∈ closure {pr ζ}
    rw [he]
    exact subset_closure rfl)
  have h2 : ψ ζ ⤳ e (pr ζ) := hψe (pr ζ) ▸ h1.map ψ.continuous
  have h3 : pr (ψ ζ) ⤳ pr ζ := he (pr ζ) ▸ h2.map hpr
  have h4 : ψ ζ ⤳ ζ := specializes_iff_mem_closure.mpr (by
    rw [← key (ψ ζ) ((hψF ζ).mpr hζ) fun ζ' hζ' hs => ?_]
    · exact specializes_iff_mem_closure.mp h3
    · have h5 : pr (ψ.symm ζ') ∈ F := (hψF _).mp (by rwa [ψ.apply_symm_apply])
      have h6 : ψ.symm ζ' ⤳ ζ := by
        have h7 := hs.map ψ.symm.continuous
        rwa [ψ.symm_apply_apply] at h7
      rw [← hmax _ h5 h6, ψ.apply_symm_apply])
  exact hmax _ ((hψF ζ).mpr hζ) h4

/-- A point of codimension one in a proper closed subset of an integral scheme is a generic point
of this subset. -/
theorem eq_of_specializes_of_codimension_one {P : Scheme.{u}} [IsIntegral P] {Φ : Set P}
    (hΦ : IsClosed Φ) (hne : Φ ≠ Set.univ) {ζ : P}
    (hζ : ringKrullDim (P.presheaf.stalk ζ) = 1) {ζ' : P} (hmem : ζ' ∈ Φ) (hs : ζ' ⤳ ζ) :
    ζ' = ζ := by
  by_contra hn
  have hgen : genericPoint P ≠ ζ' := by
    rintro rfl
    refine hne (Set.univ_subset_iff.mp ?_)
    rw [← genericPoint_closure (α := P)]
    exact closure_minimal (Set.singleton_subset_iff.mpr hmem) hΦ
  have l1 : ζ ≤ ζ' := hs
  have l2 : ζ' ≤ genericPoint P := genericPoint_specializes ζ'
  have h1 : ζ < ζ' := lt_iff_le_not_ge.mpr
    ⟨l1, fun h => hn (Specializes.antisymm hs (show ζ ⤳ ζ' from h)).eq⟩
  have h2 : ζ' < genericPoint P := lt_iff_le_not_ge.mpr
    ⟨l2, fun h => hgen (Specializes.antisymm (genericPoint_specializes ζ')
      (show ζ' ⤳ genericPoint P from h)).eq⟩
  have h3 : Order.coheight ζ = 1 := by
    rw [ringKrullDim_stalk_eq_coheight] at hζ
    exact_mod_cast hζ
  have h4 := Order.coheight_add_one_le h1
  have h5 := Order.coheight_add_one_le h2
  rw [h3] at h4
  have h6 : (1 : ℕ∞) + 1 ≤ 1 := (add_le_add_left (le_add_self.trans h5) 1).trans h4
  exact absurd h6 (by decide)

/-- An ideal of a discrete valuation ring is zero or a power of the maximal ideal. -/
private theorem eq_bot_or_eq_pow {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (J : Ideal R) : J = ⊥ ∨ ∃ n : ℕ, J = IsLocalRing.maximalIdeal R ^ n := by
  refine or_iff_not_imp_left.mpr fun h => ?_
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨n, hn⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible h hϖ
  exact ⟨n, by rw [hn, hϖ.maximalIdeal_eq, Ideal.span_singleton_pow]⟩

/-- An isomorphism of local rings carries powers of the maximal ideal to powers of the maximal
ideal. -/
private theorem map_maximalIdeal_pow {R R' : Type*} [CommRing R] [IsLocalRing R] [CommRing R']
    [IsLocalRing R'] (f : R →+* R') (hf : Function.Bijective f) (n : ℕ) :
    (IsLocalRing.maximalIdeal R ^ n).map f = IsLocalRing.maximalIdeal R' ^ n := by
  have h : ((IsLocalRing.maximalIdeal R).map (RingEquiv.ofBijective f hf)).IsMaximal :=
    Ideal.map_isMaximal_of_equiv _
  rw [Ideal.map_pow]
  congr 1
  exact IsLocalRing.eq_maximalIdeal h

/-- If an automorphism of a scheme fixes a point whose local ring is a discrete valuation ring, then
the pullback of an ideal sheaf has the same stalk at this point. -/
theorem stalkIdeal_comap_of_fixed {P : Scheme.{u}} [IsIntegral P] (ψ : P ⟶ P) [IsIso ψ]
    (N : P.IdealSheafData) {ζ : P} (hψ : ψ ζ = ζ)
    [IsDiscreteValuationRing (P.presheaf.stalk ζ)] :
    (N.comap ψ).stalkIdeal ζ = N.stalkIdeal ζ := by
  have hb : Function.Bijective (ψ.stalkMap ζ).hom :=
    ConcreteCategory.bijective_of_isIso (ψ.stalkMap ζ)
  rw [Scheme.IdealSheafData.stalkIdeal_comap]
  rcases eq_bot_or_eq_pow (N.stalkIdeal ζ) with h | ⟨n, h⟩
  · have h1 : N.stalkIdeal (ψ ζ) = ⊥ := hψ.symm ▸ h
    rw [h1, h, Ideal.map_bot]
  · have h1 : ∀ ζ' : P, ζ' = ζ →
        N.stalkIdeal ζ' = IsLocalRing.maximalIdeal (P.presheaf.stalk ζ') ^ n := by
      rintro _ rfl
      exact h
    rw [h1 _ hψ, h]
    exact map_maximalIdeal_pow _ hb n

/-- The map `(g, x) ↦ (g, g • x)` is an isomorphism. -/
private theorem isIso_lift_fst_smul {C : Type*} [Category C] [CartesianMonoidalCategory C]
    (G X : C) [GrpObj G] [ModObj G X] : IsIso (lift (fst G X) γ[G, X]) := by
  refine ⟨lift (fst G X) ((fst G X)⁻¹ • snd G X), ?_, ?_⟩
  · have h : γ[G, X] = fst G X • snd G X := by simp [Hom.smul_def]
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp [ModObj.comp_smul, GrpObj.comp_inv, h, smul_smul]
  · apply CartesianMonoidalCategory.hom_ext
    · simp
    · have h : γ[G, X] = fst G X • snd G X := by simp [Hom.smul_def]
      rw [Category.assoc, lift_snd, h]
      simp [ModObj.comp_smul, smul_smul]

/-- Let a smooth group scheme `G` with geometrically irreducible fibres act on `Z`, such that
`G × Z` is a normal noetherian variety. An invertible ideal sheaf on `Z` whose support lies in an
invariant closed subset different from `Z` is invariant. -/
theorem comap_smul_eq_comap_snd_of_isInvertible {S : Scheme.{u}} (G Z : Over S) [GrpObj G]
    [ModObj G Z] [Smooth G.hom] [GeometricallyIrreducible G.hom] [IsIntegral (G ⊗ Z).left]
    [IsNoetherian (G ⊗ Z).left]
    (normal : ∀ x : (G ⊗ Z).left, IsIntegrallyClosed ((G ⊗ Z).left.presheaf.stalk x))
    {L : Z.left.IdealSheafData} (hL : L.IsInvertible) {F : Set Z.left} (hFc : IsClosed F)
    (hFne : F ≠ Set.univ) (hF : ∀ x, γ[G, Z].left x ∈ F ↔ (snd G Z).left x ∈ F)
    (hLF : ∀ z, z ∈ L.support → z ∈ F) :
    L.comap γ[G, Z].left = L.comap (snd G Z).left := by
  let pr : (G ⊗ Z).left ⟶ Z.left := (snd G Z).left
  have p₁ : Smooth pr := by
    change Smooth (pullback.snd G.hom Z.hom)
    infer_instance
  have p₂ : GeometricallyIrreducible pr := by
    change GeometricallyIrreducible (pullback.snd G.hom Z.hom)
    infer_instance
  have hiso : IsIso (lift (fst G Z) γ[G, Z]) := isIso_lift_fst_smul G Z
  let ψ : (G ⊗ Z).left ⟶ (G ⊗ Z).left := (lift (fst G Z) γ[G, Z]).left
  have p₃ : IsIso ψ := inferInstanceAs (IsIso ((Over.forget S).map (lift (fst G Z) γ[G, Z])))
  have hψ : ψ ≫ pr = γ[G, Z].left :=
    congrArg CommaMorphism.left (lift_snd (fst G Z) γ[G, Z])
  have hN : L.comap γ[G, Z].left = (L.comap pr).comap ψ := by
    rw [← Scheme.IdealSheafData.comap_comp, hψ]
  have h₂ : (L.comap pr).IsInvertible := hL.comap_of_flat pr
  rw [hN]
  refine idealSheaf_eq_of_codimension_one normal (h₂.comap_of_flat ψ) h₂ fun ζ hζ => ?_
  by_cases hmem : pr ζ ∈ F
  · -- the unit section
    let e : Z ⟶ G ⊗ Z := lift (toUnit Z ≫ η[G]) (𝟙 Z)
    have he : e ≫ snd G Z = 𝟙 Z := lift_snd _ _
    have he' : e ≫ γ[G, Z] = 𝟙 Z := by
      have h1 := one_smul (Z ⟶ G) (𝟙 Z)
      rw [Hom.smul_def] at h1
      exact h1
    have heψ : e ≫ lift (fst G Z) γ[G, Z] = e := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst]
      · rw [Category.assoc, lift_snd, he', he]
    have hfix : ψ ζ = ζ := by
      refine homeomorph_fixes_generic_point (pr := pr) pr.continuous
        (fun s hs => pr.isIrreducible_preimage pr.isOpenMap hs) (Scheme.homeoOfIso (asIso ψ))
        e.left (fun z => ?_) (fun z => ?_) hFc (fun p => ?_) hmem fun ζ' hζ' hs => ?_
      · exact congrArg (fun k : Z ⟶ Z => k.left z) he
      · exact congrArg (fun k : Z ⟶ G ⊗ Z => k.left z) heψ
      · have h1 : pr (ψ p) = γ[G, Z].left p :=
          congrArg (fun k : (G ⊗ Z).left ⟶ Z.left => k p) hψ
        exact (iff_of_eq (congrArg (· ∈ F) h1)).trans (hF p)
      · refine eq_of_specializes_of_codimension_one (hFc.preimage pr.continuous) (fun h => ?_) hζ
          hζ' hs
        refine hFne (Set.eq_univ_of_forall fun z => ?_)
        have h1 : pr (e.left z) = z := congrArg (fun k : Z ⟶ Z => k.left z) he
        exact h1 ▸ (h.symm ▸ Set.mem_univ (e.left z) : e.left z ∈ pr ⁻¹' F)
    have : IsDiscreteValuationRing ((G ⊗ Z).left.presheaf.stalk ζ) :=
      Stack.birational_algSpace_codimension_one_open_dvr_of_normal_stalk _ normal ζ hζ
    exact stalkIdeal_comap_of_fixed ψ _ hfix
  · have h1 : pr (ψ ζ) ∉ F := by
      have h2 : pr (ψ ζ) = γ[G, Z].left ζ :=
        congrArg (fun k : (G ⊗ Z).left ⟶ Z.left => k ζ) hψ
      rw [h2, hF]
      exact hmem
    have h3 : ∀ x, pr x ∉ F → (L.comap pr).stalkIdeal x = ⊤ := fun x hx => by
      rw [Scheme.IdealSheafData.stalkIdeal_comap,
        Scheme.IdealSheafData.stalkIdeal_eq_top_of_notMem_support L fun h => hx (hLF _ h),
        Ideal.map_top]
    rw [h3 ζ hmem, Scheme.IdealSheafData.stalkIdeal_comap, h3 (ψ ζ) h1, Ideal.map_top]

end HodgeAtoms
