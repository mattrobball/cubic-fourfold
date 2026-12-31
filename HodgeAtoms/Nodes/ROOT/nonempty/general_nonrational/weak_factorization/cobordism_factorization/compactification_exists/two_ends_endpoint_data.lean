module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.compactified_cobordism_endpoint_limit_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism_public.BirationalCobordism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.orbit_limits
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf4.chart_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.two_ends_limits

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

local notation "𝐒" => Spec (CommRingCat.of ℂ)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))
local notation "𝐀" => Scheme.asOver (Spec (CommRingCat.of (Polynomial ℂ))) 𝐒

/-- Two equivariant open pieces of a compactification, contracting onto its two endpoints and
cutting out the two pieces of the cobordism, give its endpoint-limit data. -/
theorem exists_endpointLimitData
    {V : Scheme} (v : V ⟶ 𝐒) [AlgebraicGeometry.IsIntegral V] [IsSeparated v]
    [LocallyOfFiniteType v] [QuasiCompact v]
    (normal : ∀ x : V, IsIntegrallyClosed (V.presheaf.stalk x)) [ModObj 𝐆 (Over.mk v)]
    {X₁ X₂ : Scheme} (x₁ : X₁ ⟶ 𝐒) (x₂ : X₂ ⟶ 𝐒)
    [AlgebraicGeometry.IsIntegral X₁] [IsSeparated x₁] [LocallyOfFiniteType x₁] [QuasiCompact x₁]
    [AlgebraicGeometry.IsIntegral X₂] [IsSeparated x₂] [LocallyOfFiniteType x₂] [QuasiCompact x₂]
    (φ : X₁.PartialIso X₂) (hφ : φ.IsOver x₁ x₂)
    (C : BirationalCobordism v normal x₁ x₂ φ hφ)
    (D : CompactifiedCobordism v normal x₁ x₂ φ hφ C)
    {L0 L1 : Over 𝐒} [ModObj 𝐆 L0] [ModObj 𝐆 L1]
    (k0 : L0 ⟶ Over.mk D.compactification.p) (k1 : L1 ⟶ Over.mk D.compactification.p)
    [IsOpenImmersion k0.left] [IsOpenImmersion k1.left]
    (hk0 : letI := D.actionVbar; IsModHom 𝐆 k0) (hk1 : letI := D.actionVbar; IsModHom 𝐆 k1)
    (p0 : L0 ⟶ Over.mk x₁) (p1 : L1 ⟶ Over.mk x₂) (s0 : Over.mk x₁ ⟶ L0) (s1 : Over.mk x₂ ⟶ L1)
    (hs0 : s0 ≫ k0 = D.endpoint₁) (hs1 : s1 ≫ k1 = D.endpoint₂)
    (c0 : 𝐀 ⊗ L0 ⟶ L0) (c1 : 𝐀 ⊗ L1 ⟶ L1)
    (hc0 : (OrbitLimits.construction v normal).val.1 false ▷ L0 ≫ c0 = γ[𝐆, L0])
    (hc1 : (OrbitLimits.construction v normal).val.1 true ▷ L1 ≫ c1 = γ[𝐆, L1])
    (h0c0 : ((λ_ L0).inv ≫ (OrbitLimits.construction v normal).val.2.1 ▷ L0) ≫ c0 = p0 ≫ s0)
    (h0c1 : ((λ_ L1).inv ≫ (OrbitLimits.construction v normal).val.2.1 ▷ L1) ≫ c1 = p1 ≫ s1)
    (hsrc : C.sourceOpen = D.compactification.j ⁻¹ᵁ k0.left.opensRange)
    (htgt : C.targetOpen = D.compactification.j ⁻¹ᵁ k1.left.opensRange)
    (hminus : ∀ {T : Scheme} (a : T ⟶ C.sourceOpen.toScheme) (b : T ⟶ L0.left),
      a ≫ C.sourceOpen.ι ≫ D.compactification.j = b ≫ k0.left →
        a ≫ C.piMinus.left ≫ C.kappa1.hom = b ≫ p0.left)
    (hplus : ∀ {T : Scheme} (a : T ⟶ C.targetOpen.toScheme) (b : T ⟶ L1.left),
      a ≫ C.targetOpen.ι ≫ D.compactification.j = b ≫ k1.left →
        a ≫ C.piPlus.left ≫ C.kappa2.hom = b ≫ p1.left) :
    Nonempty (CompactifiedCobordismEndpointLimitData v normal x₁ x₂ φ hφ C D) := by
  letI := D.actionVbar
  haveI : IsModHom 𝐆 k0 := hk0
  haveI : IsModHom 𝐆 k1 := hk1
  obtain ⟨c0', l0, hfac0, hlim0, hU0, hfun0⟩ := exists_end_chart k0 p0 s0 D.endpoint₁ hs0 _
    (orbitLimits_chart_denseRange v normal false) _ c0 hc0 h0c0
  obtain ⟨c1', l1, hfac1, hlim1, hU1, hfun1⟩ := exists_end_chart k1 p1 s1 D.endpoint₂ hs1 _
    (orbitLimits_chart_denseRange v normal true) _ c1 hc1 h0c1
  have hr0 : Set.range (C.sourceOpen.ι ≫ D.compactification.j) ⊆ Set.range k0.left := by
    rintro _ ⟨y, rfl⟩
    have h : C.sourceOpen.ι y ∈ D.compactification.j ⁻¹ᵁ k0.left.opensRange :=
      hsrc.le y.2
    exact h
  have hr1 : Set.range (C.targetOpen.ι ≫ D.compactification.j) ⊆ Set.range k1.left := by
    rintro _ ⟨y, rfl⟩
    have h : C.targetOpen.ι y ∈ D.compactification.j ⁻¹ᵁ k1.left.opensRange :=
      htgt.le y.2
    exact h
  have hr0' : Set.range (C.sourceOpen.ι ≫ D.compactification.j) ⊆
      Set.range k0.left.opensRange.ι := by
    rw [Scheme.Opens.range_ι]
    exact hr0
  have hr1' : Set.range (C.targetOpen.ι ≫ D.compactification.j) ⊆
      Set.range k1.left.opensRange.ι := by
    rw [Scheme.Opens.range_ι]
    exact hr1
  let t0 : C.sourceOpen.toScheme ⟶ k0.left.opensRange.toScheme :=
    IsOpenImmersion.lift k0.left.opensRange.ι (C.sourceOpen.ι ≫ D.compactification.j) hr0'
  have ht0 : t0 ≫ k0.left.opensRange.ι = C.sourceOpen.ι ≫ D.compactification.j :=
    IsOpenImmersion.lift_fac _ _ _
  let t1 : C.targetOpen.toScheme ⟶ k1.left.opensRange.toScheme :=
    IsOpenImmersion.lift k1.left.opensRange.ι (C.targetOpen.ι ≫ D.compactification.j) hr1'
  have ht1 : t1 ≫ k1.left.opensRange.ι = C.targetOpen.ι ≫ D.compactification.j :=
    IsOpenImmersion.lift_fac _ _ _
  let τ0 : Over.mk (C.sourceOpen.ι ≫ v) ⟶
      Over.mk (k0.left.opensRange.ι ≫ D.compactification.p) := Over.homMk t0 (by
    change t0 ≫ k0.left.opensRange.ι ≫ D.compactification.p = C.sourceOpen.ι ≫ v
    rw [reassoc_of% ht0]
    exact congrArg (C.sourceOpen.ι ≫ ·) D.compactification.obj.ι_π)
  let τ1 : Over.mk (C.targetOpen.ι ≫ v) ⟶
      Over.mk (k1.left.opensRange.ι ≫ D.compactification.p) := Over.homMk t1 (by
    change t1 ≫ k1.left.opensRange.ι ≫ D.compactification.p = C.targetOpen.ι ≫ v
    rw [reassoc_of% ht1]
    exact congrArg (C.targetOpen.ι ≫ ·) D.compactification.obj.ι_π)
  have hq0 : τ0 ≫ l0 = C.piMinus ≫ Over.homMk (V := Over.mk x₁) C.kappa1.hom C.kappa1_over := by
    ext1
    change t0 ≫ l0.left = C.piMinus.left ≫ C.kappa1.hom
    have hb := IsOpenImmersion.lift_fac k0.left _ hr0
    have h1 := hfun0 t0 (IsOpenImmersion.lift k0.left _ hr0) (hb.trans ht0.symm)
    have h2 := hminus (𝟙 _) (IsOpenImmersion.lift k0.left _ hr0)
      ((Category.id_comp _).trans hb.symm)
    rw [Category.id_comp] at h2
    exact h1.trans h2.symm
  have hq1 : τ1 ≫ l1 = C.piPlus ≫ Over.homMk (V := Over.mk x₂) C.kappa2.hom C.kappa2_over := by
    ext1
    change t1 ≫ l1.left = C.piPlus.left ≫ C.kappa2.hom
    have hb := IsOpenImmersion.lift_fac k1.left _ hr1
    have h1 := hfun1 t1 (IsOpenImmersion.lift k1.left _ hr1) (hb.trans ht1.symm)
    have h2 := hplus (𝟙 _) (IsOpenImmersion.lift k1.left _ hr1)
      ((Category.id_comp _).trans hb.symm)
    rw [Category.id_comp] at h2
    exact h1.trans h2.symm
  have hnat : ∀ {A B Y : Over 𝐒} (t : A ⟶ B) (z : 𝟙_ (Over 𝐒) ⟶ 𝐀) (c : 𝐀 ⊗ B ⟶ Y),
      ((λ_ A).inv ≫ z ▷ A) ≫ 𝐀 ◁ t ≫ c = t ≫ ((λ_ B).inv ≫ z ▷ B) ≫ c := by
    intro A B Y t z c
    rw [Category.assoc, ← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc,
      Category.assoc]
  refine ⟨{
    sourceDomain := k0.left.opensRange
    targetDomain := k1.left.opensRange
    source_universal_property := fun T f => hU0 T f
    target_universal_property := fun T f => hU1 T f
    sourceChartExtension := c0'
    targetChartExtension := c1'
    sourceChartExtension_fac := hfac0
    targetChartExtension_fac := hfac1
    sourceLimitMap := l0
    targetLimitMap := l1
    sourceLimit_diagram := hlim0
    targetLimit_diagram := hlim1
    sourceIntersection := hsrc.symm
    targetIntersection := htgt.symm
    sourceOpenToDomain := τ0
    sourceOpenToDomain_fac := ht0
    targetOpenToDomain := τ1
    targetOpenToDomain_fac := ht1
    sourceQuotientLimit_eq := hq0
    targetQuotientLimit_eq := hq1
    sourceIntersectionLimit_diagram := ?_
    targetIntersectionLimit_diagram := ?_ }⟩
  · change ((λ_ _).inv ≫ _ ▷ _) ≫ 𝐀 ◁ τ0 ≫ c0' = _
    rw [hnat]
    exact (congrArg (τ0 ≫ ·) hlim0).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ D.endpoint₁) hq0))
  · change ((λ_ _).inv ≫ _ ▷ _) ≫ 𝐀 ◁ τ1 ≫ c1' = _
    rw [hnat]
    exact (congrArg (τ1 ≫ ·) hlim1).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ D.endpoint₂) hq1))

end HodgeAtoms
