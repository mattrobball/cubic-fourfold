module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_sections
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Basic
public import Mathlib.RingTheory.RingHom.Etale
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.mark_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.cartier_scheme_compare
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.cartier_scheme_tests
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.cartier_polynomial
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.cartier_etale_ext
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.cartier_differential_square
import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_square
import HodgeAtoms.Nodes.Concepts.scheme_pullback_is_two_cartesian
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.relative_differential_base_change
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.schemeStackMapCompIso
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.cochain_transfer.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_affine_chart_comparison_exists
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotient_chart.etale_chart
import TauCeti.AlgebraicGeometry.Pullback.SpecMap
import StacksFrontier.AlgebraicGeometry.Size.FlatSurjective
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! # Zeros of the differential of a multiple of an equation of a mark -/

public section
open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open Polynomial (aeval)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
local notation "S₀" => Spec (CommRingCat.of ℂ)
/-- The affine line over the complex numbers. -/
local notation "𝔸" => Spec (CommRingCat.of (Polynomial ℂ))
/-- The affine line over the complex numbers, as a scheme over its base. -/
local notation "a₀" => Spec.map (CommRingCat.ofHom (algebraMap ℂ (Polynomial ℂ)))
local notation "dm" => schemeStack_isDeligneMumford
local notation "sm" => HodgeAtoms.schemeStackMap
/-- A ring map, in the category of rings. -/
local notation "of(" f ")" => CommRingCat.ofHom f
set_option quotPrecheck false in
local notation "Mod(" T ")" => SheafOfModules.{1} (ringCatSheaf
  (structureSheafCommRing (schemeStack T).toSchPseudofunctor))

/-- A map of modules on a scheme that is zero étale locally is zero. -/
theorem moduleMap_eq_zero_of_etale {T : Scheme.{0}} {M N : Mod(T)} (f : M ⟶ N)
    (h : ∀ t : T, ∃ (W : Scheme.{0}) (r : W ⟶ T), Etale r ∧ t ∈ Set.range r ∧
      (dmModulePullback (sm r) (dm T) (dm W)).map f = 0) : f = 0 := by
  choose W r hr hr' hz using h
  choose w hw using hr'
  refine forgettingCartier_etale_ext (dm T) f 0 W (fun t => sm (r t))
    (fun t => schemeMap_isRepresentableWith (r t) (hr t))
    (relativeDmCotangentAffineChart_jointEtaleCharts_coversTop W r hr w hw) (fun t => ?_)
  have := dmModulePullback_additive (sm (r t)) (dm T) (dm (W t))
  exact (hz t).trans (Functor.map_zero _ _ _).symm

/-- A function on a scheme that is zero étale locally is zero. -/
theorem function_eq_zero_of_etale {T : Scheme.{0}} (c : Γ(T, ⊤))
    (h : ∀ t : T, ∃ (W : Scheme.{0}) (r : W ⟶ T), Etale r ∧ t ∈ Set.range r ∧ r.appTop c = 0) : c = 0 := by
  refine TopCat.Presheaf.section_ext T.sheaf ⊤ c 0 fun t _ => ?_
  obtain ⟨W, r, hr, ⟨w, rfl⟩, hz⟩ := h t
  apply Stacks.AlgebraicGeometry.Flat.injective_stalkMap r w
  have e := Scheme.Hom.germ_stalkMap_apply r ⊤ w trivial c
  rw [map_zero, map_zero]
  refine e.trans ?_
  have : r.app ⊤ c = 0 := hz
  rw [this, map_zero]

/-- **The differential of a multiple of an étale coordinate.** On an étale chart of a family on which `u` is an étale
coordinate `y`, the differential of `c u`, with `c` a function of the base, pulls back to zero under a map from an
affine scheme if and only if `c` does. -/
theorem scaled_differential_chart {S N : Scheme.{0}} (n : N ⟶ S) (r : S ⟶ S₀) (a : N ⟶ 𝔸) (ha₀ : a ≫ a₀ = n ≫ r)
    (u : Γ(N, ⊤)) (c : Γ(S, ⊤)) (ha : a.appTop ((Scheme.ΓSpecIso (.of (Polynomial ℂ))).inv Polynomial.X) = n.appTop c * u)
    {D} (hD : DmRelativeDifferentialOnSections (dm S₀) (dm 𝔸) (dm S) (dm N) (sm a₀) (sm n) (sm a) D)
    {A B : Type} [CommRing A] [CommRing B] [Algebra A B] (b : Spec (.of A) ⟶ S) (e : Spec (.of B) ⟶ N) (y : B)
    [Etale b] [Etale e] (hy : (aeval y : Polynomial A →ₐ[A] B).toRingHom.Etale)
    (sq : e ≫ n = Spec.map of(algebraMap A B) ≫ b) (hu : e.appTop u = (Scheme.ΓSpecIso (.of B)).inv.hom y)
    {T : Scheme.{0}} [IsAffine T] (i : T ⟶ Spec (.of B)) :
    (dmModulePullback (sm (i ≫ e)) (dm N) (dm T)).map D = 0 ↔ (i ≫ e ≫ n).appTop c = 0 := by
  have nat {R S : CommRingCat} (f : R ⟶ S) (y : R) :
      (Spec.map f).appTop ((Scheme.ΓSpecIso R).inv.hom y) = (Scheme.ΓSpecIso S).inv.hom (f.hom y) :=
    (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality f) y).symm
  let κ : CommRingCat.of ℂ ⟶ CommRingCat.of A := Spec.preimage (b ≫ r)
  let : Algebra ℂ A := κ.hom.toAlgebra
  have hκ : Spec.map of(algebraMap ℂ A) = b ≫ r := Spec.map_preimage (b ≫ r)
  let c₁ : A := (Scheme.ΓSpecIso (.of A)).hom.hom (b.appTop c)
  have hc₁ : b.appTop c = (Scheme.ΓSpecIso (.of A)).inv.hom c₁ :=
    (Iso.hom_inv_id_apply (Scheme.ΓSpecIso (.of A)) (b.appTop c)).symm
  let h : Polynomial A →ₐ[A] Polynomial A := aeval (algebraMap A (Polynomial A) c₁ * Polynomial.X)
  have hx : h Polynomial.X = algebraMap A (Polynomial A) c₁ * Polynomial.X := Polynomial.aeval_X _
  let q := Spec.map of(algebraMap A B)
  let p := Spec.map of(algebraMap A (Polynomial A))
  let v := Spec.map of((aeval y : Polynomial A →ₐ[A] B).toRingHom)
  let g := Spec.map of(h.toRingHom)
  let pr := Spec.map of(Polynomial.mapRingHom (algebraMap ℂ A))
  have hv : Etale v := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr hy
  have hvp : v ≫ p = q := by
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a => (aeval y : Polynomial A →ₐ[A] B).commutes a))
  have hgp : g ≫ p = p := by
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a => h.commutes a))
  have key : e ≫ a = (v ≫ g) ≫ pr := by
    let θ : CommRingCat.of (Polynomial ℂ) ⟶ CommRingCat.of B := Spec.preimage (e ≫ a)
    have hθ : Spec.map θ = e ≫ a := Spec.map_preimage _
    rw [← hθ, ← Spec.map_comp, ← Spec.map_comp]
    refine congrArg Spec.map (CommRingCat.hom_ext (Polynomial.ringHom_ext (fun z => ?_) ?_))
    · have k : of(algebraMap ℂ (Polynomial ℂ)) ≫ θ = of(algebraMap ℂ A) ≫ of(algebraMap A B) := by
        apply Spec.map_injective
        rw [Spec.map_comp, Spec.map_comp, hθ, hκ, Category.assoc, ha₀, ← Category.assoc, sq, Category.assoc]
      have k' := congrArg (fun f => f.hom z) k
      refine Eq.trans k' ?_
      change algebraMap A B (algebraMap ℂ A z) =
        aeval y (h (Polynomial.map (algebraMap ℂ A) (Polynomial.C z)))
      rw [Polynomial.map_C]
      have : Polynomial.C (algebraMap ℂ A z) = algebraMap A (Polynomial A) (algebraMap ℂ A z) := rfl
      rw [this, h.commutes, AlgHom.commutes]
    · have k : θ.hom Polynomial.X = algebraMap A B c₁ * y := by
        apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of B)).inv).1
        have k₁ : (Scheme.ΓSpecIso (.of B)).inv.hom (θ.hom Polynomial.X) = e.appTop (n.appTop c * u) := by
          rw [← nat θ, hθ, Scheme.Hom.comp_appTop]
          exact congrArg e.appTop ha
        have k₂ : e.appTop (n.appTop c) = (Scheme.ΓSpecIso (.of B)).inv.hom (algebraMap A B c₁) := by
          have := congrArg (fun f => f.appTop c) sq
          simp only [Scheme.Hom.comp_appTop] at this
          exact this.trans ((congrArg q.appTop hc₁).trans (nat of(algebraMap A B) c₁))
        refine k₁.trans ?_
        rw [map_mul, k₂, hu]
        exact (map_mul (Scheme.ΓSpecIso (.of B)).inv.hom _ _).symm
      refine k.trans ?_
      change _ = aeval y (h (Polynomial.map (algebraMap ℂ A) Polynomial.X))
      rw [Polynomial.map_X, hx, map_mul, AlgHom.commutes, Polynomial.aeval_X]
  obtain ⟨P, hP, -⟩ := dmRelativeDifferentialOnSquare (dm (Spec (.of A))) (dm (Spec (.of (Polynomial A))))
    (dm (Spec (.of A))) (dm (Spec (.of (Polynomial A)))) (sm p) (sm p) (sm g) (sm (𝟙 _))
    (schemeStackMapCompIso g p p hgp ≪≫ (schemeStackMapCompIso p (𝟙 _) p (Category.comp_id _)).symm)
  have hvg : (v ≫ g) ≫ p = q := by rw [Category.assoc, hgp, hvp]
  obtain ⟨R, hR, -⟩ := dmRelativeDifferentialOnSquare (dm (Spec (.of A))) (dm (Spec (.of (Polynomial A))))
    (dm (Spec (.of A))) (dm (Spec (.of B))) (sm p) (sm q) (sm (v ≫ g)) (sm (𝟙 _))
    (schemeStackMapCompIso (v ≫ g) p q hvg ≪≫ (schemeStackMapCompIso q (𝟙 _) q (Category.comp_id _)).symm)
  have E₂ := forgettingCartier_scheme_compare p p q p (𝟙 _) v (𝟙 _) g (v ≫ g)
    (hvp.trans (Category.comp_id _).symm) ((Category.id_comp _).trans (Category.comp_id _).symm) hgp
    (Category.comp_id _).symm hP hR
  obtain ⟨E, hE, _⟩ := forgettingCartier_etale_square n q b e sq
  obtain ⟨F, hF, -⟩ := dmRelativeDifferentialBaseChange (dm S₀) (dm 𝔸) (dm (Spec (.of A)))
    (dm (Spec (.of (Polynomial A)))) (sm a₀) (sm p) (sm (Spec.map of(algebraMap ℂ A))) (sm pr)
    (schemePullbackIsTwoCartesian (isPullback_SpecMap_polynomial ℂ A))
  have w : (e ≫ a) ≫ a₀ = q ≫ Spec.map of(algebraMap ℂ A) := by
    rw [hκ, Category.assoc, ha₀, ← Category.assoc, sq, Category.assoc]
  have E₁ := forgettingCartier_differential_composite (dm (Spec (.of A))) (dm S) (dm S₀) (dm (Spec (.of B))) (dm N) (dm 𝔸)
    (sm q) (sm n) (dm (Spec (.of A))) (dm (Spec (.of (Polynomial A)))) (sm p) (sm a₀)
    (schemeStackMapCompIso e a _ key ≪≫ (schemeStackMapCompIso (v ≫ g) pr _ rfl).symm)
    (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) (schemeStackMapCompIso e a _ rfl) (sm a₀) ≪≫
      schemeStackMapCompIso (e ≫ a) a₀ _ w ≪≫ (schemeStackMapCompIso q _ _ rfl).symm) hE hD hR hF
  rw [← forgettingCartier_scheme_pull e i D R E₁, forgettingCartier_scheme_pull v i P R E₂]
  have t₁ := (forgettingCartier_polynomial_tests c₁ h hx (i ≫ v) P hP).2
  have t₂ := (forgettingCartier_scaling_sheaf c₁ h hx (i ≫ v) P hP).1
  have k : ((i ≫ v) ≫ p).appTop ((Scheme.ΓSpecIso (.of A)).inv.hom c₁) = (i ≫ e ≫ n).appTop c := by
    rw [Category.assoc, hvp, sq, ← hc₁]
    simp only [Scheme.Hom.comp_appTop]
    rfl
  dsimp only at t₁ t₂
  rw [k] at t₁ t₂
  exact ⟨fun h => t₁.mp (by rw [h]; rfl), t₂⟩

/-- **Zeros of the differential of a multiple of an equation of a mark.** Let `u` be an equation of a mark of a family of
prestable curves near the mark, and `c` a function of the base. The differential of `c u` along the mark pulls back
to zero under a map to the base if and only if `c` does. -/
theorem scaled_differential_zero_iff {C S N : Scheme.{0}} (p : C ⟶ S) [PrestableFamily p] {μ : S ⟶ C}
    (hμ : μ ≫ p = 𝟙 S) [AlgebraicGeometry.IsClosedImmersion μ] (hsm : ∀ s, μ s ∈ p.smoothLocus) (j : N ⟶ C)
    [IsOpenImmersion j] (σ : S ⟶ N) (hσ : σ ≫ j = μ) (u : Γ(N, ⊤))
    (hu : ∀ {T : Scheme.{0}} (z : T ⟶ N), z.appTop u = 0 ↔ z ≫ j ≫ p ≫ σ = z) (r : S ⟶ S₀) (a : N ⟶ 𝔸)
    (ha₀ : a ≫ a₀ = (j ≫ p) ≫ r) (c : Γ(S, ⊤))
    (ha : a.appTop ((Scheme.ΓSpecIso (.of (Polynomial ℂ))).inv Polynomial.X) = (j ≫ p).appTop c * u)
    {D} (hD : DmRelativeDifferentialOnSections (dm S₀) (dm 𝔸) (dm S) (dm N) (sm a₀) (sm (j ≫ p)) (sm a) D)
    {T : Scheme.{0}} (z : T ⟶ S) :
    (dmModulePullback (sm z) (dm S) (dm T)).map ((dmModulePullback (sm σ) (dm N) (dm S)).map D) = 0 ↔
      z.appTop c = 0 := by
  have cover (t : T) : ∃ (W : Scheme.{0}) (ρ : W ⟶ T), Etale ρ ∧ t ∈ Set.range ρ ∧
      ((dmModulePullback (sm ρ) (dm T) (dm W)).map ((dmModulePullback (sm z) (dm S) (dm T)).map
        ((dmModulePullback (sm σ) (dm N) (dm S)).map D)) = 0 ↔ ρ.appTop (z.appTop c) = 0) := by
    obtain ⟨A, B, _, _, _, b, e, y, _, _, hy, sq, huy, ⟨w, hw⟩⟩ :=
      exists_etale_mark_chart p hμ hsm j σ hσ u hu (z t)
    obtain ⟨x, hx₁, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := z ≫ σ) (g := e) t w
      (by rw [hw, Scheme.Hom.comp_apply])
    obtain ⟨V, hV, hxV, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := x) trivial
    let ρ : V.toScheme ⟶ T := V.ι ≫ pullback.fst (z ≫ σ) e
    let i : V.toScheme ⟶ Spec (.of B) := V.ι ≫ pullback.snd (z ≫ σ) e
    have hρ : ρ ≫ z ≫ σ = i ≫ e := by
      simp only [ρ, i, Category.assoc, pullback.condition]
    have : IsAffine V.toScheme := hV
    refine ⟨V.toScheme, ρ, inferInstance, ⟨⟨x, hxV⟩, ?_⟩, ?_⟩
    · exact (Scheme.Hom.comp_apply V.ι (pullback.fst (z ≫ σ) e) _).trans hx₁
    · rw [forgettingCartier_scheme_pull z ρ _ _ ⟨Iso.refl _⟩, forgettingCartier_scheme_pull σ (ρ ≫ z) D _ ⟨Iso.refl _⟩,
        Category.assoc, hρ, scaled_differential_chart (j ≫ p) r a ha₀ u c ha hD b e y hy sq huy i]
      have q : σ ≫ j ≫ p = 𝟙 S := by rw [← Category.assoc, hσ, hμ]
      have k : i ≫ e ≫ j ≫ p = ρ ≫ z :=
        (Category.assoc i e _).symm.trans ((congrArg (· ≫ j ≫ p) hρ.symm).trans
          (by simp only [Category.assoc, q, Category.comp_id]))
      rw [k, Scheme.Hom.comp_appTop]
      rfl
  constructor
  · intro h
    refine function_eq_zero_of_etale _ fun t => ?_
    obtain ⟨W, ρ, hρ, ht, k⟩ := cover t
    refine ⟨W, ρ, hρ, ht, k.mp ?_⟩
    have := dmModulePullback_additive (sm ρ) (dm T) (dm W)
    rw [h, Functor.map_zero]
  · intro h
    refine moduleMap_eq_zero_of_etale _ fun t => ?_
    obtain ⟨W, ρ, hρ, ht, k⟩ := cover t
    exact ⟨W, ρ, hρ, ht, k.mpr (by rw [h, map_zero])⟩

end HodgeAtoms.Stack
