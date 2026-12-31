module

public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.structure_sheaf_cohomology.hypersurface_structure_sequence.hypersurface_exact_sequence.associated_sheaf_exact.chart_tilde_identification.graded_module_induced_sheaf_morphism
public import Mathlib.Basic.Complex.Basic
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Oka.AlgebraicGeometry.Modules.LocallyExact
import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.FiniteSet
import HodgeAtoms.Nodes.«def».associated_graded_module_sheaf_on_proj.degree_zero_module_localization.api
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.structure_sheaf_cohomology.hypersurface_structure_sequence.hypersurface_exact_sequence.associated_sheaf_exact.toSheaf_shortExact.degree_zero_localization_exact
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.structure_sheaf_cohomology.hypersurface_structure_sequence.hypersurface_exact_sequence.associated_sheaf_exact.toSheaf_shortExact.basic_open_section_localization
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Dimension.Basic

public meta import HodgeAtoms.Blueprint.Attr

public section

open CategoryTheory AlgebraicGeometry MvPolynomial

namespace HodgeAtoms

local notation "R" => MvPolynomial (Fin 6) ℂ
local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
local notation "𝒜ℤ" => MvPolynomial.weightedHomogeneousSubmodule ℂ (1 : Fin 6 → ℤ)

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra

/-- A sequence induced by homogeneous maps of graded modules is locally exact on standard affine
charts of `Proj ℂ[x₀,…,x₅]` whenever the underlying sequence of modules is short exact: around
every point there is a smaller chart neighborhood `W ⊆ D₊(xᵢ)` on which the sequence of sections
is exact in the middle and the second map is surjective. The first induced sheaf map is a
monomorphism. -/
@[blueprint "ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.structure_sheaf_cohomology.hypersurface_structure_sequence.hypersurface_exact_sequence.associated_sheaf_exact.toSheaf_shortExact.chart_locally_exact"]
theorem toSheafShortExactChartLocallyExact
    {M N P : Type}
    [AddCommGroup M] [Module R M] [Module ℂ M] [IsScalarTower ℂ R M]
    [AddCommGroup N] [Module R N] [Module ℂ N] [IsScalarTower ℂ R N]
    [AddCommGroup P] [Module R P] [Module ℂ P] [IsScalarTower ℂ R P]
    (𝓜 : ℤ → Submodule ℂ M) [DirectSum.Decomposition 𝓜]
    [SetLike.GradedSMul 𝒜ℤ 𝓜]
    (𝓝 : ℤ → Submodule ℂ N) [DirectSum.Decomposition 𝓝]
    [SetLike.GradedSMul 𝒜ℤ 𝓝]
    (𝒬 : ℤ → Submodule ℂ P) [DirectSum.Decomposition 𝒬]
    [SetLike.GradedSMul 𝒜ℤ 𝒬]
    (f : M →ₗ[R] N) (hf : LinearMap.IsHomogeneous f 𝓜 𝓝 0)
    (g : N →ₗ[R] P) (hg : LinearMap.IsHomogeneous g 𝓝 𝒬 0)
    (hinj : Function.Injective f) (hexact : Function.Exact f g)
    (hsurj : Function.Surjective g) :
    let φf := gradedModuleInducedSheafMorphism 𝓜 𝓝 f hf
    let φg := gradedModuleInducedSheafMorphism 𝓝 𝒬 g hg
    Mono φf ∧
      ∀ (x : Proj 𝒜) (V : (Proj 𝒜).Opens), x ∈ V →
        ∃ (i : Fin 6) (W : (Proj 𝒜).Opens),
          W ≤ V ∧ x ∈ W ∧ W ≤ Proj.basicOpen 𝒜 (MvPolynomial.X i) ∧
            (∀ b : Γ(associatedGradedModuleSheafOnProj 𝓝, W),
              φg.app W b = 0 →
                ∃ a : Γ(associatedGradedModuleSheafOnProj 𝓜, W), φf.app W a = b) ∧
              Function.Surjective (φg.app W) := by
  intro φf φg
  have hfpoint : ∀ (U : (Proj 𝒜).Opens)
      (s : Γ(associatedGradedModuleSheafOnProj 𝓜, U)) (x : U),
      (φf.app U s).1 x =
        LocalizedModule.map
          (@Ideal.primeCompl R _ x.1.asHomogeneousIdeal.toIdeal x.1.isPrime) f (s.1 x) := by
    intro U s x
    rfl
  have hgpoint : ∀ (U : (Proj 𝒜).Opens)
      (s : Γ(associatedGradedModuleSheafOnProj 𝓝, U)) (x : U),
      (φg.app U s).1 x =
        LocalizedModule.map
          (@Ideal.primeCompl R _ x.1.asHomogeneousIdeal.toIdeal x.1.isPrime) g (s.1 x) := by
    intro U s x
    rfl
  have hmono : Mono φf := by
    apply (SheafOfModules.forget _).mono_of_mono_map
    apply PresheafOfModules.mono_of_injective
    intro U s t h
    apply Subtype.ext
    funext x
    exact IsLocalizedModule.map_injective
      (@Ideal.primeCompl R _ x.1.asHomogeneousIdeal.toIdeal x.1.isPrime)
      (LocalizedModule.mkLinearMap
        (@Ideal.primeCompl R _ x.1.asHomogeneousIdeal.toIdeal x.1.isPrime) M)
      (LocalizedModule.mkLinearMap
        (@Ideal.primeCompl R _ x.1.asHomogeneousIdeal.toIdeal x.1.isPrime) N) f hinj
      (congrArg (fun z => z.1 x) h)
  refine ⟨hmono, ?_⟩
  intro x V hxV
  obtain ⟨i, hxi⟩ : ∃ i : Fin 6, x ∈ Proj.basicOpen 𝒜 (MvPolynomial.X i) :=
    Stacks.ProjectiveSpace.exists_mem_basicOpen_X x
  obtain ⟨d, hdpos, a, ha, hxa, haV⟩ :=
    Proj.exists_homogeneous_basicOpen_superset_le (s := {x})
      (W := V ⊓ Proj.basicOpen 𝒜 (MvPolynomial.X i)) (Set.finite_singleton x) (by
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      subst hy
      exact ⟨hxV, hxi⟩)
  have hxaW : x ∈ Proj.basicOpen 𝒜 a := hxa (Set.mem_singleton x)
  obtain ⟨hfracN, hsecN, -, -⟩ := basicOpenSectionLocalization 𝓝 a d ha hdpos
  obtain ⟨hfracP, -, hpow0P, -⟩ := basicOpenSectionLocalization 𝒬 a d ha hdpos
  obtain ⟨-, hsecM, -, -⟩ := basicOpenSectionLocalization 𝓜 a d ha hdpos
  obtain ⟨hsingle, -, hmid, hsurjL⟩ :=
    degreeZeroLocalizationExact 𝓜 𝓝 𝒬 f hf g hg hexact hsurj a d ha hdpos
  have hgen : ∀ {Y : Type} [AddCommGroup Y] [Module R Y] [Module ℂ Y]
      [IsScalarTower ℂ R Y] (𝓨 : ℤ → Submodule ℂ Y) [DirectSum.Decomposition 𝓨]
      [SetLike.GradedSMul 𝒜ℤ 𝓨] (k : ℕ) (m : Y), m ∈ 𝓨 (k • (d : ℤ)) →
      LocalizedModule.mk m ⟨a ^ k, (Submonoid.mem_powers_iff _ _).2 ⟨k, rfl⟩⟩ ∈
        associatedGradedModuleSheafOnProjDegreeZeroModuleLocalization 𝒜ℤ 𝓨
          ⟨(d : ℤ), by exact_mod_cast hdpos⟩
          ⟨a, standardHomogeneous_mem_integer d a ha⟩ := by
    intro Y _ _ _ _ 𝓨 _ _ k m hm
    rw [mem_associatedGradedModuleSheafOnProjDegreeZeroModuleLocalization_iff]
    let : Module (HomogeneousLocalization.Away 𝒜ℤ a) (LocalizedModule.Away a Y) :=
      @Module.compHom (Localization (Submonoid.powers a))
        (HomogeneousLocalization.Away 𝒜ℤ a) (LocalizedModule.Away a Y)
        inferInstance inferInstance
        (LocalizedModule.moduleOfIsLocalization
          (S := Submonoid.powers a) (M := Y)
          (T := Localization (Submonoid.powers a)))
        inferInstance
        (algebraMap (HomogeneousLocalization.Away 𝒜ℤ a)
          (Localization (Submonoid.powers a)))
    exact Submodule.subset_span
      ⟨k, m, hm, SetLike.pow_mem_graded k (standardHomogeneous_mem_integer d a ha), rfl⟩
  have hmk_p : ∀ {Y : Type} [AddCommGroup Y] [Module R Y] [Module ℂ Y]
      [IsScalarTower ℂ R Y] (u v : Y) (k l : ℕ),
      LocalizedModule.mk u ⟨a ^ k, (Submonoid.mem_powers_iff _ _).2 ⟨k, rfl⟩⟩ =
        LocalizedModule.mk v ⟨a ^ l, (Submonoid.mem_powers_iff _ _).2 ⟨l, rfl⟩⟩ →
      ∀ (y : Proj 𝒜) (hy : y ∈ Proj.basicOpen 𝒜 a),
        LocalizedModule.mk u
          (⟨a ^ k, pow_mem ((Proj.mem_basicOpen 𝒜 a y).mp hy) k⟩ :
            ↥(@Ideal.primeCompl R _ y.asHomogeneousIdeal.toIdeal y.isPrime)) =
          LocalizedModule.mk v
          (⟨a ^ l, pow_mem ((Proj.mem_basicOpen 𝒜 a y).mp hy) l⟩ :
            ↥(@Ideal.primeCompl R _ y.asHomogeneousIdeal.toIdeal y.isPrime)) := by
    intro Y _ _ _ _ u v k l hEq y hy
    rw [LocalizedModule.mk_eq] at hEq ⊢
    obtain ⟨⟨_, n, rfl⟩, hn⟩ := hEq
    refine ⟨⟨a ^ n, pow_mem ((Proj.mem_basicOpen 𝒜 a y).mp hy) n⟩, ?_⟩
    simpa only [Submonoid.smul_def] using hn
  have hsec_ext : ∀ {Y : Type} [AddCommGroup Y] [Module R Y] [Module ℂ Y]
      [IsScalarTower ℂ R Y] (𝓨 : ℤ → Submodule ℂ Y) [DirectSum.Decomposition 𝓨]
      [SetLike.GradedSMul 𝒜ℤ 𝓨]
      (s t : Γ(associatedGradedModuleSheafOnProj 𝓨, Proj.basicOpen 𝒜 a)),
      (∀ y : Proj.basicOpen 𝒜 a, s.1 y = t.1 y) → s = t := by
    intro Y _ _ _ _ 𝓨 _ _ s t h
    exact Subtype.ext (funext h)
  refine ⟨i, Proj.basicOpen 𝒜 a, le_trans haV inf_le_left, hxaW,
    le_trans haV inf_le_right, ?_, ?_⟩
  · intro b hb0
    obtain ⟨k, n, hn, hb⟩ := hfracN b
    have hzero_y : ∀ (y : Proj 𝒜) (hy : y ∈ Proj.basicOpen 𝒜 a),
        LocalizedModule.mk (g n)
          (⟨a ^ k, pow_mem ((Proj.mem_basicOpen 𝒜 a y).mp hy) k⟩ :
            ↥(@Ideal.primeCompl R _ y.asHomogeneousIdeal.toIdeal y.isPrime)) = 0 := by
      intro y hy
      have h0 : (φg.app (Proj.basicOpen 𝒜 a) b).1 ⟨y, hy⟩ = 0 := by
        rw [hb0]
        rfl
      have h1 := hgpoint _ b ⟨y, hy⟩
      have h2 : LocalizedModule.map _ g (b.1 ⟨y, hy⟩) =
          LocalizedModule.mk (g n)
            ⟨a ^ k, pow_mem ((Proj.mem_basicOpen 𝒜 a y).mp hy) k⟩ := by
        have e1 : b.1 ⟨y, hy⟩ = LocalizedModule.mk n
            ⟨a ^ k, pow_mem ((Proj.mem_basicOpen 𝒜 a y).mp hy) k⟩ := hb y hy
        rw [e1, LocalizedModule.map_mk]
      exact h2.symm.trans (h1.symm.trans h0)
    obtain ⟨Npow, hNpow⟩ := hpow0P (w := g n) (d := k • (d : ℤ))
      (by simpa using hg.map_mem hn) ha hdpos (fun y hyf => by
        have hz := hzero_y y ((Proj.mem_basicOpen 𝒜 a y).mpr hyf)
        rw [← LocalizedModule.zero_mk
          (S := @Ideal.primeCompl R _ y.asHomogeneousIdeal.toIdeal y.isPrime) (1),
          LocalizedModule.mk_eq] at hz
        obtain ⟨⟨t, htp⟩, hte⟩ := hz
        refine ⟨t, htp, ?_⟩
        simpa [Submonoid.smul_def] using hte)
    have hmap0 : LocalizedModule.map (Submonoid.powers a) g
        (LocalizedModule.mk n ⟨a ^ k, (Submonoid.mem_powers_iff _ _).2 ⟨k, rfl⟩⟩) = 0 := by
      rw [LocalizedModule.map_mk,
        ← LocalizedModule.zero_mk (S := Submonoid.powers a) (1),
        LocalizedModule.mk_eq]
      refine ⟨⟨a ^ Npow, (Submonoid.mem_powers_iff _ _).2 ⟨Npow, rfl⟩⟩, ?_⟩
      simpa [Submonoid.smul_def] using hNpow
    obtain ⟨x0, hx0L, hfx0⟩ := hmid _ (hgen 𝓝 k n hn) hmap0
    obtain ⟨k2, m1, hm1, hx_eq⟩ := hsingle 𝓜 hx0L
    obtain ⟨s1, hs1⟩ := hsecM k2 m1 hm1
    refine ⟨s1, ?_⟩
    apply hsec_ext
    intro y
    rw [hfpoint _ s1 y,
      show s1.1 y = LocalizedModule.mk m1
        ⟨a ^ k2, pow_mem ((Proj.mem_basicOpen 𝒜 a y.1).mp y.2) k2⟩ from hs1 y.1 y.2,
      LocalizedModule.map_mk,
      show b.1 y = LocalizedModule.mk n
        ⟨a ^ k, pow_mem ((Proj.mem_basicOpen 𝒜 a y.1).mp y.2) k⟩ from hb y.1 y.2]
    refine hmk_p _ _ _ _ ?_ y.1 y.2
    rw [← hfx0, hx_eq, LocalizedModule.map_mk]
  · intro c
    obtain ⟨k, p, hp, hc⟩ := hfracP c
    obtain ⟨y0, hy0L, hgy0⟩ := hsurjL _ (hgen 𝒬 k p hp)
    obtain ⟨k2, n, hn, hy_eq⟩ := hsingle 𝓝 hy0L
    obtain ⟨b1, hb1⟩ := hsecN k2 n hn
    refine ⟨b1, ?_⟩
    apply hsec_ext
    intro y
    rw [hgpoint _ b1 y,
      show b1.1 y = LocalizedModule.mk n
        ⟨a ^ k2, pow_mem ((Proj.mem_basicOpen 𝒜 a y.1).mp y.2) k2⟩ from hb1 y.1 y.2,
      LocalizedModule.map_mk,
      show c.1 y = LocalizedModule.mk p
        ⟨a ^ k, pow_mem ((Proj.mem_basicOpen 𝒜 a y.1).mp y.2) k⟩ from hc y.1 y.2]
    refine hmk_p _ _ _ _ ?_ y.1 y.2
    rw [← hgy0, hy_eq, LocalizedModule.map_mk]

end HodgeAtoms
