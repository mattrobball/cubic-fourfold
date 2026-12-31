module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.concept.smooth_exponential_sequence_and_transition_class
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class
import Hironaka.Manifold.StructureSheaf.Defs
import Hironaka.Manifold.Sheaf.ContMDiff
import HodgeAtoms.Nodes.«def».concept.smooth_exponential_sequence_and_transition_class.child2.api.smoothExponential_apply
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.exponential_sequence_helpers
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.frame_extension_helpers
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.local_frame.bridge
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.zero_locus_class.exponential_sequence_c1_singular_comparison.holomorphic_smooth_exponential_boundary_naturality.inclusion_morphism_of_exponential_sequences.smooth_exponential_kernel
import Mathlib.Topology.Sheaves.LocallySurjective
import Oka.Algebra.Category.Grp.Sheaf.LocallySurjective
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Geometry.Manifold.ContMDiffMap.Extension
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.exponential_sequence.api

public section

open Bundle CategoryTheory TopologicalSpace Opposite
open scoped Manifold ContDiff Topology

namespace HodgeAtoms

attribute [local instance 10000] NormedSpace.complexToReal

/-- The sheaf of continuous complex-valued functions on `M`, seen through its
real manifold atlas at level `0`. -/
private noncomputable abbrev continuousSheafCommRing (r : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (Fin r → ℝ) M] : TopCat.Sheaf CommRingCat (TopCat.of M) :=
  Manifold.contMDiffSheafCommRing 𝓘(ℝ, Fin r → ℝ) 𝓘(ℝ, ℂ) 0 M ℂ

/-- The sheaf of continuous complex-valued functions, as a sheaf of additive
abelian groups. -/
private noncomputable abbrev continuousSheafAddCommGroup (r : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (Fin r → ℝ) M] :
    Sheaf (Opens.grothendieckTopology (TopCat.of M)) AddCommGrpCat :=
  (sheafCompose (Opens.grothendieckTopology (TopCat.of M))
    (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat)).obj
    (continuousSheafCommRing r M)

/-- The inclusion of the constant integer sheaf into the sheaf of continuous
complex-valued functions. -/
private noncomputable def continuousIntegerInclusion (r : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (Fin r → ℝ) M] :
    (constantSheaf (Opens.grothendieckTopology (TopCat.of M)) AddCommGrpCat).obj
      (AddCommGrpCat.of ℤ) ⟶ continuousSheafAddCommGroup r M :=
  let hT : Limits.IsTerminal (⊤_ (Opens (TopCat.of M))) := Limits.terminalIsTerminal
  let adj := constantSheafAdj (Opens.grothendieckTopology (TopCat.of M)) AddCommGrpCat hT
  (adj.homEquiv (AddCommGrpCat.of ℤ) (continuousSheafAddCommGroup r M)).symm
    (AddCommGrpCat.ofHom
      { toFun := fun k => Additive.ofMul (ContMDiffMap.const (k : ℂ))
        map_zero' := ContMDiffMap.ext fun _ => by
          change ((0 : ℤ) : ℂ) = 0
          exact Int.cast_zero
        map_add' := fun a b => ContMDiffMap.ext fun _ => by
          change ((a + b : ℤ) : ℂ) = (a : ℂ) + (b : ℂ)
          exact Int.cast_add a b })

/-- The continuous exponential sheaf morphism `f ↦ exp(2πi f)`. -/
private noncomputable def continuousExponential (r : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (Fin r → ℝ) M] :
    continuousSheafAddCommGroup r M ⟶
    (CategoryTheory.Sheaf.additiveUnitsFunctor
      (Opens.grothendieckTopology (TopCat.of M))).obj (continuousSheafCommRing r M) where
  hom :=
    { app := fun U => AddCommGrpCat.ofHom
        { toFun := fun f =>
            let fR : (continuousSheafCommRing r M).obj.obj U := Additive.toMul f
            let hf : ContMDiff 𝓘(ℝ, Fin r → ℝ) 𝓘(ℝ, ℂ) 0 fR :=
              Manifold.contMDiffSheafCommRing.contMDiff_section _ _ _ _ _ fR
            let hcont : Continuous fR := contMDiff_zero_iff.mp hf
            Additive.ofMul
              { val := (⟨fun x => Complex.exp (2 * Real.pi * Complex.I * fR x),
                  contMDiff_zero_iff.mpr
                    (Complex.continuous_exp.comp (continuous_const.mul hcont))⟩ :
                  C^0⟮𝓘(ℝ, Fin r → ℝ), (U.unop : Opens M); 𝓘(ℝ, ℂ), ℂ⟯)
                inv := (⟨fun x => Complex.exp (-2 * Real.pi * Complex.I * fR x),
                  contMDiff_zero_iff.mpr
                    (Complex.continuous_exp.comp (continuous_const.mul hcont))⟩ :
                  C^0⟮𝓘(ℝ, Fin r → ℝ), (U.unop : Opens M); 𝓘(ℝ, ℂ), ℂ⟯)
                val_inv := ContMDiffMap.ext fun x => by
                  change Complex.exp (2 * Real.pi * Complex.I * fR x) *
                    Complex.exp (-2 * Real.pi * Complex.I * fR x) = 1
                  rw [← Complex.exp_add]
                  have h : 2 * Real.pi * Complex.I * fR x +
                      (-2 * Real.pi * Complex.I * fR x) = 0 := by ring
                  rw [h, Complex.exp_zero]
                inv_val := ContMDiffMap.ext fun x => by
                  change Complex.exp (-2 * Real.pi * Complex.I * fR x) *
                    Complex.exp (2 * Real.pi * Complex.I * fR x) = 1
                  rw [← Complex.exp_add]
                  have h : -2 * Real.pi * Complex.I * fR x +
                      (2 * Real.pi * Complex.I * fR x) = 0 := by ring
                  rw [h, Complex.exp_zero] }
          map_zero' := Units.ext (ContMDiffMap.ext fun x => by
            change Complex.exp (2 * Real.pi * Complex.I * (0 : ℂ)) = 1
            simp)
          map_add' := fun f g => Units.ext (ContMDiffMap.ext fun x => by
            change Complex.exp (2 * Real.pi * Complex.I *
                ((Additive.toMul f : (continuousSheafCommRing r M).obj.obj U) x +
                  (Additive.toMul g : (continuousSheafCommRing r M).obj.obj U) x)) =
              Complex.exp (2 * Real.pi * Complex.I *
                (Additive.toMul f : (continuousSheafCommRing r M).obj.obj U) x) *
              Complex.exp (2 * Real.pi * Complex.I *
                (Additive.toMul g : (continuousSheafCommRing r M).obj.obj U) x)
            rw [mul_add, Complex.exp_add]) }
      naturality := fun U V i => by
        ext f
        exact Units.ext (ContMDiffMap.ext fun x => rfl) }

/-- Continuous local logarithm: on a topological space, a nowhere-zero continuous
`g` admits, near each point, a continuous `f` with `exp(2πi f) = g`. -/
private theorem continuous_local_logarithm {M : Type} [TopologicalSpace M]
    {U : Set M} (hU : IsOpen U)
    {g : M → ℂ} (hg : ContinuousOn g U) (hg_ne : ∀ y ∈ U, g y ≠ 0)
    {x : M} (hx : x ∈ U) :
    ∃ (V : Set M) (f : M → ℂ), IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
      ContinuousOn f V ∧
      ∀ y ∈ V, Complex.exp ((2 * ↑Real.pi * Complex.I) * f y) = g y := by
  set a := g x with ha_def
  have ha_ne : a ≠ 0 := hg_ne x hx
  have hh : ContinuousOn (fun y => g y / a) U := hg.div_const a
  have hx_h1 : g x / a = 1 := div_self ha_ne
  obtain ⟨V, hV_open, hxV, hV_sub, hV_mem⟩ :
      ∃ V : Set M, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ V ⊆ (fun y => g y / a) ⁻¹' Complex.slitPlane := by
    have h1 : ContinuousWithinAt (fun y => g y / a) U x := hh x hx
    have h2 : Complex.slitPlane ∈ 𝓝 (g x / a) :=
      Complex.isOpen_slitPlane.mem_nhds (by rw [hx_h1]; exact Complex.one_mem_slitPlane)
    have h3 : (fun y => g y / a) ⁻¹' Complex.slitPlane ∈ 𝓝[U] x :=
      h1.preimage_mem_nhdsWithin h2
    rw [mem_nhdsWithin] at h3
    obtain ⟨V₀, hV₀_open, hxV₀, hV₀_sub⟩ := h3
    exact ⟨V₀ ∩ U, hV₀_open.inter hU, ⟨hxV₀, hx⟩, Set.inter_subset_right,
      fun y hy => hV₀_sub ⟨hy.1, hy.2⟩⟩
  have hmem : ∀ y ∈ V, g y / a ∈ Complex.slitPlane := fun y hy => hV_mem hy
  have hne : ∀ y ∈ V, g y / a ≠ 0 :=
    fun y hy => div_ne_zero (hg_ne y (hV_sub hy)) ha_ne
  have hhV : ContinuousOn (fun y => g y / a) V := hh.mono hV_sub
  have hlog : ContinuousOn (fun y => Complex.log (g y / a)) V := by
    have hlogc : ContinuousOn Complex.log Complex.slitPlane :=
      fun z hz => (Complex.contDiffAt_log (n := 1) hz).continuousAt.continuousWithinAt
    have hcomp := hlogc.comp hhV (fun y hy => hmem y hy)
    simpa [Function.comp_def] using hcomp
  set c : ℂ := (2 * ↑Real.pi * Complex.I) with hc_def
  have hf : ContinuousOn (fun y => (Complex.log (g y / a) + Complex.log a) / c) V :=
    (hlog.add continuousOn_const).div_const c
  have hexp : ∀ y ∈ V, Complex.exp (c * ((Complex.log (g y / a) + Complex.log a) / c)) = g y := by
    intro y hy
    have hc_ne : c ≠ 0 := Complex.two_pi_I_ne_zero
    have h1 : c * ((Complex.log (g y / a) + Complex.log a) / c)
        = Complex.log (g y / a) + Complex.log a := by
      field_simp
    rw [h1, Complex.exp_add, Complex.exp_log (hne y hy), Complex.exp_log ha_ne]
    field_simp
  exact ⟨V, fun y => (Complex.log (g y / a) + Complex.log a) / c,
    hV_open, hxV, hV_sub, hf, fun y hy => by
      have h := hexp y hy
      simpa [hc_def] using h⟩

/-- The continuous exponential sequence `0 → ℤ_M → C⁰_M → (C⁰_M)^* → 0` is exact. -/
private theorem continuousExponentialSequence_shortExact (r : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (Fin r → ℝ) M] :
    ∃ (hzero : continuousIntegerInclusion r M ≫ continuousExponential r M = 0),
      (ShortComplex.mk (continuousIntegerInclusion r M) (continuousExponential r M)
        hzero).ShortExact := by
  have hIntApply : ∀ (U : Opens M) (k : ℤ),
      ((continuousIntegerInclusion r M).hom.app (op U))
        ((CategoryTheory.toSheafify (Opens.grothendieckTopology (TopCat.of M))
          ((Functor.const (Opens (TopCat.of M))ᵒᵖ).obj (AddCommGrpCat.of ℤ))).app (op U) k) =
          Additive.ofMul (ContMDiffMap.const (k : ℂ)) := by
    intro U k
    let J := Opens.grothendieckTopology (TopCat.of M)
    let P := (Functor.const (Opens (TopCat.of M))ᵒᵖ).obj (AddCommGrpCat.of ℤ)
    let F := continuousSheafAddCommGroup r M
    let hT : Limits.IsTerminal (⊤_ (Opens (TopCat.of M))) := Limits.terminalIsTerminal
    let adj := constantSheafAdj J AddCommGrpCat hT
    let g : AddCommGrpCat.of ℤ ⟶
        ((CategoryTheory.sheafSections J AddCommGrpCat).obj
          (op (⊤_ (Opens (TopCat.of M))))).obj F :=
      AddCommGrpCat.ofHom
        { toFun := fun k => Additive.ofMul (ContMDiffMap.const (k : ℂ))
          map_zero' := ContMDiffMap.ext fun _ => by
            change ((0 : ℤ) : ℂ) = 0
            exact Int.cast_zero
          map_add' := fun a b => ContMDiffMap.ext fun _ => by
            change ((a + b : ℤ) : ℂ) = (a : ℂ) + (b : ℂ)
            exact Int.cast_add a b }
    let Q := (Functor.const (Opens (TopCat.of M))ᵒᵖ).obj
      (((CategoryTheory.sheafSections J AddCommGrpCat).obj
        (op (⊤_ (Opens (TopCat.of M))))).obj F)
    let η : P ⟶ Q := (Functor.const (Opens (TopCat.of M))ᵒᵖ).map g
    let δ : Q ⟶ F.obj := (CategoryTheory.constantPresheafAdj AddCommGrpCat hT).counit.app F.obj
    change ((adj.homEquiv (AddCommGrpCat.of ℤ) F).symm g).hom.app (op U)
        ((CategoryTheory.toSheafify J P).app (op U) k) =
      Additive.ofMul (ContMDiffMap.const (k : ℂ))
    rw [CategoryTheory.Adjunction.homEquiv_counit]
    rw [CategoryTheory.constantSheafAdj_counit_app]
    change ((CategoryTheory.sheafifyMap J η ≫
        CategoryTheory.sheafifyLift J δ F.property).app (op U))
        ((CategoryTheory.toSheafify J P).app (op U) k) = _
    change ((CategoryTheory.toSheafify J P ≫ CategoryTheory.sheafifyMap J η ≫
        CategoryTheory.sheafifyLift J δ F.property).app (op U)) k = _
    rw [← CategoryTheory.toSheafify_naturality_assoc]
    rw [CategoryTheory.toSheafify_sheafifyLift]
    simp [η, δ, CategoryTheory.constantPresheafAdj, g]
    change ConcreteCategory.hom (F.obj.map (hT.from U).op)
        (Additive.ofMul (ContMDiffMap.const (k : ℂ))) = _
    rfl
  have hexpApply : ∀ (U : Opens M) (f : (continuousSheafAddCommGroup r M).obj.obj (op U))
      (x : U),
      (((Additive.toMul ((continuousExponential r M).hom.app (op U) f) :
          Units (C^0⟮𝓘(ℝ, Fin r → ℝ), U; 𝓘(ℝ, ℂ), ℂ⟯)).val)) x =
        Complex.exp (2 * Real.pi * Complex.I *
          ((Additive.toMul f : C^0⟮𝓘(ℝ, Fin r → ℝ), U; 𝓘(ℝ, ℂ), ℂ⟯) x)) :=
    fun U f x => rfl
  have hzero : continuousIntegerInclusion r M ≫ continuousExponential r M = 0 := by
    let J := Opens.grothendieckTopology (TopCat.of M)
    let A := continuousSheafAddCommGroup r M
    let F := (CategoryTheory.Sheaf.additiveUnitsFunctor J).obj (continuousSheafCommRing r M)
    let hT : Limits.IsTerminal (⊤_ (Opens (TopCat.of M))) := Limits.terminalIsTerminal
    let adj := constantSheafAdj J AddCommGrpCat hT
    let φ : AddCommGrpCat.of ℤ ⟶ A.obj.obj (op (⊤_ (Opens (TopCat.of M)))) :=
      AddCommGrpCat.ofHom
        { toFun := fun k => Additive.ofMul (ContMDiffMap.const (k : ℂ))
          map_zero' := ContMDiffMap.ext fun _ => by
            change ((0 : ℤ) : ℂ) = 0
            exact Int.cast_zero
          map_add' := fun a b => ContMDiffMap.ext fun _ => by
            change ((a + b : ℤ) : ℂ) = (a : ℂ) + (b : ℂ)
            exact Int.cast_add a b }
    have h1 := adj.homEquiv_naturality_right_symm (X := AddCommGrpCat.of ℤ)
      (Y := A) (Y' := F) φ (continuousExponential r M)
    have h2 : φ ≫ ((sheafSections J AddCommGrpCat).obj (op (⊤_ (Opens (TopCat.of M))))).map
        (continuousExponential r M) = 0 := by
      apply AddCommGrpCat.hom_ext
      apply AddMonoidHom.ext
      intro n
      refine Units.ext (ContMDiffMap.ext fun x => ?_)
      change Complex.exp (2 * Real.pi * Complex.I * (n : ℂ)) = 1
      rw [mul_comm, Complex.exp_int_mul_two_pi_mul_I]
    refine Eq.trans h1.symm ?_
    rw [h2]
    exact map_zero (adj.homAddEquiv (AddCommGrpCat.of ℤ) F).symm
  have hmono : Mono (continuousIntegerInclusion r M) := by
    let J := Opens.grothendieckTopology (TopCat.of M)
    let P := (Functor.const (Opens (TopCat.of M))ᵒᵖ).obj (AddCommGrpCat.of ℤ)
    let F := continuousSheafAddCommGroup r M
    let hT : Limits.IsTerminal (⊤_ (Opens (TopCat.of M))) := Limits.terminalIsTerminal
    let g : AddCommGrpCat.of ℤ ⟶
        ((CategoryTheory.sheafSections J AddCommGrpCat).obj
          (op (⊤_ (Opens (TopCat.of M))))).obj F :=
      AddCommGrpCat.ofHom
        { toFun := fun k => Additive.ofMul (ContMDiffMap.const (k : ℂ))
          map_zero' := ContMDiffMap.ext fun _ => by
            change ((0 : ℤ) : ℂ) = 0
            exact Int.cast_zero
          map_add' := fun a b => ContMDiffMap.ext fun _ => by
            change ((a + b : ℤ) : ℂ) = (a : ℂ) + (b : ℂ)
            exact Int.cast_add a b }
    let η : P ⟶ F.obj :=
      (Functor.const (Opens (TopCat.of M))ᵒᵖ).map g ≫
        (CategoryTheory.constantPresheafAdj AddCommGrpCat hT).counit.app F.obj
    have hfac : CategoryTheory.toSheafify J P ≫ (continuousIntegerInclusion r M).hom = η := by
      ext U k
      change ((continuousIntegerInclusion r M).hom.app U)
          ((CategoryTheory.toSheafify J P).app U k) = (η.app U) k
      rw [hIntApply U.unop k]
      simp [η, CategoryTheory.constantPresheafAdj, g]
      rfl
    have hη : CategoryTheory.Presheaf.IsLocallyInjective J η := by
      constructor
      intro U a b hab
      rw [Opens.mem_grothendieckTopology]
      intro x hx
      have hab' : a = b := by
        change ℤ at a
        change ℤ at b
        have hcast : (a : ℂ) = (b : ℂ) := by
          have hval := congrArg
            (fun f : (continuousSheafAddCommGroup r M).obj.obj U =>
              ((Additive.toMul f : C^0⟮𝓘(ℝ, Fin r → ℝ), U.unop; 𝓘(ℝ, ℂ), ℂ⟯) ⟨x, hx⟩)) hab
          change (a : ℂ) = (b : ℂ) at hval
          exact hval
        exact Int.cast_injective hcast
      exact ⟨U.unop, 𝟙 _, by simp [CategoryTheory.Presheaf.equalizerSieve, hab'], hx⟩
    haveI : CategoryTheory.Presheaf.IsLocallyInjective J (CategoryTheory.toSheafify J P) :=
      inferInstance
    haveI : CategoryTheory.Presheaf.IsLocallySurjective J (CategoryTheory.toSheafify J P) :=
      inferInstance
    have hcomp : CategoryTheory.Presheaf.IsLocallyInjective J
        (CategoryTheory.toSheafify J P ≫ (continuousIntegerInclusion r M).hom) := by
      rw [hfac]
      exact hη
    have hmono' : CategoryTheory.Presheaf.IsLocallyInjective J
        (continuousIntegerInclusion r M).hom :=
      (CategoryTheory.Presheaf.comp_isLocallyInjective_iff J
        (CategoryTheory.toSheafify J P) (continuousIntegerInclusion r M).hom).mp hcomp
    have hSheaf : CategoryTheory.Sheaf.IsLocallyInjective (continuousIntegerInclusion r M) :=
      (CategoryTheory.Sheaf.isLocallyInjective_sheafToPresheaf_map_iff
        (continuousIntegerInclusion r M)).mp hmono'
    letI : CategoryTheory.Sheaf.IsLocallyInjective (continuousIntegerInclusion r M) := hSheaf
    exact CategoryTheory.Sheaf.mono_of_isLocallyInjective _
  have hepi : Epi (continuousExponential r M) := by
    have h_local : CategoryTheory.Sheaf.IsLocallySurjective (continuousExponential r M) := by
      change TopCat.Presheaf.IsLocallySurjective (continuousExponential r M).hom
      rw [TopCat.Presheaf.isLocallySurjective_iff]
      intro U s x hx
      let u : Units (C^0⟮𝓘(ℝ, Fin r → ℝ), U; 𝓘(ℝ, ℂ), ℂ⟯) := Additive.toMul s
      let g : M → ℂ := Function.extend Subtype.val u.val.val 0
      have hg : ContinuousOn g U := by
        have h1 : ContMDiffOn 𝓘(ℝ, Fin r → ℝ) 𝓘(ℝ, ℂ) 0 g U :=
          ContMDiffMap.contMDiffOn_extend U u.val 0
        exact contMDiffOn_zero_iff.mp h1
      have hne : ∀ y ∈ (U : Set M), g y ≠ 0 := by
        intro y hy
        have heval : g y = u.val ⟨y, hy⟩ :=
          Subtype.val_injective.extend_apply u.val.val 0 ⟨y, hy⟩
        rw [heval]
        have hmul : u.val ⟨y, hy⟩ * u.inv ⟨y, hy⟩ = 1 := by
          have h := congrArg
            (fun t : C^0⟮𝓘(ℝ, Fin r → ℝ), U; 𝓘(ℝ, ℂ), ℂ⟯ => t ⟨y, hy⟩) u.val_inv
          simpa using h
        intro hzero'
        rw [hzero', zero_mul] at hmul
        exact one_ne_zero hmul.symm
      obtain ⟨V, f, hVopen, hxV, hVU, hf, hexp⟩ :=
        continuous_local_logarithm U.isOpen hg hne hx
      let V' : Opens (TopCat.of M) := ⟨V, hVopen⟩
      let fV : C^0⟮𝓘(ℝ, Fin r → ℝ), V'; 𝓘(ℝ, ℂ), ℂ⟯ :=
        ⟨fun z => f z, contMDiff_zero_iff.mpr
          (continuousOn_iff_continuous_restrict.mp hf)⟩
      have hVle : V' ≤ U := fun y hy => hVU hy
      refine ⟨V', hVle, ?_⟩
      constructor
      · refine ⟨Additive.ofMul fV, ?_⟩
        apply Additive.toMul.injective
        apply Units.ext
        refine ContMDiffMap.ext fun z => ?_
        have h1 : (((Additive.toMul ((continuousExponential r M).hom.app (op V')
            (Additive.ofMul fV)) :
            Units (C^0⟮𝓘(ℝ, Fin r → ℝ), V'; 𝓘(ℝ, ℂ), ℂ⟯))).val) z =
            Complex.exp (2 * Real.pi * Complex.I * f z.val) :=
          hexpApply V' (Additive.ofMul fV) z
        have h2 : (((Additive.toMul (TopCat.Presheaf.restrictOpen s V' hVle) :
            Units (C^0⟮𝓘(ℝ, Fin r → ℝ), V'; 𝓘(ℝ, ℂ), ℂ⟯))).val) z =
            u.val ⟨z.val, hVU z.property⟩ :=
          Manifold.contMDiffSheafCommRing.map_apply _ _ _ _ _ hVle u.val z
        refine h1.trans ((hexp z.val z.property).trans ?_)
        refine (Subtype.val_injective.extend_apply u.val.val 0
          ⟨z.val, hVU z.property⟩).trans ?_
        exact h2.symm
      · exact hxV
    exact (CategoryTheory.Sheaf.isLocallySurjective_iff_epi_addCommGrp
      (continuousExponential r M)).mp h_local
  have hexact : (ShortComplex.mk (continuousIntegerInclusion r M) (continuousExponential r M)
      hzero).Exact := by
    rw [TopCat.Sheaf.exact_iff_stalkFunctor_map_exact]
    intro x
    rw [CategoryTheory.ShortComplex.ab_exact_iff]
    intro z hz
    let S := ShortComplex.mk (continuousIntegerInclusion r M) (continuousExponential r M) hzero
    obtain ⟨U, hxU, σ, rfl⟩ := TopCat.Presheaf.exists_germ_eq S.X₂.obj z
    have hz' := hz
    change (TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map S.g.hom
      (TopCat.Presheaf.germ S.X₂.obj U x hxU σ) = 0 at hz'
    rw [TopCat.Presheaf.stalkFunctor_map_germ_apply] at hz'
    have hz'' : TopCat.Presheaf.germ S.X₃.obj U x hxU
        (S.g.hom.app (op U) σ) = TopCat.Presheaf.germ S.X₃.obj U x hxU 0 := by
      rw [map_zero]
      exact hz'
    obtain ⟨W, hxW, iU, i0, heq⟩ :=
      TopCat.Presheaf.germ_eq S.X₃.obj x hxU hxU _ _ hz''
    have heq0 : S.X₃.obj.map iU.op (S.g.hom.app (op U) σ) = 0 := by
      rw [heq]
      exact map_zero _
    have hnat := S.g.hom.naturality iU.op
    have hpush := congrArg
      (fun m : S.X₂.obj.obj (op U) ⟶ S.X₃.obj.obj (op W) =>
        (ConcreteCategory.hom m) σ) hnat
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hpush
    rw [heq0] at hpush
    let σW := S.X₂.obj.map iU.op σ
    have hzeroW : (ConcreteCategory.hom (S.g.hom.app (op W))) σW = 0 := hpush
    have hunit : Additive.toMul ((S.g.hom.app (op W)) σW) =
        (1 : Units ((continuousSheafCommRing r M).obj.obj (op W))) := by
      have h := congrArg Additive.toMul hzeroW
      convert h using 1
      rfl
    let sW : (continuousSheafCommRing r M).obj.obj (op W) := Additive.toMul σW
    let fW : ↥W → ℂ := fun y => sW y
    have hcont : Continuous fW :=
      contMDiff_zero_iff.mp
        (Manifold.contMDiffSheafCommRing.contMDiff_section _ _ _ _ _ sW)
    have hexpW : ∀ y : W, Complex.exp (2 * Real.pi * Complex.I * fW y) = 1 := by
      intro y
      have hval : (((Additive.toMul ((S.g.hom.app (op W)) σW) :
          Units (C^0⟮𝓘(ℝ, Fin r → ℝ), W; 𝓘(ℝ, ℂ), ℂ⟯))).val) y = 1 := by
        have h := congrArg (fun u : Units (C^0⟮𝓘(ℝ, Fin r → ℝ), W; 𝓘(ℝ, ℂ), ℂ⟯) =>
          u.val y) hunit
        exact h
      change (((Additive.toMul ((continuousExponential r M).hom.app (op W) σW) :
          Units (C^0⟮𝓘(ℝ, Fin r → ℝ), W; 𝓘(ℝ, ℂ), ℂ⟯))).val) y = 1
        at hval
      rw [hexpApply] at hval
      exact hval
    have hkernel := (smooth_exponential_kernel (E := Fin r → ℝ) (H := Fin r → ℝ)
      (I := 𝓘(ℝ, Fin r → ℝ)) (M := ↥W) (f := fW) hcont).1.mp hexpW
    obtain ⟨n, hn⟩ := hkernel.2 ⟨x, hxW⟩
    obtain ⟨S', hSopen, hxS, hconst⟩ := hkernel.1.exists_open ⟨x, hxW⟩
    have hVopen : IsOpen (Subtype.val '' S') := W.2.isOpenMap_subtypeVal S' hSopen
    let V : Opens M := ⟨Subtype.val '' S', hVopen⟩
    have hVW : V ≤ W := by
      rintro y ⟨z, hz, rfl⟩
      exact z.2
    have hxV : x ∈ V := ⟨⟨x, hxW⟩, hxS, rfl⟩
    have hconstn : ∀ y : V, fW (Set.inclusion hVW y) = (n : ℂ) := by
      intro y
      rcases y.2 with ⟨z, hz, hzy⟩
      have hinc : Set.inclusion hVW y = z := by
        apply Subtype.ext
        exact hzy.symm
      rw [hinc, hconst z hz, hn]
    let iVW : V ⟶ W := homOfLE hVW
    have hrest : S.X₂.obj.map iVW.op σW =
        Additive.ofMul (ContMDiffMap.const (n : ℂ)) := by
      apply congrArg Additive.ofMul
      ext y
      change sW (Set.inclusion hVW y) = (n : ℂ)
      exact hconstn y
    let J := Opens.grothendieckTopology (TopCat.of M)
    let Zpre := (Functor.const (Opens (TopCat.of M))ᵒᵖ).obj (AddCommGrpCat.of ℤ)
    have hleft : (continuousIntegerInclusion r M).hom.app (op V)
        ((toSheafify J Zpre).app (op V) n) =
        Additive.ofMul (ContMDiffMap.const (n : ℂ)) := hIntApply V n
    have hsection : (continuousIntegerInclusion r M).hom.app (op V)
        ((toSheafify J Zpre).app (op V) n) = S.X₂.obj.map iVW.op σW :=
      hleft.trans hrest.symm
    let iVU : V ⟶ U := iVW ≫ iU
    have hcomp : S.X₂.obj.map iVU.op =
        S.X₂.obj.map iU.op ≫ S.X₂.obj.map iVW.op := by
      simp only [iVU, op_comp, S.X₂.obj.map_comp]
    have hmap : S.X₂.obj.map iVW.op σW = S.X₂.obj.map iVU.op σ := by
      rw [hcomp, ConcreteCategory.comp_apply]
    have hgerm : TopCat.Presheaf.germ S.X₂.obj V x hxV
        ((continuousIntegerInclusion r M).hom.app (op V)
          ((toSheafify J Zpre).app (op V) n)) =
        TopCat.Presheaf.germ S.X₂.obj U x hxU σ := by
      rw [hsection, hmap]
      exact TopCat.Presheaf.germ_res_apply S.X₂.obj iVU x hxV σ
    let F₁ := (TopCat.Sheaf.forget AddCommGrpCat (TopCat.of M)).obj S.X₁
    let F₂ := (TopCat.Sheaf.forget AddCommGrpCat (TopCat.of M)).obj S.X₂
    refine ⟨TopCat.Presheaf.germ F₁ V x hxV
      ((toSheafify J Zpre).app (op V) n), ?_⟩
    have hstalk := TopCat.Presheaf.stalkFunctor_map_germ_apply V x hxV
      ((TopCat.Sheaf.forget AddCommGrpCat (TopCat.of M)).map S.f)
      ((toSheafify J Zpre).app (op V) n)
    change (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map
        ((TopCat.Sheaf.forget AddCommGrpCat (TopCat.of M)).map S.f)))
        ((ConcreteCategory.hom (TopCat.Presheaf.germ F₁ V x hxV))
          ((ConcreteCategory.hom ((toSheafify J Zpre).app (op V))) n)) =
      (ConcreteCategory.hom (TopCat.Presheaf.germ F₂ U x hxU)) σ
    exact hstalk.trans hgerm
  exact ⟨hzero, ShortComplex.ShortExact.mk' hexact hmono hepi⟩

/-- The inclusion of smooth complex-valued functions into continuous ones. -/
private noncomputable def smoothToContinuous (r : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (Fin r → ℝ) M] :
    smoothSheafCommRing 𝓘(ℝ, Fin r → ℝ) 𝓘(ℝ, ℂ) M ℂ ⟶ continuousSheafCommRing r M where
  hom :=
    { app := fun U => CommRingCat.ofHom
        { toFun := fun f =>
            let f' : C^∞⟮𝓘(ℝ, Fin r → ℝ), U.unop; 𝓘(ℝ, ℂ), ℂ⟯ := f
            (⟨f', contMDiff_zero_iff.mpr f'.contMDiff.continuous⟩ :
              C^0⟮𝓘(ℝ, Fin r → ℝ), U.unop; 𝓘(ℝ, ℂ), ℂ⟯)
          map_one' := ContMDiffMap.ext fun x => rfl
          map_mul' := fun f g => ContMDiffMap.ext fun x => rfl
          map_zero' := ContMDiffMap.ext fun x => rfl
          map_add' := fun f g => ContMDiffMap.ext fun x => rfl }
      naturality := fun _ _ _ => by
        apply CommRingCat.hom_ext
        apply RingHom.ext
        intro f
        apply ContMDiffMap.ext
        intro x
        rfl }

/-- The inclusion of holomorphic complex-valued functions into continuous ones,
seen through the real atlas. -/
private noncomputable def holomorphicToContinuous (r d : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (Fin r → ℝ) M] [ChartedSpace (Fin d → ℂ) M]
    [IsManifold 𝓘(ℂ, Fin d → ℂ) ω M] :
    TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) M ⟶ continuousSheafCommRing r M where
  hom :=
    { app := fun U => CommRingCat.ofHom
        { toFun := fun f =>
            (⟨TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) M U f,
              contMDiff_zero_iff.mpr
                (TauCeti.holomorphicStructureSheaf.contMDiff f).continuous⟩ :
              C^0⟮𝓘(ℝ, Fin r → ℝ), U.unop; 𝓘(ℝ, ℂ), ℂ⟯)
          map_one' := ContMDiffMap.ext fun x =>
            TauCeti.holomorphicStructureSheaf.one_apply x
          map_mul' := fun f g => ContMDiffMap.ext fun x =>
            TauCeti.holomorphicStructureSheaf.mul_apply f g x
          map_zero' := ContMDiffMap.ext fun x =>
            TauCeti.holomorphicStructureSheaf.zero_apply x
          map_add' := fun f g => ContMDiffMap.ext fun x =>
            TauCeti.holomorphicStructureSheaf.add_apply f g x }
      naturality := fun _ _ h => by
        apply CommRingCat.hom_ext
        apply RingHom.ext
        intro f
        apply ContMDiffMap.ext
        intro x
        exact TauCeti.holomorphicStructureSheaf.map_apply h f x }

/-- The smooth exponential connecting homomorphism is compatible with passage
to continuous functions. -/
private theorem smooth_boundary_to_continuous (r : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (Fin r → ℝ) M] [IsManifold 𝓘(ℝ, Fin r → ℝ) ∞ M]
    (hzero_sm : smoothIntegerInclusion r M ≫ smoothExponential r M = 0)
    (hSE_sm : (ShortComplex.mk (smoothIntegerInclusion r M) (smoothExponential r M)
      hzero_sm).ShortExact)
    (hzero_c : continuousIntegerInclusion r M ≫ continuousExponential r M = 0)
    (hSE_c : (ShortComplex.mk (continuousIntegerInclusion r M) (continuousExponential r M)
      hzero_c).ShortExact)
    (a : Sheaf.H ((CategoryTheory.Sheaf.additiveUnitsFunctor
      (Opens.grothendieckTopology (TopCat.of M))).obj
      (smoothSheafCommRing 𝓘(ℝ, Fin r → ℝ) 𝓘(ℝ, ℂ) M ℂ)) 1) :
    Sheaf.H.δ hSE_c 1 2 rfl
        (Sheaf.H.map ((CategoryTheory.Sheaf.additiveUnitsFunctor
          (Opens.grothendieckTopology (TopCat.of M))).map (smoothToContinuous r M)) 1 a) =
      Sheaf.H.δ hSE_sm 1 2 rfl a := by
  let J := Opens.grothendieckTopology (TopCat.of M)
  let S := ShortComplex.mk (smoothIntegerInclusion r M) (smoothExponential r M) hzero_sm
  let T := ShortComplex.mk (continuousIntegerInclusion r M) (continuousExponential r M) hzero_c
  let i := smoothToContinuous r M
  let iAdd : S.X₂ ⟶ T.X₂ :=
    (sheafCompose J (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat)).map i
  let iUnits : S.X₃ ⟶ T.X₃ := (Sheaf.additiveUnitsFunctor J).map i
  have hcexp : ∀ (U : Opens M) (f : (continuousSheafAddCommGroup r M).obj.obj (op U)) (x : U),
      (((Additive.toMul ((continuousExponential r M).hom.app (op U) f) :
          Units (C^0⟮𝓘(ℝ, Fin r → ℝ), U; 𝓘(ℝ, ℂ), ℂ⟯)).val)) x =
        Complex.exp (2 * Real.pi * Complex.I *
          ((Additive.toMul f : C^0⟮𝓘(ℝ, Fin r → ℝ), U; 𝓘(ℝ, ℂ), ℂ⟯) x)) :=
    fun U f x => rfl
  have hLeft : S.f ≫ iAdd = (constantSheaf J AddCommGrpCat).map (𝟙 (AddCommGrpCat.of ℤ)) ≫ T.f := by
    let U : (Opens (TopCat.of M))ᵒᵖ := op (⊤_ (Opens (TopCat.of M)))
    let hT : Limits.IsTerminal U.unop := Limits.terminalIsTerminal
    let adj := constantSheafAdj J AddCommGrpCat hT
    apply (adj.homEquiv (AddCommGrpCat.of ℤ) T.X₂).injective
    rw [adj.homEquiv_naturality_left (𝟙 _) T.f, adj.homEquiv_naturality_right S.f iAdd]
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro k
    apply ContMDiffMap.ext
    intro x
    have hvS : ((Additive.toMul (((adj.homEquiv (AddCommGrpCat.of ℤ) S.X₂) S.f).hom k) :
        C^∞⟮𝓘(ℝ, Fin r → ℝ), (⊤_ (Opens (TopCat.of M)) : Opens M); 𝓘(ℝ, ℂ), ℂ⟯) x) =
        (k : ℂ) :=
      congrArg (fun φ : AddCommGrpCat.of ℤ ⟶ S.X₂.obj.obj (op (⊤_ (Opens (TopCat.of M)))) =>
        ((Additive.toMul (φ.hom k) :
          C^∞⟮𝓘(ℝ, Fin r → ℝ), (⊤_ (Opens (TopCat.of M)) : Opens M); 𝓘(ℝ, ℂ), ℂ⟯) x))
        (Equiv.apply_symm_apply (adj.homEquiv (AddCommGrpCat.of ℤ) S.X₂) _)
    have hvT : ((Additive.toMul (((adj.homEquiv (AddCommGrpCat.of ℤ) T.X₂) T.f).hom k) :
        C^0⟮𝓘(ℝ, Fin r → ℝ), (⊤_ (Opens (TopCat.of M)) : Opens M); 𝓘(ℝ, ℂ), ℂ⟯) x) =
        (k : ℂ) :=
      congrArg (fun φ : AddCommGrpCat.of ℤ ⟶ T.X₂.obj.obj (op (⊤_ (Opens (TopCat.of M)))) =>
        ((Additive.toMul (φ.hom k) :
          C^0⟮𝓘(ℝ, Fin r → ℝ), (⊤_ (Opens (TopCat.of M)) : Opens M); 𝓘(ℝ, ℂ), ℂ⟯) x))
        (Equiv.apply_symm_apply (adj.homEquiv (AddCommGrpCat.of ℤ) T.X₂) _)
    exact hvS.trans hvT.symm
  have hRight : S.g ≫ iUnits = iAdd ≫ T.g := by
    apply Sheaf.hom_ext
    ext U f
    apply Additive.toMul.injective
    apply Units.ext
    apply ContMDiffMap.ext
    intro x
    have hL : (((Additive.toMul ((S.g.hom.app U) f) :
        Units (C^∞⟮𝓘(ℝ, Fin r → ℝ), U.unop; 𝓘(ℝ, ℂ), ℂ⟯)).val)) x =
        Complex.exp (2 * Real.pi * Complex.I *
          ((Additive.toMul f : C^∞⟮𝓘(ℝ, Fin r → ℝ), U.unop; 𝓘(ℝ, ℂ), ℂ⟯) x)) :=
      HodgeAtoms.smoothExponential_apply r M U.unop f x
    refine hL.trans ?_
    exact (hcexp U.unop (iAdd.hom.app U f) x).symm
  let comparison : S ⟶ T :=
    { τ₁ := (constantSheaf J AddCommGrpCat).map (𝟙 (AddCommGrpCat.of ℤ))
      τ₂ := iAdd
      τ₃ := iUnits
      comm₁₂ := hLeft.symm
      comm₂₃ := hRight.symm }
  have hδ := Sheaf.H.δ_naturality 1 2 rfl hSE_sm hSE_c comparison a
  have hδ' : Sheaf.H.δ hSE_c 1 2 rfl (Sheaf.H.map iUnits 1 a) =
      Sheaf.H.map ((constantSheaf J AddCommGrpCat).map (𝟙 (AddCommGrpCat.of ℤ))) 2
        (Sheaf.H.δ hSE_sm 1 2 rfl a) := hδ
  exact hδ'.trans (by simp)

/-- The holomorphic exponential connecting homomorphism is compatible with
passage to continuous functions. -/
private theorem holomorphic_boundary_to_continuous (r d : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (Fin r → ℝ) M] [ChartedSpace (Fin d → ℂ) M]
    [IsManifold 𝓘(ℂ, Fin d → ℂ) ω M]
    (hzero_c : continuousIntegerInclusion r M ≫ continuousExponential r M = 0)
    (hSE_c : (ShortComplex.mk (continuousIntegerInclusion r M) (continuousExponential r M)
      hzero_c).ShortExact)
    (a : Sheaf.H ((CategoryTheory.Sheaf.additiveUnitsFunctor
      (Opens.grothendieckTopology (TopCat.of M))).obj
      (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) M)) 1) :
    Sheaf.H.δ hSE_c 1 2 rfl
        (Sheaf.H.map ((CategoryTheory.Sheaf.additiveUnitsFunctor
          (Opens.grothendieckTopology (TopCat.of M))).map
          (holomorphicToContinuous r d M)) 1 a) =
      Sheaf.H.map ((constantSheaf (Opens.grothendieckTopology (TopCat.of M))
        AddCommGrpCat).map
        (AddCommGrpCat.ofHom (AddEquiv.ulift (α := ℤ)).toAddMonoidHom)) 2
        (Sheaf.H.δ (exponentialSequence_shortExact d M) 1 2 rfl a) := by
  let J := Opens.grothendieckTopology (TopCat.of M)
  let S := exponentialSequence d M
  let T := ShortComplex.mk (continuousIntegerInclusion r M) (continuousExponential r M) hzero_c
  let i := holomorphicToContinuous r d M
  let iAdd : S.X₂ ⟶ T.X₂ :=
    (sheafCompose J (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat)).map i
  let iUnits : S.X₃ ⟶ T.X₃ := (Sheaf.additiveUnitsFunctor J).map i
  let coefficientMap := (constantSheaf J AddCommGrpCat).map
    (AddCommGrpCat.ofHom (AddEquiv.ulift (α := ℤ)).toAddMonoidHom)
  have hcexp : ∀ (U : Opens M) (f : (continuousSheafAddCommGroup r M).obj.obj (op U)) (x : U),
      (((Additive.toMul ((continuousExponential r M).hom.app (op U) f) :
          Units (C^0⟮𝓘(ℝ, Fin r → ℝ), U; 𝓘(ℝ, ℂ), ℂ⟯)).val)) x =
        Complex.exp (2 * Real.pi * Complex.I *
          ((Additive.toMul f : C^0⟮𝓘(ℝ, Fin r → ℝ), U; 𝓘(ℝ, ℂ), ℂ⟯) x)) :=
    fun U f x => rfl
  have hLeft : S.f ≫ iAdd = coefficientMap ≫ T.f := by
    let U : (Opens (TopCat.of M))ᵒᵖ := op (⊤_ (Opens (TopCat.of M)))
    let hT : Limits.IsTerminal U.unop := Limits.terminalIsTerminal
    let adj := constantSheafAdj J AddCommGrpCat hT
    let down : AddCommGrpCat.of (ULift.{0} ℤ) ⟶ AddCommGrpCat.of ℤ :=
      AddCommGrpCat.ofHom AddEquiv.ulift.toAddMonoidHom
    let fHol : (constantSheaf J AddCommGrpCat).obj (AddCommGrpCat.of (ULift.{0} ℤ)) ⟶
        S.X₂ := S.f
    change fHol ≫ iAdd = coefficientMap ≫ T.f
    apply (adj.homEquiv (AddCommGrpCat.of (ULift.{0} ℤ)) T.X₂).injective
    rw [adj.homEquiv_naturality_left down T.f, adj.homEquiv_naturality_right fHol iAdd]
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro n
    apply ContMDiffMap.ext
    intro x
    have hvT : ((Additive.toMul (((adj.homEquiv (AddCommGrpCat.of ℤ) T.X₂) T.f).hom n.down) :
        C^0⟮𝓘(ℝ, Fin r → ℝ), (⊤_ (Opens (TopCat.of M)) : Opens M); 𝓘(ℝ, ℂ), ℂ⟯) x) =
        (n.down : ℂ) :=
      congrArg (fun φ : AddCommGrpCat.of ℤ ⟶ T.X₂.obj.obj (op (⊤_ (Opens (TopCat.of M)))) =>
        ((Additive.toMul (φ.hom n.down) :
          C^0⟮𝓘(ℝ, Fin r → ℝ), (⊤_ (Opens (TopCat.of M)) : Opens M); 𝓘(ℝ, ℂ), ℂ⟯) x))
        (Equiv.apply_symm_apply (adj.homEquiv (AddCommGrpCat.of ℤ) T.X₂) _)
    refine Eq.trans ?_ hvT.symm
    change ((Additive.toMul ((iAdd.hom.app U)
        (((adj.homEquiv (AddCommGrpCat.of (ULift.{0} ℤ)) S.X₂) S.f).hom n)) :
        C^0⟮𝓘(ℝ, Fin r → ℝ), U.unop; 𝓘(ℝ, ℂ), ℂ⟯) x) = (n.down : ℂ)
    rw [exponentialSequence_integer_to_constant d M n]
    exact TauCeti.holomorphicStructureSheaf.algebraMap_apply U (n.down : ℂ) x
  have hRight : S.g ≫ iUnits = iAdd ≫ T.g := by
    apply Sheaf.hom_ext
    ext U f
    apply Additive.toMul.injective
    apply Units.ext
    apply ContMDiffMap.ext
    intro x
    have hL : (((Additive.toMul ((S.g.hom.app U) f) :
        Units ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) M).obj.obj U)).val)) x =
        Complex.exp (2 * Real.pi * Complex.I *
          TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) M U f x) :=
      exponentialSequence_g_apply d M U.unop f x
    refine hL.trans ?_
    exact (hcexp U.unop (iAdd.hom.app U f) x).symm
  let comparison : S ⟶ T :=
    { τ₁ := coefficientMap
      τ₂ := iAdd
      τ₃ := iUnits
      comm₁₂ := hLeft.symm
      comm₂₃ := hRight.symm }
  have hδ := Sheaf.H.δ_naturality 1 2 rfl (exponentialSequence_shortExact d M) hSE_c
    comparison a
  have hδ' : Sheaf.H.δ hSE_c 1 2 rfl (Sheaf.H.map iUnits 1 a) =
      Sheaf.H.map coefficientMap 2
        (Sheaf.H.δ (exponentialSequence_shortExact d M) 1 2 rfl a) := hδ
  exact hδ'

/-- A continuous change of local frames identifies the two exponential boundaries
in constant-sheaf cohomology, even for unrelated real and complex atlases. -/
@[blueprint "smooth_holomorphic_boundary_of_gauge"]
theorem smoothHolomorphicBoundaryOfGauge
    (r d : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (Fin r → ℝ) M] [IsManifold 𝓘(ℝ, Fin r → ℝ) ∞ M]
    [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω M]
    (E : M → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E]
    [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ, Fin r → ℝ)]
    (hline : ∀ x, Module.finrank ℂ (E x) = 1)
    (L : M → Type) [∀ x, AddCommGroup (L x)] [∀ x, Module ℂ (L x)]
    [∀ x, TopologicalSpace (L x)] [TopologicalSpace (TotalSpace ℂ L)]
    [FiberBundle ℂ L] [VectorBundle ℂ ℂ L]
    [ContMDiffVectorBundle ω ℂ L 𝓘(ℂ, Fin d → ℂ)]
    (a : M → M → ℂ)
    (ha : ∀ i, ContinuousOn (a i)
      ((trivializationAt ℂ E i).baseSet ∩ (trivializationAt ℂ L i).baseSet))
    (hne : ∀ i x, x ∈ (trivializationAt ℂ E i).baseSet ∩
      (trivializationAt ℂ L i).baseSet → a i x ≠ 0)
    (hchange : ∀ i j x,
      x ∈ (trivializationAt ℂ E i).baseSet ∩ (trivializationAt ℂ L i).baseSet →
      x ∈ (trivializationAt ℂ E j).baseSet ∩ (trivializationAt ℂ L j).baseSet →
      (trivializationAt ℂ E i).coordChangeL ℂ (trivializationAt ℂ E j) x 1 * a j x =
        a i x * (trivializationAt ℂ L i).coordChangeL ℂ (trivializationAt ℂ L j) x 1) :
    let data := (smoothExponentialSequenceAndTransitionClass r M E hline).1
    let ι := (constantSheaf (Opens.grothendieckTopology (TopCat.of M)) AddCommGrpCat).map
      (AddCommGrpCat.ofHom (AddEquiv.ulift (α := ℤ)).toAddMonoidHom)
    data.2.1 data.2.2 = Sheaf.H.map ι 2 (exponentialChernClass d M L) := by
  obtain ⟨hzero_sm, hSE_sm, -, -, -, hδeq, hclasseq, hTrans⟩ :=
    (smoothExponentialSequenceAndTransitionClass r M E hline).property
  obtain ⟨hzero_c, hSE_c⟩ := continuousExponentialSequence_shortExact r M
  show (smoothExponentialSequenceAndTransitionClass r M E hline).1.2.1
      (smoothExponentialSequenceAndTransitionClass r M E hline).1.2.2 =
    Sheaf.H.map ((constantSheaf (Opens.grothendieckTopology (TopCat.of M)) AddCommGrpCat).map
      (AddCommGrpCat.ofHom (AddEquiv.ulift (α := ℤ)).toAddMonoidHom)) 2
      (exponentialChernClass d M L)
  rw [hδeq, hclasseq, exponentialChernClass_eq_delta]
  let J := Opens.grothendieckTopology (TopCat.of M)
  let Fsm : Sheaf J AddCommGrpCat := (Sheaf.additiveUnitsFunctor J).obj
    (smoothSheafCommRing 𝓘(ℝ, Fin r → ℝ) 𝓘(ℝ, ℂ) M ℂ)
  let Fhol : Sheaf J AddCommGrpCat := (Sheaf.additiveUnitsFunctor J).obj
    (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) M)
  let Fc : Sheaf J AddCommGrpCat := (Sheaf.additiveUnitsFunctor J).obj
    (continuousSheafCommRing r M)
  let τsm : Fsm ⟶ Fc := (Sheaf.additiveUnitsFunctor J).map (smoothToContinuous r M)
  let τhol : Fhol ⟶ Fc := (Sheaf.additiveUnitsFunctor J).map (holomorphicToContinuous r d M)
  let F := Fsm
  let UE : M → Opens M := fun x =>
    ⟨(trivializationAt ℂ E x).baseSet,
      (trivializationAt ℂ E x).open_baseSet⟩
  have hU : ∀ x : M, ∃ i, x ∈ UE i := fun x =>
    ⟨x, FiberBundle.mem_baseSet_trivializationAt ℂ E x⟩
  let eE : M → Trivialization ℂ (Bundle.TotalSpace.proj : Bundle.TotalSpace ℂ E → M) :=
    fun x => trivializationAt ℂ E x
  let gMapE : ∀ i j : M, C^∞⟮𝓘(ℝ, Fin r → ℝ), (UE i ⊓ UE j : Opens M); 𝓘(ℝ, ℂ), ℂ⟯ := fun i j =>
    ⟨fun x => (eE i).coordChangeL ℂ (eE j) x.1 1, by
      have hR : ContMDiff 𝓘(ℝ, Fin r → ℝ) 𝓘(ℝ, ℂ) ∞
          (fun x : ↥(UE i ⊓ UE j) => (eE i).coordChangeL ℝ (eE j) x.1 (1 : ℂ)) :=
        (contMDiff_subtype_val.coordChangeL (e := eE i) (e' := eE j)
          (fun x : ↥(UE i ⊓ UE j) => x.2.1) (fun x : ↥(UE i ⊓ UE j) => x.2.2)).clm_apply contMDiff_const
      refine hR.congr (fun x => ?_)
      rw [(eE i).coordChangeL_apply' (eE j) ⟨x.2.1, x.2.2⟩,
        (eE i).coordChangeL_apply' (eE j) ⟨x.2.1, x.2.2⟩]⟩
  let gInvE : ∀ i j : M, C^∞⟮𝓘(ℝ, Fin r → ℝ), (UE i ⊓ UE j : Opens M); 𝓘(ℝ, ℂ), ℂ⟯ := fun i j =>
    ⟨fun x => (eE j).coordChangeL ℂ (eE i) x.1 1, by
      have hR : ContMDiff 𝓘(ℝ, Fin r → ℝ) 𝓘(ℝ, ℂ) ∞
          (fun x : ↥(UE i ⊓ UE j) => (eE j).coordChangeL ℝ (eE i) x.1 (1 : ℂ)) :=
        (contMDiff_subtype_val.coordChangeL (e := eE j) (e' := eE i)
          (fun x : ↥(UE i ⊓ UE j) => x.2.2) (fun x : ↥(UE i ⊓ UE j) => x.2.1)).clm_apply contMDiff_const
      refine hR.congr (fun x => ?_)
      rw [(eE j).coordChangeL_apply' (eE i) ⟨x.2.2, x.2.1⟩,
        (eE j).coordChangeL_apply' (eE i) ⟨x.2.2, x.2.1⟩]⟩
  have hcompE : ∀ (i j k : M) (x : M)
      (hi : x ∈ (eE i).baseSet) (hj : x ∈ (eE j).baseSet) (hk : x ∈ (eE k).baseSet),
      (eE i).coordChangeL ℂ (eE j) x 1 * (eE j).coordChangeL ℂ (eE k) x 1 =
        (eE i).coordChangeL ℂ (eE k) x 1 := by
    intro i j k x hi hj hk
    rw [← smul_eq_mul, ← ((eE j).coordChangeL ℂ (eE k) x).map_smul, smul_eq_mul, mul_one]
    rw [(eE i).coordChangeL_apply (eE j) ⟨hi, hj⟩, (eE j).coordChangeL_apply (eE k) ⟨hj, hk⟩,
      (eE i).coordChangeL_apply (eE k) ⟨hi, hk⟩]
    rw [(eE j).symm_apply_apply_mk hj]
  have hselfE : ∀ (i : M) (x : M) (hi : x ∈ (eE i).baseSet),
      (eE i).coordChangeL ℂ (eE i) x 1 = 1 := by
    intro i x hi
    rw [(eE i).coordChangeL_apply (eE i) ⟨hi, hi⟩, (eE i).apply_mk_symm hi]
  let cocyclePairE : ∀ i j : M, F.obj.obj (op (UE i ⊓ UE j)) := fun i j =>
    Additive.ofMul
      { val := gMapE i j
        inv := gInvE i j
        val_inv := ContMDiffMap.ext fun x =>
          (hcompE i j i x.1 x.2.1 x.2.2 x.2.1).trans (hselfE i x.1 x.2.1)
        inv_val := ContMDiffMap.ext fun x =>
          (hcompE j i j x.1 x.2.2 x.2.1 x.2.2).trans (hselfE j x.1 x.2.2) }
  let cE : TopCat.Presheaf.CechCochain (X := TopCat.of M) UE F.obj 1 :=
    cechCochainOfPairs cocyclePairE
  have hcEraw : ∀ i j k : M,
      F.obj.map (homOfLE (show UE i ⊓ UE j ⊓ UE k ≤ UE i ⊓ UE j from inf_le_left)).op
          (cechPair cE i j) +
        F.obj.map (homOfLE (show UE i ⊓ UE j ⊓ UE k ≤ UE j ⊓ UE k from
          le_inf (inf_le_left.trans inf_le_right) inf_le_right)).op (cechPair cE j k) =
        F.obj.map (homOfLE (show UE i ⊓ UE j ⊓ UE k ≤ UE i ⊓ UE k from
          le_inf (inf_le_left.trans inf_le_left) inf_le_right)).op (cechPair cE i k) := by
    intro i j k
    simp only [cE, cechPair_cechCochainOfPairs]
    exact Units.ext (ContMDiffMap.ext fun x =>
      hcompE i j k x.1 x.2.1.1 x.2.1.2 x.2.2)
  have hUE : ∀ x : M, ∃ i, x ∈ UE i := hU
  have hUEtop : (⨆ i, UE i : Opens (TopCat.of M)) = ⊤ :=
    top_unique fun x _ => Opens.mem_iSup.mpr (hUE x)
  have hcE_val : ∀ (i j : M) (x : ↥(UE i ⊓ UE j)),
      (((Additive.toMul (cechPair cE i j)).val).1 x : ℂ) =
        (eE i).coordChangeL ℂ (eE j) x.1 1 := by
    intro i j x
    have hpair : cechPair cE i j = cocyclePairE i j :=
      cechPair_cechCochainOfPairs (Y := TopCat.of M) (U := UE) (P := Fsm.obj)
        cocyclePairE i j
    rw [hpair]
    rfl
  have hzE : TopCat.Presheaf.cechD (X := TopCat.of M) UE Fsm.obj 1 (-cE) = 0 :=
    cechD_neg_eq_zero_of_pairs (Y := TopCat.of M) UE Fsm.obj cE hcEraw
  let O_M : TopCat.Sheaf CommRingCat (TopCat.of M) :=
    TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) M
  let O_M_star : Sheaf J AddCommGrpCat.{0} := (Sheaf.additiveUnitsFunctor J).obj O_M
  let eL : M → Trivialization ℂ (Bundle.TotalSpace.proj : Bundle.TotalSpace ℂ L → M) :=
    fun x => trivializationAt ℂ L x
  let UL : M → Opens M := fun x => ⟨(eL x).baseSet, (eL x).open_baseSet⟩
  have hU : ∀ x : M, ∃ b, x ∈ UL b := fun x => ⟨x, FiberBundle.mem_baseSet_trivializationAt ℂ L x⟩
  have hUtop : (⨆ b, UL b : Opens (TopCat.of M)) = ⊤ :=
    top_unique fun x _ => Opens.mem_iSup.mpr (hU x)
  have hcompL : ∀ (a b c : M) (x : M),
      x ∈ (eL a).baseSet → x ∈ (eL b).baseSet → x ∈ (eL c).baseSet →
      (eL a).coordChangeL ℂ (eL b) x 1 * (eL b).coordChangeL ℂ (eL c) x 1 =
        (eL a).coordChangeL ℂ (eL c) x 1 := by
    intro a b c x ha hb hc
    rw [← smul_eq_mul, ← ((eL b).coordChangeL ℂ (eL c) x).map_smul, smul_eq_mul, mul_one]
    rw [(eL a).coordChangeL_apply (eL b) ⟨ha, hb⟩, (eL b).coordChangeL_apply (eL c) ⟨hb, hc⟩,
      (eL a).coordChangeL_apply (eL c) ⟨ha, hc⟩, (eL b).symm_apply_apply_mk hb]
  have hselfL : ∀ (a : M) (x : M), x ∈ (eL a).baseSet → (eL a).coordChangeL ℂ (eL a) x 1 = 1 := by
    intro a x ha
    rw [(eL a).coordChangeL_apply (eL a) ⟨ha, ha⟩, (eL a).apply_mk_symm ha]
  have hframe_relL : ∀ (a b : M) (x : M), x ∈ (eL a).baseSet → x ∈ (eL b).baseSet →
      (eL a).symm x (1 : ℂ) = ((eL a).coordChangeL ℂ (eL b) x 1) • (eL b).symm x (1 : ℂ) := by
    intro a b x ha hb
    have hlin := map_smul ((eL b).symmL ℂ x) ((eL a).coordChangeL ℂ (eL b) x 1) (1 : ℂ)
    rw [Trivialization.symmL_apply _ hb, Trivialization.symmL_apply _ hb, smul_eq_mul, mul_one] at hlin
    rw [← hlin, Trivialization.coordChangeL_apply _ _ ⟨ha, hb⟩]
    exact ((eL b).symm_apply_apply_mk hb _).symm
  let mkFrameL : ∀ (b : M) (W : Opens M), (W : Set M) ⊆ (eL b).baseSet → LocalFrame d M L W :=
    fun b W hW =>
      LocalFrame.mk (fun x => (eL b).symm x.1 (1 : ℂ))
        (LocalFrame.isLocalFrameOn_of_ne_zero_contMDiff (d := d) (E := L)
          (fun x : W => (eL b).symm x.1 (1 : ℂ))
          (fun x h0 => by
            have hx := hW x.2
            have h1 := (eL b).apply_mk_symm hx (1 : ℂ)
            rw [h0] at h1
            have h2 := congrArg Prod.snd h1
            have h3 : ((eL b) ⟨x.1, (0 : L x.1)⟩).2 = 0 := ((eL b).linear ℂ hx).map_zero
            exact zero_ne_one (h3.symm.trans h2))
          (fun x => by
            have hx := hW x.2
            have htar : ((x.1, (1 : ℂ)) : M × ℂ) ∈ (eL b).target := (eL b).mem_target.2 hx
            have hsymm := (eL b).contMDiffOn_symm (IB := 𝓘(ℂ, Fin d → ℂ)) (n := ω)
            have hat := (hsymm _ htar).contMDiffAt ((eL b).open_target.mem_nhds htar)
            have hf : ContMDiffAt 𝓘(ℂ, Fin d → ℂ) (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ, ℂ)) ω
                (fun y : W => ((y.1, (1 : ℂ)) : M × ℂ)) x :=
              contMDiff_subtypeVal.contMDiffAt.prodMk contMDiffAt_const
            exact (hat.comp x hf).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y =>
              (eL b).mk_symm (hW y.2) (1 : ℂ))))
  have htrans_holL : ∀ (W : Opens M) (a b : M),
      (W : Set M) ⊆ (eL a).baseSet ∩ (eL b).baseSet →
      ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) ω (fun x : W => (eL a).coordChangeL ℂ (eL b) x.1 1) := by
    intro W a b hW x
    have h := (contMDiffOn_coordChangeL (IB := 𝓘(ℂ, Fin d → ℂ)) (n := ω) (eL a) (eL b)).clm_apply
      (contMDiffOn_const (c := (1 : ℂ)))
    exact ((h x.1 (hW x.2)).contMDiffAt ((((eL a).open_baseSet.inter
      (eL b).open_baseSet).mem_nhds (hW x.2)))).comp x contMDiff_subtypeVal.contMDiffAt
  let gUnitL : ∀ (a b : M), (O_M.obj.obj (op (UL a ⊓ UL b)))ˣ := fun a b =>
    { val := TauCeti.holomorphicStructureSheaf.ofContMDiff
        (fun x : ↥(UL a ⊓ UL b) => (eL a).coordChangeL ℂ (eL b) x.1 1)
        (htrans_holL (UL a ⊓ UL b) a b (fun _ hx => ⟨hx.1, hx.2⟩))
      inv := TauCeti.holomorphicStructureSheaf.ofContMDiff
        (fun x : ↥(UL a ⊓ UL b) => (eL b).coordChangeL ℂ (eL a) x.1 1)
        (htrans_holL (UL a ⊓ UL b) b a (fun _ hx => ⟨hx.2, hx.1⟩))
      val_inv := by
        apply TauCeti.holomorphicStructureSheaf.ext
        intro x
        rw [TauCeti.holomorphicStructureSheaf.mul_apply, TauCeti.holomorphicStructureSheaf.one_apply]
        erw [TauCeti.holomorphicStructureSheaf.ofContMDiff_apply,
          TauCeti.holomorphicStructureSheaf.ofContMDiff_apply]
        exact (hcompL a b a x.1 x.2.1 x.2.2 x.2.1).trans (hselfL a x.1 x.2.1)
      inv_val := by
        apply TauCeti.holomorphicStructureSheaf.ext
        intro x
        rw [TauCeti.holomorphicStructureSheaf.mul_apply, TauCeti.holomorphicStructureSheaf.one_apply]
        erw [TauCeti.holomorphicStructureSheaf.ofContMDiff_apply,
          TauCeti.holomorphicStructureSheaf.ofContMDiff_apply]
        exact (hcompL b a b x.1 x.2.2 x.2.1 x.2.2).trans (hselfL b x.1 x.2.2) }
  have hgUnit_applyL (a b : M) (x : ↥(UL a ⊓ UL b)) :
      ((gUnitL a b : (O_M.obj.obj (op (UL a ⊓ UL b)))ˣ) : O_M.obj.obj (op (UL a ⊓ UL b))) x =
        (eL a).coordChangeL ℂ (eL b) x.1 1 :=
    TauCeti.holomorphicStructureSheaf.ofContMDiff_apply _ _ x
  have hOstar_map_applyL {A B : Opens M} (h : B ≤ A) (u : (O_M.obj.obj (op A))ˣ) (x : B) :
      ((Additive.toMul (O_M_star.obj.map (homOfLE h).op (Additive.ofMul u)) :
          (O_M.obj.obj (op B))ˣ) : O_M.obj.obj (op B)) x =
        (u : O_M.obj.obj (op A)) ⟨x.1, h x.2⟩ := by
    change ((Units.map (O_M.obj.map (homOfLE h).op).hom.toMonoidHom u :
      (O_M.obj.obj (op B))ˣ) : O_M.obj.obj (op B)) x = _
    exact TauCeti.holomorphicStructureSheaf.map_apply (homOfLE h).op (u : O_M.obj.obj (op A)) x
  let cL : TopCat.Presheaf.CechCochain (X := TopCat.of M) UL O_M_star.obj 1 :=
    cechCochainOfPairs fun a b => Additive.ofMul (gUnitL a b)
  have hcL : ∀ a b k : M,
      O_M_star.obj.map (homOfLE (show UL a ⊓ UL b ⊓ UL k ≤ UL a ⊓ UL b from inf_le_left)).op
          (cechPair cL a b) +
        O_M_star.obj.map (homOfLE (show UL a ⊓ UL b ⊓ UL k ≤ UL b ⊓ UL k from
          le_inf (inf_le_left.trans inf_le_right) inf_le_right)).op (cechPair cL b k) =
        O_M_star.obj.map (homOfLE (show UL a ⊓ UL b ⊓ UL k ≤ UL a ⊓ UL k from
          le_inf (inf_le_left.trans inf_le_left) inf_le_right)).op (cechPair cL a k) := by
    intro a b k
    have hpair (p q : M) : cechPair cL p q = Additive.ofMul (gUnitL p q) :=
      cechPair_cechCochainOfPairs (Y := TopCat.of M) (U := UL) (P := O_M_star.obj)
        (fun x y => Additive.ofMul (gUnitL x y)) p q
    rw [hpair a b, hpair b k, hpair a k]
    refine Additive.toMul.injective (Units.ext (TauCeti.holomorphicStructureSheaf.ext fun x => ?_))
    have h1 : UL a ⊓ UL b ⊓ UL k ≤ UL a ⊓ UL b := inf_le_left
    have h2 : UL a ⊓ UL b ⊓ UL k ≤ UL b ⊓ UL k := le_inf (inf_le_left.trans inf_le_right) inf_le_right
    have h3 : UL a ⊓ UL b ⊓ UL k ≤ UL a ⊓ UL k := le_inf (inf_le_left.trans inf_le_left) inf_le_right
    let A : (O_M.obj.obj (op (UL a ⊓ UL b ⊓ UL k)))ˣ :=
      Additive.toMul (O_M_star.obj.map (homOfLE h1).op (Additive.ofMul (gUnitL a b)))
    let B : (O_M.obj.obj (op (UL a ⊓ UL b ⊓ UL k)))ˣ :=
      Additive.toMul (O_M_star.obj.map (homOfLE h2).op (Additive.ofMul (gUnitL b k)))
    let C : (O_M.obj.obj (op (UL a ⊓ UL b ⊓ UL k)))ˣ :=
      Additive.toMul (O_M_star.obj.map (homOfLE h3).op (Additive.ofMul (gUnitL a k)))
    have hA : (A : O_M.obj.obj (op (UL a ⊓ UL b ⊓ UL k))) x = (eL a).coordChangeL ℂ (eL b) x.1 1 :=
      (hOstar_map_applyL h1 (gUnitL a b) x).trans (hgUnit_applyL a b _)
    have hB : (B : O_M.obj.obj (op (UL a ⊓ UL b ⊓ UL k))) x = (eL b).coordChangeL ℂ (eL k) x.1 1 :=
      (hOstar_map_applyL h2 (gUnitL b k) x).trans (hgUnit_applyL b k _)
    have hC : (C : O_M.obj.obj (op (UL a ⊓ UL b ⊓ UL k))) x = (eL a).coordChangeL ℂ (eL k) x.1 1 :=
      (hOstar_map_applyL h3 (gUnitL a k) x).trans (hgUnit_applyL a k _)
    change ((A * B : (O_M.obj.obj (op (UL a ⊓ UL b ⊓ UL k)))ˣ) :
      O_M.obj.obj (op (UL a ⊓ UL b ⊓ UL k))) x = (C : O_M.obj.obj (op (UL a ⊓ UL b ⊓ UL k))) x
    rw [Units.val_mul, TauCeti.holomorphicStructureSheaf.mul_apply, hA, hB, hC]
    exact hcompL a b k x.1 x.2.1.1 x.2.1.2 x.2.2
  have hzL : TopCat.Presheaf.cechD (X := TopCat.of M) UL O_M_star.obj 1 (-cL) = 0 :=
    cechD_neg_eq_zero_of_pairs (Y := TopCat.of M) UL O_M_star.obj cL hcL
  have hUL : ∀ x : M, ∃ i, x ∈ UL i := hU
  have hL_hol : lineBundleClass d M L =
      TopCat.Sheaf.cechToH (X := TopCat.of M) (U := UL) hUtop Fhol (-cL) hzL := by
    let Fbundle : FrameExtension d M L := Classical.choice (frameExtension_class_well_defined d M L).1
    let S : ShortComplex (Sheaf J AddCommGrpCat.{0}) :=
      ShortComplex.mk Fbundle.f Fbundle.g Fbundle.zero
    have hS : S.ShortExact := Fbundle.shortExact
    let t : TopCat.Presheaf.CechCochain (X := TopCat.of M) UL S.X₂.obj 0 := fun σ =>
      Fbundle.X.obj.map (homOfLE (iInf_le (fun a : Fin 1 => UL (σ a)) 0)).op
        (Fbundle.frameSection (UL (σ 0)) (mkFrameL (σ 0) (UL (σ 0)) Set.Subset.rfl))
    let s : S.X₃.obj.obj (op (⊤ : Opens (TopCat.of M))) :=
      (constantSheafAdj J AddCommGrpCat Limits.isTerminalTop).unit.app
        (AddCommGrpCat.of (ULift.{0} ℤ)) (ULift.up (1 : ℤ))
    have hLift : TopCat.Sheaf.IsCechLift (X := TopCat.of M) (U := UL) S (-cL) t s := by
      constructor
      · funext σ
        set W : Opens M := TopCat.Presheaf.cechOpen (X := TopCat.of M) UL σ
        have hW0 : W ≤ UL (σ 0) := iInf_le _ 0
        have hW1 : W ≤ UL (σ 1) := iInf_le _ 1
        have hW01 : W ≤ UL (σ 0) ⊓ UL (σ 1) := le_inf hW0 hW1
        let s0W : LocalFrame d M L W := mkFrameL (σ 0) W (fun _ hx => hW0 hx)
        let s1W : LocalFrame d M L W := mkFrameL (σ 1) W (fun _ hx => hW1 hx)
        have hres0 :
            Fbundle.X.obj.map (homOfLE hW0).op
              (Fbundle.frameSection (UL (σ 0)) (mkFrameL (σ 0) (UL (σ 0)) Set.Subset.rfl)) =
              Fbundle.frameSection W s0W :=
          Fbundle.restrict_frame (UL (σ 0)) W hW0 _ s0W (fun _ => rfl)
        have hres1 :
            Fbundle.X.obj.map (homOfLE hW1).op
              (Fbundle.frameSection (UL (σ 1)) (mkFrameL (σ 1) (UL (σ 1)) Set.Subset.rfl)) =
              Fbundle.frameSection W s1W :=
          Fbundle.restrict_frame (UL (σ 1)) W hW1 _ s1W (fun _ => rfl)
        have hscale : ∀ x : W,
            s0W.toSection x =
              (((Additive.toMul (cL σ) :
                  (O_M.obj.obj (op W))ˣ) : O_M.obj.obj (op W)) x) • s1W.toSection x := by
          intro x
          have hval :
              (((Additive.toMul (cL σ) :
                  (O_M.obj.obj (op W))ˣ) : O_M.obj.obj (op W)) x) =
                (eL (σ 0)).coordChangeL ℂ (eL (σ 1)) x.1 1 := by
            change (((Additive.toMul (O_M_star.obj.map (homOfLE hW01).op
                (Additive.ofMul (gUnitL (σ 0) (σ 1)))) :
                (O_M.obj.obj (op W))ˣ) : O_M.obj.obj (op W)) x) = _
            exact (hOstar_map_applyL hW01 (gUnitL (σ 0) (σ 1)) x).trans
              (hgUnit_applyL (σ 0) (σ 1) ⟨x.1, hW01 x.2⟩)
          rw [hval]
          exact hframe_relL (σ 0) (σ 1) x.1 (hW0 x.2) (hW1 x.2)
        have hsc := Fbundle.scale_frame W s1W s0W (cL σ) hscale
        rw [TopCat.Presheaf.cechD_apply, Fin.sum_univ_two]
        simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_zsmul, neg_one_zsmul]
        have hmap_comp {A B C : Opens M} (hCB : C ≤ B) (hBA : B ≤ A) (v : Fbundle.X.obj.obj (op A)) :
            Fbundle.X.obj.map (homOfLE hCB).op (Fbundle.X.obj.map (homOfLE hBA).op v) =
              Fbundle.X.obj.map (homOfLE (hCB.trans hBA)).op v := by
          rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]
          rfl
        have h0 :
            Fbundle.X.obj.map
                (homOfLE (TopCat.Presheaf.cechOpen_le_comp (X := TopCat.of M) UL σ (0 : Fin 2).succAbove)).op
                (t (σ ∘ (0 : Fin 2).succAbove)) =
              Fbundle.frameSection W s1W :=
          (hmap_comp
            (TopCat.Presheaf.cechOpen_le_comp (X := TopCat.of M) UL σ (0 : Fin 2).succAbove)
            (iInf_le (fun a : Fin 1 => UL ((σ ∘ (0 : Fin 2).succAbove) a)) 0) _).trans hres1
        have h1 :
            Fbundle.X.obj.map
                (homOfLE (TopCat.Presheaf.cechOpen_le_comp (X := TopCat.of M) UL σ (1 : Fin 2).succAbove)).op
                (t (σ ∘ (1 : Fin 2).succAbove)) =
              Fbundle.frameSection W s0W :=
          (hmap_comp
            (TopCat.Presheaf.cechOpen_le_comp (X := TopCat.of M) UL σ (1 : Fin 2).succAbove)
            (iInf_le (fun a : Fin 1 => UL ((σ ∘ (1 : Fin 2).succAbove) a)) 0) _).trans hres0
        rw [h0, h1, hsc]
        change Fbundle.frameSection W s1W + -(Fbundle.f.hom.app (op W) (cL σ) + Fbundle.frameSection W s1W) =
          Fbundle.f.hom.app (op W) (-(cL σ))
        rw [map_neg]
        abel
      · funext σ
        let fσ : op (UL (σ 0)) ⟶ op (TopCat.Presheaf.cechOpen (X := TopCat.of M) UL σ) :=
          (homOfLE (iInf_le (fun a : Fin 1 => UL (σ a)) 0)).op
        change Fbundle.g.hom.app (op (TopCat.Presheaf.cechOpen (X := TopCat.of M) UL σ))
            (Fbundle.X.obj.map fσ
              (Fbundle.frameSection (UL (σ 0)) (mkFrameL (σ 0) (UL (σ 0)) Set.Subset.rfl))) =
          S.X₃.obj.map (homOfLE (TopCat.Presheaf.cechOpen_le (X := TopCat.of M) UL (fun _ => le_top) σ)).op s
        have hgl := NatTrans.naturality_apply Fbundle.g.hom fσ
          (Fbundle.frameSection (UL (σ 0)) (mkFrameL (σ 0) (UL (σ 0)) Set.Subset.rfl))
        rw [hgl, Fbundle.degree_one]
        rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
        have hs_eq :
            S.X₃.obj.map (Limits.terminal.from (⊤ : Opens (TopCat.of M))).op
                (((constantSheafAdj J AddCommGrpCat Limits.terminalIsTerminal).unit.app
                  (AddCommGrpCat.of (ULift.{0} ℤ))) (ULift.up 1)) = s := by
          dsimp only [s]
          have h1 :
              (constantSheafAdj J AddCommGrpCat Limits.terminalIsTerminal).unit.app
                  (AddCommGrpCat.of (ULift.{0} ℤ)) =
                (toSheafify J ((Functor.const (Opens (TopCat.of M))ᵒᵖ).obj
                  (AddCommGrpCat.of (ULift.{0} ℤ)))).app (op (⊤_ (Opens (TopCat.of M)))) := by
            simp only [constantSheafAdj, Adjunction.comp_unit_app, constantPresheafAdj,
              sheafificationAdjunction_unit_app]
            rfl
          have h2 :
              (constantSheafAdj J AddCommGrpCat Limits.isTerminalTop).unit.app
                  (AddCommGrpCat.of (ULift.{0} ℤ)) =
                (toSheafify J ((Functor.const (Opens (TopCat.of M))ᵒᵖ).obj
                  (AddCommGrpCat.of (ULift.{0} ℤ)))).app (op (⊤ : Opens (TopCat.of M))) := by
            simp only [constantSheafAdj, Adjunction.comp_unit_app, constantPresheafAdj,
              sheafificationAdjunction_unit_app]
            rfl
          rw [h1, h2]
          have hnat := (toSheafify J ((Functor.const (Opens (TopCat.of M))ᵒᵖ).obj
            (AddCommGrpCat.of (ULift.{0} ℤ)))).naturality
            (Limits.terminal.from (⊤ : Opens (TopCat.of M))).op
          have happ := DFunLike.congr_fun (congr_arg ConcreteCategory.hom hnat) (ULift.up (1 : ℤ))
          rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at happ
          exact happ.symm
        conv_rhs => rw [← hs_eq, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
        exact congrArg (fun m =>
          (ConcreteCategory.hom (S.X₃.obj.map m))
            (((constantSheafAdj J AddCommGrpCat Limits.terminalIsTerminal).unit.app
              (AddCommGrpCat.of (ULift.{0} ℤ))) (ULift.up 1)))
          (Subsingleton.elim _ _)
    have hCech :
        TopCat.Sheaf.cechToH (X := TopCat.of M) (U := UL) hUtop O_M_star (-cL) hzL =
          TopCat.Sheaf.H.δSections hS s :=
      TopCat.Sheaf.cechToH_eq (X := TopCat.of M) (U := UL) hUtop hS hzL hLift
    have hExt : TopCat.Sheaf.H.δSections hS s = Fbundle.shortExact.extClass := by
      have haddC :
          CategoryTheory.Abelian.Ext.addEquiv₀
              (CategoryTheory.Abelian.Ext.mk₀ (𝟙 (TopCat.Sheaf.constZ (TopCat.of M)))) = 𝟙 _ := by
        change CategoryTheory.Abelian.Ext.homEquiv₀
          (CategoryTheory.Abelian.Ext.mk₀ (𝟙 (TopCat.Sheaf.constZ (TopCat.of M)))) = 𝟙 _
        unfold CategoryTheory.Abelian.Ext.homEquiv₀
        simp
      have h_eqC :
          TopCat.Sheaf.H.equiv₀ (TopCat.Sheaf.constZ (TopCat.of M))
              (CategoryTheory.Abelian.Ext.mk₀ (𝟙 (TopCat.Sheaf.constZ (TopCat.of M)))) = s := by
        unfold TopCat.Sheaf.H.equiv₀ CategoryTheory.Sheaf.H.equiv₀
        simp only [AddEquiv.trans_apply]
        rw [haddC]
        simp only [AddCommGrpCat.uliftZMultiplesAddEquiv]
        simp
        rfl
      have h_eq :
          TopCat.Sheaf.H.equiv₀ S.X₃ (CategoryTheory.Abelian.Ext.mk₀ (𝟙 S.X₃)) = s := h_eqC
      have h_symm :
          (TopCat.Sheaf.H.equiv₀ S.X₃).symm s = CategoryTheory.Abelian.Ext.mk₀ (𝟙 S.X₃) := by
        rw [← h_eq]
        exact AddEquiv.symm_apply_apply _ _
      have h1 : TopCat.Sheaf.H.δSections hS s =
          TopCat.Sheaf.H.δ hS 0 1 rfl ((TopCat.Sheaf.H.equiv₀ S.X₃).symm s) := rfl
      have h2 : TopCat.Sheaf.H.δ hS 0 1 rfl ((TopCat.Sheaf.H.equiv₀ S.X₃).symm s) =
          (CategoryTheory.Abelian.Ext.mk₀ (𝟙 S.X₃)).comp hS.extClass rfl := by
        rw [h_symm]
        rfl
      rw [h1, h2]
      simp
    have hclass : lineBundleClass d M L = Fbundle.shortExact.extClass :=
      lineBundleClass_eq_extClass d M L Fbundle
    exact hclass.trans (hExt.symm.trans hCech.symm)
  let cE_cont : TopCat.Presheaf.CechCochain (X := TopCat.of M) UE Fc.obj 1 :=
    TopCat.Presheaf.cechCochainMap (X := TopCat.of M) UE τsm.hom 1 cE
  let cL_cont : TopCat.Presheaf.CechCochain (X := TopCat.of M) UL Fc.obj 1 :=
    TopCat.Presheaf.cechCochainMap (X := TopCat.of M) UL τhol.hom 1 cL
  have hpair_mapE : ∀ a b : M,
      cechPair cE_cont a b = τsm.hom.app (op (UE a ⊓ UE b)) (cechPair cE a b) := by
    intro a b
    have hq : UE a ⊓ UE b ≤ TopCat.Presheaf.cechOpen (X := TopCat.of M) UE ![a, b] := by
      refine le_iInf fun k => ?_
      fin_cases k <;> simp
    let q := (homOfLE hq).op
    change Fc.obj.map q (τsm.hom.app _ (cE ![a, b])) =
      τsm.hom.app _ (Fsm.obj.map q (cE ![a, b]))
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply]
    exact congrArg (fun f => f (cE ![a, b])) (τsm.hom.naturality q).symm
  have hpair_mapL : ∀ a b : M,
      cechPair cL_cont a b = τhol.hom.app (op (UL a ⊓ UL b)) (cechPair cL a b) := by
    intro a b
    have hq : UL a ⊓ UL b ≤ TopCat.Presheaf.cechOpen (X := TopCat.of M) UL ![a, b] := by
      refine le_iInf fun k => ?_
      fin_cases k <;> simp
    let q := (homOfLE hq).op
    change Fc.obj.map q (τhol.hom.app _ (cL ![a, b])) =
      τhol.hom.app _ (Fhol.obj.map q (cL ![a, b]))
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply]
    exact congrArg (fun f => f (cL ![a, b])) (τhol.hom.naturality q).symm
  have hcE_cont_val : ∀ (i j : M) (x : ↥(UE i ⊓ UE j)),
      (((Additive.toMul (cechPair cE_cont i j) :
        Units (C^0⟮𝓘(ℝ, Fin r → ℝ), ↥(UE i ⊓ UE j); 𝓘(ℝ, ℂ), ℂ⟯)).val) x) =
        (eE i).coordChangeL ℂ (eE j) x.1 1 := by
    intro i j x
    rw [hpair_mapE i j]
    exact hcE_val i j x
  have hcL_cont_val : ∀ (i j : M) (x : ↥(UL i ⊓ UL j)),
      (((Additive.toMul (cechPair cL_cont i j) :
        Units (C^0⟮𝓘(ℝ, Fin r → ℝ), ↥(UL i ⊓ UL j); 𝓘(ℝ, ℂ), ℂ⟯)).val) x) =
        (eL i).coordChangeL ℂ (eL j) x.1 1 := by
    intro i j x
    rw [hpair_mapL i j]
    have hpair : cechPair cL i j = Additive.ofMul (gUnitL i j) :=
      cechPair_cechCochainOfPairs (Y := TopCat.of M) (U := UL) (P := O_M_star.obj)
        (fun a b => Additive.ofMul (gUnitL a b)) i j
    rw [hpair]
    exact hgUnit_applyL i j x
  have hcE_cont : ∀ a b k : M,
      Fc.obj.map (homOfLE (show UE a ⊓ UE b ⊓ UE k ≤ UE a ⊓ UE b from inf_le_left)).op
          (cechPair cE_cont a b) +
        Fc.obj.map (homOfLE (show UE a ⊓ UE b ⊓ UE k ≤ UE b ⊓ UE k from
          le_inf (inf_le_left.trans inf_le_right) inf_le_right)).op (cechPair cE_cont b k) =
        Fc.obj.map (homOfLE (show UE a ⊓ UE b ⊓ UE k ≤ UE a ⊓ UE k from
          le_inf (inf_le_left.trans inf_le_left) inf_le_right)).op (cechPair cE_cont a k) := by
    intro a b k
    rw [hpair_mapE a b, hpair_mapE b k, hpair_mapE a k]
    have hnat (V : Opens M) (h : UE a ⊓ UE b ⊓ UE k ≤ V) (u : Fsm.obj.obj (op V)) :
        Fc.obj.map (homOfLE h).op (τsm.hom.app (op V) u) =
          τsm.hom.app (op (UE a ⊓ UE b ⊓ UE k)) (Fsm.obj.map (homOfLE h).op u) := by
      rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply]
      exact congrArg (fun f => f u) (τsm.hom.naturality (homOfLE h).op).symm
    rw [hnat _ _ _, hnat _ _ _, hnat _ _ _, ← map_add, hcEraw a b k]
  have hcL_cont : ∀ a b k : M,
      Fc.obj.map (homOfLE (show UL a ⊓ UL b ⊓ UL k ≤ UL a ⊓ UL b from inf_le_left)).op
          (cechPair cL_cont a b) +
        Fc.obj.map (homOfLE (show UL a ⊓ UL b ⊓ UL k ≤ UL b ⊓ UL k from
          le_inf (inf_le_left.trans inf_le_right) inf_le_right)).op (cechPair cL_cont b k) =
        Fc.obj.map (homOfLE (show UL a ⊓ UL b ⊓ UL k ≤ UL a ⊓ UL k from
          le_inf (inf_le_left.trans inf_le_left) inf_le_right)).op (cechPair cL_cont a k) := by
    intro a b k
    rw [hpair_mapL a b, hpair_mapL b k, hpair_mapL a k]
    have hnat (V : Opens M) (h : UL a ⊓ UL b ⊓ UL k ≤ V) (u : Fhol.obj.obj (op V)) :
        Fc.obj.map (homOfLE h).op (τhol.hom.app (op V) u) =
          τhol.hom.app (op (UL a ⊓ UL b ⊓ UL k)) (Fhol.obj.map (homOfLE h).op u) := by
      rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply]
      exact congrArg (fun f => f u) (τhol.hom.naturality (homOfLE h).op).symm
    rw [hnat _ _ _, hnat _ _ _, hnat _ _ _, ← map_add, hcL a b k]
  have hzE_cont : TopCat.Presheaf.cechD (X := TopCat.of M) UE Fc.obj 1 (-cE_cont) = 0 :=
    cechD_neg_eq_zero_of_pairs (Y := TopCat.of M) UE Fc.obj cE_cont hcE_cont
  have hzL_cont : TopCat.Presheaf.cechD (X := TopCat.of M) UL Fc.obj 1 (-cL_cont) = 0 :=
    cechD_neg_eq_zero_of_pairs (Y := TopCat.of M) UL Fc.obj cL_cont hcL_cont
  have hclassE : smoothLineBundleTransitionClass 𝓘(ℝ, Fin r → ℝ) M ℂ E hline =
      TopCat.Sheaf.cechToH (X := TopCat.of M) (U := UE) hUEtop Fsm (-cE) hzE := by
    have he_smoothE : ∀ i : M, (eE i).toOpenPartialHomeomorph ∈
        (contMDiffFiberwiseLinear M ℂ 𝓘(ℝ, Fin r → ℝ) ∞).maximalAtlas
          (TotalSpace ℂ E) :=
      fun i => Bundle.Trivialization.mem_maximalAtlas_of_memTrivializationAtlas
        (𝓘(ℝ, Fin r → ℝ)) ∞ (eE i)
    exact hclasseq.symm.trans
      ((hTrans M M UE hUE eE he_smoothE (fun i => rfl) cE hcE_val hcEraw
        UE hUE eE he_smoothE (fun i => rfl) cE hcE_val hcEraw).2).symm
  have hclassE_cont : Sheaf.H.map τsm 1
        (smoothLineBundleTransitionClass 𝓘(ℝ, Fin r → ℝ) M ℂ E hline) =
      TopCat.Sheaf.cechToH (X := TopCat.of M) (U := UE) hUEtop Fc (-cE_cont) hzE_cont := by
    refine (congrArg (Sheaf.H.map τsm 1) hclassE).trans ?_
    exact (TopCat.Sheaf.cechToH_map (X := TopCat.of M) hUEtop τsm hzE).symm.trans
      (TopCat.Sheaf.cechToH_congr (X := TopCat.of M) hUEtop Fc (map_neg _ _) _ _)
  have hclassL_cont : Sheaf.H.map τhol 1 (lineBundleClass d M L) =
      TopCat.Sheaf.cechToH (X := TopCat.of M) (U := UL) hUtop Fc (-cL_cont) hzL_cont := by
    refine (congrArg (Sheaf.H.map τhol 1) hL_hol).trans ?_
    exact (TopCat.Sheaf.cechToH_map (X := TopCat.of M) hUtop τhol hzL).symm.trans
      (TopCat.Sheaf.cechToH_congr (X := TopCat.of M) hUtop Fc (map_neg _ _) _ _)
  let W : M → Opens M := fun i => UE i ⊓ UL i
  have hW : ∀ x : M, ∃ i, x ∈ W i := fun x =>
    ⟨x, ⟨FiberBundle.mem_baseSet_trivializationAt ℂ E x,
      FiberBundle.mem_baseSet_trivializationAt ℂ L x⟩⟩
  let sUnit : ∀ v : M, Fc.obj.obj (op (W v)) := fun v =>
    Additive.ofMul
      { val := (⟨fun x => (a v x.1)⁻¹, contMDiff_zero_iff.mpr
          (continuousOn_iff_continuous_restrict.mp
            ((ha v).inv₀ (fun x hx => hne v x hx)))⟩ :
          C^0⟮𝓘(ℝ, Fin r → ℝ), W v; 𝓘(ℝ, ℂ), ℂ⟯)
        inv := (⟨fun x => a v x.1, contMDiff_zero_iff.mpr
          (continuousOn_iff_continuous_restrict.mp (ha v))⟩ :
          C^0⟮𝓘(ℝ, Fin r → ℝ), W v; 𝓘(ℝ, ℂ), ℂ⟯)
        val_inv := ContMDiffMap.ext fun x =>
          inv_mul_cancel₀ (hne v x.1 ⟨x.2.1, x.2.2⟩)
        inv_val := ContMDiffMap.ext fun x =>
          mul_inv_cancel₀ (hne v x.1 ⟨x.2.1, x.2.2⟩) }
  have hgauge : TopCat.Sheaf.cechToH (X := TopCat.of M) (U := UE) hUEtop Fc (-cE_cont)
        hzE_cont =
      TopCat.Sheaf.cechToH (X := TopCat.of M) (U := UL) hUtop Fc (-cL_cont) hzL_cont :=
    cechToH_eq_of_gauge_refine UE hUE UL hUL Fc cE_cont cL_cont hzE_cont hzL_cont W hW id id
      (fun v => inf_le_left) (fun v => inf_le_right)
      (fun v w => Fc.obj.map (homOfLE (le_inf (inf_le_left.trans inf_le_left)
        (inf_le_right.trans inf_le_left))).op (cechPair cE_cont v w))
      (fun v w => Fc.obj.map (homOfLE (le_inf (inf_le_left.trans inf_le_right)
        (inf_le_right.trans inf_le_right))).op (cechPair cL_cont v w))
      (fun v w => rfl) (fun v w => rfl) sUnit (by
        intro v w
        apply Additive.toMul.injective
        apply Units.ext
        apply ContMDiffMap.ext
        intro x
        have hx1 : x.1 ∈ (trivializationAt ℂ E v).baseSet ∩
            (trivializationAt ℂ L v).baseSet := ⟨x.2.1.1, x.2.1.2⟩
        have hx2 : x.1 ∈ (trivializationAt ℂ E w).baseSet ∩
            (trivializationAt ℂ L w).baseSet := ⟨x.2.2.1, x.2.2.2⟩
        refine Eq.trans (b := (a v x.1)⁻¹ * ((trivializationAt ℂ E v).coordChangeL ℂ
            (trivializationAt ℂ E w) x.1 1) * (a w x.1)) rfl ?_
        rw [mul_assoc, hchange v w x.1 hx1 hx2, inv_mul_cancel_left₀ (hne v x.1 hx1)]
        exact (hcL_cont_val v w ⟨x.1, ⟨x.2.1.2, x.2.2.2⟩⟩).symm)
  calc Sheaf.H.δ hSE_sm 1 2 rfl
        (smoothLineBundleTransitionClass 𝓘(ℝ, Fin r → ℝ) M ℂ E hline)
      = Sheaf.H.δ hSE_c 1 2 rfl (Sheaf.H.map τsm 1
          (smoothLineBundleTransitionClass 𝓘(ℝ, Fin r → ℝ) M ℂ E hline)) :=
        (smooth_boundary_to_continuous r M hzero_sm hSE_sm hzero_c hSE_c _).symm
    _ = Sheaf.H.δ hSE_c 1 2 rfl
          (TopCat.Sheaf.cechToH (X := TopCat.of M) (U := UE) hUEtop Fc (-cE_cont) hzE_cont) :=
        congrArg (Sheaf.H.δ hSE_c 1 2 rfl) hclassE_cont
    _ = Sheaf.H.δ hSE_c 1 2 rfl
          (TopCat.Sheaf.cechToH (X := TopCat.of M) (U := UL) hUtop Fc (-cL_cont) hzL_cont) :=
        congrArg (Sheaf.H.δ hSE_c 1 2 rfl) hgauge
    _ = Sheaf.H.δ hSE_c 1 2 rfl (Sheaf.H.map τhol 1 (lineBundleClass d M L)) :=
        congrArg (Sheaf.H.δ hSE_c 1 2 rfl) hclassL_cont.symm
    _ = Sheaf.H.map ((constantSheaf (Opens.grothendieckTopology (TopCat.of M))
          AddCommGrpCat).map
          (AddCommGrpCat.ofHom (AddEquiv.ulift (α := ℤ)).toAddMonoidHom)) 2
          (Sheaf.H.δ (exponentialSequence_shortExact d M) 1 2 rfl (lineBundleClass d M L)) :=
        holomorphic_boundary_to_continuous r d M hzero_c hSE_c _


end HodgeAtoms
