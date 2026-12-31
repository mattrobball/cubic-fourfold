module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.blowup_fixed_divisor_shifted_pole_module.contact_fibre
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Basic
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Relative.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.LineBundle.LocalBasis
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.AlgebraicGeometry.Morphisms.Flat.NonZeroDivisors
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.RingTheory.Localization.AtPrime.Basic

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open TopologicalSpace TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- If `t₀` is a nonzerodivisor in `B` generating a maximal ideal `m = (t₀)`, then divisibility
by `t₀ ^ j` in `B` is equivalent to divisibility by `t₀ ^ j` in the localization `B_m`. -/
theorem dvd_pow_of_localization_atPrime_span_singleton {B : Type*} [CommRing B]
    {t₀ : B} (ht : IsSMulRegular B t₀) (hmax : (Ideal.span {t₀} : Ideal B).IsMaximal)
    (j : ℕ) (b : B) :
    t₀ ^ j ∣ b ↔
      (algebraMap B (Localization.AtPrime (Ideal.span {t₀})) t₀) ^ j ∣
        algebraMap B (Localization.AtPrime (Ideal.span {t₀})) b := by
  let m : Ideal B := Ideal.span {t₀}
  have : m.IsPrime := hmax.isPrime
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨algebraMap B (Localization.AtPrime m) c, by rw [map_mul, map_pow]⟩
  · intro hdvd
    have ht_loc : IsSMulRegular (Localization.AtPrime m)
        (algebraMap B (Localization.AtPrime m) t₀) := by
      intro x y hxy
      induction x using Localization.induction_on with
      | H x =>
        induction y using Localization.induction_on with
        | H y =>
          rcases x with ⟨a₁, s₁⟩
          rcases y with ⟨a₂, s₂⟩
          change (algebraMap B (Localization.AtPrime m) t₀) * Localization.mk a₁ s₁ =
            (algebraMap B (Localization.AtPrime m) t₀) * Localization.mk a₂ s₂ at hxy
          rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul, Localization.mk_mul,
            one_mul, one_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hxy
          obtain ⟨u, hu⟩ := hxy
          rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
          refine ⟨u, ?_⟩
          apply ht
          change t₀ * ((u : B) * ((s₂ : B) * a₁)) = t₀ * ((u : B) * ((s₁ : B) * a₂))
          have hu' : (u : B) * ((s₂ : B) * (t₀ * a₁)) = (u : B) * ((s₁ : B) * (t₀ * a₂)) := hu
          calc
            t₀ * ((u : B) * ((s₂ : B) * a₁)) = (u : B) * ((s₂ : B) * (t₀ * a₁)) := by ring
            _ = (u : B) * ((s₁ : B) * (t₀ * a₂)) := hu'
            _ = t₀ * ((u : B) * ((s₁ : B) * a₂)) := by ring
    induction j generalizing b with
    | zero => simp
    | succ j ih =>
      have h1 : algebraMap B (Localization.AtPrime m) t₀ ∣
          algebraMap B (Localization.AtPrime m) b := by
        obtain ⟨q, hq⟩ := hdvd
        exact ⟨algebraMap B (Localization.AtPrime m) t₀ ^ j * q, by rw [hq, pow_succ', mul_assoc]⟩
      obtain ⟨q, hq⟩ := h1
      induction q using Localization.induction_on with
      | H q =>
        rcases q with ⟨c, s⟩
        rw [← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap,
          Localization.mk_mul, one_mul, Localization.mk_eq_mk_iff,
          Localization.r_iff_exists] at hq
        obtain ⟨u, hu⟩ := hq
        have hu' : (u : B) * ((s : B) * b) = (u : B) * (1 * (t₀ * c)) := hu
        have hus_not : ((u * s : m.primeCompl) : B) ∉ m := (u * s).property
        have htop : m ⊔ Ideal.span {((u * s : m.primeCompl) : B)} = ⊤ := by
          by_contra hne
          have hmeq : m = m ⊔ Ideal.span {((u * s : m.primeCompl) : B)} :=
            hmax.eq_of_le hne le_sup_left
          have hmem : ((u * s : m.primeCompl) : B) ∈ m ⊔ Ideal.span {((u * s : m.primeCompl) : B)} :=
            Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
          rw [← hmeq] at hmem
          exact hus_not hmem
        have h1mem : (1 : B) ∈ m ⊔ Ideal.span {((u * s : m.primeCompl) : B)} := by
          rw [htop]; exact Submodule.mem_top
        obtain ⟨x₀, hx₀, y₀, hy₀, hxy⟩ := Submodule.mem_sup.mp h1mem
        obtain ⟨x, rfl⟩ := Ideal.mem_span_singleton'.mp hx₀
        obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.mp hy₀
        have hb_eq : b = t₀ * (x * b + y * ((u : B) * c)) := by
          have h1b : (x * t₀ + y * ((u : B) * (s : B))) * b = b := by
            change (x * t₀ + y * ((u * s : m.primeCompl) : B)) * b = b
            rw [hxy, one_mul]
          calc
            b = (x * t₀ + y * ((u : B) * (s : B))) * b := h1b.symm
            _ = x * t₀ * b + y * ((u : B) * ((s : B) * b)) := by ring
            _ = x * t₀ * b + y * ((u : B) * (1 * (t₀ * c))) := by rw [hu']
            _ = t₀ * (x * b + y * ((u : B) * c)) := by ring
        set b' : B := x * b + y * ((u : B) * c)
        have hdvd' : (algebraMap B (Localization.AtPrime m) t₀) ^ j ∣
            algebraMap B (Localization.AtPrime m) b' := by
          obtain ⟨w, hw⟩ := hdvd
          refine ⟨w, ?_⟩
          apply ht_loc
          change algebraMap B (Localization.AtPrime m) t₀ *
              algebraMap B (Localization.AtPrime m) b' =
            algebraMap B (Localization.AtPrime m) t₀ *
              (algebraMap B (Localization.AtPrime m) t₀ ^ j * w)
          rw [← map_mul, ← hb_eq, hw, pow_succ', mul_assoc]
        obtain ⟨d, hd⟩ := ih b' hdvd'
        exact ⟨d, by rw [hb_eq, hd, pow_succ', mul_assoc]⟩

/-- Around any base point `t : T` of a pointed prestable family `P` mapped to `W` with an
effective Cartier divisor `D` on `W`, there exist compatible affine opens `(U_T, U, V)` with
`t ∈ U_T`, `U ≤ π⁻¹ U_T`, `σ⁻¹ U = U_T`, `U ≤ f⁻¹ V`, a regular local parameter `τ` for `σ.ker`
on `U`, and a regular local equation `d` for `D` on `V`. -/
theorem exists_pointed_divisor_affine_chart {T W : Scheme.{u}} {m : ℕ}
    (P : PointedPrestableFamily T m) (idx : Fin m) (f : P.total ⟶ W)
    (D : W.IdealSheafData) (hD : D.IsEffectiveCartier) (t : T) :
    ∃ (U_T : T.affineOpens) (U : P.total.affineOpens) (V : W.affineOpens)
      (_ : t ∈ U_T.val) (_ : U.val ≤ P.toBase ⁻¹ᵁ U_T.val)
      (_ : (P.marking idx) ⁻¹ᵁ U.val = U_T.val) (_ : U.val ≤ f ⁻¹ᵁ V.val)
      (τ : Γ(P.total, U)) (d : Γ(W, V)),
      IsSMulRegular Γ(P.total, U) τ ∧
      (P.marking idx).ker.ideal U = Ideal.span {τ} ∧
      IsSMulRegular Γ(W, V) d ∧
      D.ideal V = Ideal.span {d} := by
  let σ := P.marking idx
  let π := P.toBase
  obtain ⟨V, hfV, d, hd_reg, hd_gen⟩ := (D.isEffectiveCartier_iff).mp hD (f (σ t))
  obtain ⟨_, ⟨U₀, hU₀, rfl⟩, htU₀, -⟩ :=
    T.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ t) isOpen_univ
  obtain ⟨U_c, hσUc, τ_c, hτc_reg, hτc_gen⟩ :=
    (σ.ker.isEffectiveCartier_iff).mp (P.isRelativeEffectiveCartier_ker_marking idx).isEffectiveCartier (σ t)
  have hmem_inter : σ t ∈ (U_c.val ⊓ (π ⁻¹ᵁ U₀ ⊓ f ⁻¹ᵁ V.val) : P.total.Opens) := by
    refine ⟨hσUc, ?_, hfV⟩
    show π (σ t) ∈ U₀
    have hcomp : π (σ t) = t := by
      rw [← Scheme.Hom.comp_apply, P.marking_comp_toBase idx]
      rfl
    rw [hcomp]
    exact htU₀
  obtain ⟨_, ⟨U₁, hU₁, rfl⟩, hσU₁, hU₁le⟩ :=
    P.total.isBasis_affineOpens.exists_subset_of_mem_open hmem_inter
      (U_c.val ⊓ (π ⁻¹ᵁ U₀ ⊓ f ⁻¹ᵁ V.val)).isOpen
  replace hU₁le : U₁ ≤ U_c.val ⊓ (π ⁻¹ᵁ U₀ ⊓ f ⁻¹ᵁ V.val) := hU₁le
  have hU₁c : U₁ ≤ U_c.val := hU₁le.trans inf_le_left
  have hU₁π : U₁ ≤ π ⁻¹ᵁ U₀ := (hU₁le.trans inf_le_right).trans inf_le_left
  have hU₁V : U₁ ≤ f ⁻¹ᵁ V.val := (hU₁le.trans inf_le_right).trans inf_le_right
  let τ₁ : Γ(P.total, U₁) := P.total.presheaf.map (homOfLE hU₁c).op τ_c
  have hτ₁_reg : IsSMulRegular Γ(P.total, U₁) τ₁ := U_c.property.isSMulRegular_map hU₁c hτc_reg
  have hτ₁_gen : σ.ker.ideal ⟨U₁, hU₁⟩ = Ideal.span {τ₁} := by
    rw [← σ.ker.map_ideal (U := ⟨U₁, hU₁⟩) (V := U_c) hU₁c, hτc_gen, Ideal.map_span,
      Set.image_singleton]
    rfl
  -- Shrink `U₀` to a basic open `U_T = T.basicOpen g` inside `U₀ ⊓ σ⁻¹ U₁`.
  have ht_inter : t ∈ (U₀ ⊓ σ ⁻¹ᵁ U₁ : T.Opens) := ⟨htU₀, hσU₁⟩
  obtain ⟨_, ⟨U₂, hU₂, rfl⟩, htU₂, hU₂le⟩ :=
    T.isBasis_affineOpens.exists_subset_of_mem_open ht_inter (U₀ ⊓ σ ⁻¹ᵁ U₁).isOpen
  replace hU₂le : U₂ ≤ U₀ ⊓ σ ⁻¹ᵁ U₁ := hU₂le
  obtain ⟨g, g₂, hbg_eq, htg⟩ :=
    exists_basicOpen_le_affine_inter hU₀ hU₂ t ⟨htU₀, htU₂⟩
  have hg_le : T.basicOpen g ≤ U₀ ⊓ σ ⁻¹ᵁ U₁ := by
    rw [hbg_eq]
    exact (T.basicOpen_le g₂).trans hU₂le
  let U_T : T.affineOpens := ⟨T.basicOpen g, hU₀.basicOpen g⟩
  have hUT_σ : U_T.val ≤ σ ⁻¹ᵁ U₁ := hg_le.trans inf_le_right
  let gU₁ : Γ(P.total, U₁) := π.appLE U₀ U₁ hU₁π g
  let U : P.total.affineOpens := ⟨P.total.basicOpen gU₁, hU₁.basicOpen gU₁⟩
  have hU_eq : U.val = π ⁻¹ᵁ U_T.val ⊓ U₁ := by
    change P.total.basicOpen (π.appLE U₀ U₁ hU₁π g) = π ⁻¹ᵁ T.basicOpen g ⊓ U₁
    rw [Scheme.Hom.preimage_basicOpen]
    ext x
    simp only [Scheme.Hom.appLE, CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply,
      Scheme.basicOpen_res, Opens.coe_inf, Set.mem_inter_iff]
    exact and_comm
  have hUU₁ : U.val ≤ U₁ := P.total.basicOpen_le gU₁
  have hUπ : U.val ≤ π ⁻¹ᵁ U_T.val := by
    rw [hU_eq]
    exact inf_le_left
  have hUV : U.val ≤ f ⁻¹ᵁ V.val := hUU₁.trans hU₁V
  have hUσ : σ ⁻¹ᵁ U.val = U_T.val := by
    rw [hU_eq]
    ext x
    have hcomp : π (σ x) = x := by
      rw [← Scheme.Hom.comp_apply, P.marking_comp_toBase idx]
      rfl
    constructor
    · intro hx
      have h1 : π (σ x) ∈ U_T.val := hx.1
      rwa [hcomp] at h1
    · intro hx
      exact ⟨show π (σ x) ∈ U_T.val by rw [hcomp]; exact hx, hUT_σ hx⟩
  let τ : Γ(P.total, U) := P.total.presheaf.map (homOfLE hUU₁).op τ₁
  have hτ_reg : IsSMulRegular Γ(P.total, U) τ := hU₁.isSMulRegular_map hUU₁ hτ₁_reg
  have hτ_gen : σ.ker.ideal U = Ideal.span {τ} := by
    rw [← σ.ker.map_ideal (U := U) (V := ⟨U₁, hU₁⟩) hUU₁, hτ₁_gen, Ideal.map_span,
      Set.image_singleton]
    rfl
  exact ⟨U_T, U, V, htg, hUπ, hUσ, hUV, τ, d, hτ_reg, hτ_gen, hd_reg, hd_gen⟩

/-- Intrinsic contact order at least `j` along an effective Cartier divisor `D` at the `idx`-th
marking of a pointed prestable family `P` over a point `t : T`: on the fibre curve over
`Spec κ(t)`, the pullback of `D` is contained in the `j`-th power of the marking ideal on an open
neighbourhood of the marked point. -/
def HasContactOrderGe {T W : Scheme.{u}} {m : ℕ} (P : PointedPrestableFamily T m)
    (idx : Fin m) (f : P.total ⟶ W) (D : W.IdealSheafData) (j : ℕ) (t : T) : Prop :=
  let g := T.fromSpecResidueField t
  let Pt := P.pullback g
  let ft := Limits.pullback.fst P.toBase g ≫ f
  ∃ Ω : Pt.total.Opens, Set.range (Pt.marking idx) ⊆ (Ω : Set Pt.total) ∧
    ∀ W' : Pt.total.affineOpens, W'.val ≤ Ω →
      (D.comap ft).ideal W' ≤ ((Pt.marking idx).ker ^ j).ideal W'

private lemma isPullback_marking_pullback {T T' : Scheme.{u}} {m : ℕ}
    (P : PointedPrestableFamily T m) (idx : Fin m) (g : T' ⟶ T) :
    IsPullback ((P.pullback g).marking idx) g (Limits.pullback.fst P.toBase g) (P.marking idx) := by
  dsimp only [PointedPrestableFamily.pullback]
  refine ⟨⟨P.pullback_marking_fst g idx⟩, ⟨PullbackCone.IsLimit.mk _ ?_ ?_ ?_ ?_⟩⟩
  · intro s
    exact s.fst ≫ Limits.pullback.snd P.toBase g
  · intro s
    apply Limits.pullback.hom_ext
    · rw [Category.assoc, Limits.pullback.lift_fst]
      calc
        (s.fst ≫ Limits.pullback.snd P.toBase g) ≫ g ≫ P.marking idx
            = s.fst ≫ (Limits.pullback.snd P.toBase g ≫ g) ≫ P.marking idx := by
              simp only [Category.assoc]
        _ = s.fst ≫ (Limits.pullback.fst P.toBase g ≫ P.toBase) ≫ P.marking idx := by
              rw [Limits.pullback.condition]
        _ = (s.fst ≫ Limits.pullback.fst P.toBase g) ≫ P.toBase ≫ P.marking idx := by
              simp only [Category.assoc]
        _ = (s.snd ≫ P.marking idx) ≫ P.toBase ≫ P.marking idx := by
              rw [s.condition]
        _ = s.snd ≫ (P.marking idx ≫ P.toBase) ≫ P.marking idx := by
              simp only [Category.assoc]
        _ = s.snd ≫ P.marking idx := by
              rw [P.marking_comp_toBase, Category.id_comp]
        _ = s.fst ≫ Limits.pullback.fst P.toBase g := s.condition.symm
    · rw [Category.assoc, Limits.pullback.lift_snd, Category.comp_id]
  · intro s
    rw [Category.assoc, ← Limits.pullback.condition, ← Category.assoc, s.condition,
      Category.assoc, P.marking_comp_toBase, Category.comp_id]
  · intro s u hu _
    rw [← hu, Category.assoc, Limits.pullback.lift_snd, Category.comp_id]

private lemma isAffineOpen_preimage_fst_of_chart {T : Scheme.{u}} {m : ℕ}
    (P : PointedPrestableFamily T m) (U_T : T.affineOpens) (U : P.total.affineOpens)
    (hUπ : U.val ≤ P.toBase ⁻¹ᵁ U_T.val) {t : T} (ht : t ∈ U_T.val) :
    IsAffineOpen (Limits.pullback.fst P.toBase (T.fromSpecResidueField t) ⁻¹ᵁ U.val) := by
  let g := T.fromSpecResidueField t
  let fst := Limits.pullback.fst P.toBase g
  let snd := Limits.pullback.snd P.toBase g
  let U_t : (Limits.pullback P.toBase g).Opens := fst ⁻¹ᵁ U.val
  have hg_range : Set.range g ⊆ Set.range U_T.val.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    simpa [g, Scheme.fromSpecResidueField_apply] using ht
  let g' : Spec (T.residueField t) ⟶ U_T.val.toScheme :=
    IsOpenImmersion.lift U_T.val.ι g hg_range
  have hg'_fac : g' ≫ U_T.val.ι = g := IsOpenImmersion.lift_fac U_T.val.ι g hg_range
  let pU : U.val.toScheme ⟶ U_T.val.toScheme := P.toBase.resLE U_T.val U.val hUπ
  have hpU_fac : pU ≫ U_T.val.ι = U.val.ι ≫ P.toBase := Scheme.Hom.resLE_comp_ι P.toBase hUπ
  let a : U_t.toScheme ⟶ U.val.toScheme := fst.resLE U.val U_t le_rfl
  have ha_fac : a ≫ U.val.ι = U_t.ι ≫ fst := Scheme.Hom.resLE_comp_ι fst le_rfl
  let b : U_t.toScheme ⟶ Spec (T.residueField t) := U_t.ι ≫ snd
  have hcomm : a ≫ pU = b ≫ g' := by
    rw [← cancel_mono U_T.val.ι, Category.assoc, hpU_fac, ← Category.assoc, ha_fac,
      Category.assoc, Limits.pullback.condition, Category.assoc, hg'_fac, ← Category.assoc]
  have hsq : IsPullback a b pU g' := by
    refine ⟨⟨hcomm⟩, ⟨PullbackCone.IsLimit.mk _ ?_ ?_ ?_ ?_⟩⟩
    · intro s
      have hs_comm : (s.fst ≫ U.val.ι) ≫ P.toBase = s.snd ≫ g := by
        rw [Category.assoc, ← hpU_fac, ← Category.assoc, s.condition, Category.assoc, hg'_fac]
      let w : s.pt ⟶ Limits.pullback P.toBase g := Limits.pullback.lift (s.fst ≫ U.val.ι) s.snd hs_comm
      have hw_range : Set.range w ⊆ Set.range U_t.ι := by
        rw [Scheme.Opens.range_ι]
        rintro _ ⟨z, rfl⟩
        change fst (w z) ∈ U.val
        have : fst (w z) = U.val.ι (s.fst z) := by
          rw [← Scheme.Hom.comp_apply, Limits.pullback.lift_fst, Scheme.Hom.comp_apply]
        rw [this]
        exact (s.fst z).2
      exact IsOpenImmersion.lift U_t.ι w hw_range
    · intro s
      rw [← cancel_mono U.val.ι, Category.assoc, ha_fac, ← Category.assoc,
        IsOpenImmersion.lift_fac, Limits.pullback.lift_fst]
    · intro s
      dsimp only [b]
      rw [← Category.assoc, IsOpenImmersion.lift_fac, Limits.pullback.lift_snd]
    · intro s u hu1 hu2
      rw [← cancel_mono U_t.ι, IsOpenImmersion.lift_fac]
      apply Limits.pullback.hom_ext
      · rw [Limits.pullback.lift_fst, Category.assoc, ← ha_fac, ← Category.assoc, hu1]
      · rw [Limits.pullback.lift_snd]
        exact hu2
  have : IsAffine U.val.toScheme := U.property
  have : IsAffine U_T.val.toScheme := U_T.property
  have : IsAffine (Limits.pullback pU g') := inferInstance
  exact IsAffine.of_isIso hsq.isoPullback.hom

private lemma isSMulRegular_of_effectiveCartier_span {X : Scheme.{u}}
    (I : X.IdealSheafData) (hI : I.IsEffectiveCartier) (U : X.affineOpens)
    (a : Γ(X, U)) (hIa : I.ideal U = Ideal.span {a}) :
    IsSMulRegular Γ(X, U) a := by
  intro x y hxy
  apply X.IsSheaf.section_ext
  intro z hz
  obtain ⟨V₀, hzV₀, b, hb_reg, hIb⟩ := (I.isEffectiveCartier_iff).mp hI z
  obtain ⟨_, ⟨V, hV, rfl⟩, hzV, hVle⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open
      (show z ∈ U.val ⊓ V₀.val from ⟨hz, hzV₀⟩) (U.val ⊓ V₀.val).isOpen
  replace hVle : V ≤ U.val ⊓ V₀.val := hVle
  have hVU : V ≤ U.val := hVle.trans inf_le_left
  have hVV₀ : V ≤ V₀.val := hVle.trans inf_le_right
  refine ⟨V, hVU, hzV, ?_⟩
  have hIaV : I.ideal ⟨V, hV⟩ = Ideal.span {X.presheaf.map (homOfLE hVU).op a} := by
    rw [← I.map_ideal (U := ⟨V, hV⟩) (V := U) hVU, hIa, Ideal.map_span, Set.image_singleton]
    rfl
  have hIbV : I.ideal ⟨V, hV⟩ = Ideal.span {X.presheaf.map (homOfLE hVV₀).op b} := by
    rw [← I.map_ideal (U := ⟨V, hV⟩) (V := V₀) hVV₀, hIb, Ideal.map_span, Set.image_singleton]
    rfl
  have haV : IsSMulRegular Γ(X, V) (X.presheaf.map (homOfLE hVU).op a) := by
    have hbV := V₀.property.isSMulRegular_map hVV₀ hb_reg
    rw [hIaV] at hIbV
    obtain ⟨u, hu⟩ : X.presheaf.map (homOfLE hVU).op a ∣ X.presheaf.map (homOfLE hVV₀).op b :=
      Ideal.mem_span_singleton.mp (hIbV.symm ▸ Ideal.mem_span_singleton_self _)
    intro r₁ r₂ hr
    apply hbV
    change X.presheaf.map (homOfLE hVV₀).op b * r₁ = X.presheaf.map (homOfLE hVV₀).op b * r₂
    rw [hu, mul_comm _ u, mul_assoc, mul_assoc]
    exact congrArg (u * ·) hr
  apply haV
  have hmap := congrArg (X.presheaf.map (homOfLE hVU).op) hxy
  simpa only [smul_eq_mul, map_mul] using hmap

private lemma chart_fibre_data {T W : Scheme.{u}} {m : ℕ}
    (P : PointedPrestableFamily T m) (idx : Fin m) (f : P.total ⟶ W)
    (D : W.IdealSheafData)
    (U_T : T.affineOpens) (U : P.total.affineOpens) (V : W.affineOpens)
    (hUπ : U.val ≤ P.toBase ⁻¹ᵁ U_T.val)
    (hUσ : (P.marking idx) ⁻¹ᵁ U.val = U_T.val)
    (hUV : U.val ≤ f ⁻¹ᵁ V.val)
    (τ : Γ(P.total, U)) (hτ_gen : (P.marking idx).ker.ideal U = Ideal.span {τ})
    (d : Γ(W, V)) (hd_gen : D.ideal V = Ideal.span {d})
    {t : T} (ht : t ∈ U_T.val) :
    let g := T.fromSpecResidueField t
    let Pt := P.pullback g
    let fst : Pt.total ⟶ P.total := Limits.pullback.fst P.toBase g
    let U_t : Pt.total.affineOpens := ⟨fst ⁻¹ᵁ U.val, isAffineOpen_preimage_fst_of_chart P U_T U hUπ ht⟩
    let φ : Γ(P.total, U) →+* Γ(Pt.total, U_t) := (fst.appLE U.val U_t.val le_rfl).hom
    let a : Γ(P.total, U) := f.appLE V.val U.val hUV d
    let p : Ideal Γ(T, U_T) := (U_T.property.primeIdealOf ⟨t, ht⟩).asIdeal
    IsSMulRegular Γ(Pt.total, U_t) (φ τ) ∧
    (∀ r : Γ(T, U_T), r ∈ p → φ (P.toBase.appLE U_T.val U.val hUπ r) = 0) ∧
    (∀ r : Γ(T, U_T), φ τ ∣ φ (P.toBase.appLE U_T.val U.val hUπ r) → r ∈ p) ∧
    ∀ j : ℕ, (HasContactOrderGe P idx f D j t ↔ (φ τ) ^ j ∣ φ a) := by
  intro g Pt fst U_t φ a p
  let snd : Pt.total ⟶ Spec (T.residueField t) := Limits.pullback.snd P.toBase g
  let ft : Pt.total ⟶ W := fst ≫ f
  have hker_eq : (Pt.marking idx).ker = (P.marking idx).ker.comap fst :=
    Scheme.IdealSheafData.ker_eq_comap_of_isPullback (P.marking idx)
      (isPullback_marking_pullback P idx g)
  have hτ_Ut : (Pt.marking idx).ker.ideal U_t = Ideal.span {φ τ} := by
    rw [hker_eq, Scheme.IdealSheafData.ideal_comap_of_le _ fst U U_t le_rfl,
      hτ_gen, Ideal.map_span, Set.image_singleton]
  have hφτ_reg : IsSMulRegular Γ(Pt.total, U_t) (φ τ) :=
    isSMulRegular_of_effectiveCartier_span (Pt.marking idx).ker
      (Pt.isRelativeEffectiveCartier_ker_marking idx).isEffectiveCartier U_t (φ τ) hτ_Ut
  have hg_range : Set.range g ⊆ (U_T.val : Set T) := by
    rintro _ ⟨z, rfl⟩
    simpa [g, Scheme.fromSpecResidueField_apply] using ht
  have hg_pre : g ⁻¹ᵁ U_T.val = ⊤ := by
    ext z
    simp only [Opens.coe_top, Set.mem_univ, iff_true]
    exact hg_range ⟨z, rfl⟩
  have hσt_pre : (Pt.marking idx) ⁻¹ᵁ U_t.val = ⊤ := by
    ext z
    simp only [Opens.coe_top, Set.mem_univ, iff_true]
    show fst (Pt.marking idx z) ∈ U.val
    have hc : fst (Pt.marking idx z) = (P.marking idx) (g z) := by
      rw [← Scheme.Hom.comp_apply, P.pullback_marking_fst, Scheme.Hom.comp_apply]
    rw [hc]
    have hgz : g z ∈ U_T.val := hg_range ⟨z, rfl⟩
    rw [← hUσ] at hgz
    exact hgz
  have hker_g : RingHom.ker (g.appLE U_T.val ⊤ hg_pre.ge).hom = p := by
    let z₀ : Spec (T.residueField t) := ⟨⊥, inferInstance⟩
    have htop_aff : IsAffineOpen (⊤ : (Spec (T.residueField t)).Opens) := isAffineOpen_top _
    have hcomap := IsAffineOpen.comap_primeIdealOf_appLE (f := g) U_T.val U_T.property
      ⊤ htop_aff hg_pre.ge (x := z₀) trivial
    have hgz₀ : g z₀ = t := Scheme.fromSpecResidueField_apply t z₀
    have hpt_eq : U_T.property.primeIdealOf ⟨g z₀, hg_pre.ge trivial⟩ =
        U_T.property.primeIdealOf ⟨t, ht⟩ := by
      congr 1
      exact Subtype.ext hgz₀
    have hbot : (htop_aff.primeIdealOf ⟨z₀, trivial⟩).asIdeal = ⊥ := by
      refine eq_bot_iff.mpr fun x hx => ?_
      by_contra hx0
      have hinj : Function.Injective (Scheme.ΓSpecIso (T.residueField t)).hom.hom :=
        (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (T.residueField t)).hom).1
      have hne : (Scheme.ΓSpecIso (T.residueField t)).hom x ≠ 0 := by
        intro h0
        exact hx0 ((map_eq_zero_iff _ hinj).mp h0)
      have huK : IsUnit ((Scheme.ΓSpecIso (T.residueField t)).hom x) := isUnit_iff_ne_zero.mpr hne
      have hu : IsUnit x := by
        have := huK.map (Scheme.ΓSpecIso (T.residueField t)).inv.hom
        simpa using this
      exact (htop_aff.primeIdealOf ⟨z₀, trivial⟩).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hx hu)
    have hker_eq_comap : RingHom.ker (g.appLE U_T.val ⊤ hg_pre.ge).hom =
        Ideal.comap (g.appLE U_T.val ⊤ hg_pre.ge).hom ⊥ := rfl
    rw [hker_eq_comap, ← hbot]
    exact congrArg PrimeSpectrum.asIdeal (hcomap.trans hpt_eq)
  have hsnd_top : U_t.val ≤ snd ⁻¹ᵁ ⊤ := fun _ _ => trivial
  have hcomp_app : ∀ r : Γ(T, U_T),
      φ (P.toBase.appLE U_T.val U.val hUπ r) =
        snd.appLE ⊤ U_t.val hsnd_top (g.appLE U_T.val ⊤ hg_pre.ge r) := by
    intro r
    have h1 : (P.toBase.appLE U_T.val U.val hUπ ≫ fst.appLE U.val U_t.val le_rfl) r =
        (fst ≫ P.toBase).appLE U_T.val U_t.val (fun _ hz => hUπ hz) r :=
      congrArg (fun m => m r) (Scheme.Hom.appLE_comp_appLE fst P.toBase U_T.val U.val U_t.val hUπ le_rfl)
    have h2 : (g.appLE U_T.val ⊤ hg_pre.ge ≫ snd.appLE ⊤ U_t.val hsnd_top) r =
        (snd ≫ g).appLE U_T.val U_t.val (fun z _ => hg_range ⟨snd z, rfl⟩) r :=
      congrArg (fun m => m r) (Scheme.Hom.appLE_comp_appLE snd g U_T.val ⊤ U_t.val hg_pre.ge hsnd_top)
    change (P.toBase.appLE U_T.val U.val hUπ ≫ fst.appLE U.val U_t.val le_rfl) r =
      (g.appLE U_T.val ⊤ hg_pre.ge ≫ snd.appLE ⊤ U_t.val hsnd_top) r
    rw [h1, h2]
    have hcond : fst ≫ P.toBase = snd ≫ g := Limits.pullback.condition
    have hEq : ∀ {ψ₁ ψ₂ : Pt.total ⟶ T} (h : ψ₁ = ψ₂)
        (h₁ : U_t.val ≤ ψ₁ ⁻¹ᵁ U_T.val) (h₂ : U_t.val ≤ ψ₂ ⁻¹ᵁ U_T.val),
        ψ₁.appLE U_T.val U_t.val h₁ r = ψ₂.appLE U_T.val U_t.val h₂ r := by
      intro ψ₁ ψ₂ h h₁ h₂
      subst h
      rfl
    exact hEq hcond _ _
  -- Retraction from `Γ(Pt.total, U_t)` onto `Γ(Spec (T.residueField t), ⊤) ≃+* T.residueField t`.
  let ret_t : Γ(Pt.total, U_t) →+* T.residueField t :=
    ((Pt.marking idx).appLE U_t.val ⊤ hσt_pre.ge ≫ (Scheme.ΓSpecIso (T.residueField t)).hom).hom
  have hret_comp : snd.appLE ⊤ U_t.val hsnd_top ≫ (Pt.marking idx).appLE U_t.val ⊤ hσt_pre.ge =
      𝟙 (Γ(Spec (T.residueField t), ⊤)) := by
    rw [Scheme.Hom.appLE_comp_appLE]
    have hms : (Pt.marking idx) ≫ snd = 𝟙 (Spec (T.residueField t)) :=
      Pt.marking_comp_toBase idx
    have hEq : ∀ {ψ₁ ψ₂ : Spec (T.residueField t) ⟶ Spec (T.residueField t)} (h : ψ₁ = ψ₂)
        (h₁ : ⊤ ≤ ψ₁ ⁻¹ᵁ ⊤) (h₂ : ⊤ ≤ ψ₂ ⁻¹ᵁ ⊤),
        ψ₁.appLE ⊤ ⊤ h₁ = ψ₂.appLE ⊤ ⊤ h₂ := by
      intro ψ₁ ψ₂ h h₁ h₂; subst h; rfl
    rw [hEq hms _ (fun _ _ => trivial)]
    change 𝟙 Γ(Spec (T.residueField t), ⊤) ≫
      (Spec (T.residueField t)).presheaf.map (𝟙 (op ⊤)) = 𝟙 Γ(Spec (T.residueField t), ⊤)
    rw [Category.id_comp, CategoryTheory.Functor.map_id]
  have hret_t_surj : Function.Surjective ret_t := by
    intro c
    refine ⟨snd.appLE ⊤ U_t.val hsnd_top ((Scheme.ΓSpecIso (T.residueField t)).inv c), ?_⟩
    change ((Scheme.ΓSpecIso (T.residueField t)).inv ≫
      (snd.appLE ⊤ U_t.val hsnd_top ≫ (Pt.marking idx).appLE U_t.val ⊤ hσt_pre.ge) ≫
      (Scheme.ΓSpecIso (T.residueField t)).hom) c = c
    rw [hret_comp, Category.id_comp, Iso.inv_hom_id]
    rfl
  have hret_t_ker : RingHom.ker ret_t = Ideal.span {φ τ} := by
    rw [← hτ_Ut, Scheme.Hom.ker_apply (Pt.marking idx) U_t]
    ext b
    simp only [RingHom.mem_ker, ret_t, CommRingCat.hom_comp, RingHom.coe_comp,
      Function.comp_apply, Scheme.Hom.appLE]
    have hinj1 : Function.Injective (Scheme.ΓSpecIso (T.residueField t)).hom.hom :=
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (T.residueField t)).hom).1
    have hIsoRes : IsIso ((Spec (T.residueField t)).presheaf.map (homOfLE hσt_pre.ge).op) := by
      have : homOfLE hσt_pre.ge = eqToHom hσt_pre.symm := Subsingleton.elim _ _
      rw [this]
      infer_instance
    have hinj2 : Function.Injective
        ((Spec (T.residueField t)).presheaf.map (homOfLE hσt_pre.ge).op).hom :=
      (ConcreteCategory.bijective_of_isIso _).1
    rw [map_eq_zero_iff _ hinj1, map_eq_zero_iff _ hinj2]
  have hmax_Ut : (Ideal.span {φ τ} : Ideal Γ(Pt.total, U_t)).IsMaximal := by
    rw [← hret_t_ker]
    exact RingHom.ker_isMaximal_of_surjective ret_t hret_t_surj
  have hzero : ∀ r : Γ(T, U_T), r ∈ p → φ (P.toBase.appLE U_T.val U.val hUπ r) = 0 := by
    intro r hr
    rw [hcomp_app r]
    have hgr : g.appLE U_T.val ⊤ hg_pre.ge r = 0 := by
      rw [← hker_g, RingHom.mem_ker] at hr
      exact hr
    rw [hgr, map_zero]
  have hdvd_p : ∀ r : Γ(T, U_T), φ τ ∣ φ (P.toBase.appLE U_T.val U.val hUπ r) → r ∈ p := by
    intro r ⟨c, hc⟩
    rw [← hker_g, RingHom.mem_ker]
    have hτ0 : ret_t (φ τ) = 0 := by
      rw [← RingHom.mem_ker, hret_t_ker]
      exact Ideal.mem_span_singleton_self _
    have hret_r : ret_t (φ (P.toBase.appLE U_T.val U.val hUπ r)) = 0 := by
      rw [hc, map_mul, hτ0, zero_mul]
    rw [hcomp_app r] at hret_r
    have hret_eq : ret_t (snd.appLE ⊤ U_t.val hsnd_top (g.appLE U_T.val ⊤ hg_pre.ge r)) =
        (Scheme.ΓSpecIso (T.residueField t)).hom (g.appLE U_T.val ⊤ hg_pre.ge r) := by
      change ((snd.appLE ⊤ U_t.val hsnd_top ≫ (Pt.marking idx).appLE U_t.val ⊤ hσt_pre.ge) ≫
        (Scheme.ΓSpecIso (T.residueField t)).hom) (g.appLE U_T.val ⊤ hg_pre.ge r) = _
      rw [hret_comp, Category.id_comp]
    rw [hret_eq] at hret_r
    have hinj : Function.Injective (Scheme.ΓSpecIso (T.residueField t)).hom.hom :=
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (T.residueField t)).hom).1
    exact (map_eq_zero_iff _ hinj).mp hret_r
  refine ⟨hφτ_reg, hzero, hdvd_p, fun j => ?_⟩
  have hDa_Ut : (D.comap ft).ideal U_t = Ideal.span {φ a} := by
    have hUtV : U_t.val ≤ ft ⁻¹ᵁ V.val := fun _ hz => hUV hz
    rw [Scheme.IdealSheafData.ideal_comap_of_le D ft V U_t hUtV, hd_gen, Ideal.map_span,
      Set.image_singleton]
    congr 1
    congr 1
    exact (congrArg (fun m => m d) (Scheme.Hom.appLE_comp_appLE fst f V.val U.val U_t.val hUV le_rfl)).symm
  have hpow_Ut : ((Pt.marking idx).ker ^ j).ideal U_t = Ideal.span {(φ τ) ^ j} := by
    rw [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply, hτ_Ut, Ideal.span_singleton_pow]
  constructor
  · rintro ⟨Ω, hΩ_range, hΩ_le⟩
    let z₀ : Spec (T.residueField t) := ⟨⊥, inferInstance⟩
    let x_t : Pt.total := Pt.marking idx z₀
    have hxt_Ut : x_t ∈ U_t.val := by
      have : z₀ ∈ (Pt.marking idx) ⁻¹ᵁ U_t.val := by rw [hσt_pre]; trivial
      exact this
    have hxt_Ω : x_t ∈ Ω := hΩ_range ⟨z₀, rfl⟩
    obtain ⟨_, ⟨W₀, hW₀, rfl⟩, hxtW₀, hW₀le⟩ :=
      Pt.total.isBasis_affineOpens.exists_subset_of_mem_open
        (show x_t ∈ U_t.val ⊓ Ω from ⟨hxt_Ut, hxt_Ω⟩) (U_t.val ⊓ Ω).isOpen
    replace hW₀le : W₀ ≤ U_t.val ⊓ Ω := hW₀le
    obtain ⟨s, s₀, hbs_eq, hxts⟩ :=
      exists_basicOpen_le_affine_inter U_t.property hW₀ x_t ⟨hxt_Ut, hxtW₀⟩
    have hs_le : Pt.total.basicOpen s ≤ U_t.val ⊓ Ω := by
      rw [hbs_eq]
      exact (Pt.total.basicOpen_le s₀).trans hW₀le
    let W' : Pt.total.affineOpens := ⟨Pt.total.basicOpen s, U_t.property.basicOpen s⟩
    have hW'Ut : W'.val ≤ U_t.val := hs_le.trans inf_le_left
    have hW'Ω : W'.val ≤ Ω := hs_le.trans inf_le_right
    have hle_W' : (D.comap ft).ideal W' ≤ ((Pt.marking idx).ker ^ j).ideal W' := hΩ_le W' hW'Ω
    rw [← (D.comap ft).map_ideal (U := W') (V := U_t) hW'Ut, hDa_Ut, Ideal.map_span,
      Set.image_singleton,
      ← ((Pt.marking idx).ker ^ j).map_ideal (U := W') (V := U_t) hW'Ut, hpow_Ut,
      Ideal.map_span, Set.image_singleton] at hle_W'
    have hdvd_W' : (Pt.total.presheaf.map (homOfLE hW'Ut).op ((φ τ) ^ j)) ∣
        (Pt.total.presheaf.map (homOfLE hW'Ut).op (φ a)) :=
      Ideal.mem_span_singleton.mp (hle_W' (Ideal.mem_span_singleton_self _))
    have hs_not_mem : s ∉ (Ideal.span {φ τ} : Ideal Γ(Pt.total, U_t)) := by
      rw [← hret_t_ker, RingHom.mem_ker]
      intro hs0
      have hres_s : (Pt.marking idx).app U_t.val s = 0 := by
        have hinj1 : Function.Injective (Scheme.ΓSpecIso (T.residueField t)).hom.hom :=
          (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (T.residueField t)).hom).1
        have hIsoRes : IsIso ((Spec (T.residueField t)).presheaf.map (homOfLE hσt_pre.ge).op) := by
          have : homOfLE hσt_pre.ge = eqToHom hσt_pre.symm := Subsingleton.elim _ _
          rw [this]
          infer_instance
        have hinj2 : Function.Injective
            ((Spec (T.residueField t)).presheaf.map (homOfLE hσt_pre.ge).op).hom :=
          (ConcreteCategory.bijective_of_isIso _).1
        exact (map_eq_zero_iff _ hinj2).mp ((map_eq_zero_iff _ hinj1).mp hs0)
      have hxts' : z₀ ∈ (Pt.marking idx) ⁻¹ᵁ Pt.total.basicOpen s := hxts
      rw [Scheme.Hom.preimage_basicOpen, hres_s, Scheme.basicOpen_zero] at hxts'
      exact hxts'
    have : (Ideal.span {φ τ} : Ideal Γ(Pt.total, U_t)).IsPrime := hmax_Ut.isPrime
    let loc := Localization.AtPrime (Ideal.span {φ τ} : Ideal Γ(Pt.total, U_t))
    let _ : Algebra Γ(Pt.total, U_t) Γ(Pt.total, W') :=
      (Pt.total.presheaf.map (homOfLE hW'Ut).op).hom.toAlgebra
    have : IsLocalization.Away s Γ(Pt.total, W') := U_t.property.isLocalization_basicOpen s
    have hs_unit : IsUnit (algebraMap Γ(Pt.total, U_t) loc s) :=
      IsLocalization.map_units (M := (Ideal.span {φ τ} : Ideal Γ(Pt.total, U_t)).primeCompl) loc
        ⟨s, hs_not_mem⟩
    let ψ : Γ(Pt.total, W') →+* loc :=
      IsLocalization.Away.lift s hs_unit
    have hψ_comp : ∀ b : Γ(Pt.total, U_t),
        ψ (Pt.total.presheaf.map (homOfLE hW'Ut).op b) = algebraMap Γ(Pt.total, U_t) loc b :=
      fun b => IsLocalization.Away.lift_eq s hs_unit b
    rw [dvd_pow_of_localization_atPrime_span_singleton hφτ_reg hmax_Ut j (φ a)]
    obtain ⟨q, hq⟩ := hdvd_W'
    refine ⟨ψ q, ?_⟩
    have h := congrArg ψ hq
    rw [map_mul, hψ_comp, hψ_comp, map_pow] at h
    exact h
  · intro hdvd
    refine ⟨U_t.val, ?_, fun W' hW' => ?_⟩
    · rintro _ ⟨z, rfl⟩
      have : z ∈ (Pt.marking idx) ⁻¹ᵁ U_t.val := by rw [hσt_pre]; trivial
      exact this
    · change (D.comap ft).ideal W' ≤ ((Pt.marking idx).ker ^ j).ideal W'
      rw [← (D.comap ft).map_ideal (U := W') (V := U_t) hW', hDa_Ut, Ideal.map_span,
        Set.image_singleton,
        ← ((Pt.marking idx).ker ^ j).map_ideal (U := W') (V := U_t) hW', hpow_Ut,
        Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_span_singleton]
      exact map_dvd (Pt.total.presheaf.map (homOfLE hW').op).hom hdvd

/-- The locus of base points `t : T` where the fibre of a pointed prestable family has contact
order at least `j` along an effective Cartier divisor `D` at the `idx`-th marking is closed in
`T`. -/
theorem contactOrderGe_isClosed {T W : Scheme.{u}} {m : ℕ}
    (P : PointedPrestableFamily T m) (idx : Fin m) (f : P.total ⟶ W)
    (D : W.IdealSheafData) (hD : D.IsEffectiveCartier) (j : ℕ) :
    IsClosed {t : T | HasContactOrderGe P idx f D j t} := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro t₀ ht₀
  obtain ⟨U_T, U, V, ht₀UT, hUπ, hUσ, hUV, τ, d, _, hτ_gen, _, hd_gen⟩ :=
    exists_pointed_divisor_affine_chart P idx f D hD t₀
  let R := Γ(T, U_T)
  let A := Γ(P.total, U)
  let _ : Algebra R A := (P.toBase.appLE U_T.val U.val hUπ).hom.toAlgebra
  let ret : A →ₐ[R] R :=
    { toRingHom := ((P.marking idx).appLE U.val U_T.val hUσ.ge).hom
      commutes' := fun r => by
        change (P.toBase.appLE U_T.val U.val hUπ ≫ (P.marking idx).appLE U.val U_T.val hUσ.ge) r = r
        rw [Scheme.Hom.appLE_comp_appLE]
        have hEq : ∀ {ψ₁ ψ₂ : T ⟶ T} (h : ψ₁ = ψ₂)
            (h₁ : U_T.val ≤ ψ₁ ⁻¹ᵁ U_T.val) (h₂ : U_T.val ≤ ψ₂ ⁻¹ᵁ U_T.val),
            ψ₁.appLE U_T.val U_T.val h₁ r = ψ₂.appLE U_T.val U_T.val h₂ r := by
          intro ψ₁ ψ₂ h h₁ h₂; subst h; rfl
        rw [hEq (P.marking_comp_toBase idx) _ le_rfl]
        change (𝟙 Γ(T, U_T.val) ≫ T.presheaf.map (𝟙 (op U_T.val))) r = r
        rw [Category.id_comp, CategoryTheory.Functor.map_id]
        rfl }
  have hker : RingHom.ker ret.toRingHom = Ideal.span {τ} := by
    rw [← hτ_gen, Scheme.Hom.ker_apply (P.marking idx) U]
    ext x
    simp only [RingHom.mem_ker, ret, Scheme.Hom.appLE, CommRingCat.hom_comp,
      RingHom.coe_comp, Function.comp_apply]
    have hIso : IsIso (T.presheaf.map (homOfLE hUσ.ge).op) := by
      have : homOfLE hUσ.ge = eqToHom hUσ.symm := Subsingleton.elim _ _
      rw [this]
      infer_instance
    exact map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso _).1
  let a : A := f.appLE V.val U.val hUV d
  obtain ⟨S, _, _, hfib⟩ := contactOrder_fibre_equations.{u} ret τ hker a j
  let Z : Set U_T.val := (fun x : U_T.val => U_T.property.primeIdealOf x) ⁻¹'
    PrimeSpectrum.zeroLocus S
  have hZ_closed : IsClosed Z :=
    (PrimeSpectrum.isClosed_zeroLocus S).preimage U_T.property.isoSpec.hom.continuous
  have hZ_eq : ∀ x : U_T.val, HasContactOrderGe P idx f D j x.val ↔ x ∈ Z := by
    intro x
    obtain ⟨hreg, hzero, hdvd_p, hiff⟩ :=
      chart_fibre_data P idx f D U_T U V hUπ hUσ hUV τ hτ_gen d hd_gen x.property
    rw [hiff j, hfib (U_T.property.primeIdealOf x).asIdeal _ _ hreg hzero hdvd_p]
    rfl
  let Ω : Set T := (Subtype.val '' Zᶜ)
  have hΩ_open : IsOpen Ω := U_T.val.isOpen.isOpenMap_subtypeVal _ hZ_closed.isOpen_compl
  refine ⟨Ω, ?_, hΩ_open, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact fun h => hx ((hZ_eq x).mp h)
  · exact ⟨⟨t₀, ht₀UT⟩, fun h => ht₀ ((hZ_eq ⟨t₀, ht₀UT⟩).mpr h), rfl⟩

/-- Away from the support of an effective Cartier divisor `D`, the canonical pullback of the ideal
inclusion `D.sheafι` into the structure sheaf is an isomorphism. -/
theorem contactOrderZero_pullback_iso_unit {T W : Scheme.{u}} (ev : T ⟶ W)
    (D : W.IdealSheafData) (hD : D.IsEffectiveCartier)
    (hdisj : ∀ t : T, ev t ∉ D.support) :
    IsIso ((Scheme.Modules.pullback ev).map D.sheafι ≫
      (Scheme.Modules.pullbackObjUnitIso ev).hom) := by
  have htop : D.comap ev = ⊤ := by
    refine eq_top_iff.mpr fun U r _ => ?_
    rw [← Scheme.IdealSheafData.sections_eq_ideal]
    have h1 : (1 : Γ(T, U)) ∈ (D.comap ev).sections U.val := by
      rw [Scheme.IdealSheafData.one_mem_sections_iff_le_support_compl]
      intro t _ ht
      rw [← (D.comap ev).range_subschemeι] at ht
      have hcomm : (D.comap ev).subschemeι ≫ ev =
          ((D.comapIso ev).hom ≫ Limits.pullback.snd ev D.subschemeι) ≫ D.subschemeι := by
        rw [← D.comapIso_hom_fst ev, Category.assoc, Category.assoc, Limits.pullback.condition]
      obtain ⟨z, rfl⟩ := ht
      have hev : ev ((D.comap ev).subschemeι z) ∈ D.support := by
        change ev ((D.comap ev).subschemeι z) ∈ (D.support : Set W)
        rw [← D.range_subschemeι]
        refine ⟨((D.comapIso ev).hom ≫ Limits.pullback.snd ev D.subschemeι) z, ?_⟩
        exact (congrArg (fun φ : (D.comap ev).subscheme ⟶ W => φ.base z) hcomm).symm
      exact hdisj _ hev
    simpa only [mul_one] using Ideal.mul_mem_left _ r h1
  have hD' : (D.comap ev).IsEffectiveCartier := by
    rw [htop]
    rw [Scheme.IdealSheafData.isEffectiveCartier_iff]
    intro x
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
      T.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    exact ⟨⟨U, hU⟩, hxU, 1, IsSMulRegular.one Γ(T, U), by simp⟩
  have : IsIso (D.pullbackSheafHom ev) := D.isIso_pullbackSheafHom ev hD hD'
  have : IsIso (D.comap ev).sheafι := by
    rw [htop]
    infer_instance
  rw [← D.pullbackSheafHom_sheafι ev]
  infer_instance

/-- On a reduced base `T` where every fibre of a pointed prestable family `P` has exact contact
order `j` along an effective Cartier divisor `D` at the `idx`-th marking, there is an open
neighbourhood `U` of the marking section on which `D.comap (U.ι ≫ f) ≤ ((P.marking idx).ker ^ j).comap U.ι`
and the pullback along the marking of the canonical factorization
`D.pullbackSheafHom (U.ι ≫ f) ≫ (D.comap (U.ι ≫ f)).sheafHomOfLE hle` is an isomorphism of
invertible sheaves on `T`. -/
theorem contactJet_iso_of_exact_order {T W : Scheme.{u}} [IsReduced T] {m : ℕ}
    (P : PointedPrestableFamily T m) (idx : Fin m) (f : P.total ⟶ W)
    (D : W.IdealSheafData) (hD : D.IsEffectiveCartier) (j : ℕ)
    (hexact : ∀ t : T, HasContactOrderGe P idx f D j t ∧ ¬ HasContactOrderGe P idx f D (j + 1) t) :
    ∃ (Ω : P.total.Opens) (σ' : T ⟶ Ω.toScheme) (_ : σ' ≫ Ω.ι = P.marking idx)
      (hle : D.comap (Ω.ι ≫ f) ≤ ((P.marking idx).ker ^ j).comap Ω.ι),
      IsIso ((Scheme.Modules.pullback σ').map
        (D.pullbackSheafHom (Ω.ι ≫ f) ≫ (D.comap (Ω.ι ≫ f)).sheafHomOfLE hle)) := by
  classical
  have hchart : ∀ t : T,
      ∃ (U_T : T.affineOpens) (U : P.total.affineOpens) (V : W.affineOpens)
        (ht : t ∈ U_T.val) (hUπ : U.val ≤ P.toBase ⁻¹ᵁ U_T.val)
        (hUσ : (P.marking idx) ⁻¹ᵁ U.val = U_T.val) (hUV : U.val ≤ f ⁻¹ᵁ V.val)
        (τ : Γ(P.total, U)) (d : Γ(W, V)) (b : Γ(P.total, U)),
        IsSMulRegular Γ(P.total, U) τ ∧
        (P.marking idx).ker.ideal U = Ideal.span {τ} ∧
        D.ideal V = Ideal.span {d} ∧
        f.appLE V.val U.val hUV d = τ ^ j * b ∧
        IsUnit ((P.marking idx).appLE U.val U_T.val hUσ.ge b) := by
    intro t
    obtain ⟨U_T, U, V, ht, hUπ, hUσ, hUV, τ, d, hτ_reg, hτ_gen, _, hd_gen⟩ :=
      exists_pointed_divisor_affine_chart P idx f D hD t
    let R := Γ(T, U_T)
    let A := Γ(P.total, U)
    let _ : Algebra R A := (P.toBase.appLE U_T.val U.val hUπ).hom.toAlgebra
    let ret : A →ₐ[R] R :=
      { toRingHom := ((P.marking idx).appLE U.val U_T.val hUσ.ge).hom
        commutes' := fun r => by
          change (P.toBase.appLE U_T.val U.val hUπ ≫ (P.marking idx).appLE U.val U_T.val hUσ.ge) r = r
          rw [Scheme.Hom.appLE_comp_appLE]
          have hEq : ∀ {ψ₁ ψ₂ : T ⟶ T} (h : ψ₁ = ψ₂)
              (h₁ : U_T.val ≤ ψ₁ ⁻¹ᵁ U_T.val) (h₂ : U_T.val ≤ ψ₂ ⁻¹ᵁ U_T.val),
              ψ₁.appLE U_T.val U_T.val h₁ r = ψ₂.appLE U_T.val U_T.val h₂ r := by
            intro ψ₁ ψ₂ h h₁ h₂; subst h; rfl
          rw [hEq (P.marking_comp_toBase idx) _ le_rfl]
          change (𝟙 Γ(T, U_T.val) ≫ T.presheaf.map (𝟙 (op U_T.val))) r = r
          rw [Category.id_comp, CategoryTheory.Functor.map_id]
          rfl }
    have hker : RingHom.ker ret.toRingHom = Ideal.span {τ} := by
      rw [← hτ_gen, Scheme.Hom.ker_apply (P.marking idx) U]
      ext x
      simp only [RingHom.mem_ker, ret, Scheme.Hom.appLE, CommRingCat.hom_comp,
        RingHom.coe_comp, Function.comp_apply]
      have hIso : IsIso (T.presheaf.map (homOfLE hUσ.ge).op) := by
        have : homOfLE hUσ.ge = eqToHom hUσ.symm := Subsingleton.elim _ _
        rw [this]
        infer_instance
      exact map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso _).1
    let a : A := f.appLE V.val U.val hUV d
    have hfib_exact : ∀ p : Ideal R, p.IsPrime →
        ∃ (B : Type u) (inst : CommRing B) (φ : A →+* B),
          IsSMulRegular B (φ τ) ∧
          (∀ r, r ∈ p → φ (algebraMap R A r) = 0) ∧
          (∀ r, φ τ ∣ φ (algebraMap R A r) → r ∈ p) ∧
          φ τ ^ j ∣ φ a ∧ ¬ φ τ ^ (j + 1) ∣ φ a := by
      intro p hp
      let pSpec : PrimeSpectrum R := ⟨p, hp⟩
      have hUT : IsAffineOpen U_T.val := U_T.property
      let x : U_T.val := hUT.isoSpec.inv pSpec
      have hx_prime : hUT.primeIdealOf x = pSpec := by
        change (hUT.isoSpec.inv ≫ hUT.isoSpec.hom) pSpec = pSpec
        rw [Iso.inv_hom_id]
        rfl
      obtain ⟨hreg, hzero, hdvd_p, hiff⟩ :=
        chart_fibre_data P idx f D U_T U V hUπ hUσ hUV τ hτ_gen d hd_gen x.property
      have hp_eq : (U_T.property.primeIdealOf ⟨x.val, x.property⟩).asIdeal = p :=
        congrArg PrimeSpectrum.asIdeal hx_prime
      rw [hp_eq] at hzero hdvd_p
      exact ⟨_, inferInstance, _, hreg, hzero, hdvd_p, (hiff j).mp (hexact x.val).1,
        fun h => (hexact x.val).2 ((hiff (j + 1)).mpr h)⟩
    obtain ⟨ha_mem, r, ⟨hr_unit, hr_cong⟩, _⟩ :=
      contactLeadingCoeff_of_exact_fibre_order.{u} ret τ hker hτ_reg a j hfib_exact
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at ha_mem
    obtain ⟨b, hb⟩ := ha_mem
    have hret_b : ret b = r := by
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hr_cong
      obtain ⟨c, hc⟩ := hr_cong
      have hsub : τ ^ j * (b - algebraMap R A r - τ * c) = 0 := by
        calc
          τ ^ j * (b - algebraMap R A r - τ * c) =
              (τ ^ j * b - τ ^ j * algebraMap R A r) - τ ^ (j + 1) * c := by rw [pow_succ]; ring
          _ = (a - τ ^ j * algebraMap R A r) - τ ^ (j + 1) * c := by rw [hb]
          _ = 0 := by rw [hc, sub_self]
      have hreg_j : IsSMulRegular A (τ ^ j) := IsSMulRegular.pow j hτ_reg
      have h0 : b - algebraMap R A r - τ * c = 0 := by
        apply hreg_j
        simpa only [smul_eq_mul, mul_zero] using hsub
      have hτ0 : ret τ = 0 := by
        change τ ∈ RingHom.ker ret.toRingHom
        rw [hker]
        exact Ideal.mem_span_singleton_self τ
      have hret0 := congrArg ret h0
      rw [map_sub, map_sub, map_mul, hτ0, zero_mul, sub_zero, AlgHom.commutes, map_zero] at hret0
      exact sub_eq_zero.mp hret0
    exact ⟨U_T, U, V, ht, hUπ, hUσ, hUV, τ, d, b, hτ_reg, hτ_gen, hd_gen, hb, hret_b ▸ hr_unit⟩
  choose U_T U V ht hUπ hUσ hUV τ d b hτ_reg hτ_gen hd_gen hfb hunit using hchart
  let Ω : P.total.Opens := ⨆ t : T, (U t).val
  have hσ_range : Set.range (P.marking idx) ⊆ Set.range Ω.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨t, rfl⟩
    refine Opens.mem_iSup.mpr ⟨t, ?_⟩
    have : t ∈ (P.marking idx) ⁻¹ᵁ (U t).val := by rw [hUσ t]; exact ht t
    exact this
  let σ' : T ⟶ Ω.toScheme := IsOpenImmersion.lift Ω.ι (P.marking idx) hσ_range
  have hσ'_fac : σ' ≫ Ω.ι = P.marking idx := IsOpenImmersion.lift_fac Ω.ι (P.marking idx) hσ_range
  have hU_le_Ω : ∀ t : T, (U t).val ≤ Ω := fun t => le_iSup (fun s : T => (U s).val) t
  have hUΩ_img : ∀ t : T, Ω.ι ''ᵁ (Ω.ι ⁻¹ᵁ (U t).val) = (U t).val := fun t => by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hx; exact ⟨⟨x, hU_le_Ω t hx⟩, hx, rfl⟩
  let UΩ : T → Ω.toScheme.affineOpens := fun t =>
    ⟨Ω.ι ⁻¹ᵁ (U t).val,
      (Scheme.Hom.isAffineOpen_iff_of_isOpenImmersion Ω.ι).mp (by rw [hUΩ_img t]; exact (U t).property)⟩
  have hcover_Ω : ⨆ t : T, (UΩ t).val = ⊤ := by
    refine eq_top_iff.mpr fun x _ => ?_
    obtain ⟨t, ht'⟩ := Opens.mem_iSup.mp x.property
    exact Opens.mem_iSup.mpr ⟨t, ht'⟩
  have hle : D.comap (Ω.ι ≫ f) ≤ ((P.marking idx).ker ^ j).comap Ω.ι := by
    refine Scheme.IdealSheafData.le_of_iSup_eq_top UΩ hcover_Ω fun t => ?_
    have hle_U : (D.comap f).ideal (U t) ≤ ((P.marking idx).ker ^ j).ideal (U t) := by
      rw [Scheme.IdealSheafData.ideal_comap_of_le D f (V t) (U t) (hUV t), hd_gen t,
        Ideal.map_span, Set.image_singleton,
        Scheme.IdealSheafData.ideal_pow, Pi.pow_apply, hτ_gen t, Ideal.span_singleton_pow,
        Ideal.span_singleton_le_span_singleton]
      exact ⟨b t, hfb t⟩
    rw [Scheme.IdealSheafData.comap_comp,
      Scheme.IdealSheafData.ideal_comap_of_le (D.comap f) Ω.ι (U t) (UΩ t) le_rfl,
      Scheme.IdealSheafData.ideal_comap_of_le ((P.marking idx).ker ^ j) Ω.ι (U t) (UΩ t) le_rfl]
    exact Ideal.map_mono hle_U
  refine ⟨Ω, σ', hσ'_fac, hle, ?_⟩
  let φ_Ω := D.pullbackSheafHom (Ω.ι ≫ f) ≫ (D.comap (Ω.ι ≫ f)).sheafHomOfLE hle
  let φ_T := (Scheme.Modules.pullback σ').map φ_Ω
  have : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible T
      ((Scheme.Modules.pullback σ').obj ((Scheme.Modules.pullback (Ω.ι ≫ f)).obj D.sheaf)) := by
    have := hD.isInvertible_sheaf
    infer_instance
  refine Scheme.Modules.isIso_of_forall_exists_bijective_smul φ_T fun t => ?_
  have hσ'_pre : σ' ⁻¹ᵁ (UΩ t).val = (U_T t).val := by
    ext x
    change Ω.ι (σ' x) ∈ (U t).val ↔ x ∈ (U_T t).val
    have hcomp : Ω.ι (σ' x) = (P.marking idx) x := by
      simpa [Scheme.Hom.comp_apply] using congrArg (fun ψ : T ⟶ P.total => ψ.base x) hσ'_fac
    rw [hcomp, ← hUσ t]
    rfl
  have hUΩ_V : (UΩ t).val ≤ (Ω.ι ≫ f) ⁻¹ᵁ (V t).val := fun _ hx => hUV t hx
  let sD_Ω : Γ((Scheme.Modules.pullback (Ω.ι ≫ f)).obj D.sheaf, (UΩ t).val) :=
    (Ω.ι ≫ f).pullbackSectionsLE D.sheaf (V t).val (UΩ t).val hUΩ_V
      (D.sectionMk (d t) (D.mem_sections_of_ideal_eq_span (hd_gen t)))
  let sD_T : Γ((Scheme.Modules.pullback σ').obj ((Scheme.Modules.pullback (Ω.ι ≫ f)).obj D.sheaf),
      (U_T t).val) :=
    σ'.pullbackSectionsLE _ (UΩ t).val (U_T t).val hσ'_pre.ge sD_Ω
  let τΩ : Γ(Ω.toScheme, (UΩ t).val) := Ω.ι.appLE (U t).val (UΩ t).val le_rfl (τ t)
  let bΩ : Γ(Ω.toScheme, (UΩ t).val) := Ω.ι.appLE (U t).val (UΩ t).val le_rfl (b t)
  let JΩ := ((P.marking idx).ker ^ j).comap Ω.ι
  have hJΩ_gen : JΩ.ideal (UΩ t) = Ideal.span {τΩ ^ j} := by
    rw [Scheme.IdealSheafData.ideal_comap_of_le _ Ω.ι (U t) (UΩ t) le_rfl,
      Scheme.IdealSheafData.ideal_pow, Pi.pow_apply, hτ_gen t, Ideal.span_singleton_pow,
      Ideal.map_span, Set.image_singleton, map_pow]
  have hτΩ_reg : IsSMulRegular Γ(Ω.toScheme, (UΩ t).val) (τΩ ^ j) := by
    have hIsoΩ : IsIso (Ω.ι.appLE (U t).val (UΩ t).val le_rfl) := by
      have h1 : Ω.ι.appLE (U t).val (UΩ t).val le_rfl = Ω.ι.app (U t).val := by
        rw [Scheme.Hom.appLE]
        have hle : homOfLE (le_rfl : (UΩ t).val ≤ Ω.ι ⁻¹ᵁ (U t).val) = 𝟙 (UΩ t).val :=
          Subsingleton.elim _ _
        rw [hle, op_id, CategoryTheory.Functor.map_id, Category.comp_id]
      rw [h1]
      have hApp : ∀ {A B : P.total.Opens} (h : A = B),
          IsIso (Ω.ι.app A) → IsIso (Ω.ι.app B) := by
        rintro A B rfl h; exact h
      exact hApp (hUΩ_img t) inferInstance
    have hbij : Function.Bijective (Ω.ι.appLE (U t).val (UΩ t).val le_rfl).hom :=
      ConcreteCategory.bijective_of_isIso (Ω.ι.appLE (U t).val (UΩ t).val le_rfl)
    have hτΩ_one : IsSMulRegular Γ(Ω.toScheme, (UΩ t).val) τΩ := by
      intro x y hxy
      obtain ⟨x₀, rfl⟩ := hbij.2 x
      obtain ⟨y₀, rfl⟩ := hbij.2 y
      have h' : Ω.ι.appLE (U t).val (UΩ t).val le_rfl (τ t * x₀) =
          Ω.ι.appLE (U t).val (UΩ t).val le_rfl (τ t * y₀) := by
        rw [map_mul, map_mul]
        exact hxy
      exact congrArg (Ω.ι.appLE (U t).val (UΩ t).val le_rfl) (hτ_reg t (hbij.1 h'))
    exact IsSMulRegular.pow j hτΩ_one
  let eΩ : Γ(JΩ.sheaf, (UΩ t).val) :=
    JΩ.sectionMk (τΩ ^ j) (JΩ.mem_sections_of_ideal_eq_span (U := UΩ t) hJΩ_gen)
  have hφΩ_sD : φ_Ω.app (UΩ t).val sD_Ω = bΩ • eΩ := by
    apply JΩ.sheafι_app_injective (UΩ t).val
    have hrhs : JΩ.sheafι.app (UΩ t).val (bΩ • eΩ) = bΩ * τΩ ^ j := by
      have hsm := (JΩ.sheafι.val.app (op (UΩ t).val)).hom.map_smul bΩ eΩ
      have hsec := JΩ.sheafι_app_sectionMk (U := (UΩ t).val) (s := τΩ ^ j)
        (JΩ.mem_sections_of_ideal_eq_span (U := UΩ t) hJΩ_gen)
      exact hsm.trans (congrArg (bΩ • ·) hsec)
    rw [hrhs]
    have hcomp : φ_Ω.app (UΩ t).val sD_Ω =
        ((D.comap (Ω.ι ≫ f)).sheafHomOfLE hle).app (UΩ t).val
          ((D.pullbackSheafHom (Ω.ι ≫ f)).app (UΩ t).val sD_Ω) := rfl
    rw [hcomp, Scheme.IdealSheafData.sheafι_app_sheafHomOfLE_app]
    change (D.comap (Ω.ι ≫ f)).sheafι.app (UΩ t).val
        ((D.pullbackSheafHom (Ω.ι ≫ f)).app (UΩ t).val
          ((Ω.ι ≫ f).pullbackSectionsLE D.sheaf (V t).val (UΩ t).val hUΩ_V
            (D.sectionMk (d t) (D.mem_sections_of_ideal_eq_span (hd_gen t))))) = bΩ * τΩ ^ j
    rw [Scheme.Hom.pullbackSectionsLE_apply]
    have hnat := (D.pullbackSheafHom (Ω.ι ≫ f)).mapPresheaf.naturality_apply (homOfLE hUΩ_V).op
      ((Ω.ι ≫ f).pullbackSections D.sheaf (V t).val
        (D.sectionMk (d t) (D.mem_sections_of_ideal_eq_span (hd_gen t))))
    simp only [Scheme.Modules.mapPresheaf_app, unop_op] at hnat
    rw [hnat, Scheme.IdealSheafData.sheafι_app_map, Scheme.Hom.pullbackSections_apply,
      Scheme.IdealSheafData.pullbackSheafHom_app_unit_app,
      Scheme.IdealSheafData.sheafι_app_sectionMk, Scheme.IdealSheafData.sheafι_app_sectionMk]
    change (Ω.ι ≫ f).appLE (V t).val (UΩ t).val hUΩ_V (d t) = bΩ * τΩ ^ j
    rw [← congrArg (fun m => m (d t))
      (Scheme.Hom.appLE_comp_appLE Ω.ι f (V t).val (U t).val (UΩ t).val (hUV t) le_rfl)]
    change Ω.ι.appLE (U t).val (UΩ t).val le_rfl (f.appLE (V t).val (U t).val (hUV t) (d t)) = bΩ * τΩ ^ j
    rw [hfb t, map_mul, map_pow, mul_comm]
  let eT : Γ((Scheme.Modules.pullback σ').obj JΩ.sheaf, (U_T t).val) :=
    σ'.pullbackSectionsLE JΩ.sheaf (UΩ t).val (U_T t).val hσ'_pre.ge eΩ
  let r_unit : Γ(T, (U_T t).val) := (P.marking idx).appLE (U t).val (U_T t).val (hUσ t).ge (b t)
  have hφT_sD : φ_T.app (U_T t).val sD_T = r_unit • eT := by
    dsimp only [sD_T, eT, φ_T]
    rw [Scheme.Hom.pullbackSectionsLE_naturality, hφΩ_sD, map_smulₛₗ]
    congr 1
    change (Ω.ι.appLE (U t).val (UΩ t).val le_rfl ≫ σ'.appLE (UΩ t).val (U_T t).val hσ'_pre.ge) (b t) =
      (P.marking idx).appLE (U t).val (U_T t).val (hUσ t).ge (b t)
    rw [Scheme.Hom.appLE_comp_appLE]
    have hEq : ∀ {ψ₁ ψ₂ : T ⟶ P.total} (h : ψ₁ = ψ₂)
        (h₁ : (U_T t).val ≤ ψ₁ ⁻¹ᵁ (U t).val) (h₂ : (U_T t).val ≤ ψ₂ ⁻¹ᵁ (U t).val),
        ψ₁.appLE (U t).val (U_T t).val h₁ (b t) = ψ₂.appLE (U t).val (U_T t).val h₂ (b t) := by
      intro ψ₁ ψ₂ h h₁ h₂; subst h; rfl
    exact hEq hσ'_fac _ _
  -- Show `eT` is a local basis of `(Scheme.Modules.pullback σ').obj JΩ.sheaf` over `U_T t`.
  have heT_basis : ∀ (W' : T.Opens) (i : W' ⟶ (U_T t).val),
      Function.Bijective fun q : Γ(T, W') =>
        q • ((Scheme.Modules.pullback σ').obj JΩ.sheaf).presheaf.map i.op eT := by
    have hιΩ_pre : (⊤ : (UΩ t).val.toScheme.Opens) ≤ (UΩ t).val.ι ⁻¹ᵁ (UΩ t).val := fun x _ => x.2
    have hι_pre : (⊤ : (U_T t).val.toScheme.Opens) ≤ (U_T t).val.ι ⁻¹ᵁ (U_T t).val := fun x _ => x.2
    let eΩ_top : Γ((Scheme.Modules.pullback (UΩ t).val.ι).obj JΩ.sheaf, ⊤) :=
      (UΩ t).val.ι.pullbackSectionsLE JΩ.sheaf (UΩ t).val ⊤ hιΩ_pre eΩ
    let α_Ω : 𝟙_ (UΩ t).val.toScheme.Modules ⟶
        (Scheme.Modules.pullback (UΩ t).val.ι).obj JΩ.sheaf :=
      ((Scheme.Modules.pullback (UΩ t).val.ι).obj JΩ.sheaf).unitHomEquivTop.symm eΩ_top
    have hα_app : α_Ω.app ⊤ (1 : Γ((UΩ t).val.toScheme, ⊤)) = eΩ_top := by
      have h := Scheme.Modules.unitHomEquivTop_symm_val_app
        ((Scheme.Modules.pullback (UΩ t).val.ι).obj JΩ.sheaf) eΩ_top ⊤ 1
      have hle1 : (⊤ : (UΩ t).val.toScheme.Opens).leTop = 𝟙 ⊤ := Subsingleton.elim _ _
      rw [hle1, op_id, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply, one_smul] at h
      exact h
    have hα_iso : IsIso α_Ω := by
      refine Scheme.Modules.isIso_of_forall_exists_bijective_smul α_Ω fun _ => ?_
      refine ⟨⊤, trivial, (1 : Γ((UΩ t).val.toScheme, ⊤)), fun W₀ i₀ => ?_⟩
      rw [hα_app]
      have hbi := JΩ.bijective_smul_map_sectionMk hτΩ_reg hJΩ_gen
        (V := (UΩ t).val.ι ''ᵁ W₀) ((UΩ t).val.ι_image_le W₀)
      have hbij_pb := Scheme.Hom.bijective_pullbackSections_of_le_opensRange (UΩ t).val.ι JΩ.sheaf
        ((UΩ t).val.ι ''ᵁ W₀) (by
          rw [Scheme.Opens.opensRange_ι]; exact (UΩ t).val.ι_image_le W₀)
      have hbij_ring : Function.Bijective ((UΩ t).val.ι.app ((UΩ t).val.ι ''ᵁ W₀)).hom :=
        ConcreteCategory.bijective_of_isIso ((UΩ t).val.ι.app ((UΩ t).val.ι ''ᵁ W₀))
      have hpre_eq : (UΩ t).val.ι ⁻¹ᵁ ((UΩ t).val.ι ''ᵁ W₀) = W₀ :=
        (UΩ t).val.ι.preimage_image_eq W₀
      have hIsoW₀ : IsIso (((Scheme.Modules.pullback (UΩ t).val.ι).obj JΩ.sheaf).presheaf.map
          (eqToHom hpre_eq.symm).op) := inferInstance
      have hIsoR₀ : IsIso ((UΩ t).val.toScheme.presheaf.map (eqToHom hpre_eq.symm).op) := inferInstance
      have hsec_eq :
          ((Scheme.Modules.pullback (UΩ t).val.ι).obj JΩ.sheaf).presheaf.map i₀.op eΩ_top =
          ((Scheme.Modules.pullback (UΩ t).val.ι).obj JΩ.sheaf).presheaf.map (eqToHom hpre_eq.symm).op
            ((UΩ t).val.ι.pullbackSections JΩ.sheaf ((UΩ t).val.ι ''ᵁ W₀)
              (JΩ.sheaf.presheaf.map (homOfLE ((UΩ t).val.ι_image_le W₀)).op eΩ)) := by
        dsimp only [eΩ_top]
        rw [Scheme.Hom.presheaf_map_pullbackSectionsLE, ← Scheme.Hom.pullbackSections_restrict,
          Scheme.Hom.pullbackSectionsLE_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
          ← op_comp]
        congr 2
      rw [hsec_eq]
      let f_ring : Γ(Ω.toScheme, (UΩ t).val.ι ''ᵁ W₀) → Γ((UΩ t).val.toScheme, W₀) :=
        fun q => (UΩ t).val.toScheme.presheaf.map (eqToHom hpre_eq.symm).op
          ((UΩ t).val.ι.app ((UΩ t).val.ι ''ᵁ W₀) q)
      have hf_ring_bij : Function.Bijective f_ring :=
        (ConcreteCategory.bijective_of_isIso _).comp hbij_ring
      let f_mod : Γ(JΩ.sheaf, (UΩ t).val.ι ''ᵁ W₀) →
          Γ((Scheme.Modules.pullback (UΩ t).val.ι).obj JΩ.sheaf, W₀) :=
        fun s => ((Scheme.Modules.pullback (UΩ t).val.ι).obj JΩ.sheaf).presheaf.map
          (eqToHom hpre_eq.symm).op ((UΩ t).val.ι.pullbackSections JΩ.sheaf ((UΩ t).val.ι ''ᵁ W₀) s)
      have hf_mod_bij : Function.Bijective f_mod :=
        (ConcreteCategory.bijective_of_isIso _).comp hbij_pb
      have hcomm_smul : ∀ q : Γ(Ω.toScheme, (UΩ t).val.ι ''ᵁ W₀),
          f_ring q • ((Scheme.Modules.pullback (UΩ t).val.ι).obj JΩ.sheaf).presheaf.map
            (eqToHom hpre_eq.symm).op ((UΩ t).val.ι.pullbackSections JΩ.sheaf ((UΩ t).val.ι ''ᵁ W₀)
              (JΩ.sheaf.presheaf.map (homOfLE ((UΩ t).val.ι_image_le W₀)).op eΩ)) =
          f_mod (q • JΩ.sheaf.presheaf.map (homOfLE ((UΩ t).val.ι_image_le W₀)).op eΩ) := by
        intro q
        dsimp only [f_ring, f_mod]
        rw [map_smulₛₗ, Scheme.Modules.map_smul]
      have hcomp_bij : Function.Bijective (fun q : Γ(Ω.toScheme, (UΩ t).val.ι ''ᵁ W₀) =>
          f_ring q • ((Scheme.Modules.pullback (UΩ t).val.ι).obj JΩ.sheaf).presheaf.map
            (eqToHom hpre_eq.symm).op ((UΩ t).val.ι.pullbackSections JΩ.sheaf ((UΩ t).val.ι ''ᵁ W₀)
              (JΩ.sheaf.presheaf.map (homOfLE ((UΩ t).val.ι_image_le W₀)).op eΩ))) := by
        simp_rw [hcomm_smul]
        exact hf_mod_bij.comp hbi
      refine ⟨fun r₁ r₂ h => ?_, fun y => ?_⟩
      · obtain ⟨q₁, rfl⟩ := hf_ring_bij.2 r₁
        obtain ⟨q₂, rfl⟩ := hf_ring_bij.2 r₂
        exact congrArg f_ring (hcomp_bij.1 h)
      · obtain ⟨q, hq⟩ := hcomp_bij.2 y
        exact ⟨f_ring q, hq⟩
    -- Pull back `α_Ω⁻¹` along `σ'_t : (U_T t).toScheme ⟶ (UΩ t).toScheme` via `exists_pullbackIso_comp_of_pullback`.
    let σ'_t : (U_T t).val.toScheme ⟶ (UΩ t).val.toScheme :=
      σ'.resLE (UΩ t).val (U_T t).val hσ'_pre.ge
    have hσ'_t_fac : σ'_t ≫ (UΩ t).val.ι = (U_T t).val.ι ≫ σ' :=
      Scheme.Hom.resLE_comp_ι σ' hσ'_pre.ge
    let oneΩ : Γ(𝟙_ (UΩ t).val.toScheme.Modules, ⊤) :=
      Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor (⊤ : (UΩ t).val.toScheme.Opens)) 1
    have hd_app : (asIso α_Ω).inv.app ⊤ eΩ_top = oneΩ := by
      have hcomp : (α_Ω ≫ (asIso α_Ω).inv).app ⊤ oneΩ = oneΩ := by
        change ((asIso α_Ω).hom ≫ (asIso α_Ω).inv).app ⊤ oneΩ = oneΩ
        rw [Iso.hom_inv_id]
        rfl
      have hα_oneΩ : α_Ω.app ⊤ oneΩ = eΩ_top := by
        dsimp only [oneΩ]
        rw [Scheme.Modules.sectionsFunctor_ε]
        exact hα_app
      exact (congrArg ((asIso α_Ω).inv.app ⊤) hα_oneΩ.symm).trans hcomp
    obtain ⟨e_comp, he_comp⟩ := Scheme.Hom.exists_pullbackIso_comp_of_pullback
      (UΩ t).val.ι JΩ.sheaf (UΩ t).val σ'_t ⊤ hιΩ_pre
      (asIso α_Ω).symm (fun _ : Unit => eΩ) (fun _ : Unit => oneΩ)
      (fun _ => hd_app) (W := ⊤) σ'_t.preimage_top.ge
    let γ_T : (Scheme.Modules.pullback (U_T t).val.ι).obj ((Scheme.Modules.pullback σ').obj JΩ.sheaf) ≅
        𝟙_ (U_T t).val.toScheme.Modules :=
      (Scheme.Modules.pullbackComp (U_T t).val.ι σ').app JΩ.sheaf ≪≫
        (Scheme.Modules.pullbackCongr hσ'_t_fac.symm).app JΩ.sheaf ≪≫
        e_comp ≪≫
        Scheme.Modules.pullbackObjUnitIso σ'_t
    have hle_top_comp : ⊤ ≤ ((U_T t).val.ι ≫ σ') ⁻¹ᵁ (UΩ t).val := fun x _ => by
      have hx : ((U_T t).val.ι x : T) ∈ (U_T t).val := x.2
      change σ' ((U_T t).val.ι x) ∈ (UΩ t).val
      have : ((U_T t).val.ι x : T) ∈ σ' ⁻¹ᵁ (UΩ t).val := hσ'_pre.symm ▸ hx
      exact this
    let oneT : Γ(𝟙_ (U_T t).val.toScheme.Modules, ⊤) :=
      Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor (⊤ : (U_T t).val.toScheme.Opens)) 1
    have hγ_app : γ_T.hom.app ⊤
        ((U_T t).val.ι.pullbackSectionsLE ((Scheme.Modules.pullback σ').obj JΩ.sheaf)
          (U_T t).val ⊤ hι_pre eT) = oneT := by
      have h1 : (((Scheme.Modules.pullbackComp (U_T t).val.ι σ').hom.app JΩ.sheaf).app ⊤)
            ((U_T t).val.ι.pullbackSectionsLE ((Scheme.Modules.pullback σ').obj JΩ.sheaf)
              (U_T t).val ⊤ hι_pre eT) =
          ((U_T t).val.ι ≫ σ').pullbackSectionsLE JΩ.sheaf (UΩ t).val ⊤ hle_top_comp eΩ := by
        apply (ConcreteCategory.bijective_of_isIso
          (((Scheme.Modules.pullbackComp (U_T t).val.ι σ').inv.app JΩ.sheaf).app ⊤)).1
        have hlhs : (((Scheme.Modules.pullbackComp (U_T t).val.ι σ').inv.app JΩ.sheaf).app ⊤)
            ((((Scheme.Modules.pullbackComp (U_T t).val.ι σ').hom.app JΩ.sheaf).app ⊤)
              ((U_T t).val.ι.pullbackSectionsLE ((Scheme.Modules.pullback σ').obj JΩ.sheaf)
                (U_T t).val ⊤ hι_pre eT)) =
            (U_T t).val.ι.pullbackSectionsLE ((Scheme.Modules.pullback σ').obj JΩ.sheaf)
              (U_T t).val ⊤ hι_pre eT := by
          change (((Scheme.Modules.pullbackComp (U_T t).val.ι σ').hom.app JΩ.sheaf ≫
            (Scheme.Modules.pullbackComp (U_T t).val.ι σ').inv.app JΩ.sheaf).app ⊤) _ = _
          rw [Iso.hom_inv_id_app]
          rfl
        exact hlhs.trans (Scheme.Hom.pullbackSectionsLE_comp σ' JΩ.sheaf (UΩ t).val (U_T t).val.ι
          (U_T t).val hσ'_pre.ge hι_pre eΩ).symm
      have h2 := Scheme.Hom.pullbackSectionsLE_congr ((U_T t).val.ι ≫ σ') JΩ.sheaf (UΩ t).val ⊤
        hle_top_comp hσ'_t_fac.symm eΩ
      have h3 := he_comp ()
      have h4 : (Scheme.Modules.pullbackObjUnitIso σ'_t).hom.app ⊤
            (σ'_t.pullbackSectionsLE (𝟙_ (UΩ t).val.toScheme.Modules) ⊤ ⊤ σ'_t.preimage_top.ge
              oneΩ) = oneT := by
        rw [Scheme.Hom.pullbackSectionsLE_top]
        have hunit := Scheme.Hom.pullbackObjUnitIso_hom_app_pullbackSections_ε σ'_t ⊤ 1
        simp only [Scheme.Hom.preimage_top] at hunit
        exact hunit.trans (congrArg
          (Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor (⊤ : (U_T t).val.toScheme.Opens)))
          (map_one (σ'_t.app ⊤).hom))
      have hstep1 : γ_T.hom.app ⊤
            ((U_T t).val.ι.pullbackSectionsLE ((Scheme.Modules.pullback σ').obj JΩ.sheaf)
              (U_T t).val ⊤ hι_pre eT) =
          (Scheme.Modules.pullbackObjUnitIso σ'_t).hom.app ⊤
            (e_comp.hom.app ⊤
              (((Scheme.Modules.pullbackCongr hσ'_t_fac.symm).hom.app JΩ.sheaf).app ⊤
                (((U_T t).val.ι ≫ σ').pullbackSectionsLE JΩ.sheaf (UΩ t).val ⊤ hle_top_comp eΩ))) :=
        congrArg (fun z => (Scheme.Modules.pullbackObjUnitIso σ'_t).hom.app ⊤
          (e_comp.hom.app ⊤
            (((Scheme.Modules.pullbackCongr hσ'_t_fac.symm).hom.app JΩ.sheaf).app ⊤ z))) h1
      have hstep2 : (Scheme.Modules.pullbackObjUnitIso σ'_t).hom.app ⊤
            (e_comp.hom.app ⊤
              (((Scheme.Modules.pullbackCongr hσ'_t_fac.symm).hom.app JΩ.sheaf).app ⊤
                (((U_T t).val.ι ≫ σ').pullbackSectionsLE JΩ.sheaf (UΩ t).val ⊤ hle_top_comp eΩ))) =
          (Scheme.Modules.pullbackObjUnitIso σ'_t).hom.app ⊤
            (e_comp.hom.app ⊤
              ((σ'_t ≫ (UΩ t).val.ι).pullbackSectionsLE JΩ.sheaf (UΩ t).val ⊤
                (hσ'_t_fac ▸ hle_top_comp) eΩ)) :=
        congrArg (fun z => (Scheme.Modules.pullbackObjUnitIso σ'_t).hom.app ⊤ (e_comp.hom.app ⊤ z)) h2
      have hstep3 : (Scheme.Modules.pullbackObjUnitIso σ'_t).hom.app ⊤
            (e_comp.hom.app ⊤
              ((σ'_t ≫ (UΩ t).val.ι).pullbackSectionsLE JΩ.sheaf (UΩ t).val ⊤
                (hσ'_t_fac ▸ hle_top_comp) eΩ)) =
          (Scheme.Modules.pullbackObjUnitIso σ'_t).hom.app ⊤
            (σ'_t.pullbackSectionsLE (𝟙_ (UΩ t).val.toScheme.Modules) ⊤ ⊤ σ'_t.preimage_top.ge
              oneΩ) :=
        congrArg ((Scheme.Modules.pullbackObjUnitIso σ'_t).hom.app ⊤) h3
      exact hstep1.trans (hstep2.trans (hstep3.trans h4))
    intro W' i
    let W₀ : (U_T t).val.toScheme.Opens := (U_T t).val.ι ⁻¹ᵁ W'
    have himg : (U_T t).val.ι ''ᵁ W₀ = W' := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩; exact hy
      · intro hx; exact ⟨⟨x, i.le hx⟩, hx, rfl⟩
    have hIsoRing : IsIso ((U_T t).val.ι.app W') := by
      rw [← himg]
      infer_instance
    have hbij_mod := Scheme.Hom.bijective_pullbackSections_of_le_opensRange (U_T t).val.ι
      ((Scheme.Modules.pullback σ').obj JΩ.sheaf) W' (by
        rw [Scheme.Opens.opensRange_ι]; exact i.le)
    have hbij_ring : Function.Bijective ((U_T t).val.ι.app W').hom :=
      ConcreteCategory.bijective_of_isIso ((U_T t).val.ι.app W')
    have hbij_γ : Function.Bijective (γ_T.hom.app W₀) :=
      ConcreteCategory.bijective_of_isIso (γ_T.hom.app W₀)
    have hγ_W₀ : ∀ q : Γ(T, W'),
        γ_T.hom.app W₀
          ((U_T t).val.ι.pullbackSections ((Scheme.Modules.pullback σ').obj JΩ.sheaf) W'
            (q • ((Scheme.Modules.pullback σ').obj JΩ.sheaf).presheaf.map i.op eT)) =
        (U_T t).val.ι.app W' q := by
      intro q
      rw [map_smulₛₗ, Scheme.Modules.Hom.app_smul]
      have hsec : (U_T t).val.ι.pullbackSections ((Scheme.Modules.pullback σ').obj JΩ.sheaf) W'
            (((Scheme.Modules.pullback σ').obj JΩ.sheaf).presheaf.map i.op eT) =
          ((Scheme.Modules.pullback (U_T t).val.ι).obj
            ((Scheme.Modules.pullback σ').obj JΩ.sheaf)).presheaf.map
            (homOfLE (le_top : W₀ ≤ ⊤)).op
            ((U_T t).val.ι.pullbackSectionsLE ((Scheme.Modules.pullback σ').obj JΩ.sheaf)
              (U_T t).val ⊤ hι_pre eT) := by
        have hL : (U_T t).val.ι.pullbackSections ((Scheme.Modules.pullback σ').obj JΩ.sheaf) W'
              (((Scheme.Modules.pullback σ').obj JΩ.sheaf).presheaf.map i.op eT) =
            (U_T t).val.ι.pullbackSectionsLE ((Scheme.Modules.pullback σ').obj JΩ.sheaf)
              (U_T t).val W₀ (fun _ hx => i.le hx) eT := by
          rw [← Scheme.Hom.pullbackSectionsLE_self]
          exact Scheme.Hom.pullbackSectionsLE_map (U_T t).val.ι
            ((Scheme.Modules.pullback σ').obj JΩ.sheaf) (U_T t).val W₀
            (fun _ hx => i.le hx) i le_rfl eT
        have hR := Scheme.Hom.presheaf_map_pullbackSectionsLE (U_T t).val.ι
          ((Scheme.Modules.pullback σ').obj JΩ.sheaf) (U_T t).val ⊤
          hι_pre (homOfLE (le_top : W₀ ≤ ⊤)) eT
        exact hL.trans hR.symm
      rw [hsec]
      have hnat := γ_T.hom.mapPresheaf.naturality_apply (homOfLE (le_top : W₀ ≤ ⊤)).op
        ((U_T t).val.ι.pullbackSectionsLE ((Scheme.Modules.pullback σ').obj JΩ.sheaf)
          (U_T t).val ⊤ hι_pre eT)
      simp only [Scheme.Modules.mapPresheaf_app, unop_op] at hnat
      rw [hnat, hγ_app]
      have hone : (𝟙_ (U_T t).val.toScheme.Modules).presheaf.map (homOfLE (le_top : W₀ ≤ ⊤)).op
          oneT = (1 : Γ((U_T t).val.toScheme, W₀)) := by
        dsimp only [oneT]
        rw [Scheme.Modules.sectionsFunctor_ε]
        exact map_one ((U_T t).val.toScheme.presheaf.map (homOfLE (le_top : W₀ ≤ ⊤)).op).hom
      rw [hone]
      change ((U_T t).val.ι.app W' q) * (1 : Γ((U_T t).val.toScheme, W₀)) = _
      exact mul_one _
    have hbij_comp : Function.Bijective
        ((γ_T.hom.app W₀ ∘
          (U_T t).val.ι.pullbackSections ((Scheme.Modules.pullback σ').obj JΩ.sheaf) W') ∘
          (fun q : Γ(T, W') =>
            q • ((Scheme.Modules.pullback σ').obj JΩ.sheaf).presheaf.map i.op eT)) := by
      have heq : ((γ_T.hom.app W₀ ∘
          (U_T t).val.ι.pullbackSections ((Scheme.Modules.pullback σ').obj JΩ.sheaf) W') ∘
          (fun q : Γ(T, W') =>
            q • ((Scheme.Modules.pullback σ').obj JΩ.sheaf).presheaf.map i.op eT)) =
          ((U_T t).val.ι.app W').hom := funext hγ_W₀
      rw [heq]
      exact hbij_ring
    refine ⟨fun a b h => hbij_comp.1 (congrArg (γ_T.hom.app W₀ ∘
        (U_T t).val.ι.pullbackSections ((Scheme.Modules.pullback σ').obj JΩ.sheaf) W') h),
      fun y => ?_⟩
    obtain ⟨q, hq⟩ := hbij_comp.2 (γ_T.hom.app W₀
      ((U_T t).val.ι.pullbackSections ((Scheme.Modules.pullback σ').obj JΩ.sheaf) W' y))
    exact ⟨q, (hbij_γ.comp hbij_mod).1 hq⟩
  refine ⟨(U_T t).val, ht t, sD_T, fun W' i => ?_⟩
  rw [hφT_sD, Scheme.Modules.map_smul]
  have hrW : IsUnit (T.presheaf.map i.op r_unit) := (hunit t).map (T.presheaf.map i.op).hom
  obtain ⟨u, hu⟩ := hrW
  have hmul_bij : Function.Bijective (fun q : Γ(T, W') => q * T.presheaf.map i.op r_unit) := by
    refine ⟨fun a b h => ?_, fun y => ⟨y * (u⁻¹ : Γ(T, W')ˣ).val, ?_⟩⟩
    · dsimp only at h
      have h' := congrArg (fun x : Γ(T, W') => x * (u⁻¹ : Γ(T, W')ˣ).val) h
      simpa only [← hu, mul_assoc, Units.mul_inv, mul_one] using h'
    · simp only [← hu, mul_assoc, Units.inv_mul, mul_one]
  have heq : (fun q : Γ(T, W') => q • (T.presheaf.map i.op r_unit •
      ((Scheme.Modules.pullback σ').obj JΩ.sheaf).presheaf.map i.op eT)) =
      (fun q : Γ(T, W') => q • ((Scheme.Modules.pullback σ').obj JΩ.sheaf).presheaf.map i.op eT) ∘
        (fun q : Γ(T, W') => q * T.presheaf.map i.op r_unit) := by
    funext q
    simp [mul_smul]
  rw [heq]
  exact (heT_basis W' i).comp hmul_bij

end HodgeAtoms
