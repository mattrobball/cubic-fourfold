module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.parameter_space_of_cubics
public import HodgeAtoms.Nodes.«def».cubic_fourfold.analytic_transport.biholomorphism_public.IsCubicFormPoint
import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Coalgebra.Hom
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import TauCeti.RingTheory.RegularLocalRing.Basic

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- Every complex point of the smooth-cubic parameter scheme is the point `[F]` of a nonzero
homogeneous cubic form `F` in six variables. -/
@[blueprint "cubic_parameter_point_form"]
theorem exists_cubicFormPoint_of_parameterPoint
    (b : ComplexPoint (Over.mk
      («def.parameter_space_of_cubics».2.1.ι ≫ «def.parameter_space_of_cubics».1.hom))) :
    ∃ (F : MvPolynomial (Fin 6) ℂ) (_ : F ≠ 0)
      (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3),
      IsCubicFormPoint F hhom (b.left ≫ «def.parameter_space_of_cubics».2.1.ι) := by
  let V := ↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
  let Vdual := V →ₗ[ℂ] ℂ
  let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ Vdual
  let : GradedRing 𝒜 := TauCeti.SymmetricAlgebra.gradedAlgebra ℂ Vdual
  let PV := «def.parameter_space_of_cubics.projective_space_of_forms»
  let p : Spec (CommRingCat.of ℂ) ⟶ Proj 𝒜 :=
    b.left ≫ «def.parameter_space_of_cubics».2.1.ι
  have hp_sec : p ≫ PV.hom = 𝟙 _ := by
    change (b.left ≫ «def.parameter_space_of_cubics».2.1.ι) ≫
      «def.parameter_space_of_cubics».1.hom = 𝟙 _
    rw [Category.assoc]
    exact b.w
  let y : Proj 𝒜 := p.base (IsLocalRing.closedPoint ℂ)
  -- Step 1: Find a linear form `ψ₀ : Vdual` not vanishing at `y`.
  have hψ₀ : ∃ ψ₀ : Vdual, y ∈ Proj.basicOpen 𝒜 (SymmetricAlgebra.ι ℂ Vdual ψ₀) := by
    have htop := TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top ℂ Vdual id (by simp)
    have hy : y ∈ (⊤ : (Proj 𝒜).Opens) := trivial
    rw [← htop, TopologicalSpace.Opens.mem_iSup] at hy
    exact hy
  obtain ⟨ψ₀, hy₀⟩ := hψ₀
  let f₀ : SymmetricAlgebra ℂ Vdual := SymmetricAlgebra.ι ℂ Vdual ψ₀
  have hf₀ : f₀ ∈ 𝒜 1 := TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule ℂ Vdual ψ₀
  -- Step 2: Lift `p` into the affine chart `Spec (Away 𝒜 f₀)` and get `φ : Away 𝒜 f₀ →+* ℂ`.
  have hrange : Set.range p ⊆ (Proj.awayι 𝒜 f₀ hf₀ one_pos).opensRange := by
    have hpre : p ⁻¹ᵁ (Proj.awayι 𝒜 f₀ hf₀ one_pos).opensRange = ⊤ :=
      Scheme.preimage_eq_top_of_closedPoint_mem p (by
        rw [Proj.opensRange_awayι]
        exact hy₀)
    rintro _ ⟨z, rfl⟩
    have hz : z ∈ p ⁻¹ᵁ (Proj.awayι 𝒜 f₀ hf₀ one_pos).opensRange := by
      rw [hpre]
      trivial
    exact hz
  let p' : Spec (CommRingCat.of ℂ) ⟶ Spec (CommRingCat.of (HomogeneousLocalization.Away 𝒜 f₀)) :=
    IsOpenImmersion.lift (Proj.awayι 𝒜 f₀ hf₀ one_pos) p hrange
  have hp' : p' ≫ Proj.awayι 𝒜 f₀ hf₀ one_pos = p :=
    IsOpenImmersion.lift_fac (Proj.awayι 𝒜 f₀ hf₀ one_pos) p hrange
  let φ : HomogeneousLocalization.Away 𝒜 f₀ →+* ℂ := (Spec.fullyFaithful.preimage p').unop.hom
  have hφ_map : Spec.map (CommRingCat.ofHom φ) = p' := by
    exact Spec.fullyFaithful.map_preimage p'
  -- Step 3: `φ` is the identity on scalars `ℂ`.
  have hφ_fromZero : ∀ c : ℂ,
      φ ((HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers f₀))
        (algebraMap ℂ (𝒜 0) c)) = c := by
    have hspec : Spec.map (CommRingCat.ofHom
        (φ.comp ((HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers f₀)).comp
          (algebraMap ℂ (𝒜 0))))) = Spec.map (𝟙 (CommRingCat.of ℂ)) := by
      rw [Spec.map_id, CommRingCat.ofHom_comp, Spec.map_comp, hφ_map,
        ← TauCeti.SymmetricAlgebra.awayι_projToSpec ℂ Vdual hf₀ one_pos, ← Category.assoc, hp']
      exact hp_sec
    have hring : CommRingCat.ofHom
        (φ.comp ((HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers f₀)).comp
          (algebraMap ℂ (𝒜 0)))) = 𝟙 (CommRingCat.of ℂ) :=
      Quiver.Hom.op_inj (Spec.fullyFaithful.map_injective hspec)
    intro c
    exact congrArg (fun f : CommRingCat.of ℂ ⟶ CommRingCat.of ℂ => f.hom c) hring
  have hφ_scalar : ∀ c : ℂ,
      φ (HomogeneousLocalization.Away.mk 𝒜 hf₀ 0 (algebraMap ℂ (SymmetricAlgebra ℂ Vdual) c)
        (by rw [zero_smul]; exact SetLike.algebraMap_mem_graded 𝒜 c)) = c := by
    intro c
    have hmk : HomogeneousLocalization.Away.mk 𝒜 hf₀ 0 (algebraMap ℂ (SymmetricAlgebra ℂ Vdual) c)
        (by rw [zero_smul]; exact SetLike.algebraMap_mem_graded 𝒜 c) =
        HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers f₀) (algebraMap ℂ (𝒜 0) c) := by
      ext
      change Localization.mk (algebraMap ℂ (SymmetricAlgebra ℂ Vdual) c) ⟨f₀ ^ 0, _⟩ =
        Localization.mk ((algebraMap ℂ (𝒜 0) c : SymmetricAlgebra ℂ Vdual)) ⟨1, _⟩
      rw [SetLike.GradeZero.coe_algebraMap]
      congr 1
      exact Subtype.ext (pow_zero f₀)
    rw [hmk]
    exact hφ_fromZero c
  -- Helper identities for `Away.mk 𝒜 hf₀`.
  have hmk_add : ∀ (d : ℕ) (a b : SymmetricAlgebra ℂ Vdual)
      (ha : a ∈ 𝒜 (d • 1)) (hb : b ∈ 𝒜 (d • 1)),
      HomogeneousLocalization.Away.mk 𝒜 hf₀ d (a + b) (add_mem ha hb) =
        HomogeneousLocalization.Away.mk 𝒜 hf₀ d a ha +
          HomogeneousLocalization.Away.mk 𝒜 hf₀ d b hb := by
    intro d a b ha hb
    ext
    simp [HomogeneousLocalization.val_add, Localization.add_mk_self]
  have hmk_mul : ∀ (d₁ d₂ : ℕ) (a b : SymmetricAlgebra ℂ Vdual)
      (ha : a ∈ 𝒜 (d₁ • 1)) (hb : b ∈ 𝒜 (d₂ • 1)),
      HomogeneousLocalization.Away.mk 𝒜 hf₀ (d₁ + d₂) (a * b)
          (by rw [add_smul]; exact SetLike.mul_mem_graded ha hb) =
        HomogeneousLocalization.Away.mk 𝒜 hf₀ d₁ a ha *
          HomogeneousLocalization.Away.mk 𝒜 hf₀ d₂ b hb := by
    intro d₁ d₂ a b ha hb
    ext
    simp [HomogeneousLocalization.val_mul, Localization.mk_mul, pow_add]
  -- Step 4: Define the linear functional `L : Vdual →ₗ[ℂ] ℂ` and recover `F ∈ V`.
  let L : Vdual →ₗ[ℂ] ℂ :=
    { toFun := fun ψ => φ (HomogeneousLocalization.Away.mk 𝒜 hf₀ 1
        (SymmetricAlgebra.ι ℂ Vdual ψ)
        (by rw [one_smul]; exact TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule ℂ Vdual ψ))
      map_add' := fun ψ₁ ψ₂ => by
        have h1 : HomogeneousLocalization.Away.mk 𝒜 hf₀ 1 (SymmetricAlgebra.ι ℂ Vdual (ψ₁ + ψ₂))
            (by rw [one_smul]; exact TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule ℂ Vdual _) =
            HomogeneousLocalization.Away.mk 𝒜 hf₀ 1 (SymmetricAlgebra.ι ℂ Vdual ψ₁)
              (by rw [one_smul]; exact TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule ℂ Vdual _) +
            HomogeneousLocalization.Away.mk 𝒜 hf₀ 1 (SymmetricAlgebra.ι ℂ Vdual ψ₂)
              (by rw [one_smul]; exact TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule ℂ Vdual _) := by
          simpa only [map_add] using hmk_add 1 (SymmetricAlgebra.ι ℂ Vdual ψ₁)
            (SymmetricAlgebra.ι ℂ Vdual ψ₂)
            (by rw [one_smul]; exact TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule ℂ Vdual _)
            (by rw [one_smul]; exact TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule ℂ Vdual _)
        rw [h1, map_add]
      map_smul' := fun c ψ => by
        simp only [RingHom.id_apply, smul_eq_mul]
        have h1 : HomogeneousLocalization.Away.mk 𝒜 hf₀ 1 (SymmetricAlgebra.ι ℂ Vdual (c • ψ))
            (by rw [one_smul]; exact TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule ℂ Vdual _) =
            HomogeneousLocalization.Away.mk 𝒜 hf₀ 0 (algebraMap ℂ (SymmetricAlgebra ℂ Vdual) c)
              (by rw [zero_smul]; exact SetLike.algebraMap_mem_graded 𝒜 c) *
            HomogeneousLocalization.Away.mk 𝒜 hf₀ 1 (SymmetricAlgebra.ι ℂ Vdual ψ)
              (by rw [one_smul]; exact TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule ℂ Vdual _) := by
          have hm := hmk_mul 0 1 (algebraMap ℂ (SymmetricAlgebra ℂ Vdual) c)
            (SymmetricAlgebra.ι ℂ Vdual ψ)
            (by rw [zero_smul]; exact SetLike.algebraMap_mem_graded 𝒜 c)
            (by rw [one_smul]; exact TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule ℂ Vdual ψ)
          simpa only [zero_add, map_smul, Algebra.smul_def] using hm
        rw [h1, map_mul, hφ_scalar] }
  have hLψ₀ : L ψ₀ = 1 := by
    have h1 : HomogeneousLocalization.Away.mk 𝒜 hf₀ 1 f₀
        (by rw [one_smul]; exact hf₀) = 1 := by
      ext
      simp [HomogeneousLocalization.val_one]
    change φ (HomogeneousLocalization.Away.mk 𝒜 hf₀ 1 f₀ _) = 1
    rw [h1, map_one]
  have : Module.Finite ℂ V := by
    refine Module.Finite.of_fg_top ?_
    let S : Finset (Fin 6 → Fin 4) := Finset.univ.filter fun g => ∑ i, (g i : ℕ) = 3
    let emb : {g // g ∈ S} → V := fun g =>
      ⟨MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i => (g.1 i : ℕ)) 1, by
        rw [MvPolynomial.mem_homogeneousSubmodule]
        refine MvPolynomial.isHomogeneous_monomial 1 ?_
        have hg := (Finset.mem_filter.mp g.2).2
        rw [Finsupp.degree_apply, Finset.sum_subset (Finset.subset_univ _)
          (fun i _ hi => Finsupp.notMem_support_iff.mp hi)]
        exact hg⟩
    refine ⟨Finset.univ.image emb, eq_top_iff.mpr fun x _ => ?_⟩
    have hx : x.1 = ∑ d ∈ x.1.support,
        x.1.coeff d • MvPolynomial.monomial d (1 : ℂ) := by
      conv_lhs => rw [x.1.as_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    have hmem_deg : ∀ d ∈ x.1.support, ∑ i : Fin 6, d i = 3 := by
      intro d hd
      have hdeg := x.2 (MvPolynomial.mem_support_iff.mp hd)
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hdeg
    have hsub : x = ∑ d ∈ x.1.support.attach,
        x.1.coeff d.1 •
          (⟨MvPolynomial.monomial d.1 1, by
            rw [MvPolynomial.mem_homogeneousSubmodule]
            refine MvPolynomial.isHomogeneous_monomial 1 ?_
            rw [Finsupp.degree_eq_weight_one]
            exact x.2 (MvPolynomial.mem_support_iff.mp d.2)⟩ : V) := by
      apply Subtype.ext
      conv_lhs => rw [hx]
      simp only [Submodule.coe_sum, SetLike.val_smul]
      exact (Finset.sum_attach x.1.support
        (fun d => x.1.coeff d • MvPolynomial.monomial d (1 : ℂ))).symm
    rw [hsub]
    refine Submodule.sum_mem _ fun d _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    have hdeg := hmem_deg d.1 d.2
    let g : Fin 6 → Fin 4 := fun i => ⟨d.1 i, by
      have hi : d.1 i ≤ ∑ j : Fin 6, d.1 j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega⟩
    have hgS : g ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdeg⟩
    refine Finset.mem_image.mpr ⟨⟨g, hgS⟩, Finset.mem_univ _, ?_⟩
    apply Subtype.ext
    have hdeg_eq : (Finsupp.equivFunOnFinite.symm fun i => (g i : ℕ)) = d.1 := by
      ext i
      rfl
    change MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i => (g i : ℕ)) 1 =
      MvPolynomial.monomial d.1 1
    rw [hdeg_eq]
  let v : V := (Module.evalEquiv ℂ V).symm L
  have hv_apply : ∀ ψ : Vdual, ψ v = L ψ := by
    intro ψ
    have h := LinearMap.congr_fun ((Module.evalEquiv ℂ V).apply_symm_apply L) ψ
    exact h
  refine ⟨v.1, ?_, v.2, hp_sec, ?_⟩
  · intro h0
    have hv0 : v = 0 := Subtype.ext h0
    have := hv_apply ψ₀
    rw [hv0, map_zero, hLψ₀] at this
    exact zero_ne_one this
  · -- Step 5: Match `φ (Away.mk 𝒜 hf₀ d s _)` with `SymmetricAlgebra.lift (applyₗ v) s`.
    have hφ_eq : ∀ (d : ℕ) (s : SymmetricAlgebra ℂ Vdual) (hs : s ∈ 𝒜 d),
        φ (HomogeneousLocalization.Away.mk 𝒜 hf₀ d s (by rw [smul_eq_mul, mul_one]; exact hs)) =
          SymmetricAlgebra.lift (LinearMap.applyₗ (R := ℂ) (M₂ := ℂ) v) s := by
      intro d s hs
      induction hs using Submodule.pow_induction_on_left' with
      | algebraMap r =>
        rw [AlgHom.commutes]
        exact hφ_scalar r
      | add x y i hx hy ihx ihy =>
        have hadd := hmk_add i x y
          (by rw [smul_eq_mul, mul_one]; exact hx)
          (by rw [smul_eq_mul, mul_one]; exact hy)
        rw [hadd, map_add, map_add, ihx, ihy]
      | mem_mul m hm i x hx ih =>
        obtain ⟨ψ, rfl⟩ := hm
        have hψ1 : SymmetricAlgebra.ι ℂ Vdual ψ ∈ 𝒜 (1 • 1) := by
          rw [one_smul]
          exact TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule ℂ Vdual ψ
        have hxi : x ∈ 𝒜 (i • 1) := by
          rw [smul_eq_mul, mul_one]
          exact hx
        have hmul := hmk_mul 1 i (SymmetricAlgebra.ι ℂ Vdual ψ) x hψ1 hxi
        have hmul' : HomogeneousLocalization.Away.mk 𝒜 hf₀ (i + 1)
            (SymmetricAlgebra.ι ℂ Vdual ψ * x)
            (by
              rw [smul_eq_mul, mul_one, add_comm]
              exact SetLike.mul_mem_graded
                (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule ℂ Vdual ψ) hx) =
            HomogeneousLocalization.Away.mk 𝒜 hf₀ 1 (SymmetricAlgebra.ι ℂ Vdual ψ) hψ1 *
            HomogeneousLocalization.Away.mk 𝒜 hf₀ i x hxi := by
          simpa only [add_comm 1 i] using hmul
        rw [hmul', map_mul, map_mul, ih, SymmetricAlgebra.lift_ι_apply, LinearMap.applyₗ_apply_apply]
        change L ψ * _ = ψ v * _
        rw [hv_apply ψ]
    -- Step 6: Connect membership in `y.asHomogeneousIdeal` with vanishing under `φ`.
    intro d s hs
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · obtain ⟨c, hc⟩ : ∃ c : ℂ, s = algebraMap ℂ (SymmetricAlgebra ℂ Vdual) c := by
        refine ⟨TauCeti.SymmetricAlgebra.homogeneousSubmoduleZeroEquiv ℂ Vdual ⟨s, hs⟩, ?_⟩
        have h := (TauCeti.SymmetricAlgebra.homogeneousSubmoduleZeroEquiv ℂ Vdual).symm_apply_apply
          ⟨s, hs⟩
        have hval := congrArg Subtype.val h
        simpa only [TauCeti.SymmetricAlgebra.coe_homogeneousSubmoduleZeroEquiv_symm_apply] using
          hval.symm
      subst hc
      rw [AlgHom.commutes]
      simp only [Algebra.algebraMap_self, RingHom.id_apply]
      constructor
      · intro hmem
        by_contra hc0
        have hu : IsUnit (algebraMap ℂ (SymmetricAlgebra ℂ Vdual) c) :=
          (isUnit_iff_ne_zero.mpr hc0).map _
        exact y.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem hu)
      · rintro rfl
        simp
    · let q : PrimeSpectrum (HomogeneousLocalization.Away 𝒜 f₀) :=
        p'.base (IsLocalRing.closedPoint ℂ)
      have hyq : (Proj.awayι 𝒜 f₀ hf₀ one_pos).base q = y := by
        change (p' ≫ Proj.awayι 𝒜 f₀ hf₀ one_pos).base (IsLocalRing.closedPoint ℂ) = y
        rw [hp']
      have hq_comap : q = PrimeSpectrum.comap φ (IsLocalRing.closedPoint ℂ) := by
        change p'.base (IsLocalRing.closedPoint ℂ) = _
        rw [← hφ_map]
        rfl
      have hiff_not : s ∉ y.asHomogeneousIdeal ↔
          HomogeneousLocalization.Away.isLocalizationElem hf₀ hs ∉ q.asIdeal := by
        have hpre := Proj.awayι_preimage_basicOpen 𝒜 hf₀ one_pos hs hd
        have hmem : y ∈ Proj.basicOpen 𝒜 s ↔
            q ∈ PrimeSpectrum.basicOpen (HomogeneousLocalization.Away.isLocalizationElem hf₀ hs) := by
          rw [← hpre, ← hyq]
          rfl
        simpa [Proj.mem_basicOpen, PrimeSpectrum.mem_basicOpen] using hmem
      have hiff : s ∈ y.asHomogeneousIdeal ↔
          HomogeneousLocalization.Away.isLocalizationElem hf₀ hs ∈ q.asIdeal :=
        not_iff_not.mp hiff_not
      have hloc_eq : HomogeneousLocalization.Away.isLocalizationElem hf₀ hs =
          HomogeneousLocalization.Away.mk 𝒜 hf₀ d s (by rw [smul_eq_mul, mul_one]; exact hs) := by
        ext
        simp [HomogeneousLocalization.Away.isLocalizationElem]
      change s ∈ y.asHomogeneousIdeal ↔
        SymmetricAlgebra.lift (LinearMap.applyₗ (R := ℂ) (M₂ := ℂ) v) s = 0
      rw [hiff, hloc_eq, hq_comap]
      change φ (HomogeneousLocalization.Away.mk 𝒜 hf₀ d s _) ∈
          IsLocalRing.maximalIdeal ℂ ↔ _
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_ne_zero, not_not, hφ_eq d s hs]

end HodgeAtoms
