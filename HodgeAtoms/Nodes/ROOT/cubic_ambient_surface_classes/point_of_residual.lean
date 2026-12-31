module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics
public import HodgeAtoms.Nodes.«def».cubic_fourfold.analytic_transport.biholomorphism_public.IsCubicFormPoint
public import Mathlib.Topology.Baire.Lemmas
public import TauCeti.RingTheory.MvPolynomial.Finrank
public import TauCeti.AlgebraicGeometry.RationalPoint.Image

import HodgeAtoms.Nodes.«def».cubic_fourfold.analytic_transport.biholomorphism_public.IsCubicFormPoint.api
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Baire.CompleteMetrizable
import Other.Analysis.Complex.Polynomial.Complement
import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison
import TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Basic

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomogeneousLocalization Topology

namespace HodgeAtoms

/-- A nonempty Zariski open set of the smooth-cubic parameter space contains the point of a cubic
form whose coefficient vector lies in a given nonempty open set and a given residual set. -/
@[blueprint "cubic_point_of_residual"]
theorem exists_point_of_residual
    (O : Set («def.parameter_space_of_cubics».2.1.toScheme)) (hO : IsOpen O) (hne : O.Nonempty)
    (U Good : Set ({d : Fin 6 →₀ ℕ // d.degree = 3} → ℂ)) (hU : IsOpen U) (hUne : U.Nonempty)
    (hG : Good ∈ residual ({d : Fin 6 →₀ ℕ // d.degree = 3} → ℂ)) :
    ∃ a ∈ U ∩ Good,
      ∃ (hhom : ((TauCeti.homogeneousMonomialBasis (σ := Fin 6) (R := ℂ) 3).equivFun.symm a :
            MvPolynomial (Fin 6) ℂ) ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
        (b : ComplexPoint (Over.mk
          («def.parameter_space_of_cubics».2.1.ι ≫ «def.parameter_space_of_cubics».1.hom))),
        IsCubicFormPoint _ hhom (b.left ≫ «def.parameter_space_of_cubics».2.1.ι) ∧
          Point.underlying b ∈ O := by
  classical
  let P := «def.parameter_space_of_cubics»
  let B := P.2.1.toScheme
  let base : B ⟶ Spec (CommRingCat.of ℂ) := P.2.1.ι ≫ P.1.hom
  -- Take a standard projective chart through a point of the open set.
  obtain ⟨y, hy⟩ := hne
  let J := {d : Fin 6 →₀ ℕ // d.degree = 3}
  let : Fintype J := Fintype.ofFinite J
  let M := ↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3) →ₗ[ℂ] ℂ
  let q : Module.Basis J ℂ M :=
    (TauCeti.homogeneousMonomialBasis (σ := Fin 6) (R := ℂ) 3).dualBasis
  let A := TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ M
  let x (j : J) := SymmetricAlgebra.ι ℂ M (q j)
  let hx (j : J) : x j ∈ A 1 := TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule ℂ M _
  have hcover : (⨆ j, Proj.basicOpen A (x j)) = ⊤ :=
    TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top ℂ M q q.span_eq
  have hycover : P.2.1.ι y ∈ (⨆ j, Proj.basicOpen A (x j)) := by
    rw [hcover]
    trivial
  obtain ⟨j, hj⟩ := (TopologicalSpace.Opens.mem_iSup.mp hycover)
  let R := Away A (x j)
  let g : Spec (CommRingCat.of R) ⟶ P.1.left := Proj.awayι A (x j) (hx j) one_pos
  have : IsOpenImmersion g :=
    inferInstanceAs (IsOpenImmersion (Proj.awayι A (x j) (hx j) one_pos))
  have hgy : P.2.1.ι y ∈ Set.range g := by
    change P.2.1.ι y ∈ (Proj.awayι A (x j) (hx j) one_pos).opensRange
    rw [Proj.opensRange_awayι]
    exact hj
  -- A nonempty principal open inside the inverse image of the open set.
  obtain ⟨a, ha, hsub⟩ : ∃ a : R, a ≠ 0 ∧
      (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum R)) ⊆ g ⁻¹' (P.2.1.ι '' O) := by
    obtain ⟨w, hw⟩ := hgy
    have hwO : g w ∈ P.2.1.ι '' O := ⟨y, hy, hw.symm⟩
    have hopen' := (P.2.1.ι.isOpenEmbedding.isOpenMap _ hO).preimage g.continuous
    obtain ⟨_, ⟨a, rfl⟩, ha, hsub⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hwO hopen'
    refine ⟨a, ?_, hsub⟩
    intro hzero
    exact (PrimeSpectrum.mem_basicOpen a w).mp ha (hzero.symm ▸ w.asIdeal.zero_mem)
  obtain ⟨n, s, hs, hsne, he⟩ : ∃ (n : ℕ) (s : SymmetricAlgebra ℂ M)
      (hs : s ∈ A (n • (1 : ℕ))), s ≠ 0 ∧ Away.mk A (hx j) n s hs = a := by
    obtain ⟨n, s, hs, he⟩ := Away.mk_surjective A (hx j) a
    refine ⟨n, s, hs, ?_, he⟩
    intro hzero
    apply ha
    rw [← he]
    apply HomogeneousLocalization.val_injective
    simp only [Away.val_mk, val_zero, hzero, Localization.mk_zero]
  let e := SymmetricAlgebra.equivMvPolynomial q
  let S : Set (J → ℂ) := {v | MvPolynomial.eval v (e s) ≠ 0}
  let T : Set (J → ℂ) := {v | MvPolynomial.eval v (e (x j)) ≠ 0}
  have hSopen : IsOpen S := isOpen_ne_fun (MvPolynomial.continuous_eval (e s)) continuous_const
  have hSdense : Dense S :=
    (e s).dense_complex_nonzero (fun h => hsne (e.injective (h.trans (map_zero e).symm)))
  have hTopen : IsOpen T :=
    isOpen_ne_fun (MvPolynomial.continuous_eval (e (x j))) continuous_const
  have hxne : e (x j) ≠ 0 := by
    simp [e, x, SymmetricAlgebra.equivMvPolynomial_ι]
  have hTdense : Dense T := (e (x j)).dense_complex_nonzero hxne
  have hW : ((U ∩ S) ∩ T).Nonempty :=
    hTdense.inter_open_nonempty _ (hU.inter hSopen) (hSdense.inter_open_nonempty U hU hUne)
  obtain ⟨v, ⟨⟨hvU, hvS⟩, hvx⟩, hvG⟩ :=
    (dense_of_mem_residual hG).inter_open_nonempty _ ((hU.inter hSopen).inter hTopen) hW
  let φ : SymmetricAlgebra ℂ M →ₐ[ℂ] ℂ := (MvPolynomial.aeval v).comp e.toAlgHom
  have hφ : IsUnit (φ (x j)) := isUnit_iff_ne_zero.mpr (by
    simpa [φ, MvPolynomial.aeval_eq_eval] using
      (show MvPolynomial.eval v (e (x j)) ≠ 0 from hvx))
  let α : R →+* ℂ := Away.lift A φ.toRingHom hφ
  have hα : α a ≠ 0 := by
    rw [← he]
    dsimp only [α]
    rw [Away.lift_mk]
    apply mul_ne_zero
    · simpa [φ, MvPolynomial.aeval_eq_eval] using
        (show MvPolynomial.eval v (e s) ≠ 0 from hvS)
    · exact Units.ne_zero _
  let z : Spec (CommRingCat.of ℂ) ⟶ Spec (CommRingCat.of R) :=
    Spec.map (CommRingCat.ofHom α)
  let c := IsLocalRing.closedPoint ℂ
  have hzO : g (z c) ∈ P.2.1.ι '' O := by
    apply hsub
    change a ∉ (z c).asIdeal
    change α a ∉ IsLocalRing.maximalIdeal ℂ
    rw [IsLocalRing.maximalIdeal_eq_bot]
    exact fun h => hα (Ideal.mem_bot.mp h)
  have hzB : Set.range (z ≫ g) ⊆ Set.range P.2.1.ι := by
    rintro _ ⟨c', rfl⟩
    rw [Subsingleton.elim c' c]
    change g (z c) ∈ Set.range P.2.1.ι
    exact Set.image_subset_range _ _ hzO
  let b₀ := IsOpenImmersion.lift P.2.1.ι (z ≫ g) hzB
  have hb₀ : b₀ ≫ P.2.1.ι = z ≫ g := IsOpenImmersion.lift_fac _ _ _
  have hsec : g ≫ P.1.hom = Spec.map (CommRingCat.ofHom
      ((HomogeneousLocalization.fromZeroRingHom A (Submonoid.powers (x j))).comp
        (algebraMap ℂ (A 0)))) :=
    TauCeti.SymmetricAlgebra.awayι_projToSpec ℂ M (hx j) one_pos
  have hzsec : (z ≫ g) ≫ P.1.hom = 𝟙 _ := by
    rw [Category.assoc, hsec, ← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext r
    change α (HomogeneousLocalization.fromZeroRingHom A _ (algebraMap ℂ (A 0) r)) = r
    rw [← HomogeneousLocalization.algebraMap_eq, Away.lift_algebraMap]
    exact φ.commutes r
  have hbbase : b₀ ≫ base = 𝟙 _ := by
    rw [show base = P.2.1.ι ≫ P.1.hom from rfl, ← Category.assoc, hb₀]
    exact hzsec
  have hmem : b₀ c ∈ O := by
    obtain ⟨w, hw, hw'⟩ := hzO
    have hh : P.2.1.ι (b₀ c) = g (z c) :=
      congrArg (fun f : Spec (CommRingCat.of ℂ) ⟶ P.1.left => f c) hb₀
    exact (P.2.1.ι.isOpenEmbedding.injective (hh.trans hw'.symm)).symm ▸ hw
  let F := (TauCeti.homogeneousMonomialBasis (σ := Fin 6) (R := ℂ) 3).equivFun.symm v
  have hφF : φ = SymmetricAlgebra.lift (LinearMap.applyₗ (R := ℂ) (M₂ := ℂ) F) := by
    apply SymmetricAlgebra.algHom_ext
    refine q.ext fun k => ?_
    have h1 : φ (SymmetricAlgebra.ι ℂ M (q k)) = v k := by
      simp [φ, e]
    have h2 : q k F = v k := by
      change (TauCeti.homogeneousMonomialBasis (σ := Fin 6) (R := ℂ) 3).dualBasis k F = v k
      rw [Module.Basis.dualBasis_apply, ← Module.Basis.equivFun_apply]
      exact congrFun
        ((TauCeti.homogeneousMonomialBasis (σ := Fin 6) (R := ℂ) 3).equivFun.apply_symm_apply v) k
    change φ (SymmetricAlgebra.ι ℂ M (q k)) =
      SymmetricAlgebra.lift (LinearMap.applyₗ (R := ℂ) (M₂ := ℂ) F)
        (SymmetricAlgebra.ι ℂ M (q k))
    rw [h1, SymmetricAlgebra.lift_ι_apply, LinearMap.applyₗ_apply_apply, h2]
  have hpoint : IsCubicFormPoint F.1 F.2 (z ≫ g) := by
    refine IsCubicFormPoint.of_section_and_ideal _ _ _ ⟨hzsec, fun d t ht => ?_⟩
    change t ∈ (show ProjectiveSpectrum A from g (z c)).asHomogeneousIdeal ↔
      SymmetricAlgebra.lift (LinearMap.applyₗ (R := ℂ) (M₂ := ℂ) F) t = 0
    rw [← hφF]
    let pt : ProjectiveSpectrum A := g (z c)
    change t ∈ pt.asHomogeneousIdeal ↔ φ t = 0
    have key : ∀ (m : ℕ) (u : SymmetricAlgebra ℂ M) (_ : u ∈ A m), 0 < m →
        (u ∈ pt.asHomogeneousIdeal ↔ φ u = 0) := by
      intro m u hu hm
      have hpre := Proj.awayι_preimage_basicOpen A (hx j) one_pos hu hm
      have hiff : g (z c) ∈ Proj.basicOpen A u ↔
          z c ∈ PrimeSpectrum.basicOpen (Away.isLocalizationElem (hx j) hu) := by
        rw [← hpre]
        rfl
      have hz : Away.isLocalizationElem (hx j) hu ∈ (z c).asIdeal ↔ φ u = 0 := by
        change α (Away.isLocalizationElem (hx j) hu) ∈ IsLocalRing.maximalIdeal ℂ ↔ _
        rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot]
        dsimp only [α, Away.isLocalizationElem]
        rw [Away.lift_mk, Units.mul_left_eq_zero, pow_one]
        rfl
      have hnot : u ∉ pt.asHomogeneousIdeal ↔
          Away.isLocalizationElem (hx j) hu ∉ (z c).asIdeal := hiff
      exact (not_iff_not.mp hnot).trans hz
    have hxj : x j ∉ pt.asHomogeneousIdeal := by
      rw [key 1 (x j) (hx j) one_pos]
      exact hφ.ne_zero
    have htx := key (d + 1) (t * x j) (SetLike.mul_mem_graded ht (hx j)) (Nat.succ_pos d)
    rw [map_mul, mul_eq_zero, or_iff_left hφ.ne_zero] at htx
    rw [← htx]
    exact ⟨fun h => Ideal.mul_mem_right _ _ h, fun h => (pt.isPrime.mem_or_mem h).resolve_right hxj⟩
  refine ⟨v, ⟨hvU, hvG⟩, F.2, Over.homMk b₀ hbbase, ?_, hmem⟩
  exact (congrArg (IsCubicFormPoint F.1 F.2) hb₀).mpr hpoint

end HodgeAtoms
