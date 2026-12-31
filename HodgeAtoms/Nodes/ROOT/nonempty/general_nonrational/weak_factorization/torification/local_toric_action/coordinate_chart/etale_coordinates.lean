module

public import HodgeAtoms.Nodes.«def».gm_weight_function
public import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import Hironaka.Algebra.RegularSmooth.SchemeForms
import Hironaka.Scheme.Smooth.EtaleCoordinates
import Hironaka.Scheme.Smooth.EtaleLocal
import Hironaka.Scheme.Smooth.DifferentialBasis
import Hironaka.Scheme.Smooth.Adapted
import Hironaka.Scheme.Smooth.BlowUpSmoothChart
import HodgeAtoms.Nodes.«def».gm_weight_function.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.unit_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.weight_grading
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.homogeneous_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.cotangent_localization

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti.DiagonalizableGroup IsLocalRing
open scoped CategoryTheory.MonObj TensorProduct KaehlerDifferential

namespace HodgeAtoms

universe u

variable (K : Type u) [Field K]

local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝔾" => Grp.X (multiplicativeGroupScheme K)

/-- Two morphisms to affine space over a field agree if they do over the field and on
coordinates. -/
theorem hom_affineSpace_ext {T : Scheme.{u}} {n : ℕ}
    {a b : T ⟶ Spec (CommRingCat.of (MvPolynomial (Fin n) K))}
    (h : a ≫ Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin n) K))) =
      b ≫ Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin n) K))))
    (hX : ∀ i, a.appTop ((Scheme.ΓSpecIso _).inv (MvPolynomial.X i)) =
      b.appTop ((Scheme.ΓSpecIso _).inv (MvPolynomial.X i))) : a = b := by
  refine ext_of_isAffine ?_
  rw [← cancel_epi (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin n) K))).inv]
  ext1
  refine MvPolynomial.ringHom_ext (fun c => ?_) hX
  have h1 := ConcreteCategory.congr_hom (congrArg Scheme.Hom.appTop h)
    ((Scheme.ΓSpecIso (CommRingCat.of K)).inv c)
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
    CommRingCat.comp_apply] at h1
  have h2 := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality
    (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin n) K)))) c
  rw [CommRingCat.comp_apply, CommRingCat.comp_apply] at h2
  rw [← h2] at h1
  exact h1

/-- Étale coordinates of pure weight. Let `V` be an affine smooth scheme of relative dimension `n`
over a field of characteristic zero, with an action of `𝔾ₘ` and an affine good quotient, and `q` a
rational point such that the weights of the functions which do not vanish at `q` are closed under
negation. There are functions `z i` of weight `w i`, for `i : Fin n`, which define a morphism to
affine space étale near `q`. Either all functions of nonzero weight vanish at `q`, and so do all
`z i`; or the weights of the functions not vanishing at `q` are multiples of some `k ≠ 0`, and
exactly one `z i` does not vanish at `q`, of weight `k`. -/
theorem exists_etale_weighted_coordinates [CharZero K] (V Q : Over 𝐒) [IsAffine V.left]
    [IsAffine Q.left] [ModObj 𝔾 V] (π : V ⟶ Q)
    (hinv : (γ[𝔾, V]).left ≫ π.left = (snd 𝔾 V).left ≫ π.left)
    (hgood : affineGoodQuotient 𝔾 V Q inferInstance π (by ext; exact hinv))
    (n : ℕ) [SmoothOfRelativeDimension n V.hom] (q : 𝟙_ (Over 𝐒) ⟶ V)
    (hq : ∀ d a, IsWeightFunction K V d a → q.left.appTop a ≠ 0 →
      ∃ b, IsWeightFunction K V (-d) b ∧ q.left.appTop b ≠ 0) :
    ∃ (z : Fin n → Γ(V.left, ⊤)) (w : Fin n → ℤ) (k : ℤ),
      (∀ i, IsWeightFunction K V (w i) (z i)) ∧
      (∀ d a, IsWeightFunction K V d a → q.left.appTop a ≠ 0 → k ∣ d) ∧
      ((k = 0 ∧ ∀ i, q.left.appTop (z i) = 0) ∨
        (k ≠ 0 ∧ ∃ i₀, w i₀ = k ∧ q.left.appTop (z i₀) ≠ 0 ∧
          ∀ i ≠ i₀, q.left.appTop (z i) = 0)) ∧
      ∃ (O : V.left.Opens) (h : V.left ⟶ Spec (CommRingCat.of (MvPolynomial (Fin n) K))),
        Set.range q.left.base ⊆ (O : Set V.left) ∧
        h ≫ Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin n) K))) = V.hom ∧
        (∀ i, h.appTop ((Scheme.ΓSpecIso _).inv (MvPolynomial.X i)) = z i) ∧
        Etale (O.ι ≫ h) := by
  let s₀ : (Spec (CommRingCat.of K) : Scheme.{u}) := IsLocalRing.closedPoint K
  obtain ⟨x, hx⟩ : ∃ x : V.left, x = q.left s₀ := ⟨_, rfl⟩
  have hxr : ∀ y ∈ Set.range q.left.base, y = x := by
    rintro _ ⟨s, rfl⟩
    rw [hx]
    exact congrArg q.left (Subsingleton.elim (α := PrimeSpectrum K) _ _)
  let := V.hom.hironaka_sectionsAlgebra ⊤
  have halg := specMap_sectionsAlgebra_top K V
  let : Algebra Γ(Q.left, ⊤) Γ(V.left, ⊤) := π.left.appTop.hom.toAlgebra
  obtain ⟨𝒜, _, h0, h𝒜⟩ := exists_weight_grading K V Q π hinv hgood fun r => rfl
  obtain ⟨q₀, -, hne, hmem⟩ := exists_value_unitPoint K V halg q
  let := V.hom.stalkAlgebra x
  let := V.left.presheaf.algebra_section_stalk (U := ⊤) ⟨x, trivial⟩
  have := V.hom.isScalarTower_sectionsAlgebra_stalk ⊤ (x := x) trivial
  have hloc : IsLocalization.AtPrime (V.left.presheaf.stalk x)
      ((isAffineOpen_top V.left).primeIdealOf ⟨x, trivial⟩).asIdeal :=
    (isAffineOpen_top V.left).isLocalization_stalk ⟨x, trivial⟩
  have : Algebra.FormallyEtale Γ(V.left, ⊤) (V.left.presheaf.stalk x) :=
    Algebra.FormallyEtale.of_isLocalization
      ((isAffineOpen_top V.left).primeIdealOf ⟨x, trivial⟩).asIdeal.primeCompl
  let κ := ResidueField (V.left.presheaf.stalk x)
  have hκ : ∀ a : Γ(V.left, ⊤), algebraMap Γ(V.left, ⊤) κ a ≠ 0 ↔ q.left.appTop a ≠ 0 := by
    intro a
    have h1 : algebraMap Γ(V.left, ⊤) κ a =
        residue (V.left.presheaf.stalk x) (V.left.presheaf.germ ⊤ x trivial a) := rfl
    rw [h1, residue_ne_zero_iff_isUnit, ← Scheme.mem_basicOpen _ _ x trivial,
      hmem x (hx ▸ ⟨s₀, rfl⟩), ne_eq, ne_eq, hne]
  have hκ0 : ∀ a : Γ(V.left, ⊤), algebraMap Γ(V.left, ⊤) κ a = 0 ↔ q.left.appTop a = 0 :=
    fun a => not_iff_not.mp (hκ a)
  have : CharZero κ := charZero_of_injective_algebraMap (algebraMap K κ).injective
  have hrank := finrank_residueField_tensor_kaehler_stalk V.hom n x
  have hfin : Module.Finite (V.left.presheaf.stalk x) Ω[V.left.presheaf.stalk x⁄K] :=
    finite_kaehlerDifferential_stalk V.hom n x
  obtain ⟨e, he⟩ := exists_cotangent_equiv_of_formallyEtale K Γ(V.left, ⊤)
    (V.left.presheaf.stalk x) κ
  have hfin' : FiniteDimensional κ (κ ⊗[Γ(V.left, ⊤)] Ω[Γ(V.left, ⊤)⁄K]) := Module.Finite.equiv e
  have hK : ∀ c : K, algebraMap K Γ(V.left, ⊤) c ∈ 𝒜 0 := by
    intro c
    refine (h0 _).mpr ⟨Q.hom.appTop ((Scheme.ΓSpecIso (CommRingCat.of K)).inv c), ?_⟩
    have h1 : V.hom.appLE ⊤ ⊤ le_top = V.hom.appTop := (Scheme.Hom.app_eq_appLE V.hom).symm
    change _ = V.hom.appLE ⊤ ⊤ le_top ((Scheme.ΓSpecIso (CommRingCat.of K)).inv c)
    rw [h1, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, Over.w π]
  obtain ⟨z, w, k, hzw, hk, hz, b, hb⟩ := exists_homogeneous_basis_kaehler (K := K) (κ := κ) 𝒜 hK
    (fun a => ⟨q₀ a, by
      have h1 : algebraMap Γ(V.left, ⊤) κ (a - algebraMap K _ (q₀ a)) = 0 := by
        rw [hκ0, hne, map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply, sub_self]
      rw [map_sub, sub_eq_zero] at h1
      rw [h1, ← IsScalarTower.algebraMap_apply]⟩)
    (fun d a ha hxa => by
      obtain ⟨b, hb, hqb⟩ := hq d a ((h𝒜 d a).mp ha) ((hκ a).mp hxa)
      exact ⟨b, (h𝒜 _ b).mpr hb, (hκ b).mpr hqb⟩) n (e.finrank_eq.symm.trans hrank)
  refine ⟨z, w, k, fun i => (h𝒜 _ _).mp (hzw i),
    fun d a ha hqa => hk d a ((h𝒜 d a).mpr ha) ((hκ a).mpr hqa), ?_, ?_⟩
  · simpa only [ne_eq, hκ0] using hz
  · obtain ⟨U, hxU, hUV, het⟩ := exists_etale_toAffineSpace_of_basis V.hom n
      ⟨⊤, isAffineOpen_top V.left⟩ (x := x) trivial z ⟨b.map e.symm, fun i => by
        rw [Module.Basis.map_apply, hb, LinearEquiv.symm_apply_eq]
        exact (he (z i)).symm⟩
    let h : V.left ⟶ Spec (CommRingCat.of (MvPolynomial (Fin n) K)) :=
      V.left.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.aeval z).toRingHom)
    have hh : h ≫ Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin n) K))) =
        V.hom := by
      have h1 : CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin n) K)) ≫
          CommRingCat.ofHom (MvPolynomial.aeval z).toRingHom =
          CommRingCat.ofHom (algebraMap K Γ(V.left, ⊤)) := by
        ext c
        exact (MvPolynomial.aeval z).commutes c
      rw [Category.assoc, ← Spec.map_comp, h1, halg, Iso.hom_inv_id_assoc]
    have hhz : ∀ i, h.appTop ((Scheme.ΓSpecIso _).inv (MvPolynomial.X i)) = z i := by
      intro i
      have h1 : V.left.isoSpec.hom.appTop = (Scheme.ΓSpecIso Γ(V.left, ⊤)).hom :=
        Scheme.toSpecΓ_appTop V.left
      have h2 := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality
        (CommRingCat.ofHom (R := MvPolynomial (Fin n) K) (S := Γ(V.left, ⊤))
          (MvPolynomial.aeval (R := K) z).toRingHom)) (MvPolynomial.X i)
      rw [CommRingCat.comp_apply, CommRingCat.comp_apply] at h2
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, ← h2, h1]
      refine (ConcreteCategory.congr_hom (Scheme.ΓSpecIso Γ(V.left, ⊤)).inv_hom_id _).trans ?_
      exact MvPolynomial.aeval_X z i
    refine ⟨U.1, h, fun y hy => hxr y hy ▸ hxU, hh, hhz, ?_⟩
    have h1 : U.1.ι ≫ h = toAffineSpace V.hom U.1
        fun i => V.left.presheaf.map (homOfLE hUV).op (z i) := by
      refine hom_affineSpace_ext K ?_ fun i => ?_
      · rw [toAffineSpace_comp_structure, Category.assoc, hh]
      · rw [toAffineSpace_appTop_X, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hhz]
        have h2 : U.1.ι.appTop = V.left.presheaf.map (homOfLE hUV).op ≫ U.1.topIso.inv := by
          rw [Iso.eq_comp_inv, Scheme.Opens.ι_appTop, Scheme.Opens.topIso_hom]
          exact (V.left.presheaf.map_comp _ _).symm
        exact ConcreteCategory.congr_hom h2 (z i)
    rw [h1]
    exact het

end HodgeAtoms
