module

public import HodgeAtoms.Nodes.«def».gm_weight_function
public import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient
public import HodgeAtoms.Nodes.«def».normalized_blow_up.generator_locus
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.toric_target_points
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_variety_over_ring
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import StacksFrontier.AlgebraicGeometry.Properties.Normal
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Action
import HodgeAtoms.Nodes.«def».gm_weight_function.api
import HodgeAtoms.Nodes.«def».normalized_blow_up.chart_transport
import HodgeAtoms.Nodes.«def».normalized_blow_up.generator_locus_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.no_limit_quotient.torus_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.canonical_toroidal_lifting.adapted_chart_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.chart_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.unit_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.weight_grading
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.luna_fundamental_lemma.quotient_etale.field_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.chamber_quotient.quotient_over_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.toroidal_chart.blowup_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.toroidal_chart.monomial_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.toroidal_chart.monomial_ideal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.toroidal_chart.stabilizer_weights
import StacksFrontier.AlgebraicGeometry.Intersection.Projections.OffDiagonalIncidenceVariety
import TauCeti.AlgebraicGeometry.Pullback.Carrier

/-!
# Adapted monomial charts of the normalized blow-up of a torific ideal
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.DiagonalizableGroup
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

/-- On a ring over the chart of the blow-up of an ideal at an element `m`, every element of the
ideal is a multiple of `m`. -/
private theorem exists_eq_mul_of_affineBlowUpAlgebra {A C : Type*} [CommRing A] [CommRing C]
    {J : Ideal A} {m : A} (κ : affineBlowUpAlgebra J m →+* C) (g : A →+* C)
    (hκ : ∀ a, κ (algebraMap A _ a) = g a) {a : A} (ha : a ∈ J) : ∃ y, g a = y * g m := by
  refine ⟨κ ⟨_, affineBlowUpAlgebra.mul_invSelf_mem ha⟩, ?_⟩
  rw [← hκ, ← hκ, ← map_mul]
  refine congrArg κ (Subtype.ext ?_)
  change algebraMap A (Localization.Away m) a = algebraMap A (Localization.Away m) a *
    IsLocalization.Away.invSelf m * algebraMap A (Localization.Away m) m
  rw [mul_assoc, mul_comm (IsLocalization.Away.invSelf m), IsLocalization.Away.mul_invSelf,
    mul_one]

local notation "𝐒" => Spec (CommRingCat.of ℂ)
local notation "𝔾" => Grp.X (multiplicativeGroupScheme ℂ)

/-- Let `W` be a smooth variety over `ℂ` with an effective action of `𝔾ₘ` and an affine good
quotient `Q`, and let `f : W' ⟶ W` be the equivariant normalized blow-up of an ideal sheaf `I`, with
an affine good quotient `Q'`, under the hypotheses of the existence of torific charts. Then for
every closed point `p` of `W'` there are a chart `V` of `W` over a chart of `Q` with monomial
coordinates, and a neighbourhood `D` of the image of `p` in `Q'`, such that `f` maps the points over
`D` to `V`, and such a point lies outside the inverse image of the support of `I` if and only if all
monomials are nonzero at its image. -/
theorem IsNormalizedBlowUp.exists_adapted_chart (W Q : Over 𝐒) [IsIntegral W.left]
    [IsSeparated W.hom] [LocallyOfFiniteType W.hom] [IsIntegral Q.left] [LocallyOfFiniteType Q.hom]
    [Smooth W.hom] [Stacks.AlgebraicGeometry.IsNormal W.left] [actW : ModObj 𝔾 W] (pi : W ⟶ Q)
    (hpi : actW.smul ≫ pi = snd 𝔾 W ≫ pi) (hgood : affineGoodQuotient 𝔾 W Q actW pi hpi)
    [IsAffineHom pi.left]
    (heff : ∀ t : 𝟙_ (Over 𝐒) ⟶ 𝔾, (TauCeti.translation W t).hom = 𝟙 W → t = 1) {N : ℕ}
    (c : Fin N → ℤ) (I : W.left.IdealSheafData) (W' Q' : Over 𝐒) [IsIntegral W'.left]
    [LocallyOfFiniteType W'.hom] [IsIntegral Q'.left] [LocallyOfFiniteType Q'.hom]
    [actW' : ModObj 𝔾 W'] (pi' : W' ⟶ Q') (hpi' : actW'.smul ≫ pi' = snd 𝔾 W' ≫ pi')
    (hgood' : affineGoodQuotient 𝔾 W' Q' actW' pi' hpi') (f : W' ⟶ W) [IsModHom 𝔾 f]
    (hf : IsNormalizedBlowUp I f.left)
    (hideal : ∀ (T : Q.left.Opens) (hT : IsAffineOpen T) (V : Over 𝐒) [IsAffine V.left]
      [ModObj 𝔾 V] (i : V ⟶ W) [IsModHom 𝔾 i] [IsOpenImmersion i.left]
      (_ : i.left ''ᵁ ⊤ = pi.left ⁻¹ᵁ T) (h : ⊤ ≤ i.left ⁻¹ᵁ pi.left ⁻¹ᵁ T),
      (I.ideal ⟨pi.left ⁻¹ᵁ T, hT.preimage pi.left⟩).map (i.left.appLE _ ⊤ h).hom =
        ∏ j, Ideal.span {a | IsWeightFunction ℂ V (c j) a})
    (hsat : ∀ (T : Q.left.Opens) (hT : IsAffineOpen T) (V : Over 𝐒) [IsAffine V.left]
      [ModObj 𝔾 V] (i : V ⟶ W) [IsModHom 𝔾 i] [IsOpenImmersion i.left]
      (_ : i.left ''ᵁ ⊤ = pi.left ⁻¹ᵁ T) (h : ⊤ ≤ i.left ⁻¹ᵁ pi.left ⁻¹ᵁ T),
      ∀ m ∈ I.ideal ⟨pi.left ⁻¹ᵁ T, hT.preimage pi.left⟩,
        IsWeightFunction ℂ V (∑ j, c j) (i.left.appLE _ ⊤ h m) →
          ∃ D : Q'.left.Opens, IsAffineOpen D ∧ pi'.left.base ⁻¹' (D : Set Q'.left) =
            generatorLocus I f.left ⟨pi.left ⁻¹ᵁ T, hT.preimage pi.left⟩ m)
    (hchar : ∀ (V : Over 𝐒) [IsAffine V.left] [ModObj 𝔾 V] (i : V ⟶ W) [IsModHom 𝔾 i]
      [IsOpenImmersion i.left] {n : ℕ} (z : Fin n → Γ(V.left, ⊤)) (w : Fin n → ℤ)
      (_ : ∀ k, IsWeightFunction ℂ V (w k) (z k))
      (h : V.left ⟶ Spec (CommRingCat.of (MvPolynomial (Fin n) ℂ))) [Etale h]
      (_ : h ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin n) ℂ))) = V.hom)
      (_ : ∀ k, h.appTop ((Scheme.ΓSpecIso _).inv (MvPolynomial.X k)) = z k)
      (q : 𝟙_ (Over 𝐒) ⟶ V) (k : Fin n),
      ∃ j, ∀ t : ℂˣ, (∀ s : 𝟙_ (Over 𝐒) ⟶ 𝔾,
        multiplicativeGroupSchemePointsMulEquiv (R := ℂ) (A := ℂ)
          (toUnit (Scheme.asOver (Spec (CommRingCat.of ℂ)) 𝐒) ≫ s) = t →
        q ≫ (TauCeti.translation V s).hom = q) → t ^ w k = t ^ c j)
    (p : W'.left) (hp : IsClosed ({p} : Set W'.left)) :
    ∃ (V QV : Over 𝐒) (_ : IsAffine V.left) (_ : Nonempty V.left) (_ : IsAffine QV.left)
      (actV : ModObj 𝔾 V) (i : V ⟶ W) (j : QV ⟶ Q) (π : V ⟶ QV)
      (hπ : actV.smul ≫ π = snd 𝔾 V ≫ π) (n : ℕ) (w : Fin n → ℤ)
      (S S₀ : AddSubmonoid (Fin n → ℤ)) (L : Finset (Fin n → ℤ)) (h₀ : S₀ ≤ S)
      (χ : V.left ⟶ Spec (CommRingCat.of (AddMonoidAlgebra ℂ S)))
      (κ₀ : QV.left ⟶ Spec (CommRingCat.of (AddMonoidAlgebra ℂ S₀))),
      affineGoodQuotient 𝔾 V QV actV π hπ ∧ IsModHom 𝔾 i ∧ IsOpenImmersion i.left ∧
      IsOpenImmersion j.left ∧ IsPullback i.left π.left pi.left j.left ∧
      (∀ t : ℂˣ, (∀ k, t ^ w k = 1) → t = 1) ∧
      (∀ x, x ∈ S ↔ ∀ l ∈ L, 0 ≤ ∑ i, l i * x i) ∧ (∀ x, ∃ a ∈ S, a + x ∈ S) ∧
      (∀ x ∈ S, x ∈ S₀ ↔ ∑ k, x k * w k = 0) ∧ Etale κ₀ ∧
      κ₀ ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (AddMonoidAlgebra ℂ S₀))) = QV.hom ∧
      χ ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (AddMonoidAlgebra ℂ S))) = V.hom ∧
      IsPullback χ π.left (Spec.map (CommRingCat.ofHom
        (AddMonoidAlgebra.mapDomainRingHom ℂ (AddSubmonoid.inclusion h₀)))) κ₀ ∧
      (∀ x : S, IsWeightFunction ℂ V (∑ k, (x : Fin n → ℤ) k * w k)
        (weightedSpecPullback χ (AddMonoidAlgebra.single x 1))) ∧
      ∃ D : Q'.left.Opens, pi'.left p ∈ D ∧ ∀ y : W'.left, pi'.left y ∈ D →
        ∃ v : V.left, i.left v = f.left y ∧ (f.left y ∉ I.support ↔ ∀ x : S,
          v ∈ V.left.basicOpen (weightedSpecPullback χ (AddMonoidAlgebra.single x 1))) := by
  -- a rational point over `p` and a coordinate chart at its image
  obtain ⟨x, hx⟩ := exists_fieldPoint_of_mem_closedPoints ℂ W' p (mem_closedPoints_iff.mpr hp)
  obtain ⟨v₀, -⟩ := exists_unit_to_fieldPoint (K := ℂ)
  have hxp : ∀ s, (v₀ ≫ x).left s = p := fun s => by
    rw [← hx]
    exact congrArg x.left (Subsingleton.elim (α := PrimeSpectrum ℂ) _ _)
  have hfp : IsClosed ({f.left p} : Set W.left) :=
    Stacks.AlgebraicGeometry.isClosed_singleton_image_of_locallyOfFiniteType ℂ f.left W'.hom W.hom
      (Over.w f) p hp
  obtain ⟨V, QV, c₁, c₂, c₃, d₁, d₂, d₃, actV, i, j, π, hπ, q, n, z, w, K, E, Y₀, QY₀, e₁,
    e₂, actY₀,
    q₀, hq₀, φ, g₀, h, κ₀, hκ₀i, χ, hgoodV, hi, hio, hjo, hsq, hcomm, hqp, hz, hstab, hhe, hhS, hhz,
    hg₀, hP₀, hE, hκ₀, hw₀, hχ, hχe, hφ, hgen⟩ := exists_monomial_chart W Q pi hpi hgood _ hfp
  let T : Q.left.Opens := j.left ''ᵁ ⊤
  have hT : IsAffineOpen T := (isAffineOpen_top QV.left).image_of_isOpenImmersion j.left
  have hiT : i.left ''ᵁ ⊤ = pi.left ⁻¹ᵁ T := by
    refine TopologicalSpace.Opens.ext ?_
    have h1 : Set.range i.left.base = pi.left.base ⁻¹' Set.range j.left.base :=
      Scheme.Pullback.range_snd_of_isPullback hsq.flip
    exact (Set.image_univ (f := i.left.base)).trans
      (h1.trans (congrArg (pi.left.base ⁻¹' ·) (Set.image_univ (f := j.left.base)).symm))
  have hle : (⊤ : V.left.Opens) ≤ i.left ⁻¹ᵁ pi.left ⁻¹ᵁ T := by
    rw [← hiT, i.left.preimage_image_eq]
  let U : W.left.affineOpens := ⟨pi.left ⁻¹ᵁ T, hT.preimage pi.left⟩
  have hpU : p ∈ f.left ⁻¹ᵁ U.1 := by
    obtain ⟨s⟩ := (inferInstanceAs (Nonempty (PrimeSpectrum ℂ)) : Nonempty (𝟙_ (Over 𝐒)).left)
    exact ⟨(q ≫ π).left s, trivial, hqp s⟩
  -- the ideal is generated by monomials, and one of them generates it near `p`
  have hJ := hideal T hT V i hiT hle
  have hχw : ∀ x : E, IsWeightFunction ℂ V (∑ k, (x : Fin n → ℤ) k * w k)
      (χ (AddMonoidAlgebra.single x 1)) := fun x => by
    rw [hχ]
    exact (hw₀ x).pullback φ
  obtain ⟨b, hb, m, hm, hmb, hpm⟩ : ∃ b : Fin N → E,
      (∀ j, ∑ k, (b j : Fin n → ℤ) k * w k = c j) ∧ ∃ m ∈ I.ideal U,
        i.left.appLE U.1 ⊤ hle m = χ (AddMonoidAlgebra.single (∑ j, b j) 1) ∧
        p ∈ generatorLocus I f.left U m := by
    obtain ⟨m, hm, ⟨x, ⟨b, hb, rfl⟩, hx⟩, hpm⟩ := hf.exists_mem_generatorLocus_of_isOpenImmersion U
      i.left hiT hle _ (hJ.trans (prod_span_isWeightFunction_eq V QV π hπ hgoodV w E χ hχw hgen c))
      p hpU
    exact ⟨b, hb, m, hm, hx.symm, hpm⟩
  have hmw : IsWeightFunction ℂ V (∑ j, c j) (i.left.appLE U.1 ⊤ hle m) := by
    have h1 : ∑ j, c j = ∑ k, ((∑ j, b j : E) : Fin n → ℤ) k * w k := by
      simp only [← hb, AddSubmonoid.coe_finsetSum, Finset.sum_apply, Finset.sum_mul]
      exact Finset.sum_comm
    rw [hmb, h1]
    exact hχw _
  -- the chart of the blow-up
  obtain ⟨D, hD, hDm⟩ := hsat T hT V i hiT hle m hm hmw
  obtain ⟨V', QV', a₁, a₂, a₃, b₁, b₂, b₃, actV', i', j', π', hπ', p', hgoodV', hi', hio', hjo',
    hjr',
    hcomm', hsq', hp'⟩ := exists_affine_restriction 𝔾 W' Q' pi' hpi' hgood' D hD (v₀ ≫ x) (by
      rintro _ ⟨s, rfl⟩
      have h1 : p ∈ pi'.left.base ⁻¹' (D : Set Q'.left) := hDm.ge hpm
      exact (congrArg pi'.left (hxp s)).symm ▸ h1)
  have hi'r : Set.range i'.left.base = generatorLocus I f.left U m := by
    have h1 : Set.range i'.left.base = pi'.left.base ⁻¹' Set.range j'.left.base :=
      Scheme.Pullback.range_snd_of_isPullback hsq'.flip
    rw [h1, hjr', hDm]
  obtain ⟨f', hf'mod, hf'⟩ := exists_modHom_lift_of_range_subset 𝔾 i (i' ≫ f) (by
    rintro _ ⟨y, rfl⟩
    have h1 : i'.left y ∈ generatorLocus I f.left U m := hi'r.le ⟨y, rfl⟩
    have h2 : f.left (i'.left y) ∈ i.left ''ᵁ ⊤ :=
      hiT.ge ((mem_generatorLocus_iff _ _ _ _ _).mp h1).1
    obtain ⟨y', -, hy'⟩ := h2
    exact ⟨y', hy'⟩)
  have hne' : Nonempty V'.left := by
    obtain ⟨s⟩ := (inferInstanceAs (Nonempty (PrimeSpectrum ℂ)) : Nonempty (𝟙_ (Over 𝐒)).left)
    exact ⟨p'.left s⟩
  have hchart := hf.exists_chart_ringHom_of_isOpenImmersion U hm i.left hiT hle i'.left
    ((Set.image_univ (f := i'.left.base)).trans hi'r) f'.left (congrArg CommaMorphism.left hf')
  rw [hmb] at hchart
  obtain ⟨κ, hκ, hκA, hC, hm0, hinj, hclosed⟩ := hchart
  have hc : ∀ k, k ∉ K → ∃ (j : Fin N) (u : Fin n → ℤ), (∀ l, l ∉ K → u l = 0) ∧
      w k = c j + ∑ l, u l * w l := fun k _ =>
    exists_weight_eq_add_sum_of_stabilizer c w K _ hstab (hchar V i z w hz h hhS hhz q) k
  have hw1 : ∀ t : ℂˣ, (∀ k, t ^ w k = 1) → t = 1 := fun t ht => by
    obtain ⟨s, hs, hs1⟩ := exists_groupPoint_of_unit ℂ t
    refine hs1 (heff s (translation_eq_id_of_generating_weights W V QV i π hπ
      (fun x : E => χ (AddMonoidAlgebra.single x 1)) _ hχw hgen t (fun x => ?_) s hs))
    exact Finset.sum_induction _ (fun d => t ^ d = 1)
      (fun d e hd he => by rw [zpow_add, hd, he, one_mul]) (zpow_zero t)
      fun k _ => by rw [mul_comm, zpow_mul, ht k, one_zpow]
  -- the adapted coordinates
  have hdiv : ∀ t : Fin N → E, (∀ j, ∑ k, (t j : Fin n → ℤ) k * w k = c j) →
      ∃ y, f'.left.appTop (χ (AddMonoidAlgebra.single (∑ j, t j) 1)) =
        y * f'.left.appTop (χ (AddMonoidAlgebra.single (∑ j, b j) 1)) := fun t ht =>
    exists_eq_mul_of_affineBlowUpAlgebra κ f'.left.appTop.hom hκA
      ((hJ.trans (prod_span_isWeightFunction_eq V QV π hπ hgoodV w E χ hχw hgen c)).ge
        (Ideal.subset_span ⟨_, ⟨t, ht, rfl⟩, rfl⟩))
  obtain ⟨s₀⟩ := (inferInstanceAs (Nonempty (PrimeSpectrum ℂ)) : Nonempty (𝟙_ (Over 𝐒)).left)
  have hp's : i'.left (p'.left s₀) = p :=
    (congrArg (fun k : 𝟙_ (Over 𝐒) ⟶ W' => k.left s₀) hp').trans (hxp s₀)
  obtain ⟨σ, h₀, hph, hσ, hloc⟩ := exists_adapted_algEquiv w K E hE V V' QV' π' hπ' hgoodV' f' χ
    hχw c b hb hc hm0 hdiv (p'.left s₀)
  obtain ⟨L, S₀, hS, χ₁, κ₁, hL, hgenE, hS₀, hκ₁, hκ₁S, hχ₁S, hsq₁, hχ₁w, hχ₁b⟩ :=
    exists_chart_coordinates_of_algEquiv w K E hE V QV Y₀ QY₀ π hπ hgoodV q₀ hq₀ φ g₀ hP₀ κ₀ hκ₀
      hw₀ σ hσ
  have hpj : ∀ z, pi'.left (i'.left z) = j'.left (π'.left z) := fun z =>
    congrArg (fun k : V'.left ⟶ Q'.left => k z) hsq'.w
  refine ⟨V, QV, c₁, ⟨q.left s₀⟩, d₁, actV, i, j, π, hπ, n, w, E, S₀, L, hS, χ₁, κ₁, hgoodV, hi,
    hio, hjo, hsq, hw1, hL, hgenE, hS₀, hκ₁, hκ₁S, hχ₁S, hsq₁, hχ₁w,
    j'.left ''ᵁ QV'.left.basicOpen h₀, ⟨_, hph, (hpj _).symm.trans (congrArg pi'.left hp's)⟩, ?_⟩
  rintro y ⟨z, hz, hzy⟩
  have hy : y ∈ Set.range i'.left.base := by
    have h1 : Set.range i'.left.base = pi'.left.base ⁻¹' Set.range j'.left.base :=
      Scheme.Pullback.range_snd_of_isPullback hsq'.flip
    rw [h1]
    exact ⟨z, hzy⟩
  obtain ⟨y', rfl⟩ := hy
  have hzz : π'.left y' = z := j'.left.injective ((hpj y').symm.trans hzy.symm)
  have h9 : i.left (f'.left y') = f.left (i'.left y') :=
    congrArg (fun k : V' ⟶ W => k.left y') hf'
  refine ⟨f'.left y', h9, ?_⟩
  have h8 : i'.left y' ∈ generatorLocus I f.left U m := hi'r.le ⟨_, rfl⟩
  have h10 : f'.left y' ∈ V.left.basicOpen (χ (AddMonoidAlgebra.single (∑ j, b j) 1)) ↔
      f.left (i'.left y') ∉ I.support := by
    refine Iff.trans ?_ (mem_basicOpen_iff_notMem_support I f.left U hm h8)
    rw [← hmb, Scheme.basicOpen_appLE]
    exact (and_iff_right trivial).trans (iff_of_eq (congrArg (· ∈ W.left.basicOpen m) h9))
  refine h10.symm.trans ((hloc y' (hzz ▸ hz)).symm.trans (forall_congr' fun x => ?_))
  rw [hχ]
  exact (hχ₁b x _).symm

end HodgeAtoms
