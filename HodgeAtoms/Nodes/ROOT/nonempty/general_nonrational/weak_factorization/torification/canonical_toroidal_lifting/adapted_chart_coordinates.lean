module

public import HodgeAtoms.Nodes.«def».gm_weight_function
public import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.toric_target_points
public import Mathlib.Algebra.MonoidAlgebra.Grading
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import HodgeAtoms.Nodes.«def».gm_weight_function.api
import HodgeAtoms.Nodes.«def».gm_weight_function.linear
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_variety_over_ring
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.canonical_toroidal_lifting.adapted_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.affine_quotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.closed_orbit_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.luna_fundamental_lemma.induced_quotient_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.chamber_quotient.chart_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.toroidal_chart.quotient_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.toroidal_chart.toric_target

/-!
# New monomial coordinates on a chart with an action of the multiplicative group

An automorphism of the algebra of a monoid of exponents that preserves weights replaces the monomial
coordinates of a chart over its quotient by new ones. On a chart of a blow-up of a torific ideal,
the automorphism can be chosen such that near the image of a given point of the quotient of the
blow-up, all new monomials are nonzero exactly outside the exceptional locus.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.DiagonalizableGroup
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

local notation "𝐒" => Spec (CommRingCat.of ℂ)
local notation "𝔾" => Grp.X (multiplicativeGroupScheme ℂ)

/-- Let `V` over `QV` be the base change along an étale morphism of a quotient of the spectrum of
the algebra of the monoid `E` of the exponents that are nonnegative outside `I`, and let `σ` be an
automorphism of this algebra that preserves weights. Then `V` over `QV` is the base change along an
étale morphism `κ₁` of the spectrum of the algebra of `E` over that of the submonoid of weight zero,
such that a new monomial is nonzero exactly where the function given by its image under `σ` is. -/
theorem exists_chart_coordinates_of_algEquiv {n : ℕ} (w : Fin n → ℤ) (I : Set (Fin n))
    (E : AddSubmonoid (Fin n → ℤ)) (hE : ∀ x, x ∈ E ↔ ∀ k, k ∉ I → 0 ≤ x k)
    (V QV Y₀ QY₀ : Over 𝐒) [IsAffine V.left] [IsAffine QV.left] [IsAffine Y₀.left]
    [IsAffine QY₀.left] [actV : ModObj 𝔾 V] [actY₀ : ModObj 𝔾 Y₀] (π : V ⟶ QV)
    (hπ : actV.smul ≫ π = snd 𝔾 V ≫ π) (hgood : affineGoodQuotient 𝔾 V QV actV π hπ)
    (q₀ : Y₀ ⟶ QY₀) (hq₀ : actY₀.smul ≫ q₀ = snd 𝔾 Y₀ ≫ q₀) (φ : V ⟶ Y₀) [IsModHom 𝔾 φ]
    (g₀ : QV ⟶ QY₀) [hg₀ : Etale g₀.left] (hP₀ : IsPullback φ.left π.left q₀.left g₀.left)
    (κ₀ : Y₀.left ⟶ Spec (CommRingCat.of (AddMonoidAlgebra ℂ E))) [IsIso κ₀]
    (hκ₀ : κ₀ ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (AddMonoidAlgebra ℂ E))) = Y₀.hom)
    (hw₀ : ∀ x : E, IsWeightFunction ℂ Y₀ (∑ k, (x : Fin n → ℤ) k * w k)
      (weightedSpecPullback κ₀ (AddMonoidAlgebra.single x 1)))
    (σ : AddMonoidAlgebra ℂ E ≃ₐ[ℂ] AddMonoidAlgebra ℂ E)
    (hσ : ∀ x : E, σ (AddMonoidAlgebra.single x 1) ∈ AddMonoidAlgebra.gradeBy ℂ
      (fun y : E => ∑ k, (y : Fin n → ℤ) k * w k) (∑ k, (x : Fin n → ℤ) k * w k)) :
    ∃ (L : Finset (Fin n → ℤ)) (S₀ : AddSubmonoid (Fin n → ℤ)) (h₀ : S₀ ≤ E)
      (χ : V.left ⟶ Spec (CommRingCat.of (AddMonoidAlgebra ℂ E)))
      (κ₁ : QV.left ⟶ Spec (CommRingCat.of (AddMonoidAlgebra ℂ S₀))),
      (∀ x, x ∈ E ↔ ∀ l ∈ L, 0 ≤ ∑ i, l i * x i) ∧ (∀ x, ∃ a ∈ E, a + x ∈ E) ∧
      (∀ x ∈ E, x ∈ S₀ ↔ ∑ k, x k * w k = 0) ∧ Etale κ₁ ∧
      κ₁ ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (AddMonoidAlgebra ℂ S₀))) = QV.hom ∧
      χ ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (AddMonoidAlgebra ℂ E))) = V.hom ∧
      IsPullback χ π.left (Spec.map (CommRingCat.ofHom
        (AddMonoidAlgebra.mapDomainRingHom ℂ (AddSubmonoid.inclusion h₀)))) κ₁ ∧
      (∀ x : E, IsWeightFunction ℂ V (∑ k, (x : Fin n → ℤ) k * w k)
        (weightedSpecPullback χ (AddMonoidAlgebra.single x 1))) ∧
      ∀ (x : E) (v : V.left),
        v ∈ V.left.basicOpen (weightedSpecPullback χ (AddMonoidAlgebra.single x 1)) ↔
          v ∈ V.left.basicOpen (φ.left.appTop
            (weightedSpecPullback κ₀ (σ (AddMonoidAlgebra.single x 1)))) := by
  classical
  let L : Finset (Fin n → ℤ) :=
    (Finset.univ.filter fun k => k ∉ I).image fun k => Pi.single k 1
  have hL : ∀ x, x ∈ E ↔ ∀ l ∈ L, 0 ≤ ∑ i, l i * x i := fun x => by
    have h1 : ∀ k : Fin n, ∑ i, (Pi.single k 1 : Fin n → ℤ) i * x i = x k := fun k => by
      simp [Pi.single_apply]
    rw [hE]
    refine ⟨fun h l hl => ?_, fun h k hk => ?_⟩
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hl
      exact (h k (Finset.mem_filter.mp hk).2).trans_eq (h1 k).symm
    · exact (h _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ k, hk⟩))).trans_eq (h1 k)
  have hgen : ∀ x, ∃ a ∈ E, a + x ∈ E := fun x =>
    ⟨fun k => |x k|, (hE _).mpr fun k _ => abs_nonneg _, (hE _).mpr fun k _ => by
      change 0 ≤ |x k| + x k
      exact neg_le_iff_add_nonneg'.mp (neg_abs_le (x k))⟩
  -- the new coordinates on `Y₀`
  let s : CommRingCat.of (AddMonoidAlgebra ℂ E) ⟶ CommRingCat.of (AddMonoidAlgebra ℂ E) :=
    CommRingCat.ofHom σ.toRingEquiv.toRingHom
  have hs : IsIso s := (σ.toRingEquiv.toCommRingCatIso).isIso_hom
  let κ : Y₀.left ⟶ Spec (CommRingCat.of (AddMonoidAlgebra ℂ E)) := κ₀ ≫ Spec.map s
  have hκi : IsIso κ := inferInstance
  have hκ : κ ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (AddMonoidAlgebra ℂ E))) = Y₀.hom := by
    have h1 : CommRingCat.ofHom (algebraMap ℂ (AddMonoidAlgebra ℂ E)) ≫ s =
        CommRingCat.ofHom (algebraMap ℂ (AddMonoidAlgebra ℂ E)) :=
      CommRingCat.hom_ext (RingHom.ext fun c => σ.commutes c)
    rw [Category.assoc, ← Spec.map_comp, h1, hκ₀]
  have hκσ : ∀ r, weightedSpecPullback κ r = weightedSpecPullback κ₀ (σ r) := fun r =>
    weightedSpecPullback_comp κ₀ s r
  let h : AddMonoidAlgebra ℂ E →+* Γ(Y₀.left, ⊤) :=
    κ₀.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra ℂ E))).inv.hom
  have hh : ∀ r, h r = weightedSpecPullback κ₀ r := fun r => (weightedSpecPullback_apply κ₀ r).symm
  have hw : ∀ x : E, IsWeightFunction ℂ Y₀ (∑ i, (x : Fin n → ℤ) i * w i)
      (weightedSpecPullback κ (AddMonoidAlgebra.single x 1)) := fun x => by
    rw [hκσ, ← hh]
    refine isWeightFunction_of_mem_gradeBy _ h (fun c => ?_) (fun y => (hh _).symm ▸ hw₀ y) (hσ x)
    refine (hh _).trans ((weightedSpecPullback_comp κ₀ (CommRingCat.ofHom
      (algebraMap ℂ (AddMonoidAlgebra ℂ E))) c).symm.trans ?_)
    rw [hκ₀, weightedSpecPullback_apply]
  -- the good quotient of `Y₀`
  have hft : LocallyOfFiniteType Y₀.hom := by
    obtain ⟨Y, -, -, -, κY, hκYi, hκY, -⟩ := exists_toric_target_of_submonoid n w E L hL hgen
    have hY := Y.locallyOfFiniteType
    have h1 : Y₀.hom = κ₀ ≫ inv κY ≫ Y.X.hom := by
      rw [← hκY, IsIso.inv_hom_id_assoc, hκ₀]
    rw [h1]
    infer_instance
  obtain ⟨QX, qX, hinvX, hQXa, -, -, hgoodX⟩ := exists_affineGoodQuotient_of_isAffine ℂ Y₀
  have hqX : actY₀.smul ≫ qX = snd 𝔾 Y₀ ≫ qX := Over.OverMorphism.ext hinvX
  obtain ⟨r, hr, -⟩ := lunaInducedQuotientMorphism ℂ 𝔾 Y₀ QX QY₀ actY₀ qX hqX hgoodX q₀ hq₀
  have hP : IsPullback φ.left (π.left ≫ 𝟙 QV.left) (qX.left ≫ r.left) g₀.left := by
    have h1 : qX.left ≫ r.left = q₀.left := congrArg CommaMorphism.left hr
    rw [h1, Category.comp_id]
    exact hP₀
  obtain ⟨g, -, hP₃, hP₄⟩ := exists_quotient_base_change ℂ V Y₀ QV QX π hπ hgood qX hqX hgoodX φ
    g₀.left (𝟙 QV.left) r.left hP
  have hget : Etale g.left := MorphismProperty.of_isPullback (P := @Etale) hP₃.flip hg₀
  obtain ⟨S₀, h₀, χ, κ₁, hS₀, hκ₁, hκ₁S, hχS, hsq, hχw, hχb⟩ :=
    exists_chart_coordinates w E Y₀ QX V QV qX hqX hgoodX φ g π hP₄ κ hκ hw
  refine ⟨L, S₀, h₀, χ, κ₁, hL, hgen, hS₀, hκ₁, hκ₁S, hχS, hsq, hχw, fun x v => ?_⟩
  rw [hχb, ← hκσ, weightedSpecPullback_apply, ← Scheme.preimage_basicOpen_top,
    ← Scheme.preimage_basicOpen_top, basicOpen_eq_of_affine]
  rfl

/-- Let `V` be an affine scheme with an action of the multiplicative group and monomial functions of
the exponents in `E`, and let `f : V' ⟶ V` be an equivariant morphism from an integral affine scheme
with good quotient `QV'`, such that all products of monomials of weights `c j` are multiples on `V'`
of the product of the monomials `b j`. Then for every point `p` of `V'` there are an automorphism
`σ` of the algebra of `E` that preserves weights and a neighbourhood of the image of `p` in `QV'`,
such that over this neighbourhood, the product of the `b j` is nonzero if and only if all monomials
in the new coordinates are nonzero. -/
theorem exists_adapted_algEquiv {n : ℕ} (w : Fin n → ℤ) (I : Set (Fin n))
    (E : AddSubmonoid (Fin n → ℤ)) (hE : ∀ x, x ∈ E ↔ ∀ k, k ∉ I → 0 ≤ x k)
    (V V' QV' : Over 𝐒) [IsAffine V'.left] [IsIntegral V'.left] [IsAffine QV'.left]
    [ModObj 𝔾 V] [actV' : ModObj 𝔾 V'] (π' : V' ⟶ QV')
    (hπ' : actV'.smul ≫ π' = snd 𝔾 V' ≫ π') (hgood' : affineGoodQuotient 𝔾 V' QV' actV' π' hπ')
    (f : V' ⟶ V) [IsModHom 𝔾 f] (χ : AddMonoidAlgebra ℂ E →+* Γ(V.left, ⊤))
    (hχw : ∀ x : E, IsWeightFunction ℂ V (∑ k, (x : Fin n → ℤ) k * w k)
      (χ (AddMonoidAlgebra.single x 1))) {N : ℕ} (c : Fin N → ℤ) (b : Fin N → E)
    (hb : ∀ j, ∑ k, (b j : Fin n → ℤ) k * w k = c j)
    (hc : ∀ i, i ∉ I → ∃ (j : Fin N) (u : Fin n → ℤ), (∀ k, k ∉ I → u k = 0) ∧
      w i = c j + ∑ k, u k * w k)
    (hχ₀ : f.left.appTop (χ (AddMonoidAlgebra.single (∑ j, b j) 1)) ≠ 0)
    (hdiv : ∀ t : Fin N → E, (∀ j, ∑ k, (t j : Fin n → ℤ) k * w k = c j) →
      ∃ y, f.left.appTop (χ (AddMonoidAlgebra.single (∑ j, t j) 1)) =
        y * f.left.appTop (χ (AddMonoidAlgebra.single (∑ j, b j) 1)))
    (p : V'.left) :
    ∃ (σ : AddMonoidAlgebra ℂ E ≃ₐ[ℂ] AddMonoidAlgebra ℂ E) (h₀ : Γ(QV'.left, ⊤)),
      π'.left p ∈ QV'.left.basicOpen h₀ ∧
      (∀ x : E, σ (AddMonoidAlgebra.single x 1) ∈ AddMonoidAlgebra.gradeBy ℂ
        (fun y : E => ∑ k, (y : Fin n → ℤ) k * w k) (∑ k, (x : Fin n → ℤ) k * w k)) ∧
      ∀ y : V'.left, π'.left y ∈ QV'.left.basicOpen h₀ →
        ((∀ x : E, f.left y ∈ V.left.basicOpen (χ (σ (AddMonoidAlgebra.single x 1)))) ↔
          f.left y ∈ V.left.basicOpen (χ (AddMonoidAlgebra.single (∑ j, b j) 1))) := by
  classical
  obtain ⟨wt, hwt⟩ : ∃ wt : (Fin n → ℤ) →+ ℤ, ∀ x, wt x = ∑ k, x k * w k :=
    ⟨{ toFun := fun x => ∑ k, x k * w k
       map_zero' := by simp
       map_add' := fun x y => by simp [add_mul, Finset.sum_add_distrib] }, fun _ => rfl⟩
  let χC : AddMonoidAlgebra ℂ E →+* Γ(V'.left, ⊤) := f.left.appTop.hom.comp χ
  let algC : Algebra ℂ Γ(V'.left, ⊤) :=
    (χC.comp (algebraMap ℂ (AddMonoidAlgebra ℂ E))).toAlgebra
  let χ' : AddMonoidAlgebra ℂ E →ₐ[ℂ] Γ(V'.left, ⊤) := { χC with commutes' := fun _ => rfl }
  have hχ'w : ∀ x : E, IsWeightFunction ℂ V' (wt x) (χC (AddMonoidAlgebra.single x 1)) :=
    fun x => by
      rw [hwt]
      exact (hχw x).pullback f
  have hU : ∀ i, i ∉ I → ∃ (j : Fin N) (u : Fin n → ℤ), (∀ k, k ∉ I → u k = 0) ∧
      wt (Pi.single i 1) = c j + wt u := fun i hi => by
    obtain ⟨j, u, hu, hw⟩ := hc i hi
    refine ⟨j, u, hu, ?_⟩
    rw [hwt, hwt, ← hw]
    simp [Pi.single_apply]
  have hsum : ∀ t : Fin N → E, (∀ j, ∑ k, (t j : Fin n → ℤ) k * w k = c j) →
      wt ((∑ j, t j : E) : Fin n → ℤ) = ∑ j, c j := fun t ht => by
    rw [AddSubmonoid.coe_finsetSum, map_sum]
    exact Finset.sum_congr rfl fun j _ => (hwt _).trans (ht j)
  have hdiv' : ∀ t : Fin N → E, (∀ j, wt (t j) = c j) → ∃ y ∈ π'.left.appTop.hom.range,
      χ' (AddMonoidAlgebra.single (∑ j, t j) 1) =
        y * χ' (AddMonoidAlgebra.single (∑ j, b j) 1) := fun t ht => by
    have ht' : ∀ j, ∑ k, (t j : Fin n → ℤ) k * w k = c j := fun j => (hwt _).symm.trans (ht j)
    obtain ⟨y, hy⟩ := hdiv t ht'
    have h1 : IsWeightFunction ℂ V' 0 y := by
      refine IsWeightFunction.of_mul V' QV' π' hπ' hgood' (hχ'w (∑ j, b j)) hχ₀ ?_
      rw [zero_add, hsum b hb, ← hsum t ht']
      exact hy ▸ hχ'w (∑ j, t j)
    obtain ⟨r, hr⟩ := exists_of_isWeightFunction_zero ℂ V' QV' π'
      (congrArg CommaMorphism.left hπ') hgood' y h1
    exact ⟨y, ⟨r, hr⟩, hy⟩
  have hev : ∀ (y : V'.left) (g : Γ(V'.left, ⊤)),
      g ∉ RingHom.ker (V'.left.evaluation ⊤ y trivial).hom ↔ y ∈ V'.left.basicOpen g :=
    fun y g => (not_congr RingHom.mem_ker).trans
      (Scheme.evaluation_ne_zero_iff_mem_basicOpen V'.left y trivial g)
  obtain ⟨σ, h, hh, hp, hσ, hloc⟩ := exists_adapted_coordinates I hE wt c b
    (fun j => (hwt _).trans (hb j)) hU χ' hχ₀ π'.left.appTop.hom.range hdiv'
    (V'.left.evaluation ⊤ p trivial).hom
  obtain ⟨h₀, rfl⟩ := hh
  refine ⟨σ, h₀, ?_, by simpa only [hwt] using hσ, fun y hy => ?_⟩
  · have h1 := (Scheme.evaluation_ne_zero_iff_mem_basicOpen V'.left p trivial _).1 hp
    rwa [← Scheme.preimage_basicOpen_top] at h1
  · have h1 : ∀ a, f.left y ∈ V.left.basicOpen (χ a) ↔
        χ' a ∉ RingHom.ker (V'.left.evaluation ⊤ y trivial).hom := fun a => by
      refine Iff.trans ?_ (hev y _).symm
      change _ ↔ y ∈ V'.left.basicOpen (f.left.appTop (χ a))
      rw [← Scheme.preimage_basicOpen_top]
      rfl
    have h2 := hloc (RingHom.ker (V'.left.evaluation ⊤ y trivial).hom) (RingHom.ker_isPrime _)
      ((hev y _).mpr (by
        change y ∈ V'.left.basicOpen (π'.left.appTop h₀)
        rw [← Scheme.preimage_basicOpen_top]
        exact hy))
    exact (forall_congr' fun x => h1 _).trans (h2.trans (h1 _).symm)

end HodgeAtoms
