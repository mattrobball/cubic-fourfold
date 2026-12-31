module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».gm_weight_function
public import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.toric_target_points
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import TauCeti.Geometry.Toric.Algebraic.Fan.DenseTorus
public import TauCeti.Geometry.Toric.Algebraic.Fan.Subdivision
public import TauCeti.Geometry.Toric.Algebraic.IntegralModel
import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.chamber_quotient.chamber_fan
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.chamber_quotient.chart_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.chamber_quotient.pullback_of_charts

/-!
# The chamber quotient is the base change of the toric variety of the chamber fan
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.DiagonalizableGroup TauCeti.Toric
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

local notation "𝐒" => Spec (CommRingCat.of ℂ)
local notation "𝔾" => Grp.X (multiplicativeGroupScheme ℂ)

/-- A point lies where a pulled back function is invertible exactly when the function is not in the
prime of the image point. -/
private theorem mem_basicOpen_weightedSpecPullback_iff {V : Scheme.{0}} {R : CommRingCat.{0}}
    (g : V ⟶ Spec R) (r : R) (x : V) :
    x ∈ V.basicOpen (weightedSpecPullback g r) ↔ r ∉ PrimeSpectrum.asIdeal (R := R) (g x) := by
  rw [weightedSpecPullback_apply, ← Scheme.preimage_basicOpen_top, basicOpen_eq_of_affine]
  rfl

/-- The pullback of the monomial of a sum is the product of the pullbacks. -/
private theorem weightedSpecPullback_single_add {V : Scheme.{0}} {M : Type} [AddCommMonoid M]
    (g : V ⟶ Spec (CommRingCat.of (AddMonoidAlgebra ℂ M))) (x y : M) :
    weightedSpecPullback g (AddMonoidAlgebra.single (x + y) 1) =
      weightedSpecPullback g (AddMonoidAlgebra.single x 1) *
        weightedSpecPullback g (AddMonoidAlgebra.single y 1) := by
  rw [← weightedSpecPullback_mul]
  exact congrArg _ (by rw [AddMonoidAlgebra.single_mul_single, mul_one])

/-- The pullback of the monomial of a multiple is a power. -/
private theorem weightedSpecPullback_single_nsmul {V : Scheme.{0}} {M : Type} [AddCommMonoid M]
    (g : V ⟶ Spec (CommRingCat.of (AddMonoidAlgebra ℂ M))) (n : ℕ) (x : M) :
    weightedSpecPullback g (AddMonoidAlgebra.single (n • x) 1) =
      weightedSpecPullback g (AddMonoidAlgebra.single x 1) ^ n := by
  rw [weightedSpecPullback_apply, weightedSpecPullback_apply, ← map_pow, ← map_pow]
  exact congrArg _ (congrArg _ (by rw [AddMonoidAlgebra.single_pow, one_pow]))

/-- In additive coordinates, the map of affine toric schemes for `τ ≤ σ` is the spectrum of the
inclusion of the dual semigroups. -/
private theorem isoAddMonoidAlgebra_inv_comp_map {N E : Type} [AddCommGroup N] [AddCommGroup E]
    [Module ℝ E] {l : N →+ E} (hl : IsIntegralLattice l) {τ σ : PointedCone ℝ E}
    (φ : N →+ N) (hφ : φ = AddMonoidHom.id N) (g : E →ₗ[ℝ] E) (hfg : ∀ n, g (l n) = l (φ n))
    (hmaps : Set.MapsTo g τ σ) (f : dualSemigroup hl σ →+ dualSemigroup hl τ)
    (hf : ∀ m, (f m : N →+ ℤ) = m) :
    (affineToricSchemeIsoAddMonoidAlgebraSpec hl τ).inv.left ≫
        affineToricSchemeMap hl hl φ g hfg hmaps =
      Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom ℂ f)) ≫
        (affineToricSchemeIsoAddMonoidAlgebraSpec hl σ).inv.left := by
  have key : (affineCoordinateRingMap hl hl φ g hfg hmaps).toRingHom.comp
        (AddMonoidAlgebra.toMultiplicativeAlgEquiv ℂ ℂ (dualSemigroup hl σ)).toRingHom =
      (AddMonoidAlgebra.toMultiplicativeAlgEquiv ℂ ℂ (dualSemigroup hl τ)).toRingHom.comp
        (AddMonoidAlgebra.mapDomainRingHom ℂ f) := by
    have h1 : ∀ (m : dualSemigroup hl σ) (c : ℂ),
        affineCoordinateRingMap hl hl φ g hfg hmaps
            (AddMonoidAlgebra.toMultiplicativeAlgEquiv ℂ ℂ (dualSemigroup hl σ)
              (AddMonoidAlgebra.single m c)) =
          AddMonoidAlgebra.toMultiplicativeAlgEquiv ℂ ℂ (dualSemigroup hl τ)
            (AddMonoidAlgebra.mapDomainRingHom ℂ f (AddMonoidAlgebra.single m c)) := by
      intro m c
      have h2 : dualSemigroupMap hl hl φ g hfg hmaps m = f m := by
        refine Subtype.ext ?_
        rw [coe_dualSemigroupMap, hf, hφ, AddMonoidHom.comp_id]
      have h3 : AddMonoidAlgebra.mapDomainRingHom ℂ f (AddMonoidAlgebra.single m c) =
          AddMonoidAlgebra.single (f m) c := by
        rw [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]
      have he : ∀ {S : Type} [AddCommMonoid S] (m : S) (c : ℂ),
          AddMonoidAlgebra.toMultiplicativeAlgEquiv ℂ ℂ S (AddMonoidAlgebra.single m c) =
            MonoidAlgebra.single (Multiplicative.ofAdd m) c := fun m c => by simp
      rw [h3, ← h2, he, he]
      exact affineCoordinateRingMap_single hl hl φ g hfg hmaps m c
    exact AddMonoidAlgebra.ringHom_ext (fun c => h1 0 c) fun m => h1 m 1
  have key' : (AddMonoidAlgebra.toMultiplicativeAlgEquiv ℂ ℂ
          (dualSemigroup hl τ)).symm.toRingHom.comp
        (affineCoordinateRingMap hl hl φ g hfg hmaps).toRingHom =
      (AddMonoidAlgebra.mapDomainRingHom ℂ f).comp
        (AddMonoidAlgebra.toMultiplicativeAlgEquiv ℂ ℂ (dualSemigroup hl σ)).symm.toRingHom := by
    refine RingHom.ext fun r => (AddMonoidAlgebra.toMultiplicativeAlgEquiv ℂ ℂ
      (dualSemigroup hl τ)).injective ?_
    have h4 := RingHom.congr_fun key
      ((AddMonoidAlgebra.toMultiplicativeAlgEquiv ℂ ℂ (dualSemigroup hl σ)).symm r)
    exact ((AddMonoidAlgebra.toMultiplicativeAlgEquiv ℂ ℂ
      (dualSemigroup hl τ)).apply_symm_apply _).trans
        ((congrArg (affineCoordinateRingMap hl hl φ g hfg hmaps)
          ((AddMonoidAlgebra.toMultiplicativeAlgEquiv ℂ ℂ
            (dualSemigroup hl σ)).apply_symm_apply r)).symm.trans h4)
  rw [affineToricSchemeMap_def, affineToricSchemeIsoAddMonoidAlgebraSpec_inv_left,
    affineToricSchemeIsoAddMonoidAlgebraSpec_inv_left, ← Spec.map_comp, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, key']

/-- A point of the chart of a cone lies in the dense torus exactly when no monomial of the cone
vanishes there. -/
private theorem affineToricChartι_mem_range_denseTorusι_iff {N E : Type} [AddCommGroup N]
    [AddCommGroup E] [Module ℝ E] {l : N →+ E} (hl : IsIntegralLattice l)
    (Φ : TauCeti.Toric.Fan l) (κ : Φ.cones) (h₀ : Nonempty Φ.cones)
    (y : Spec (CommRingCat.of (AddMonoidAlgebra ℂ (dualSemigroup hl κ.1)))) :
    Φ.affineToricChartι κ ((affineToricSchemeIsoAddMonoidAlgebraSpec hl κ.1).inv.left y) ∈
        Set.range (Φ.denseTorusι h₀) ↔
      ∀ m : dualSemigroup hl κ.1, AddMonoidAlgebra.single m (1 : ℂ) ∉
        PrimeSpectrum.asIdeal (R := AddMonoidAlgebra ℂ (dualSemigroup hl κ.1)) y := by
  have hface : (⊥ : PointedCone ℝ E).IsFaceOf κ.1 := (Φ.isToricCone κ.2).salient.bot_isFaceOf
  have hrange : Set.range (Φ.denseTorusι h₀) =
      Φ.affineToricChartι κ '' Set.range (faceAffineToricSchemeMap Φ.lattice hface) := by
    rw [show Φ.denseTorusι h₀ = faceAffineToricSchemeMap Φ.lattice hface ≫
      Φ.affineToricChartι κ from Φ.denseTorusι_face κ]
    exact Set.range_comp (Φ.affineToricChartι κ) (faceAffineToricSchemeMap Φ.lattice hface)
  rw [hrange, (Φ.affineToricChartι κ).isOpenEmbedding.injective.mem_set_image]
  set w := (affineToricSchemeIsoAddMonoidAlgebraSpec hl κ.1).inv.left y with hw
  have hmem : ∀ m : dualSemigroup hl κ.1,
      (MonoidAlgebra.single (Multiplicative.ofAdd m) (1 : ℂ) : affineCoordinateRing hl κ.1) ∈
          PrimeSpectrum.asIdeal (R := affineCoordinateRing hl κ.1) w ↔
        AddMonoidAlgebra.single m (1 : ℂ) ∈
          PrimeSpectrum.asIdeal (R := AddMonoidAlgebra ℂ (dualSemigroup hl κ.1)) y := by
    intro m
    have h1 : (AddMonoidAlgebra.toMultiplicativeAlgEquiv ℂ ℂ (dualSemigroup hl κ.1)).symm
        (MonoidAlgebra.single (Multiplicative.ofAdd m) (1 : ℂ)) =
          AddMonoidAlgebra.single m 1 := by
      rw [AlgEquiv.symm_apply_eq]
      simp
    rw [hw, affineToricSchemeIsoAddMonoidAlgebraSpec_inv_left, ← h1]
    rfl
  have hunit : ∀ m : dualSemigroup hl κ.1, IsUnit (faceAffineCoordinateRingMap hl hface
      (MonoidAlgebra.single (Multiplicative.ofAdd m) (1 : ℂ))) := by
    intro m
    have hneg : -(m : N →+ ℤ) ∈ dualSemigroup hl (⊥ : PointedCone ℝ E) := by
      refine (mem_dualSemigroup hl _).2 fun x hx => ?_
      rw [(Submodule.mem_bot _).1 hx, map_zero]
    rw [faceAffineCoordinateRingMap_single]
    refine IsUnit.of_mul_eq_one (MonoidAlgebra.single (Multiplicative.ofAdd ⟨_, hneg⟩) 1) ?_
    rw [MonoidAlgebra.single_mul_single, one_mul, ← ofAdd_add, MonoidAlgebra.one_def]
    congr 2
    exact Subtype.ext (add_neg_cancel _)
  obtain ⟨m₀, hm₀⟩ := IsLatticeRational.exists_isLocalization_away_faceAffineCoordinateRingMap
    hl (Φ.isToricCone κ.2).rational hface
  constructor
  · rintro ⟨z, hz⟩ m hm
    have h1 := (hmem m).2 hm
    rw [← hz, faceAffineToricSchemeMap_def] at h1
    have hz' : PrimeSpectrum (affineCoordinateRing hl (⊥ : PointedCone ℝ E)) := z
    exact (PrimeSpectrum.isPrime (R := affineCoordinateRing hl (⊥ : PointedCone ℝ E)) z).ne_top
      (Ideal.eq_top_of_isUnit_mem _ h1 (hunit m))
  · intro hy
    let := (faceAffineCoordinateRingMap hl hface).toRingHom.toAlgebra
    have := hm₀
    have hr : Set.range (faceAffineToricSchemeMap hl hface) =
        (PrimeSpectrum.basicOpen (R := affineCoordinateRing hl κ.1)
          (MonoidAlgebra.single (Multiplicative.ofAdd m₀) (1 : ℂ)) :
            Set (PrimeSpectrum (affineCoordinateRing hl κ.1))) := by
      rw [faceAffineToricSchemeMap_def]
      exact PrimeSpectrum.localization_away_comap_range _ _
    have h2 : w ∈ Set.range (faceAffineToricSchemeMap hl hface) := by
      rw [hr]
      exact fun h => hy m₀ ((hmem m₀).1 h)
    exact h2

/-- Let the affine scheme `V` over `QV` be the base change of the spectrum of the algebra of `P'`,
and let `D` be an affine open of the good quotient whose preimage is where the monomial of `s` is
invertible, `s` of positive weight. Then `D` is the base change of the spectrum of the algebra of the
dual semigroup of the chamber of `s`, and a monomial there pulls back to a quotient of monomials. -/
private theorem exists_isPullback_chamberCone_chart {N E J : Type} [AddCommGroup N] [AddCommGroup E]
    [Module ℝ E] [Finite J] {l : N →+ E} (hl : IsIntegralLattice l) (h : J → ℤ) (v : J → N)
    (P' : AddSubmonoid (ℤ × (N →+ ℤ))) (hP' : ∀ x, x ∈ P' ↔ ∀ j, 0 ≤ x.1 * h j + x.2 (v j))
    (σ : PointedCone ℝ E) (j₀ : dualSemigroup hl σ →+ P')
    (hj₀ : ∀ m, (j₀ m : ℤ × (N →+ ℤ)) = (0, (m : N →+ ℤ))) (ε : ℤ) (hε : ε ≠ 0)
    (V QV V' P : Over 𝐒) [IsAffine V.left] [IsAffine QV.left]
    [ModObj 𝔾 V] [actV' : ModObj 𝔾 V'] (π : V ⟶ QV) (p : V' ⟶ P)
    (hp : actV'.smul ≫ p = snd 𝔾 V' ≫ p) (hgood : affineGoodQuotient 𝔾 V' P actV' p hp)
    (i : V' ⟶ V) [IsModHom 𝔾 i] [IsOpenImmersion i.left] (a : P ⟶ QV) (hpa : p ≫ a = i ≫ π)
    (χ : V.left ⟶ Spec (CommRingCat.of (AddMonoidAlgebra ℂ P')))
    (κ₀ : QV.left ⟶ Spec (CommRingCat.of (AddMonoidAlgebra ℂ (dualSemigroup hl σ))))
    (hsq : IsPullback χ π.left
      (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom ℂ j₀))) κ₀)
    (hχ : ∀ x : P', IsWeightFunction ℂ V (ε * (x : ℤ × (N →+ ℤ)).1)
      (weightedSpecPullback χ (AddMonoidAlgebra.single x 1)))
    (s : P') (κ : PointedCone ℝ E)
    (hκ : κ = PointedCone.hull ℝ (l '' (v '' {j | (s : ℤ × (N →+ ℤ)).1 * h j +
      (s : ℤ × (N →+ ℤ)).2 (v j) = 0})))
    (f₀ : dualSemigroup hl σ →+ dualSemigroup hl κ) (hf₀ : ∀ m, (f₀ m : N →+ ℤ) = m)
    (hle : V.left.basicOpen (weightedSpecPullback χ (AddMonoidAlgebra.single s 1)) ≤
      i.left.opensRange)
    (D : P.left.Opens) (hD : IsAffineOpen D)
    (hDs : p.left ⁻¹ᵁ D =
      i.left ⁻¹ᵁ V.left.basicOpen (weightedSpecPullback χ (AddMonoidAlgebra.single s 1))) :
    ∃ θ : D.toScheme ⟶ Spec (CommRingCat.of (AddMonoidAlgebra ℂ (dualSemigroup hl κ))),
      (∀ (m : dualSemigroup hl κ) (x : P') (k : ℕ),
        (x : ℤ × (N →+ ℤ)) = (0, (m : N →+ ℤ)) + k • (s : ℤ × (N →+ ℤ)) →
        weightedSpecPullback ((p.left ∣_ D) ≫ θ) (AddMonoidAlgebra.single m 1) *
          weightedSpecPullback (((p.left ⁻¹ᵁ D).ι ≫ i.left) ≫ χ)
            (AddMonoidAlgebra.single s 1) ^ k =
          weightedSpecPullback (((p.left ⁻¹ᵁ D).ι ≫ i.left) ≫ χ)
            (AddMonoidAlgebra.single x 1)) ∧
      IsPullback θ (D.ι ≫ a.left)
        (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom ℂ f₀))) κ₀ := by
  let T : AddSubmonoid (ℤ × (N →+ ℤ)) :=
    { carrier := {x | ∃ k : ℕ, k • (s : ℤ × (N →+ ℤ)) + x ∈ P'}
      zero_mem' := ⟨0, by rw [zero_nsmul, add_zero]; exact P'.zero_mem⟩
      add_mem' := by
        rintro x y ⟨k, hk⟩ ⟨k', hk'⟩
        refine ⟨k + k', ?_⟩
        have h1 : (k + k') • (s : ℤ × (N →+ ℤ)) + (x + y) =
            (k • (s : ℤ × (N →+ ℤ)) + x) + (k' • (s : ℤ × (N →+ ℤ)) + y) := by
          rw [add_nsmul]
          abel
        rw [h1]
        exact P'.add_mem hk hk' }
  have hP'T : P' ≤ T := fun x hx => ⟨0, by rwa [zero_nsmul, zero_add]⟩
  let f : P' →+ T := AddSubmonoid.inclusion hP'T
  have hchart : ∀ m : N →+ ℤ, m ∈ dualSemigroup hl κ ↔
      ∃ k : ℕ, k • (s : ℤ × (N →+ ℤ)) + (0, m) ∈ P' := by
    intro m
    rw [hκ, mem_dualSemigroup_chamberCone_iff hl ((hP' _).1 s.2) m]
    exact exists_congr fun k => (hP' _).symm
  let j : dualSemigroup hl κ →+ T :=
    { toFun := fun m => ⟨(0, (m : N →+ ℤ)), (hchart _).1 m.2⟩
      map_zero' := rfl
      map_add' := fun m m' => Subtype.ext (Prod.ext (add_zero (0 : ℤ)).symm rfl) }
  let wt : T →+ ℤ := (AddMonoidHom.mulLeft ε).comp
    ((AddMonoidHom.fst ℤ (N →+ ℤ)).comp T.subtype)
  have hwt : ∀ x : T, wt x = 0 ↔ x ∈ Set.range j := by
    intro x
    constructor
    · intro h0
      have h1 : (x : ℤ × (N →+ ℤ)).1 = 0 := (mul_eq_zero.1 h0).resolve_left hε
      have h2 : ((0 : ℤ), (x : ℤ × (N →+ ℤ)).2) = (x : ℤ × (N →+ ℤ)) := Prod.ext h1.symm rfl
      have h3 : (x : ℤ × (N →+ ℤ)).2 ∈ dualSemigroup hl κ := by
        obtain ⟨k, hk⟩ := x.2
        exact (hchart _).2 ⟨k, by rwa [h2]⟩
      exact ⟨⟨_, h3⟩, Subtype.ext h2⟩
    · rintro ⟨m, rfl⟩
      exact mul_zero ε
  have hs : IsAddUnit (f s) := by
    have hneg : -(s : ℤ × (N →+ ℤ)) ∈ T := ⟨1, by rw [one_nsmul, add_neg_cancel]; exact P'.zero_mem⟩
    exact isAddUnit_iff_exists.2 ⟨⟨_, hneg⟩, Subtype.ext (add_neg_cancel _),
      Subtype.ext (neg_add_cancel _)⟩
  have hsurj : ∀ y : T, ∃ k : ℕ, y + k • f s ∈ Set.range f := by
    intro y
    obtain ⟨k, hk⟩ := y.2
    exact ⟨k, ⟨_, hk⟩, Subtype.ext (add_comm _ _)⟩
  have hc : j.comp f₀ = f.comp j₀ := by
    refine AddMonoidHom.ext fun m => Subtype.ext ?_
    change ((0 : ℤ), (f₀ m : N →+ ℤ)) = (j₀ m : ℤ × (N →+ ℤ))
    rw [hf₀, hj₀]
  obtain ⟨θ, hθ, hPB⟩ := exists_isPullback_chamber_chart j₀ f
    (AddSubmonoid.inclusion_injective hP'T) s hs hsurj j
    (fun m m' e => Subtype.ext (congrArg (fun t : T => (t : ℤ × (N →+ ℤ)).2) e)) f₀ hc wt hwt
    V QV V' P π p hp hgood i a hpa χ κ₀ hsq (fun x => hχ x) hle D hD hDs
  refine ⟨θ, fun m x k hx => ?_, hPB⟩
  rw [weightedSpecPullback_precomp (p.left ∣_ D) θ, weightedSpecPullback_precomp _ χ,
    weightedSpecPullback_precomp _ χ]
  exact hθ m x k (Subtype.ext hx)

/-- Let `P'` be the monoid of the pairs `(d, m)` of an integer and a character `m` of a lattice `N`
with `d * h j + m (v j) ≥ 0` for finitely many `(h j, v j)`, let `σ` be the cone of the `v j`, and
let the affine scheme `V` over `QV` be the base change of the spectrum of the algebra of `P'` along
a morphism `κ₀` from `QV` to the affine toric scheme of `σ`, with an action of `𝔾ₘ` for which the
monomial of `(d, m)` has weight `ε * d`. Let `V'` be the union of the loci in `V` where a monomial
with `d > 0` is invertible, and let `P` be a good quotient of `V'`, separated over `QV`, such that
these loci are preimages of affine opens. Then `P` is the base change along `κ₀` of the toric scheme
of the fan `Φ` of the chambers with `d > 0`, a subdivision of `σ`. The preimage of the dense torus
is the image of the locus where all monomials are invertible. -/
theorem exists_isPullback_chamberFan {N E J : Type} [AddCommGroup N] [AddCommGroup E] [Module ℝ E]
    [Finite J] {l : N →+ E} (hl : IsIntegralLattice l) (h : J → ℤ) (v : J → N)
    (P' : AddSubmonoid (ℤ × (N →+ ℤ))) (hP' : ∀ x, x ∈ P' ↔ ∀ j, 0 ≤ x.1 * h j + x.2 (v j))
    (hσ : IsToricCone l (PointedCone.hull ℝ (l '' Set.range v))) (Φ : TauCeti.Toric.Fan l)
    (hsub : Φ.IsSubdivision (TauCeti.Toric.Fan.ofCone hl hσ))
    (hΦ : ∀ κ, κ ∈ Φ.cones ↔ ∃ s : ℤ × (N →+ ℤ), 0 < s.1 ∧ (∀ j, 0 ≤ s.1 * h j + s.2 (v j)) ∧
      κ = PointedCone.hull ℝ (l '' (v '' {j | s.1 * h j + s.2 (v j) = 0})))
    (j₀ : dualSemigroup hl (PointedCone.hull ℝ (l '' Set.range v)) →+ P')
    (hj₀ : ∀ m, (j₀ m : ℤ × (N →+ ℤ)) = (0, (m : N →+ ℤ))) (ε : ℤ) (hε : ε ≠ 0)
    (V QV V' P : Over 𝐒) [IsAffine V.left] [IsAffine QV.left] [IsIntegral P.left]
    [ModObj 𝔾 V] [actV' : ModObj 𝔾 V'] (π : V ⟶ QV) (p : V' ⟶ P)
    (hp : actV'.smul ≫ p = snd 𝔾 V' ≫ p) (hgood : affineGoodQuotient 𝔾 V' P actV' p hp)
    (i : V' ⟶ V) [IsModHom 𝔾 i] [IsOpenImmersion i.left] (a : P ⟶ QV) [IsSeparated a.left]
    (hpa : p ≫ a = i ≫ π) (χ : V.left ⟶ Spec (CommRingCat.of (AddMonoidAlgebra ℂ P')))
    (κ₀ : QV.left ⟶ Spec (CommRingCat.of (AddMonoidAlgebra ℂ
      (dualSemigroup hl (PointedCone.hull ℝ (l '' Set.range v))))))
    (hsq : IsPullback χ π.left
      (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom ℂ j₀))) κ₀)
    (hχ : ∀ x : P', IsWeightFunction ℂ V (ε * (x : ℤ × (N →+ ℤ)).1)
      (weightedSpecPullback χ (AddMonoidAlgebra.single x 1)))
    (hi : i.left.opensRange = ⨆ s : {s : P' // 0 < (s : ℤ × (N →+ ℤ)).1},
      V.left.basicOpen (weightedSpecPullback χ (AddMonoidAlgebra.single s.1 1)))
    (hD : ∀ s : P', 0 < (s : ℤ × (N →+ ℤ)).1 → ∃ D : P.left.Opens, IsAffineOpen D ∧
      p.left ⁻¹ᵁ D =
        i.left ⁻¹ᵁ V.left.basicOpen (weightedSpecPullback χ (AddMonoidAlgebra.single s 1))) :
    ∃ θ : P.left ⟶ Φ.algebraicRealization,
      IsPullback θ a.left hsub.toFanHom.algebraicMap
        (κ₀ ≫ (affineToricSchemeIsoAddMonoidAlgebraSpec hl _).inv.left ≫
          (TauCeti.Toric.Fan.ofCone hl hσ).affineToricChartι
            ⟨_, (TauCeti.Toric.Fan.mem_ofCone_cones hl hσ).2 (.refl _)⟩) ∧
      ∀ (hΦ₀ : Nonempty Φ.cones) (z : V'.left),
        θ (p.left z) ∈ Set.range (Φ.denseTorusι hΦ₀) ↔ ∀ x : P',
          i.left z ∈ V.left.basicOpen (weightedSpecPullback χ (AddMonoidAlgebra.single x 1)) := by
  classical
  have : IsAffineHom p.left := hgood.1
  have : Surjective p.left := hgood.2.1
  let I := {s : P' // 0 < (s : ℤ × (N →+ ℤ)).1}
  let κ : I → Φ.cones := fun s => ⟨PointedCone.hull ℝ (l '' (v '' {j |
    (s.1 : ℤ × (N →+ ℤ)).1 * h j + (s.1 : ℤ × (N →+ ℤ)).2 (v j) = 0})),
      (hΦ _).2 ⟨s.1, s.2, (hP' _).1 s.1.2, rfl⟩⟩
  have hκσ : ∀ s, (κ s).1 ≤ PointedCone.hull ℝ (l '' Set.range v) := fun s =>
    Submodule.span_mono (Set.image_mono (Set.image_subset_range _ _))
  let f₀ : ∀ s, dualSemigroup hl (PointedCone.hull ℝ (l '' Set.range v)) →+
      dualSemigroup hl (κ s).1 := fun s => AddSubmonoid.inclusion (dualSemigroup_anti hl (hκσ s))
  let B : P' → V.left.Opens := fun x =>
    V.left.basicOpen (weightedSpecPullback χ (AddMonoidAlgebra.single x 1))
  have hBadd : ∀ x y : P', B (x + y) = B x ⊓ B y := fun x y => by
    change V.left.basicOpen _ = _
    rw [weightedSpecPullback_single_add, Scheme.basicOpen_mul]
  have hBle : ∀ s : I, B s.1 ≤ i.left.opensRange := fun s => by
    rw [hi]
    exact le_iSup (fun t : I => B t.1) s
  choose D hDa hDs using fun s : I => hD s.1 s.2
  choose θ hform hPB using fun s : I => exists_isPullback_chamberCone_chart hl h v P' hP'
    (PointedCone.hull ℝ (l '' Set.range v)) j₀ hj₀ ε hε V QV V' P π p hp hgood i a hpa χ κ₀ hsq hχ
    s.1 (κ s).1 rfl (f₀ s) (fun _ => rfl) (hBle s) (D s) (hDa s) (hDs s)
  have hple : ∀ U W : P.left.Opens, p.left ⁻¹ᵁ U ≤ p.left ⁻¹ᵁ W → U ≤ W := by
    intro U W hUW x hx
    obtain ⟨z, rfl⟩ := p.left.surjective x
    exact hUW hx
  have hcover : ⨆ s, D s = ⊤ := by
    refine eq_top_iff.2 fun x _ => ?_
    obtain ⟨z, rfl⟩ := p.left.surjective x
    have h1 : i.left z ∈ i.left.opensRange := ⟨z, rfl⟩
    rw [hi] at h1
    obtain ⟨s, hs⟩ := TopologicalSpace.Opens.mem_iSup.1 h1
    refine TopologicalSpace.Opens.mem_iSup.2 ⟨s, ?_⟩
    change z ∈ p.left ⁻¹ᵁ D s
    rw [hDs s]
    exact hs
  have hunit : ∀ s : I, IsUnit (weightedSpecPullback (((p.left ⁻¹ᵁ D s).ι ≫ i.left) ≫ χ)
      (AddMonoidAlgebra.single s.1 1)) := by
    intro s
    refine (p.left ⁻¹ᵁ D s).toScheme.toLocallyRingedSpace.toRingedSpace.isUnit_of_isUnit_germ ⊤ _
      fun w _ => (Scheme.mem_basicOpen_top _ _ w).1 ?_
    have h1 : w.1 ∈ i.left ⁻¹ᵁ B s.1 := hDs s ▸ w.2
    exact (mem_basicOpen_weightedSpecPullback_iff _ _ w).2
      ((mem_basicOpen_weightedSpecPullback_iff χ _ (i.left w.1)).1 h1)
  have hinj : ∀ O : P.left.Opens, Function.Injective (p.left ∣_ O).appTop := by
    intro O
    have hsec := affineGoodQuotient_sectionwise 𝔾 V' P p (congrArg CommaMorphism.left hp) hgood
    intro x y hxy
    rw [morphismRestrict_appTop] at hxy
    exact (hsec _).1 ((ConcreteCategory.bijective_of_isIso (V'.left.presheaf.map
      (eqToHom (image_morphismRestrict_preimage p.left O ⊤)).op)).1 hxy)
  have hDle : ∀ (s u : I) (t : P'), u.1 = s.1 + t → D u ≤ D s := by
    intro s u t hu
    refine hple _ _ ?_
    rw [hDs, hDs]
    change i.left ⁻¹ᵁ B u.1 ≤ i.left ⁻¹ᵁ B s.1
    rw [hu, hBadd]
    exact fun w hw => hw.1
  have hres : ∀ (s u : I) (t : P') (hu : u.1 = s.1 + t),
      P.left.homOfLE (hDle s u t hu) ≫ θ s ≫
          (affineToricSchemeIsoAddMonoidAlgebraSpec hl (κ s).1).inv.left ≫
            Φ.affineToricChartι (κ s) =
        θ u ≫ (affineToricSchemeIsoAddMonoidAlgebraSpec hl (κ u).1).inv.left ≫
          Φ.affineToricChartι (κ u) := by
    intro s u t hu
    have hu' : (u.1 : ℤ × (N →+ ℤ)) = (s.1 : ℤ × (N →+ ℤ)) + (t : ℤ × (N →+ ℤ)) :=
      congrArg Subtype.val hu
    have hκle : (κ u).1 ≤ (κ s).1 := by
      refine Submodule.span_mono (Set.image_mono (Set.image_mono fun j hj => ?_))
      have h1 := (hP' _).1 s.1.2 j
      have h2 := (hP' _).1 t.2 j
      have h3 : (u.1 : ℤ × (N →+ ℤ)).1 * h j + (u.1 : ℤ × (N →+ ℤ)).2 (v j) = 0 := hj
      rw [hu', Prod.fst_add, Prod.snd_add, AddMonoidHom.add_apply, add_mul] at h3
      change (s.1 : ℤ × (N →+ ℤ)).1 * h j + (s.1 : ℤ × (N →+ ℤ)).2 (v j) = 0
      omega
    have hface : (κ u).1.IsFaceOf (κ s).1 := Φ.isFaceOf_of_le (κ s).2 (κ u).2 hκle
    let incl : dualSemigroup hl (κ s).1 →+ dualSemigroup hl (κ u).1 :=
      AddSubmonoid.inclusion (dualSemigroup_anti hl hκle)
    have hconst : (P.left.homOfLE (hDle s u t hu) ≫ θ s) ≫
          Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom ℂ (f₀ s))) =
        θ u ≫ Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom ℂ (f₀ u))) := by
      rw [Category.assoc, (hPB s).w, (hPB u).w, Category.assoc, Scheme.homOfLE_ι_assoc,
        Category.assoc]
    have hzero : ∀ {M M' : Type} [AddCommMonoid M] [AddCommMonoid M'] (φ : M →+ M') (c : ℂ),
        AddMonoidAlgebra.mapDomainRingHom ℂ φ (AddMonoidAlgebra.single 0 c) =
          AddMonoidAlgebra.single 0 c := by
      intro M M' _ _ φ c
      rw [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single, map_zero]
    have hc : ∀ c : ℂ, weightedSpecPullback (P.left.homOfLE (hDle s u t hu) ≫ θ s)
          (AddMonoidAlgebra.single 0 c) =
        weightedSpecPullback (θ u) (AddMonoidAlgebra.single 0 c) := by
      intro c
      have h1 := congrArg (fun g => weightedSpecPullback g (R := CommRingCat.of
        (AddMonoidAlgebra ℂ (dualSemigroup hl (PointedCone.hull ℝ (l '' Set.range v)))))
        (AddMonoidAlgebra.single 0 c)) hconst
      simp only [weightedSpecPullback_comp] at h1
      change weightedSpecPullback (P.left.homOfLE (hDle s u t hu) ≫ θ s)
          (AddMonoidAlgebra.mapDomainRingHom ℂ (f₀ s) (AddMonoidAlgebra.single 0 c)) =
        weightedSpecPullback (θ u)
          (AddMonoidAlgebra.mapDomainRingHom ℂ (f₀ u) (AddMonoidAlgebra.single 0 c)) at h1
      rwa [hzero, hzero] at h1
    have hm : ∀ m : dualSemigroup hl (κ s).1,
        weightedSpecPullback (P.left.homOfLE (hDle s u t hu) ≫ θ s)
            (AddMonoidAlgebra.single m 1) =
          weightedSpecPullback (θ u) (AddMonoidAlgebra.single (incl m) 1) := by
      intro m
      obtain ⟨K, hK⟩ := (mem_dualSemigroup_chamberCone_iff hl ((hP' _).1 s.1.2)
        (m : N →+ ℤ)).1 m.2
      let x : P' := ⟨_, (hP' _).2 hK⟩
      have hx : (x : ℤ × (N →+ ℤ)) = (0, (m : N →+ ℤ)) + K • (s.1 : ℤ × (N →+ ℤ)) :=
        add_comm _ _
      have hx' : ((x + K • t : P') : ℤ × (N →+ ℤ)) =
          (0, (incl m : N →+ ℤ)) + K • (u.1 : ℤ × (N →+ ℤ)) := by
        change (x : ℤ × (N →+ ℤ)) + K • (t : ℤ × (N →+ ℤ)) =
          (0, (m : N →+ ℤ)) + K • (u.1 : ℤ × (N →+ ℤ))
        rw [hx, hu', nsmul_add, add_assoc]
      have hpre : p.left ⁻¹ᵁ D u ≤ p.left ⁻¹ᵁ D s := fun w hw => hDle s u t hu hw
      have hα : V'.left.homOfLE hpre ≫ (((p.left ⁻¹ᵁ D s).ι ≫ i.left) ≫ χ) =
          ((p.left ⁻¹ᵁ D u).ι ≫ i.left) ≫ χ := by
        rw [Category.assoc, Category.assoc, Scheme.homOfLE_ι_assoc]
      have hβ : V'.left.homOfLE hpre ≫ ((p.left ∣_ D s) ≫ θ s) =
          (p.left ∣_ D u) ≫ (P.left.homOfLE (hDle s u t hu) ≫ θ s) := by
        have h1 : V'.left.homOfLE hpre ≫ (p.left ∣_ D s) =
            (p.left ∣_ D u) ≫ P.left.homOfLE (hDle s u t hu) := by
          rw [← cancel_mono (D s).ι]
          simp only [Category.assoc, morphismRestrict_ι, Scheme.homOfLE_ι, Scheme.homOfLE_ι_assoc]
        rw [reassoc_of% h1]
      have h1 := congrArg (fun q => (V'.left.homOfLE hpre).appTop q) (hform s m x K hx)
      simp only [map_mul, map_pow, ← weightedSpecPullback_precomp] at h1
      rw [hα, hβ] at h1
      have h2 := hform u (incl m) (x + K • t) K hx'
      have h3 := hunit u
      rw [weightedSpecPullback_single_add _ x, weightedSpecPullback_single_nsmul, hu,
        weightedSpecPullback_single_add] at h2
      rw [hu, weightedSpecPullback_single_add] at h3
      have h4 : weightedSpecPullback ((p.left ∣_ D u) ≫ (P.left.homOfLE (hDle s u t hu) ≫ θ s))
            (AddMonoidAlgebra.single m 1) =
          weightedSpecPullback ((p.left ∣_ D u) ≫ θ u) (AddMonoidAlgebra.single (incl m) 1) := by
        refine (h3.pow K).mul_right_cancel ?_
        rw [h2, ← h1, mul_pow, mul_assoc]
      rw [weightedSpecPullback_precomp (p.left ∣_ D u),
        weightedSpecPullback_precomp (p.left ∣_ D u)] at h4
      exact hinj (D u) h4
    have hmono : P.left.homOfLE (hDle s u t hu) ≫ θ s =
        θ u ≫ Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom ℂ incl)) := by
      have key : ((Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra ℂ
              (dualSemigroup hl (κ s).1)))).inv ≫
            (P.left.homOfLE (hDle s u t hu) ≫ θ s).appTop).hom =
          (((Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra ℂ
              (dualSemigroup hl (κ u).1)))).inv ≫ (θ u).appTop).hom).comp
            (AddMonoidAlgebra.mapDomainRingHom ℂ incl) := by
        refine AddMonoidAlgebra.ringHom_ext (fun c => ?_) fun m => ?_
        · refine (weightedSpecPullback_apply (R := CommRingCat.of (AddMonoidAlgebra ℂ
            (dualSemigroup hl (κ s).1))) _ _).symm.trans ((hc c).trans ?_)
          rw [RingHom.comp_apply, hzero]
          exact weightedSpecPullback_apply (R := CommRingCat.of (AddMonoidAlgebra ℂ
            (dualSemigroup hl (κ u).1))) _ _
        · have h5 : AddMonoidAlgebra.mapDomainRingHom ℂ incl (AddMonoidAlgebra.single m 1) =
              AddMonoidAlgebra.single (incl m) 1 := by
            rw [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]
          refine (weightedSpecPullback_apply (R := CommRingCat.of (AddMonoidAlgebra ℂ
            (dualSemigroup hl (κ s).1))) _ _).symm.trans ((hm m).trans ?_)
          rw [RingHom.comp_apply, h5]
          exact weightedSpecPullback_apply (R := CommRingCat.of (AddMonoidAlgebra ℂ
            (dualSemigroup hl (κ u).1))) _ _
      refine hom_ext_weightedSpecPullback fun r => ?_
      rw [weightedSpecPullback_comp, weightedSpecPullback_apply, weightedSpecPullback_apply]
      exact RingHom.congr_fun key r
    have hfm : (affineToricSchemeIsoAddMonoidAlgebraSpec hl (κ u).1).inv.left ≫
          faceAffineToricSchemeMap hl hface =
        Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom ℂ incl)) ≫
          (affineToricSchemeIsoAddMonoidAlgebraSpec hl (κ s).1).inv.left := by
      rw [faceAffineToricSchemeMap_eq_affineToricSchemeMap]
      exact isoAddMonoidAlgebra_inv_comp_map hl _ rfl _ _ _ incl fun _ => rfl
    have hface' : faceAffineToricSchemeMap hl hface ≫ Φ.affineToricChartι (κ s) =
        Φ.affineToricChartι (κ u) :=
      Φ.faceAffineToricSchemeMap_comp_affineToricChartι (τ := κ u) (σ := κ s) hface
    rw [← hface', reassoc_of% hfm, reassoc_of% hmono]
  let G : ∀ s, (D s).toScheme ⟶ Φ.algebraicRealization := fun s =>
    θ s ≫ (affineToricSchemeIsoAddMonoidAlgebraSpec hl (κ s).1).inv.left ≫
      Φ.affineToricChartι (κ s)
  have hover : ∀ s t : I, P.left.homOfLE (inf_le_left : D s ⊓ D t ≤ D s) ≫ G s =
      P.left.homOfLE (inf_le_right : D s ⊓ D t ≤ D t) ≫ G t := by
    intro s t
    let u : I := ⟨s.1 + t.1, add_pos s.2 t.2⟩
    have hinf : D s ⊓ D t ≤ D u := by
      refine hple _ _ ?_
      rw [hDs u]
      change p.left ⁻¹ᵁ D s ⊓ p.left ⁻¹ᵁ D t ≤ i.left ⁻¹ᵁ B (s.1 + t.1)
      rw [hDs, hDs, hBadd]
      exact le_rfl
    have h1 : P.left.homOfLE (inf_le_left : D s ⊓ D t ≤ D s) =
        P.left.homOfLE hinf ≫ P.left.homOfLE (hDle s u t.1 rfl) :=
      (P.left.homOfLE_homOfLE _ _).symm
    have h2 : P.left.homOfLE (inf_le_right : D s ⊓ D t ≤ D t) =
        P.left.homOfLE hinf ≫ P.left.homOfLE (hDle t u s.1 (add_comm _ _)) :=
      (P.left.homOfLE_homOfLE _ _).symm
    rw [h1, h2, Category.assoc, Category.assoc]
    exact congrArg _ ((hres s u t.1 rfl).trans (hres t u s.1 (add_comm _ _)).symm)
  let 𝒰 := P.left.openCoverOfIsOpenCover D hcover
  have hcompat : ∀ s t : I, pullback.fst (D s).ι (D t).ι ≫ G s =
      pullback.snd (D s).ι (D t).ι ≫ G t := by
    intro s t
    have h1 := isPullback_opens_inf (D s) (D t)
    rw [← cancel_epi h1.isoPullback.hom, h1.isoPullback_hom_fst_assoc,
      h1.isoPullback_hom_snd_assoc]
    exact hover s t
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : P.left ⟶ Φ.algebraicRealization, ∀ s, (D s).ι ≫ Θ = G s :=
    ⟨𝒰.glueMorphisms G hcompat, fun s => 𝒰.ι_glueMorphisms G hcompat s⟩
  have hsqr : ∀ s : I, IsPullback
      (θ s ≫ (affineToricSchemeIsoAddMonoidAlgebraSpec hl (κ s).1).inv.left) ((D s).ι ≫ a.left)
      (Φ.affineToricChartι (κ s) ≫ hsub.toFanHom.algebraicMap)
      (κ₀ ≫ (affineToricSchemeIsoAddMonoidAlgebraSpec hl _).inv.left ≫
        (TauCeti.Toric.Fan.ofCone hl hσ).affineToricChartι
          ⟨_, (TauCeti.Toric.Fan.mem_ofCone_cones hl hσ).2 (.refl _)⟩) := by
    intro s
    have hmaps : Set.MapsTo hsub.toFanHom.realMap ((κ s).1 : Set E)
        (PointedCone.hull ℝ (l '' Set.range v) : Set E) := by
      rw [hsub.toFanHom_realMap]
      exact fun x hx => hκσ s hx
    rw [hsub.toFanHom.affineToricChartι_comp_algebraicMap_of_mapsTo (κ s)
      ⟨_, (TauCeti.Toric.Fan.mem_ofCone_cones hl hσ).2 (.refl _)⟩ hmaps]
    have h1 := isoAddMonoidAlgebra_inv_comp_map hl hsub.toFanHom.latticeMap
      hsub.toFanHom_latticeMap hsub.toFanHom.realMap hsub.toFanHom.map_lattice hmaps (f₀ s)
      fun _ => rfl
    have : IsIso (affineToricSchemeIsoAddMonoidAlgebraSpec hl (κ s).1).inv.left :=
      ((Over.forget _).mapIso
        (affineToricSchemeIsoAddMonoidAlgebraSpec hl (κ s).1).symm).isIso_hom
    have : IsIso (affineToricSchemeIsoAddMonoidAlgebraSpec hl
        (PointedCone.hull ℝ (l '' Set.range v))).inv.left :=
      ((Over.forget _).mapIso (affineToricSchemeIsoAddMonoidAlgebraSpec hl
        (PointedCone.hull ℝ (l '' Set.range v))).symm).isIso_hom
    have h2 := (hPB s).paste_horiz (IsPullback.of_horiz_isIso ⟨h1⟩)
    refine h2.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (asIso ((TauCeti.Toric.Fan.ofCone hl hσ).affineToricChartι
        ⟨_, (TauCeti.Toric.Fan.mem_ofCone_cones hl hσ).2 (.refl _)⟩)) ?_ ?_ ?_ ?_
    · rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp]
    · rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp]
    · rw [asIso_hom, Iso.refl_hom, Category.id_comp]
    · rw [asIso_hom, Iso.refl_hom, Category.id_comp, Category.assoc]
  have hj : ⨆ s, (Φ.affineToricChartι (κ s)).opensRange = ⊤ := by
    refine eq_top_iff.2 fun x _ => ?_
    obtain ⟨τ, y, hy⟩ := Φ.exists_affineToricChartι_apply_eq x
    obtain ⟨t, ht0, htj, hτ⟩ := (hΦ τ.1).1 τ.2
    let s : I := ⟨⟨t, (hP' t).2 htj⟩, ht0⟩
    have h1 : κ s = τ := Subtype.ext hτ.symm
    refine TopologicalSpace.Opens.mem_iSup.2 ⟨s, ?_⟩
    rw [h1]
    exact ⟨y, hy⟩
  have hΘθ : ∀ s, (θ s ≫ (affineToricSchemeIsoAddMonoidAlgebraSpec hl (κ s).1).inv.left) ≫
      Φ.affineToricChartι (κ s) = (D s).ι ≫ Θ := fun s => by
    rw [Category.assoc, hΘ]
  have hcomm : Θ ≫ hsub.toFanHom.algebraicMap = a.left ≫
      (κ₀ ≫ (affineToricSchemeIsoAddMonoidAlgebraSpec hl _).inv.left ≫
        (TauCeti.Toric.Fan.ofCone hl hσ).affineToricChartι
          ⟨_, (TauCeti.Toric.Fan.mem_ofCone_cones hl hσ).2 (.refl _)⟩) := by
    have h1 : ∀ s : I, (D s).ι ≫ Θ ≫ hsub.toFanHom.algebraicMap =
        (D s).ι ≫ a.left ≫ (κ₀ ≫ (affineToricSchemeIsoAddMonoidAlgebraSpec hl _).inv.left ≫
          (TauCeti.Toric.Fan.ofCone hl hσ).affineToricChartι
            ⟨_, (TauCeti.Toric.Fan.mem_ofCone_cones hl hσ).2 (.refl _)⟩) := fun s => by
      rw [← Category.assoc, ← hΘθ s, Category.assoc, (hsqr s).w, Category.assoc]
    exact 𝒰.hom_ext _ _ fun s => h1 s
  refine ⟨Θ, isPullback_of_open_charts Θ a.left hsub.toFanHom.algebraicMap _ hcomm D
    (fun s => Φ.affineToricChartι (κ s)) hj
    (fun s => θ s ≫ (affineToricSchemeIsoAddMonoidAlgebraSpec hl (κ s).1).inv.left) hΘθ hsqr,
    fun hΦ₀ z => ?_⟩
  obtain ⟨s, hs⟩ : ∃ s : I, p.left z ∈ D s :=
    TopologicalSpace.Opens.mem_iSup.1 (hcover.symm ▸ trivial : p.left z ∈ ⨆ s, D s)
  let z' : (p.left ⁻¹ᵁ D s).toScheme := ⟨z, hs⟩
  let y := θ s ((p.left ∣_ D s) z')
  have hΘz : Θ (p.left z) = Φ.affineToricChartι (κ s)
      ((affineToricSchemeIsoAddMonoidAlgebraSpec hl (κ s).1).inv.left y) := by
    have h1 : (D s).ι ((p.left ∣_ D s) z') = p.left z :=
      congrArg (fun q : (p.left ⁻¹ᵁ D s).toScheme ⟶ P.left => q z')
        (morphismRestrict_ι p.left (D s))
    rw [← h1]
    exact congrArg (fun q : (D s).toScheme ⟶ Φ.algebraicRealization => q ((p.left ∣_ D s) z'))
      (hΘ s)
  rw [hΘz, affineToricChartι_mem_range_denseTorusι_iff]
  have hα : ∀ x : P', z' ∈ (p.left ⁻¹ᵁ D s).toScheme.basicOpen
      (weightedSpecPullback (((p.left ⁻¹ᵁ D s).ι ≫ i.left) ≫ χ) (AddMonoidAlgebra.single x 1)) ↔
        i.left z ∈ B x := by
    intro x
    rw [mem_basicOpen_weightedSpecPullback_iff]
    exact (mem_basicOpen_weightedSpecPullback_iff χ _ (i.left z)).symm
  have key : ∀ (m : dualSemigroup hl (κ s).1) (x : P') (k : ℕ),
      (x : ℤ × (N →+ ℤ)) = (0, (m : N →+ ℤ)) + k • (s.1 : ℤ × (N →+ ℤ)) →
      (AddMonoidAlgebra.single m (1 : ℂ) ∉ PrimeSpectrum.asIdeal
          (R := AddMonoidAlgebra ℂ (dualSemigroup hl (κ s).1)) y ↔ i.left z ∈ B x) := by
    intro m x k hx
    have h1 : z' ∈ (p.left ⁻¹ᵁ D s).toScheme.basicOpen
        (weightedSpecPullback ((p.left ∣_ D s) ≫ θ s) (AddMonoidAlgebra.single m 1)) ↔
        AddMonoidAlgebra.single m (1 : ℂ) ∉ PrimeSpectrum.asIdeal
          (R := AddMonoidAlgebra ℂ (dualSemigroup hl (κ s).1)) y :=
      mem_basicOpen_weightedSpecPullback_iff _ _ z'
    rw [← h1, ← hα x, ← hform s m x k hx, Scheme.basicOpen_mul,
      Scheme.basicOpen_of_isUnit _ ((hunit s).pow k), inf_top_eq]
  constructor
  · intro hy x
    have hs1 : 0 < (s.1 : ℤ × (N →+ ℤ)).1 := s.2
    let k : ℕ := (x : ℤ × (N →+ ℤ)).1.toNat
    let b : ℕ := ((k : ℤ) - (x : ℤ × (N →+ ℤ)).1).toNat
    let c : ℕ := (s.1 : ℤ × (N →+ ℤ)).1.toNat
    have hb : (b : ℤ) = k - (x : ℤ × (N →+ ℤ)).1 := Int.toNat_of_nonneg (by omega)
    have hc : (c : ℤ) = (s.1 : ℤ × (N →+ ℤ)).1 := Int.toNat_of_nonneg hs1.le
    let m : N →+ ℤ := (s.1 : ℤ × (N →+ ℤ)).1 • (x : ℤ × (N →+ ℤ)).2 -
      (x : ℤ × (N →+ ℤ)).1 • (s.1 : ℤ × (N →+ ℤ)).2
    let y₀ : P' := b • s.1 + c • x
    have hy₀ : (y₀ : ℤ × (N →+ ℤ)) = (0, m) + k • (s.1 : ℤ × (N →+ ℤ)) := by
      change b • (s.1 : ℤ × (N →+ ℤ)) + c • (x : ℤ × (N →+ ℤ)) = _
      rw [← natCast_zsmul _ b, ← natCast_zsmul _ c, ← natCast_zsmul _ k, hb, hc]
      refine Prod.ext ?_ ?_
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        ring
      · change ((k : ℤ) - (x : ℤ × (N →+ ℤ)).1) • (s.1 : ℤ × (N →+ ℤ)).2 +
            (s.1 : ℤ × (N →+ ℤ)).1 • (x : ℤ × (N →+ ℤ)).2 =
          m + (k : ℤ) • (s.1 : ℤ × (N →+ ℤ)).2
        simp only [m, sub_smul]
        abel
    have hm : m ∈ dualSemigroup hl (κ s).1 := by
      refine (mem_dualSemigroup_chamberCone_iff hl ((hP' _).1 s.1.2) m).2 ⟨k, (hP' _).1 ?_⟩
      rw [add_comm, ← hy₀]
      exact y₀.2
    have h1 := (key ⟨m, hm⟩ y₀ k hy₀).1 (hy _)
    refine (mem_basicOpen_weightedSpecPullback_iff χ _ (i.left z)).2 fun hx => ?_
    refine (mem_basicOpen_weightedSpecPullback_iff χ _ (i.left z)).1 h1 ?_
    have h2 : AddMonoidAlgebra.single y₀ (1 : ℂ) =
        AddMonoidAlgebra.single (b • s.1) 1 * AddMonoidAlgebra.single x 1 ^ c := by
      rw [AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single, one_pow, mul_one]
    rw [h2]
    exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ hx c (by omega))
  · intro hx m
    obtain ⟨k, hk⟩ := (mem_dualSemigroup_chamberCone_iff hl ((hP' _).1 s.1.2) (m : N →+ ℤ)).1 m.2
    exact (key m ⟨_, (hP' _).2 hk⟩ k (add_comm _ _)).2 (hx _)

end HodgeAtoms
