module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».gm_weight_function
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.orbit_limits
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.invariant_functions
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.no_limit_quotient.limit_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.no_limit_quotient.torus_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.affine_quotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.unit_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.weight_grading

/-!
# Orbit limits on an affine scheme in terms of weights

A point of an affine scheme with an action of the rank-one torus has a limit at an end if and only
if all functions whose weight has the wrong sign for that end vanish at the point.
-/

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

open ClosedPointAction

variable {K : Type} [Field K] [IsAlgClosed K]

local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))
local notation "𝐀" => Scheme.asOver (Spec (CommRingCat.of (Polynomial K))) 𝐒
local notation "ψ₁" => MulEquiv.toMonoidHom (AddEquiv.toMultiplicative (AddEquiv.trans
  (LinearEquiv.toAddEquiv (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)))
  (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))))
local notation "gmHom" => TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := K) (sigma := Fin 1) ψ₁
local notation "read" => Iso.inv (Scheme.ΓSpecIso (CommRingCat.of K))
local notation "readA" => Iso.inv (Scheme.ΓSpecIso (CommRingCat.of (Polynomial K)))

/-- A polynomial over an infinite field that vanishes at all units is zero. -/
private theorem polynomial_eq_zero_of_units (p : Polynomial K)
    (h : ∀ y : Kˣ, p.eval (y : K) = 0) : p = 0 := by
  have h1 : p * Polynomial.X = 0 := by
    apply Polynomial.funext
    intro r
    by_cases hr : r = 0
    · simp [hr]
    · rw [Polynomial.eval_mul, Polynomial.eval_zero]
      exact mul_eq_zero_of_left (h (Units.mk0 r hr)) _
  exact (mul_eq_zero.mp h1).resolve_right Polynomial.X_ne_zero

/-- If `p (y) = y ^ (-n) α` for all units `y` with `n > 0`, then `α = 0`. -/
private theorem eq_zero_of_eval_units (p : Polynomial K) (α : K) {n : ℕ} (hn : n ≠ 0)
    (h : ∀ y : Kˣ, (y : K) ^ n * p.eval (y : K) = α) : α = 0 := by
  have h1 := polynomial_eq_zero_of_units (Polynomial.X ^ n * p - Polynomial.C α)
    fun y => by simp [h y]
  have h2 := congrArg (Polynomial.eval 0) h1
  simpa [hn] using h2

/-- Two morphisms to an affine scheme that agree after composition with `j` are equal, if pullback
of functions along `j` is injective. -/
private theorem eq_of_comp_eq {T T' S : Scheme} [IsAffine S] (j : T' ⟶ T)
    (hj : Function.Injective j.appTop) {a b : T ⟶ S} (h : j ≫ a = j ≫ b) : a = b := by
  refine ext_of_isAffine ?_
  ext s
  apply hj
  have h1 := congrArg (fun k : T' ⟶ S => k.appTop s) h
  simpa only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] using h1

variable {V : Scheme} (v : V ⟶ Spec (CommRingCat.of K)) [IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v]
  [QuasiCompact v] (normal : ∀ x : V, IsIntegrallyClosed (V.presheaf.stalk x))
  [ModObj (Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))) (Over.mk v)]

/-- The value at the point with coordinate `b` of the pullback of a polynomial along a chart. -/
private theorem unitPoint_limitChart_appTop (e : Bool) (b : Kˣ) (β : Polynomial K) :
    (pointsEquiv.symm b : 𝟙_ (Over 𝐒) ⟶ 𝐆).left.appTop
      (((OrbitLimits.construction v normal).val.1 e).left.appTop (readA β)) =
        read (β.eval ((if e then b⁻¹ else b : Kˣ) : K)) := by
  have h1 : (pointsEquiv.symm b : 𝟙_ (Over 𝐒) ⟶ 𝐆).left.appTop
      (((OrbitLimits.construction v normal).val.1 e).left.appTop (readA β)) =
      (pointsEquiv.symm b ≫ (OrbitLimits.construction v normal).val.1 e).left.appTop
        (readA β) := by
    rw [Over.comp_left, Scheme.Hom.comp_appTop]
    rfl
  rw [h1, unitPoint_comp_limitChart]
  exact (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom
    (Polynomial.aeval ((if e then b⁻¹ else b : Kˣ) : K) :
      Polynomial K →ₐ[K] K).toRingHom)) β).symm

omit [IsIntegral V] [IsSeparated v] [QuasiCompact v] in
/-- The orbit morphism of a point at the group point with coordinate `b` is the translate. -/
private theorem unitPoint_comp_orbit (b : Kˣ) (x : closedPoints V) :
    pointsEquiv.symm b ≫ orbit v x = (closedPointEquiv v).symm x ≫ (translation v b).hom := by
  apply (closedPointEquiv v).injective
  have h1 := orbit_evaluate v b x
  have h2 := smul_eq v b x
  rw [h1, h2, translation_eq, TauCeti.comp_translation_hom, toUnit_unit, Category.id_comp]

omit [IsIntegral V] [IsSeparated v] [QuasiCompact v] in
/-- The value at the point with coordinate `b` of the pullback of a function of weight `d` along
an orbit morphism. -/
private theorem unitPoint_orbit_appTop [IsAffine V] (b : Kˣ) (x : closedPoints V) {d : ℤ}
    {a : Γ(V, ⊤)} (ha : let := Mod.scalarRestriction (gmHom).hom.hom (Over.mk v)
      IsWeightFunction K (Over.mk v) d a) {α : K}
    (hα : ((closedPointEquiv v).symm x).left.appTop a = read α) :
    (pointsEquiv.symm b : 𝟙_ (Over 𝐒) ⟶ 𝐆).left.appTop ((orbit v x).left.appTop a) =
      read (((b ^ d : Kˣ) : K) * α) := by
  have h1 : (pointsEquiv.symm b : 𝟙_ (Over 𝐒) ⟶ 𝐆).left.appTop ((orbit v x).left.appTop a) =
      (pointsEquiv.symm b ≫ orbit v x).left.appTop a := by
    rw [Over.comp_left, Scheme.Hom.comp_appTop]
    rfl
  have h2 : ((closedPointEquiv v).symm x ≫ (translation v b).hom).left.appTop a =
      ((closedPointEquiv v).symm x).left.appTop ((translation v b).hom.left.appTop a) := by
    rw [Over.comp_left, Scheme.Hom.comp_appTop]
    rfl
  have h3 : ((closedPointEquiv v).symm x).left.appTop
      (v.appTop (read ((b ^ d : Kˣ) : K))) = read ((b ^ d : Kˣ) : K) := by
    have h4 : ((closedPointEquiv v).symm x).left ≫ v = 𝟙 _ := Over.w ((closedPointEquiv v).symm x)
    have h5 : ((closedPointEquiv v).symm x).left.appTop (v.appTop (read ((b ^ d : Kˣ) : K))) =
        (((closedPointEquiv v).symm x).left ≫ v).appTop (read ((b ^ d : Kˣ) : K)) := by
      rw [Scheme.Hom.comp_appTop]
      rfl
    rw [h5, h4, Scheme.Hom.id_appTop]
    rfl
  rw [h1, unitPoint_comp_orbit, h2, translation_appTop_of_isWeightFunction K v b ha]
  refine (map_mul _ _ _).trans ?_
  rw [h3, hα]
  exact (map_mul (read).hom _ _).symm

/-- Pullback of functions along the charts is injective. -/
private theorem limitChart_appTop_injective (e : Bool) :
    Function.Injective ((OrbitLimits.construction v normal).val.1 e).left.appTop := by
  have hread : Function.Injective (read) :=
    (Scheme.ΓSpecIso (CommRingCat.of K)).symm.commRingCatIsoToRingEquiv.injective
  have hsurj : Function.Surjective (readA) :=
    (Scheme.ΓSpecIso (CommRingCat.of (Polynomial K))).symm.commRingCatIsoToRingEquiv.surjective
  rw [injective_iff_map_eq_zero]
  intro s hs
  obtain ⟨β, rfl⟩ := hsurj s
  have h1 : β = 0 := by
    apply polynomial_eq_zero_of_units
    intro y
    apply hread
    have h2 := unitPoint_limitChart_appTop v normal e (if e then y⁻¹ else y) β
    rw [hs, map_zero] at h2
    have h3 : (if e then (if e then y⁻¹ else y)⁻¹ else (if e then y⁻¹ else y) : Kˣ) = y := by
      cases e <;> simp
    rw [h3] at h2
    exact h2.symm.trans (map_zero _).symm
  rw [h1]
  exact map_zero _

/-- A closed point `x` of an affine scheme with an action of the rank-one torus has a limit at the
end `e` if and only if all functions of negative weight (for `e = false`) or positive weight (for
`e = true`) vanish at `x`. -/
theorem nonempty_extension_iff [IsAffine V] (e : Bool) (x : closedPoints V) :
    let := Mod.scalarRestriction (gmHom).hom.hom (Over.mk v)
    Nonempty ((OrbitLimits.construction v normal).val.2.2.2.1 e x) ↔
      ∀ (d : ℤ) (a : Γ(V, ⊤)), IsWeightFunction K (Over.mk v) d a →
        (if e then 0 < d else d < 0) → x.val ∉ V.basicOpen a := by
  intro act
  have hV : IsAffine (Over.mk v).left := ‹IsAffine V›
  have hVlft : LocallyOfFiniteType (Over.mk v).hom := ‹LocallyOfFiniteType v›
  have hVint : IsIntegral (Over.mk v).left := ‹IsIntegral V›
  have hread : Function.Bijective (read) :=
    (Scheme.ΓSpecIso (CommRingCat.of K)).symm.commRingCatIsoToRingEquiv.bijective
  have hreadA : Function.Surjective (readA) :=
    (Scheme.ΓSpecIso (CommRingCat.of (Polynomial K))).symm.commRingCatIsoToRingEquiv.surjective
  let x₀ := (closedPointEquiv v).symm x
  have hx₀ : x₀.left (IsLocalRing.closedPoint K) = x.val := by
    rw [← closedPointEquiv_val, Equiv.apply_symm_apply]
  have hzero : ∀ a : Γ(V, ⊤), x₀.left.appTop a = 0 ↔ x.val ∉ V.basicOpen a := by
    intro a
    let := (Over.mk v).hom.hironaka_sectionsAlgebra ⊤
    obtain ⟨q₀, -, h1, h2⟩ := exists_value_unitPoint K (Over.mk v)
      (specMap_sectionsAlgebra_top K (Over.mk v)) x₀
    exact (h1 a).trans (not_not.symm.trans (not_congr (h2 x.val ⟨_, hx₀⟩ a).symm))
  constructor
  · rintro ⟨f, hf⟩ d a ha hd
    rw [← hzero]
    obtain ⟨α, hα⟩ := hread.2 (x₀.left.appTop a)
    obtain ⟨β, hβ⟩ := hreadA (f.left.appTop a)
    have h1 : ((OrbitLimits.construction v normal).val.1 e).left.appTop (readA β) =
        (orbit v x).left.appTop a := by
      rw [hβ, ← hf]
      change _ = ((OrbitLimits.construction v normal).val.1 e ≫ f).left.appTop a
      rw [Over.comp_left, Scheme.Hom.comp_appTop]
      rfl
    have h2 : ∀ b : Kˣ, β.eval ((if e then b⁻¹ else b : Kˣ) : K) = ((b ^ d : Kˣ) : K) * α := by
      intro b
      apply hread.1
      rw [← unitPoint_limitChart_appTop v normal e b β, h1]
      exact unitPoint_orbit_appTop v b x ha hα.symm
    have h3 : α = 0 := by
      refine eq_zero_of_eval_units β α (n := d.natAbs) ?_ fun y => ?_
      · cases e
        · have hd' : d < 0 := by simpa using hd
          lia
        · have hd' : 0 < d := by simpa using hd
          lia
      · cases e
        · have hd' : d < 0 := by simpa using hd
          have h4 := h2 y
          have h5 : (y : Kˣ) ^ d.natAbs * y ^ d = 1 := by
            rw [← zpow_natCast, ← zpow_add, show ((d.natAbs : ℤ) + d) = 0 by lia, zpow_zero]
          simp only [Bool.false_eq_true, ite_false] at h4
          rw [h4, ← mul_assoc, ← Units.val_pow_eq_pow_val, ← Units.val_mul, h5, Units.val_one,
            one_mul]
        · have hd' : 0 < d := by simpa using hd
          have h4 := h2 y⁻¹
          have h5 : (y : Kˣ) ^ d.natAbs * y⁻¹ ^ d = 1 := by
            rw [← zpow_natCast, inv_zpow', ← zpow_add, show ((d.natAbs : ℤ) + -d) = 0 by lia,
              zpow_zero]
          simp only [ite_true, inv_inv] at h4
          rw [h4, ← mul_assoc, ← Units.val_pow_eq_pow_val, ← Units.val_mul, h5, Units.val_one,
            one_mul]
    rw [← hα, h3]
    exact map_zero _
  · intro h
    obtain ⟨Q, q, hinv, hQ, -, -, hgood⟩ := exists_affineGoodQuotient_of_isAffine K (Over.mk v)
    let : Algebra Γ(Q.left, ⊤) Γ((Over.mk v).left, ⊤) := q.left.appTop.hom.toAlgebra
    obtain ⟨𝒜, _, -, h𝒜⟩ := exists_weight_grading K (Over.mk v) Q q hinv hgood fun r => rfl
    have hGlft : LocallyOfFiniteType (𝐆).hom :=
      TauCeti.DiagonalizableGroup.locallyOfFiniteType_groupScheme K _
    have hGred : IsReduced (𝐆).left :=
      (congrArg IsReduced (TauCeti.DiagonalizableGroup.groupScheme_X_left K
        (TauCeti.SplitTorus.characterGroup (Fin 1)))).mpr (inferInstanceAs (IsReduced
          (Spec (CommRingCat.of (MonoidAlgebra K (Multiplicative (Fin 1 →₀ ℤ)))))))
    have hhom : ∀ (d : ℤ) (a : Γ(V, ⊤)), IsWeightFunction K (Over.mk v) d a →
        ∃ β, ((OrbitLimits.construction v normal).val.1 e).left.appTop β =
          (orbit v x).left.appTop a := by
      intro d a ha
      obtain ⟨α, hα⟩ := hread.2 (x₀.left.appTop a)
      refine ⟨readA (Polynomial.C α * Polynomial.X ^ d.natAbs), ?_⟩
      refine eq_of_forall_point (𝐆).hom (W := ⊤) _ _ fun q => ?_
      have hq : pointsEquiv.symm (pointsEquiv q) = q := MulEquiv.symm_apply_apply _ _
      have h1 := unitPoint_limitChart_appTop v normal e (pointsEquiv q)
        (Polynomial.C α * Polynomial.X ^ d.natAbs)
      have h2 := unitPoint_orbit_appTop v (pointsEquiv q) x ha hα.symm
      rw [hq] at h1 h2
      refine h1.trans (Eq.trans ?_ h2.symm)
      congr 1
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        mul_comm]
      by_cases hα0 : α = 0
      · rw [hα0, mul_zero, mul_zero]
      · have h3 : x.val ∈ V.basicOpen a := by
          by_contra h4
          rw [← hzero, ← hα] at h4
          exact hα0 (hread.1 (h4.trans (map_zero _).symm))
        have h4 : ¬(if e then 0 < d else d < 0) := fun hd => h d a ha hd h3
        congr 1
        rw [← Units.val_pow_eq_pow_val]
        congr 1
        cases e
        · have hd : 0 ≤ d := by simpa using h4
          simp only [Bool.false_eq_true, ite_false]
          rw [← zpow_natCast, Int.natAbs_of_nonneg hd]
        · have hd : d ≤ 0 := by simpa using h4
          simp only [ite_true]
          rw [← zpow_natCast, Int.ofNat_natAbs_of_nonpos hd, inv_zpow', neg_neg]
    have hall : ∀ a : Γ(V, ⊤), ∃ β, ((OrbitLimits.construction v normal).val.1 e).left.appTop β =
        (orbit v x).left.appTop a := by
      classical
      intro a
      have h1 : ∀ d, ∃ β, ((OrbitLimits.construction v normal).val.1 e).left.appTop β =
          (orbit v x).left.appTop (DirectSum.decompose 𝒜 a d).val := fun d =>
        hhom d _ ((h𝒜 d _).mp (SetLike.coe_mem (DirectSum.decompose 𝒜 a d)))
      choose β hβ using h1
      refine ⟨∑ d ∈ (DirectSum.decompose 𝒜 a).support, β d, ?_⟩
      rw [map_sum, Finset.sum_congr rfl fun d _ => hβ d, ← map_sum]
      exact congrArg _ (DirectSum.sum_support_decompose 𝒜 a)
    have hinj := limitChart_appTop_injective v normal e
    obtain ⟨g, hg⟩ := exists_factor_of_appTop
      ((OrbitLimits.construction v normal).val.1 e).left hinj (orbit v x).left hall
    have hgS : g ≫ v = (𝐀).hom := by
      refine eq_of_comp_eq _ hinj ?_
      rw [← Category.assoc, hg]
      exact (Over.w (orbit v x)).trans (Over.w ((OrbitLimits.construction v normal).val.1 e)).symm
    exact ⟨⟨Over.homMk g hgS, Over.OverMorphism.ext hg⟩⟩

end HodgeAtoms
