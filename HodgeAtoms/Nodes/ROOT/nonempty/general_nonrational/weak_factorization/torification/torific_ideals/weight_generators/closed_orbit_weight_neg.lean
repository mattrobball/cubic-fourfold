module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».gm_weight_function
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.orbit_limits
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
import HodgeAtoms.Nodes.«def».gm_weight_function.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.no_limit_quotient.limit_criterion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.unit_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.weight_generators.neg_mem_of_add_mem
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.weight_generators.stabilizer_zpow
import TauCeti.AlgebraicGeometry.GroupAction.ClosedOrbit
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Tactic

/-!
# Step C of S2: at a closed orbit, the weights seen are closed under negation

Let `p` be a closed point of an affine scheme whose orbit is closed. The set of weights
of functions not vanishing at `p` is closed under negation: if it contains weights of
both signs this is arithmetic; otherwise `p` has a limit at one end, the limit is a fixed
point in the (closed) orbit, so `p` itself is fixed by every translation, and then a
weight-function argument (step B) forces every seen weight to be `0`.
-/

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

open ClosedPointAction

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]

local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))
local notation "𝐆ₘ" => Grp.X (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme K)
local notation "ψ₁" => MulEquiv.toMonoidHom (AddEquiv.toMultiplicative (AddEquiv.trans
  (LinearEquiv.toAddEquiv (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)))
  (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))))
local notation "gmHom" => TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := K) (sigma := Fin 1) ψ₁
local notation "read" => Iso.inv (Scheme.ΓSpecIso (CommRingCat.of K))

variable {V : Scheme} (v : V ⟶ Spec (CommRingCat.of K)) [IsIntegral V] [IsSeparated v]
  [LocallyOfFiniteType v] [QuasiCompact v]
  [ModObj (Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))) (Over.mk v)] [IsAffine V]

/-- Step C: at a closed point with closed orbit, every weight seen at the point has its
negation also seen at the point. -/
theorem exists_weight_neg_of_isClosed_orbit
    (normal : ∀ x : V, IsIntegrallyClosed (V.presheaf.stalk x)) (p : closedPoints V)
    (hclosed : IsClosed (Set.range (ClosedPointAction.orbit v p).left)) :
    ∀ {d : ℤ} {a : Γ(V, ⊤)},
      @IsWeightFunction K _ (Over.mk v)
        (Mod.scalarRestriction (gmHom).hom.hom (Over.mk v)) d a →
      ((closedPointEquiv v).symm p).left.appTop a ≠ 0 →
      ∃ a' : Γ(V, ⊤),
        @IsWeightFunction K _ (Over.mk v)
          (Mod.scalarRestriction (gmHom).hom.hom (Over.mk v)) (-d) a' ∧
        ((closedPointEquiv v).symm p).left.appTop a' ≠ 0 := by
  intro d a ha ha0
  let : ModObj 𝐆ₘ (Over.mk v) := Mod.scalarRestriction (gmHom).hom.hom (Over.mk v)
  let := ClosedPointAction.action v
  have : IsAffine (Over.mk v).left := ‹IsAffine V›
  let p0 := (closedPointEquiv v).symm p
  set S : Set ℤ := {d | ∃ b : Γ(V, ⊤), IsWeightFunction K (Over.mk v) d b ∧
    p0.left.appTop b ≠ 0} with hSdef
  have hdS : d ∈ S := ⟨a, ha, ha0⟩
  have hS0 : (0 : ℤ) ∈ S := by
    refine ⟨1, ?_, by simp⟩
    rw [isWeightFunction_iff]
    intro C _ _ t q c hc
    have hc1 : c = 1 := by
      have h1 : (Scheme.ΓSpecIso (CommRingCat.of C)).inv c
          = (Scheme.ΓSpecIso (CommRingCat.of C)).inv 1 := by
        rw [← hc, map_one, map_one]
        rfl
      exact (Scheme.ΓSpecIso (CommRingCat.of C)).symm.commRingCatIsoToRingEquiv.injective h1
    rw [hc1]
    simp only [zpow_zero, Units.val_one, one_mul, map_one]
    rfl
  have hread : Function.Bijective (read) :=
    (Scheme.ΓSpecIso (CommRingCat.of K)).symm.commRingCatIsoToRingEquiv.bijective
  have hSadd : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S := by
    rintro x ⟨b, hb, hb0⟩ y ⟨c, hc, hc0⟩
    refine ⟨b * c, hb.mul hc, ?_⟩
    obtain ⟨α, hα⟩ := hread.2 (p0.left.appTop b)
    obtain ⟨β, hβ⟩ := hread.2 (p0.left.appTop c)
    have hα0 : α ≠ 0 := by
      rintro rfl; apply hb0; rw [← hα]; exact map_zero _
    have hβ0 : β ≠ 0 := by
      rintro rfl; apply hc0; rw [← hβ]; exact map_zero _
    rw [map_mul, ← hα, ← hβ, ← map_mul]
    exact fun h => mul_ne_zero hα0 hβ0 (hread.1 (by rw [h]; exact (map_zero _).symm))
  have hzero : ∀ b : Γ(V, ⊤), p0.left.appTop b = 0 ↔ p.val ∉ V.basicOpen b := by
    intro b
    let := (Over.mk v).hom.hironaka_sectionsAlgebra ⊤
    obtain ⟨q₀, -, h1, h2⟩ := exists_value_unitPoint K (Over.mk v)
      (specMap_sectionsAlgebra_top K (Over.mk v)) p0
    have hx₀ : p0.left (IsLocalRing.closedPoint K) = p.val := by
      rw [← closedPointEquiv_val, Equiv.apply_symm_apply]
    exact (h1 b).trans (not_not.symm.trans (not_congr (h2 p.val ⟨_, hx₀⟩ b).symm))
  -- If `p` has a limit at either end (all wrong-sign weights vanish), then every
  -- translation fixes `p`: the limit is a fixed point, it lies in the closed orbit,
  -- hence some translate of `p` is fixed, hence `p` is fixed.
  have hfixed_of : ∀ e : Bool,
      (∀ (w : ℤ) (b : Γ(V, ⊤)), IsWeightFunction K (Over.mk v) w b →
        (if e then 0 < w else w < 0) → p.val ∉ V.basicOpen b) →
      ∀ t : Kˣ, (translation v t).hom.left p.val = p.val := by
    intro e hvanish t
    obtain ⟨f, hf⟩ := (nonempty_extension_iff v normal e p).mpr hvanish
    obtain ⟨-, -, hdense, -, -, hzeroScale, -, -, -, -, -, hscaleTrans, -, -, -⟩ :=
      (OrbitLimits.construction v normal).2
    let y0 := (OrbitLimits.construction v normal).val.2.1 ≫ f
    let y : closedPoints V := closedPointEquiv v y0
    have hfixover : ∀ u : Kˣ, y0 ≫ (translation v u).hom = y0 := by
      intro u
      have h1 : f ≫ (translation v u).hom
          = (OrbitLimits.construction v normal).val.2.2.1 e u ≫ f :=
        (hscaleTrans e u p ⟨f, hf⟩).symm
      calc y0 ≫ (translation v u).hom
          = (OrbitLimits.construction v normal).val.2.1 ≫ (f ≫ (translation v u).hom) := by
            rw [Category.assoc]
        _ = (OrbitLimits.construction v normal).val.2.1 ≫
            ((OrbitLimits.construction v normal).val.2.2.1 e u ≫ f) := by rw [h1]
        _ = ((OrbitLimits.construction v normal).val.2.1 ≫
            (OrbitLimits.construction v normal).val.2.2.1 e u) ≫ f := by
            rw [Category.assoc]
        _ = y0 := congrArg (· ≫ f) (hzeroScale e u)
    have hfixy : ∀ u : Kˣ, u • y = y := by
      intro u
      apply Subtype.ext
      rw [translation_apply, closedPointEquiv_val]
      have h := congrArg (fun φ : 𝟙_ (Over 𝐒) ⟶ Over.mk v =>
        φ.left (IsLocalRing.closedPoint K)) (hfixover u)
      rw [Over.comp_left] at h
      exact h
    have hyclosure : y.val ∈ closure (Set.range (ClosedPointAction.orbit v p).left) := by
      have hmem : (OrbitLimits.construction v normal).val.2.1.left (IsLocalRing.closedPoint K)
          ∈ closure (Set.range ((OrbitLimits.construction v normal).val.1 e).left) :=
        hdense e _
      have h1 : f.left ((OrbitLimits.construction v normal).val.2.1.left
            (IsLocalRing.closedPoint K))
          ∈ f.left '' closure (Set.range ((OrbitLimits.construction v normal).val.1 e).left) :=
        ⟨_, hmem, rfl⟩
      have h2 := image_closure_subset_closure_image f.left.continuous h1
      have hrange : Set.range (ClosedPointAction.orbit v p).left
          = f.left '' Set.range ((OrbitLimits.construction v normal).val.1 e).left := by
        rw [← hf]
        ext z
        constructor
        · rintro ⟨x, rfl⟩
          exact ⟨((OrbitLimits.construction v normal).val.1 e).left x, ⟨x, rfl⟩, rfl⟩
        · rintro ⟨a, ⟨x, rfl⟩, rfl⟩
          exact ⟨x, rfl⟩
      rw [hrange]
      have hyv : y.val = f.left ((OrbitLimits.construction v normal).val.2.1.left
          (IsLocalRing.closedPoint K)) := by
        rw [closedPointEquiv_val]
        rfl
      rw [hyv]
      exact h2
    have hymem : y.val ∈ Set.range (ClosedPointAction.orbit v p).left := by
      rwa [hclosed.closure_eq] at hyclosure
    obtain ⟨t0, ht0⟩ := hymem
    rw [ClosedPointAction.orbit_def] at ht0
    have hfib_ne : ((TauCeti.orbitMap 𝐆 p0).left ⁻¹' {y.val}).Nonempty := ⟨t0, ht0⟩
    have hfib_closed : IsClosed ((TauCeti.orbitMap 𝐆 p0).left ⁻¹' {y.val}) :=
      (mem_closedPoints_iff.mp y.property).preimage (by continuity)
    have : JacobsonSpace 𝐆.left := LocallyOfFiniteType.jacobsonSpace 𝐆.hom
    obtain ⟨t', ht'fib, ht'closed⟩ :=
      nonempty_inter_closedPoints hfib_ne hfib_closed.isLocallyClosed
    obtain ⟨g, hg⟩ := TauCeti.SchemeAction.exists_orbitMap_left_apply_eq_smul_left_apply
      𝐆 p0 (mem_closedPoints_iff.mp ht'closed) (IsLocalRing.closedPoint K)
    have hgy0 : g • p0 = y0 := by
      apply (closedPointEquiv v).injective
      apply Subtype.ext
      rw [closedPointEquiv_val, closedPointEquiv_val, ← hg, ht'fib]
      exact closedPointEquiv_val v y0
    have hy_eq : y = (pointsEquiv g) • p := by
      have h := smul_eq v (pointsEquiv g) p
      rw [show pointsEquiv.symm (pointsEquiv g) = g from MulEquiv.symm_apply_apply _ _] at h
      rw [h]
      change closedPointEquiv v y0 = closedPointEquiv v (g • p0)
      congr 1
      exact hgy0.symm
    have htp : t • p = p := by
      calc t • p = t • ((pointsEquiv g)⁻¹ • y) := by
            rw [hy_eq, inv_smul_smul]
        _ = (pointsEquiv g)⁻¹ • (t • y) := by
            rw [smul_smul, smul_smul, mul_comm]
        _ = (pointsEquiv g)⁻¹ • y := by rw [hfixy t]
        _ = p := by rw [hy_eq, inv_smul_smul]
    have hval := congrArg Subtype.val htp
    rwa [translation_apply] at hval
  by_cases hpos : ∃ x ∈ S, 0 < x
  · by_cases hneg : ∃ y ∈ S, y < 0
    · obtain ⟨x, hxS, hxpos⟩ := hpos
      obtain ⟨y, hyS, hyneg⟩ := hneg
      have hnd := neg_mem_of_add_mem_of_pos_neg hS0 hSadd hxpos hxS (show 0 < -y by omega)
        (show - -y ∈ S by simpa using hyS) d hdS
      obtain ⟨a', ha', ha0'⟩ := hnd
      exact ⟨a', ha', ha0'⟩
    · -- no negative weights: limit at `false`, so `p` is fixed by every translation,
      -- and step B then forces `d = 0`.
      have hfixed : ∀ t : Kˣ, (translation v t).hom.left p.val = p.val := by
        apply hfixed_of false
        intro w b hb hw hmem
        have hw' : w < 0 := by simpa using hw
        exact hneg ⟨w, ⟨b, hb, fun h0 => absurd hmem ((hzero b).mp h0)⟩, hw'⟩
      have hd0 : d = 0 := by
        by_contra hdne
        have : NeZero (d.natAbs + 1) := ⟨by simp⟩
        obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K (d.natAbs + 1)
        have hζ0 : ζ ≠ 0 := hζ.ne_zero (Nat.cast_ne_zero.mpr (by simp))
        have ht1 : (Units.mk0 ζ hζ0) ^ d = 1 :=
          zpow_eq_one_of_translation_fixes_of_weight_ne_zero v p _ (hfixed _) ha ha0
        have hζd : ζ ^ d = 1 := by
          have h := congrArg Units.val ht1
          simpa using h
        have hdvd : ((d.natAbs + 1 : ℕ) : ℤ) ∣ d := (hζ.zpow_eq_one_iff_dvd d).mp hζd
        have hdvdNat : d.natAbs + 1 ∣ d.natAbs := Int.natAbs_dvd_natAbs.mpr hdvd
        have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hdne) hdvdNat
        omega
      subst hd0
      simpa using (⟨a, ha, ha0⟩ : ∃ a' : Γ(V, ⊤),
        IsWeightFunction K (Over.mk v) (-0) a' ∧ p0.left.appTop a' ≠ 0)
  · -- no positive weights: limit at `true`, symmetric.
    have hfixed : ∀ t : Kˣ, (translation v t).hom.left p.val = p.val := by
      apply hfixed_of true
      intro w b hb hw hmem
      have hw' : 0 < w := by simpa using hw
      exact hpos ⟨w, ⟨b, hb, fun h0 => absurd hmem ((hzero b).mp h0)⟩, hw'⟩
    have hd0 : d = 0 := by
      by_contra hdne
      have : NeZero (d.natAbs + 1) := ⟨by simp⟩
      obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K (d.natAbs + 1)
      have hζ0 : ζ ≠ 0 := hζ.ne_zero (Nat.cast_ne_zero.mpr (by simp))
      have ht1 : (Units.mk0 ζ hζ0) ^ d = 1 :=
        zpow_eq_one_of_translation_fixes_of_weight_ne_zero v p _ (hfixed _) ha ha0
      have hζd : ζ ^ d = 1 := by
        have h := congrArg Units.val ht1
        simpa using h
      have hdvd : ((d.natAbs + 1 : ℕ) : ℤ) ∣ d := (hζ.zpow_eq_one_iff_dvd d).mp hζd
      have hdvdNat : d.natAbs + 1 ∣ d.natAbs := Int.natAbs_dvd_natAbs.mpr hdvd
      have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hdne) hdvdNat
      omega
    subst hd0
    simpa using (⟨a, ha, ha0⟩ : ∃ a' : Γ(V, ⊤),
      IsWeightFunction K (Over.mk v) (-0) a' ∧ p0.left.appTop a' ≠ 0)

end HodgeAtoms

