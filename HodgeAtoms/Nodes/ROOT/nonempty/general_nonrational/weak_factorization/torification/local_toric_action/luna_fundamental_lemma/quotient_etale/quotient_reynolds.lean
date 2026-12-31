module

public import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Action
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Points
import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.luna_fundamental_lemma.quotient_etale.quotient_coaction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.luna_fundamental_lemma.quotient_etale.weight_zero

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open TauCeti TauCeti.DiagonalizableGroup
open scoped CategoryTheory.MonObj TensorProduct

namespace HodgeAtoms

universe u

/-- In characteristic zero some character of the character group of `𝔾ₘ` is injective. -/
theorem exists_injective_character_multiplicativeCharacterGroup (K : Type u) [Field K]
    [_root_.CharZero K] :
    ∃ χ : multiplicativeCharacterGroup.{u} →* Kˣ, Function.Injective χ := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  refine ⟨(zpowersHom Kˣ (Units.mk0 2 h2)).comp MulEquiv.ulift.toMonoidHom, ?_⟩
  have h3 : Function.Injective fun n : ℤ => (Units.mk0 (2 : K) h2) ^ n := by
    intro m n h
    have h4 : ((2 : ℚ) ^ m : K) = ((2 : ℚ) ^ n : K) := by
      have h5 := congrArg Units.val h
      simpa using h5
    exact zpow_right_injective₀ (by norm_num : (0 : ℚ) < 2) (by norm_num)
      (by exact_mod_cast h4)
  intro a b h
  exact MulEquiv.ulift.injective (Multiplicative.toAdd.injective (h3 h))

/-- The Reynolds operator of an affine good quotient by a diagonalizable group: a retraction of
the functions onto those of the quotient, linear over them, which vanishes at a `K`-point `x` on
the functions vanishing on the orbit of `x`. -/
theorem exists_reynolds_of_affineGoodQuotient (K : Type u) [Field K] (M : FGCommGrpCat.{u})
    (hM : ∃ χ : M →* Kˣ, Function.Injective χ)
    (V Q : Over (Spec (CommRingCat.of K))) [IsAffine V.left] [IsAffine Q.left]
    [ModObj (groupScheme K M).X V] (q : V ⟶ Q)
    (hinv : (γ[(groupScheme K M).X, V]).left ≫ q.left = (snd (groupScheme K M).X V).left ≫ q.left)
    (hgood : affineGoodQuotient (groupScheme K M).X V Q inferInstance q (by ext; exact hinv)) :
    ∃ R : Γ(V.left, ⊤) →+ Γ(Q.left, ⊤), R 1 = 1 ∧
      (∀ a b, R (q.left.appTop a * b) = a * R b) ∧
      ∀ (x : (Spec (CommRingCat.of K)).asOver (Spec (CommRingCat.of K)) ⟶ V) (f : Γ(V.left, ⊤)),
        (∀ g : (Spec (CommRingCat.of K)).asOver (Spec (CommRingCat.of K)) ⟶ (groupScheme K M).X,
          (g • x).left.appTop f = 0) → x.left.appTop (q.left.appTop (R f)) = 0 := by
  let : Algebra K Γ(V.left, ⊤) := (Spec.preimage (V.left.isoSpec.inv ≫ V.hom)).hom.toAlgebra
  have halg : Spec.map (CommRingCat.ofHom (algebraMap K Γ(V.left, ⊤))) =
      V.left.isoSpec.inv ≫ V.hom := Spec.map_preimage _
  obtain ⟨θ, hcoassoc, -, hmem, hact⟩ :=
    exists_coaction_of_affineGoodQuotient K M V Q q hinv hgood halg
  have hread : Function.Injective (Scheme.ΓSpecIso (CommRingCat.of K)).inv :=
    (Scheme.ΓSpecIso (CommRingCat.of K)).symm.commRingCatIsoToRingEquiv.injective
  obtain ⟨r, hr1, hrinv, hrlin, hrzero⟩ :=
    exists_reynolds_of_coaction K M hM Γ(V.left, ⊤) θ hcoassoc
  have hq := affineGoodQuotient_sectionwise (groupScheme K M).X V Q q hinv hgood ⊤
  choose R hR using fun a => (hmem (r a)).mp (hrinv a)
  have hqinj : Function.Injective q.left.appTop := hq.1
  refine ⟨AddMonoidHom.mk' R fun a b => hqinj ?_, hqinj ?_, fun a b => hqinj ?_, ?_⟩
  · rw [map_add, hR, hR, hR, map_add]
  · change q.left.appTop (R 1) = q.left.appTop 1
    rw [hR, hr1, map_one]
  · change q.left.appTop (R (q.left.appTop a * b)) = q.left.appTop (a * R b)
    rw [map_mul, hR, hR, mul_comm (q.left.appTop a) b, hrlin b _ ((hmem _).mpr ⟨a, rfl⟩), mul_comm]
  · intro x f hf
    change x.left.appTop (q.left.appTop (R f)) = 0
    obtain ⟨x0, hx0⟩ := exists_algHom_of_point V halg x
    have h0 : x0 (r f) = 0 := by
      refine hrzero x0 f fun χ => ?_
      obtain ⟨g, hg⟩ := (schemePointsMulEquiv (R := K) (A := K) M).surjective χ
      have h := hf g
      rw [hact K g x x0 hx0, hg] at h
      exact hread (h.trans (map_zero _).symm)
    rw [hR, hx0, h0, map_zero]
    rfl

end HodgeAtoms
