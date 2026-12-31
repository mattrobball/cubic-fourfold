module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_variety_over_ring
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Basic.Complex.Basic
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Points
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.affine_toric_variety_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.toric_target_points

/-!
# A toric variety with a weighted action of the multiplicative group
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open TauCeti.DiagonalizableGroup
open TauCeti.Toric
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

local notation "𝐒" => Spec (CommRingCat.of ℂ)
local notation "𝔾" => Grp.X (multiplicativeGroupScheme ℂ)

/-- The toric variety `𝔸^{n-|I|} × 𝔾ₘ^{I}` with a weighted action of `𝔾ₘ`: its coordinates
`z i`, for `i : Fin n`, are functions of weight `w i`, invertible for `i ∈ I`, and are
universal with this property. -/
theorem exists_weighted_toric_target (n : ℕ) (w : Fin n → ℤ) (I : Set (Fin n)) :
    ∃ (Y : ToricVarietyOver 𝐒) (_ : IsAffine Y.X.left)
      (sub : 𝔾 ⟶ (splitTorusOver 𝐒 (ULift.{0} (Fin Y.rank))).X) (_ : IsMonHom sub)
      (z : Fin n → Γ(Y.X.left, ⊤))
      (j : Y.X.left ⟶ Spec (CommRingCat.of (MvPolynomial (Fin n) ℂ))),
      (∀ i ∈ I, IsUnit (z i)) ∧
      (∀ (V : Over 𝐒) [IsAffine V.left] (c : Fin n → Γ(V.left, ⊤)), (∀ i ∈ I, IsUnit (c i)) →
        ∃ f : V ⟶ Y.X, ∀ i, f.left.appTop (z i) = c i) ∧
      (∀ (V : Over 𝐒) [IsAffine V.left] (f g : V ⟶ Y.X),
        (∀ i, f.left.appTop (z i) = g.left.appTop (z i)) → f = g) ∧
      IsOpenImmersion j ∧
      j ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin n) ℂ))) = Y.X.hom ∧
      (∀ i, j.appTop ((Scheme.ΓSpecIso _).inv (MvPolynomial.X i)) = z i) ∧
      (∀ (C : Type) [CommRing C] [Algebra ℂ C] (g : (Spec (CommRingCat.of C)).asOver 𝐒 ⟶ 𝔾)
        (f : (Spec (CommRingCat.of C)).asOver 𝐒 ⟶ Y.X) (i : Fin n) (c : C),
        f.left.appTop (z i) = (Scheme.ΓSpecIso (CommRingCat.of C)).inv c →
          let := Y.action
          ((g ≫ sub) • f).left.appTop (z i) = (Scheme.ΓSpecIso (CommRingCat.of C)).inv
            (((multiplicativeGroupSchemePointsMulEquiv (R := ℂ) (A := C) g ^ w i : Cˣ) : C) * c)) ∧
      ((∀ t : ℂˣ, (∀ i, t ^ w i = 1) → t = 1) → Mono sub) := by
  obtain ⟨Y, θ, sub, hsub, hmono, hact⟩ := exists_affine_toricVarietyOver
    (isIntegralLattice_intCast_compLeft (Fin n)) (weightedCone_isToricCone I) n
    (weightedSplitDenseIso n) (weightedSplitDenseIso_hom_isMonHom n) (weightedGmToDense w)
    (weightedGmToDense_isMonHom w)
  have hθ : IsIso θ.hom.left := ((Over.forget 𝐒).mapIso θ).isIso_hom
  have haff : IsAffine ((affineToricScheme (isIntegralLattice_intCast_compLeft (Fin n))
      (weightedCone I)).asOver 𝐒).left :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of (affineCoordinateRing
      (isIntegralLattice_intCast_compLeft (Fin n)) (weightedCone I)))))
  obtain ⟨j, hj, hj1, hj2⟩ := exists_openImmersion_weightedTargetFun θ
  exact ⟨Y, IsAffine.of_isIso θ.hom.left, sub, hsub, weightedTargetFun θ, j,
    fun i hi => isUnit_weightedTargetFun θ hi,
    fun V _ c hc => exists_hom_weightedTargetFun θ V c hc,
    fun V _ f g h => hom_ext_weightedTargetFun θ h, hj, hj1, hj2,
    fun C _ _ g f i c hc => appTop_weightedTargetFun_of_smul θ g (hact _ g f) hc,
    fun h => hmono (mono_weightedGmToDense h)⟩

end HodgeAtoms
