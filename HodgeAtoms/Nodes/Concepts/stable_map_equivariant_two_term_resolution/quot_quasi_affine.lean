module
public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Quot.ProjectiveQuot.GrassmannianPoint
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceModuli.Basic
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.quotient_quasi_affine
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.quotient_sum
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.point_quotient
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.family_quotient
import StacksFrontier.AlgebraicGeometry.Quot.ProjectiveQuot.QuotRankBound
import StacksFrontier.AlgebraicGeometry.ProjectiveFromSections.FreePresentation
import StacksFrontier.AlgebraicGeometry.FiberRank.ConstantRank
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.Rank
import StacksFrontier.AlgebraicGeometry.Chow.SubbundleTopChernClass

public section
universe u
open CategoryTheory Limits AlgebraicGeometry
open Stacks.AlgebraicGeometry.Grassmannian Stacks.AlgebraicGeometry.ProjectiveQuot
open Stacks.AmpleProjectiveImmersion

namespace HodgeAtoms.Stack

/-- Let `H` be a separated scheme of finite type over an affine base, with a flat family of
quotients on projective space with a fixed Hilbert polynomial and finitely many maps to projective
space which together separate points. Let `U` be affine over `H`. If the direct sum of the direct
image of the twisted family and of the pullbacks of `𝒪(1)` along the maps is free on `U`, then `U`
is quasi-affine. -/
theorem isQuasiAffine_of_hilbertFamily {H S U : Scheme.{u}} (s : H ⟶ S) [IsAffine S]
    [IsSeparated s] [LocallyOfFiniteType s] [QuasiCompact s] {n r m : ℕ} (hr : 1 ≤ r) {P : Polynomial ℚ}
    {K : Subobject (freeModule n r H)} (hK : K ∈ hilbertFamilies n r P H) {J : Type} [Fintype J]
    (c : J → (H ⟶ Stacks.AlgebraicGeometry.projectiveSpaceAtUniverse.{u} m))
    (hsep : ∀ ⦃T : Scheme.{u}⦄ (a b : T ⟶ H), a ≫ s = b ≫ s →
      baseChange a K = baseChange b K → (∀ j, a ≫ c j = b ≫ c j) → a = b)
    (g : U ⟶ H) [IsAffineHom g] {R : ℕ}
    (e : Nonempty ((⨁ fun o : Option J => o.elim
        ((Scheme.Modules.pushforward (Stacks.AlgebraicGeometry.projectiveSpaceOver n U ↘ U)).obj
          (twist (regularityIndex.{u} n r P : ℤ) (quotient (baseChange g K))))
        (fun j => (Scheme.Modules.pullback (g ≫ c j)).obj (twistingSheafAtUniverse.{u} m)) :
          U.Modules) ≅
      SheafOfModules.free (R := U.ringCatSheaf) (ULift.{u} (Fin R)))) :
    U.IsQuasiAffine := by
  classical
  rcases isEmpty_or_nonempty U with hU | ⟨⟨x⟩⟩
  · infer_instance
  have hp := quotRank_le_freeRank hr hK (g.base x)
  let G := grassmannianPresentation hp hK
  choose π hπ hc using fun j => exists_quotient_of_projectivePoint (c j)
  have hG : freeRank.{u} n r (regularityIndex.{u} n r P) -
      (freeRank.{u} n r (regularityIndex.{u} n r P) - quotRank.{u} n r P) =
        quotRank.{u} n r P := by omega
  obtain ⟨k, N, q, ⟨eq⟩, hq⟩ := exists_quotientPresentation_biproduct (H := H)
    (fun o : Option J => o.elim (freeRank.{u} n r (regularityIndex.{u} n r P)) fun _ => m + 1)
    (E := fun o => o.elim G.target
      fun j => (Scheme.Modules.pullback (c j)).obj (twistingSheafAtUniverse.{u} m))
    (fun o => o.elim (quotRank.{u} n r P) fun _ => 1)
    (by rintro (_ | j); exacts [hp, Nat.le_add_left 1 m])
    (fun o => match o with
      | none => G.map
      | some j => π j)
    (by rintro (_ | j); exacts [G.map_epi, hπ j])
    (by
      rintro (_ | j)
      · have h := G.finiteLocallyFree
        rw [hG] at h
        exact h
      · have := Stacks.TwistPullbackPinned.isInvertibleModule_pullback_twistingSheafAtUniverse (c j)
        exact Stacks.ProjectiveFromSections.isFiniteLocallyFreeOfRank_one_of_isInvertibleModule
          ((Scheme.Modules.pullback (c j)).obj (twistingSheafAtUniverse.{u} m)))
  obtain ⟨e⟩ := e
  obtain ⟨e₀⟩ := nonempty_pullback_grassmannianPresentation_target hp hK g
  have hadd : (Scheme.Modules.pullback g).IsLeftAdjoint :=
    (Scheme.Modules.pullbackPushforwardAdjunction g).isLeftAdjoint
  have i₁ := (Scheme.Modules.pullback g).mapIso eq ≪≫ (Scheme.Modules.pullback g).mapBiproduct _ ≪≫
    biproduct.mapIso (g := fun o : Option J => o.elim
        ((Scheme.Modules.pushforward (Stacks.AlgebraicGeometry.projectiveSpaceOver n U ↘ U)).obj
          (twist (regularityIndex.{u} n r P : ℤ) (quotient (baseChange g K))))
        (fun j => (Scheme.Modules.pullback (g ≫ c j)).obj (twistingSheafAtUniverse.{u} m)))
      (fun o => match o with
        | none => e₀
        | some j => (Scheme.Modules.pullbackComp g (c j)).app _) ≪≫ e
  have hrank : N - k = R := by
    have := q.finiteLocallyFree
    have h₁ := Stacks.Chow.isFiniteLocallyFreeOfRank_pullback_obj g q.target (N - k)
    exact Stacks.AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFreeOfRank_unique _
      (Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.of_iso.{u, u, u} i₁ h₁)
      (Stacks.AlgebraicGeometry.SheafOfModules.isFiniteLocallyFreeOfRank_free_of_equiv
        (X := U) (ULift.{u} (Fin R)) R Equiv.ulift) x
  subst hrank
  exact isQuasiAffine_of_separates s q (fun T a b h₁ h₂ => hsep a b h₁
    (baseChange_eq_of_sameQuotient hp hK a b (hq a b h₂ none))
    fun j => hc j a b (hq a b h₂ (some j))) g ⟨i₁⟩

end HodgeAtoms.Stack
