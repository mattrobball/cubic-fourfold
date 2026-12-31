module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Perfect.RelativeDescentDerivedHom.HomSystem
public import StacksFrontier.AlgebraicGeometry.Modules.DerivedPullbackOpensHomGlueing
public import Mathlib.CategoryTheory.Shift.ShiftedHom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.derivedHomTransport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.affineCoverOpens

public section

open CategoryTheory AlgebraicGeometry
open Stacks.DerivedPullback (schemeFactorHom schemeFactorHom_comp schemeFactorIso)
open Stacks.AlgebraicGeometry.Scheme.DerivedPullbackOpensGlueing (resComp pullbackLE
  existsUnique_hom_of_derivedPullback_opens)

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

local notation "B[" f "]" =>
  Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback
    (LocallyRingedSpace.Hom.toShHom (Scheme.Hom.toLRSHom f))

/-- Gluing of maps in the derived category over affine opens, for the derived pullbacks of ringed
spaces. -/
theorem exists_derivedHom_of_affine_cover_ringedSpace {P : Scheme.{u}} (K L : DerivedCategory P.Modules)
    (G : ∀ {A : CommRingCat.{u}}, (Spec A ⟶ P) → Prop)
    (hG : ∀ {A : CommRingCat.{u}} (a : Spec A ⟶ P), G a → IsOpenImmersion a)
    (hcov : ∀ p : P, ∃ (A : CommRingCat.{u}) (a : Spec A ⟶ P) (z : Spec A), G a ∧ a z = p)
    (hres : ∀ {A A' : CommRingCat.{u}} (a : Spec A ⟶ P) (j : Spec A' ⟶ Spec A) [IsOpenImmersion j],
      G a → G (j ≫ a))
    (hExt : ∀ {A : CommRingCat.{u}} (a : Spec A ⟶ P), G a → ∀ n : ℤ, n < 0 →
      Subsingleton (ShiftedHom (B[a].obj K) (B[a].obj L) n))
    (τ : ∀ {A : CommRingCat.{u}} (a : Spec A ⟶ P), G a → (B[a].obj K ⟶ B[a].obj L))
    (hτ : ∀ {A A' : CommRingCat.{u}} (a : Spec A ⟶ P) (j : Spec A' ⟶ Spec A) [IsOpenImmersion j]
      (h : G a), schemeFactorHom j a (j ≫ a) rfl K L (τ a h) = τ (j ≫ a) (hres a j h)) :
    ∃ κ : K ⟶ L, ∀ {A : CommRingCat.{u}} (a : Spec A ⟶ P) (h : G a), B[a].map κ = τ a h := by
  have key {A A' : CommRingCat.{u}} (a : Spec A ⟶ P) (a' : Spec A' ⟶ P) (j : Spec A' ⟶ Spec A)
      (h : j ≫ a = a') (ha : G a) (ha' : G a') : schemeFactorHom j a a' h K L (τ a ha) = τ a' ha' := by
    subst h
    have h1 := hG a ha
    have h2 := hG _ ha'
    have h3 : IsOpenImmersion j := IsOpenImmersion.of_comp j a
    exact hτ a j ha
  let B : Set P.Opens := {U | ∃ (A : CommRingCat.{u}) (a : Spec A ⟶ P), G a ∧ Set.range a = U}
  have data (U : P.Opens) (hU : U ∈ B) : ∃ (A : CommRingCat.{u}) (a : Spec A ⟶ P) (_ : G a)
      (e : Spec A ≅ U.toScheme), e.hom ≫ U.ι = a := by
    obtain ⟨A, a, ha, hr⟩ := hU
    have ho := hG a ha
    exact ⟨A, a, ha, IsOpenImmersion.isoOfRangeEq a U.ι (by rw [hr, Scheme.Opens.range_ι]),
      IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _⟩
  choose A a ha e he using data
  have hi (U : P.Opens) (hU : U ∈ B) : (e U hU).inv ≫ a U hU = U.ι := by
    rw [Iso.inv_comp_eq, he]
  let φ (U : P.Opens) (hU : U ∈ B) : B[U.ι].obj K ⟶ B[U.ι].obj L :=
    schemeFactorHom (e U hU).inv (a U hU) U.ι (hi U hU) K L (τ (a U hU) (ha U hU))
  have hpull (U : P.Opens) (hU : U ∈ B) {A' : CommRingCat.{u}} (a' : Spec A' ⟶ P) (ha' : G a')
      (j : Spec A' ⟶ U.toScheme) (hj : j ≫ U.ι = a') :
      schemeFactorHom j U.ι a' hj K L (φ U hU) = τ a' ha' :=
    (schemeFactorHom_comp j (e U hU).inv (a U hU) U.ι (j ≫ (e U hU).inv) a' (hi U hU) rfl
      (by rw [Category.assoc, hi, hj]) hj K L _).trans (key _ _ _ _ _ _)
  have hglue := existsUnique_hom_of_derivedPullback_opens B
    (sSup_eq_top_of_affine_charts G hcov B (fun _ => Iff.rfl) hG)
    (fun U hU V _ => inf_eq_sSup_of_affine_charts G hG hres B (fun _ => Iff.rfl) U hU V)
    (K := K) (L := L)
    (fun U hU n hn => subsingleton_shiftedHom_of_chart_iso (e U hU) U.ι (a U hU) (he U hU) K L n
      (hExt _ (ha U hU) n hn)) φ (fun U hU V hV hVU => by
        rw [resComp_eq, resComp_eq]
        refine (schemeFactorHom_eq (P.homOfLE hVU) U.ι V.ι (P.homOfLE_ι hVU) K L (φ U hU)).symm.trans ?_
        have h1 := schemeFactorHom_comp (e V hV).inv ((e V hV).hom ≫ P.homOfLE hVU) U.ι (a V hV)
          (P.homOfLE hVU) V.ι (by rw [Category.assoc, P.homOfLE_ι, he]) (by simp) (P.homOfLE_ι hVU)
          (hi V hV) K L (φ U hU)
        rw [← h1, hpull U hU (a V hV) (ha V hV)])
  obtain ⟨κ, hκ, -⟩ := hglue
  refine ⟨κ, fun {A'} a' ha' => ?_⟩
  have ho := hG a' ha'
  have hU : a'.opensRange ∈ B := ⟨A', a', ha', rfl⟩
  have hj : (IsOpenImmersion.lift a'.opensRange.ι a' (by simp)) ≫ a'.opensRange.ι = a' :=
    IsOpenImmersion.lift_fac _ _ _
  rw [← hpull _ hU a' ha' _ hj, ← hκ _ hU]
  exact (schemeFactorHom_map _ _ _ hj K L κ).symm

end HodgeAtoms
