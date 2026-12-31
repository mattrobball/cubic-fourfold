module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.StableReduction.Fibers
public import TauCeti.AlgebraicGeometry.Normalization.IsIso
public import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import TauCeti.RingTheory.IntegralClosure.IntegrallyClosed
import StacksFrontier.AlgebraicGeometry.Models.PointBlowupStructureSheaf

/-!
# A model morphism onto a model with reduced special fibre is its own Stein factor

Let `p : M ⟶ N` be a quasi-compact quasi-separated (for instance proper) morphism of models over a discrete valuation ring `R` (flat finitely
presented schemes over `Spec R` with the same identified generic fibre `C`). If the special
fibre of `N` is reduced, then `N` is the relative normalization of itself in `M`: the map
`p.hom.fromNormalization` is an isomorphism.

Over an affine open `U` of `N` with `A = Γ(N, U)`, the sections of the generic fibre over `U` are
`A[1/π]` for a uniformizer `π`, and `A` is integrally closed in `A[1/π]` because `π` is a
nonzerodivisor on `A` and `A/(π)` is reduced. Sections of `M` over the preimage of `U` restrict
injectively to the common generic fibre (scheme-theoretic density), so an element integral
over `A` lands in `A[1/π]` integral over `A`, hence comes from `A`.
-/

public section

open CategoryTheory Limits AlgebraicGeometry IsLocalRing

universe u

namespace HodgeAtoms.Stack

/-- For a quasi-compact quasi-separated (for instance proper) morphism `p : M ⟶ N` of models over a
discrete valuation ring `R` (with the same generic fibre `C` over the fraction field `K`), if the
special fibre of `N` is reduced, then the morphism from the relative normalization of `N` in `M`
to `N` is an isomorphism. -/
@[blueprint "def.stack_layer.users.dm_realization.valuative_uniqueness.normalization_iso"]
theorem isIso_fromNormalization_of_isReduced_specialFiber
    {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    {C : Scheme.{u}} {toK : C ⟶ Spec (.of K)} {M N : TauCeti.Model R K C toK} (p : M ⟶ N)
    [QuasiCompact p.hom] [QuasiSeparated p.hom] [IsReduced (N.toBase.fiber (closedPoint (CommRingCat.of R)))] :
    IsIso p.hom.fromNormalization := by
  rw [Scheme.Hom.isIso_fromNormalization_iff]
  intro U hU
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hπ0 : π ≠ 0 := hπ.ne_zero
  have hπm : π ∈ maximalIdeal R := hπ.not_isUnit
  -- Restriction from sections upstairs to the generic fibre.
  have hpre : M.genericι ⁻¹ᵁ (p.hom ⁻¹ᵁ U) = N.genericι ⁻¹ᵁ U := by
    rw [← TauCeti.Model.genericι_hom p]
    rfl
  set g := M.genericι.appLE (p.hom ⁻¹ᵁ U) (N.genericι ⁻¹ᵁ U) hpre.ge
  have hcomp : p.hom.app U ≫ g = N.genericι.app U := by
    have key : ∀ (b : C ⟶ N.total) (hab : M.genericι ≫ p.hom = b)
        (h : b ⁻¹ᵁ U ≤ M.genericι ⁻¹ᵁ (p.hom ⁻¹ᵁ U)),
        p.hom.app U ≫ M.genericι.appLE (p.hom ⁻¹ᵁ U) (b ⁻¹ᵁ U) h = b.app U := by
      rintro b rfl h
      rw [Scheme.Hom.app_eq_appLE (M.genericι ≫ p.hom), Scheme.Hom.comp_appLE]
    exact key N.genericι (TauCeti.Model.genericι_hom p) hpre.ge
  have hg : Function.Injective g := by
    have key : ∀ (W : C.Opens) (hW : M.genericι ⁻¹ᵁ (p.hom ⁻¹ᵁ U) = W),
        Function.Injective (M.genericι.appLE (p.hom ⁻¹ᵁ U) W hW.ge) := by
      rintro W rfl
      rw [← Scheme.Hom.app_eq_appLE]
      exact M.genericι.app_injective _
    exact key _ hpre
  have hN : Function.Injective (N.genericι.app U) := N.genericι.app_injective U
  let := (N.genericι.app U).hom.toAlgebra
  let := N.toBase.sectionsAlgebra U
  have hloc := N.isLocalization_away_app_genericι hU hπm hπ0
  have hnzd := N.algebraMap_mem_nonZeroDivisors_sections hU hπ0
  have hred : IsReduced (Γ(N.total, U) ⧸ Ideal.span {algebraMap R Γ(N.total, U) π}) := by
    have he : algebraMap R Γ(N.total, U) π = N.total.presheaf.map (homOfLE le_top).op
        (N.toBase.appTop ((Scheme.ΓSpecIso (.of R)).inv π)) := by
      rw [Scheme.Hom.algebraMap_sections]
      rfl
    rw [he]
    exact Stacks.Models.isReduced_quotient_of_isReduced_fiber N.toBase hπ ⟨U, hU⟩
  have hic : IsIntegrallyClosedIn Γ(N.total, U) Γ(C, N.genericι ⁻¹ᵁ U) :=
    IsIntegrallyClosedIn.of_isLocalization_away hnzd
  refine ⟨fun a b hab => hN ?_, fun s hs => ?_⟩
  · rw [← hcomp]
    simp [hab]
  · have hint : IsIntegral Γ(N.total, U) (g s) := by
      obtain ⟨P, hmon, hP⟩ := hs
      refine ⟨P, hmon, ?_⟩
      have : algebraMap Γ(N.total, U) Γ(C, N.genericι ⁻¹ᵁ U) = g.hom.comp (p.hom.app U).hom := by
        rw [RingHom.algebraMap_toAlgebra, ← hcomp]
        rfl
      rw [this, ← Polynomial.hom_eval₂, hP, map_zero]
    obtain ⟨a, ha⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral hint
    refine ⟨a, hg ?_⟩
    rw [← ha, RingHom.algebraMap_toAlgebra, ← hcomp]
    rfl

end HodgeAtoms.Stack
