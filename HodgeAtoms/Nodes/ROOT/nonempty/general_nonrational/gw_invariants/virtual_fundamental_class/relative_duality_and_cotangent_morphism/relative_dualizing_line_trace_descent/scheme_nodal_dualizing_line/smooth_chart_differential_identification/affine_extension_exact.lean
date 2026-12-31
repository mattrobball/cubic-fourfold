module
public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.Cotangent.NaiveComparisonAgreement
public import Mathlib.RingTheory.Smooth.Basic
public section
universe u
namespace HodgeAtoms
@[blueprint "HodgeAtoms.smooth_extension_short_exact"]
theorem smooth_extension_short_exact {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    [Algebra.FormallySmooth R B] (P Q : Algebra.Extension.{u} R B)
    [Algebra.FormallySmooth R P.Ring] [Subsingleton Q.Cotangent]
    (φ : P.Hom Q) :
    Function.Injective P.cotangentComplex ∧
    Function.Exact P.cotangentComplex (Algebra.Extension.CotangentSpace.map φ) := by
  have hi : Function.Injective P.cotangentComplex :=
    (P.cotangentComplex_injective_iff).2 Algebra.FormallySmooth.subsingleton_h1Cotangent
  have hQ : Function.Injective Q.toKaehler := by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm ?_ bot_le
    intro x hx
    have hx' : Q.toKaehler x = 0 := hx
    obtain ⟨z, hz⟩ := (Algebra.Extension.exact_cotangentComplex_toKaehler x).1 hx'
    have hz0 : z = 0 := Subsingleton.elim _ _
    rw [hz0, map_zero] at hz
    exact hz ▸ Submodule.zero_mem ⊥
  have hc : Q.toKaehler ∘ₗ Algebra.Extension.CotangentSpace.map φ = P.toKaehler :=
    Stacks.Cotangent.toKaehler_comp_cotangentSpaceMap φ
  refine ⟨hi, ?_⟩
  intro x
  constructor
  · intro hx
    apply (Algebra.Extension.exact_cotangentComplex_toKaehler x).1
    have hc' := LinearMap.congr_fun hc x
    simpa only [LinearMap.comp_apply, hx, map_zero] using hc'.symm
  · intro hx
    apply hQ
    have hc' := LinearMap.congr_fun hc x
    have hx' := (Algebra.Extension.exact_cotangentComplex_toKaehler x).2 hx
    simpa only [LinearMap.comp_apply, map_zero, hx'] using hc'
end HodgeAtoms
