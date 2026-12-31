module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_fourier_image
public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_shifted_kirwan_matching
import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_fourier_image.api
import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_shifted_kirwan_matching.api
import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_partial_fractions.api

public section
open CategoryTheory
namespace HodgeAtoms

open scoped Classical in
/-- Mode matching gives a discrete transform when the exponent determines the curve and mode. -/
theorem exists_fixedDivisorFourierImage_of_matching (F : Type) [TopologicalSpace F]
    {D L M : Type} [Zero D] [Zero M] [AddCommGroup L] (coord : D → L) (step : L)
    (hinj : Function.Injective (fun u : D × ℤ => coord u.1 + u.2 • step)) :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    let B := LocalizedBorelLoopCohomology F ℂ
    let A := LaurentPolynomial (OrdinaryCohomologyRing F ℂ)
    ∀ (E : Option {d : Subalgebra.center ℂ A // IsNilpotent d}) (normal : ℤ → B)
      (f : D → M → B), (∀ d m, FixedDivisorShiftedKirwanMatching F E normal (f d m)) →
      ∃ out, FixedDivisorFourierImage F coord step (E.map Subtype.val).isNone
        ((E.map Subtype.val).getD 0) normal f out := by
  letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro B A E normal f h
  let P := E.map Subtype.val
  obtain ⟨units, hu, _⟩ := ((fixedDivisorShiftedKirwanMatching_iff F E normal _).mp
    (h 0 0)).2
  have mode_exists : ∀ d m (k : ℤ), ∃ v : A,
      RegularFixedDivisorKirwanValue F (P.getD 0)
        ((iritaniChernMultiplier (R := Subring.center B) units (if P.isNone then -k else k)).1.1 *
          localizedBorelTranslate F (fun _ _ => rfl) (-k) (f d m)) v := by
    intro d m k
    obtain ⟨hp, u, hu', hm⟩ := (fixedDivisorShiftedKirwanMatching_iff F E normal _).mp (h d m)
    have he : u = units := funext fun c => Units.ext (Subtype.ext ((hu' c).trans (hu c).symm))
    subst u
    obtain ⟨p, a, ha⟩ := fixedDivisorBorelPartialFractions_exists F _ _ hp
    rw [fixedDivisorBorelPartialFractionPresentation_def] at ha
    let n := if P.isNone then -k else k
    have hj : (if P.isNone then -n else n) = k := by
      dsimp only [n]
      cases hP : P.isNone <;> simp
    refine ⟨fixedDivisorOrdinaryDiscreteMode F P p a n, ?_⟩
    have hv := (hm p a ha.1 ha.2).2 n (fixedDivisorOrdinaryDiscreteMode F P p a n)
    dsimp only at hv
    rw [show (if (E.map Subtype.val).isNone then -n else n) = k from hj] at hv
    exact hv.mpr rfl
  choose mode hmode using mode_exists
  refine ⟨fun l m n => ∑ᶠ u : D × ℤ, if coord u.1 + u.2 • step = l then
    (mode u.1 m u.2).coeff n else 0, ?_⟩
  rw [fixedDivisorFourierImage_def]
  refine ⟨units, mode, hu, hmode, fun l m n => ⟨?_, rfl⟩⟩
  apply Set.Subsingleton.finite
  intro u hu' v hv'
  simp only [Function.mem_support] at hu' hv'
  exact hinj ((show coord u.1 + u.2 • step = l from by
    by_contra hne
    exact hu' (if_neg hne)).trans (show coord v.1 + v.2 • step = l from by
    by_contra hne
    exact hv' (if_neg hne)).symm)

end HodgeAtoms
