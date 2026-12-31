module
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_euler_cap_independent.factor_commute
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.signed_commute
public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
set_option quotPrecheck false
local notation "Λ" => Localization (equivariantChowDenominators.{0} 1)
local notation "Cap" X:max => Module.End Λ (LocalizedEquivariantChow X)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Quo[" F "]" => stackActionQuotient T (F).stack (F).action

/-- Signed flag and marking powers commute with the Euler correction
of every family of constant rank bundles on the quotient. -/
theorem bigJFixed_flag_comm {m : ℕ} (X : AffineEquivariantDMStack ℂ 1)
    (V : Fin (m+1) → StackFiniteLocallyFreeModule (Quo[X]).X)
    (hV : ∀ i z y, ((V i).pullback z).rank y = 1)
    (χ : Fin (m+1) → ULift.{0} (Fin 1) →₀ ℤ) :
    let f := fun i => localizedEquivariantChowCap X (characterWeightEulerFactor X (V i) 1 (χ i))
    ∀ (x : (Cap X)ˣ), ↑x = f (Fin.last m) →
    ∀ (t : ℕ) (k : Fin m → ℕ),
    let op := (-1 : Cap X) ^ (t+1) * (↑(x ^ (-(t : ℤ) - 1)) : Cap X) *
      (List.ofFn fun i : Fin m => f i.castSucc ^ k i).reverse.prod
    ∀ {I : Type} (A : I → StackFiniteLocallyFreeModule (Quo[X]).X) (r : I → ℕ),
      (∀ i z y, ((A i).pullback z).rank y = r i) → ∀ (ψ : I → ULift.{0} (Fin 1) →₀ ℤ) (L : List I),
      Commute op (L.map fun i => localizedEquivariantChowCap X
        (characterWeightEulerFactor X (A i) (r i) (ψ i))).prod := by
  intro f x hx t k op I A r hr ψ L
  exact bigJFixed_signed_commute f x hx t k
    (fun i => localizedEquivariantChowCap X (characterWeightEulerFactor X (A i) (r i) (ψ i))) L
    (fun j i => commute_localizedEquivariantChowCap_characterWeightEulerFactor X
      (V j) (A i) (hV j) (hr i) 1 (r i) (χ j) (ψ i))
end HodgeAtoms
