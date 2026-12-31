module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moment_span
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moment_span
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.character_ratio

public noncomputable section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
namespace HodgeAtoms

local notation "T'" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Laur" => LaurentPolynomial ℂ
set_option quotPrecheck false in
local notation "R" => Localization (equivariantChowDenominators.{0} 1)

/-- The last cap of the twisted cotangent line acts after Laurent
normalization by powers of its normalized unit and the numerical weight. -/
theorem bigJFixed_cap_moment (X : AffineEquivariantDMStack ℂ 1)
    (V : StackFiniteLocallyFreeModule (stackActionQuotient T' X.stack X.action).X)
    (χ : ULift.{0} (Fin 1) →₀ ℤ) (hχ : χ ≠ 0)
    (hV : ∀ x, ∀ t : x.base, (V.pullback x).rank t = 1)
    (hn : IsNilpotent (localizedEquivariantChernCap X V 1))
    (c : R →+* Laur) (η : ULift.{0} (Fin 1) →₀ ℤ)
    (hη : c (algebraMap _ R (equivariantChowCharacterGenerator (r := 1) η)) =
      LaurentPolynomial.T 1)
    (P : LocalizedEquivariantChow X →+ Laur) (hP : ∀ a x, P (a • x) = c a * P x)
    (x : LocalizedEquivariantChow X) :
    let L := stackFiniteLocallyFree_pullback
      (stackActionQuotientForget T' X.stack X.action).left
      (torusCharacterLine (splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))).symm χ)
    let A := localizedEquivariantChernCap X (stackFiniteLocallyFree_tensor V L) 1
    (fun n : ℕ => P ((A ^ n) x) * LaurentPolynomial.T (-(n : ℤ)-1)) ∈
      bigJFixed_moment_span Laur := by
  intro L A
  let C := Module.End R (LocalizedEquivariantChow X)
  let t : Rˣ := (isUnit_algebraMap_characterGenerator hχ).unit
  obtain ⟨w,hw⟩ := bigJFixed_character_ratio c η χ hχ hη
  obtain ⟨ψ,hψ,_⟩ := bigJFixed_normalized_cap X V hV χ hχ hn
  let u := Units.map (algebraMap R C).toMonoidHom t⁻¹ * ψ
  let Q := (AddMonoidHom.mulRight (LaurentPolynomial.T (-1) : Laur)).comp P
  let a (k : ℤ) := (↑(w ^ (-k-1)) : ℂ) • Q ((↑(u ^ (-k-1)) : C) x)
  unfold bigJFixed_moment_span
  refine AddSubmonoid.subset_closure ⟨a,?_,X,V,χ,hχ,w,x,Q,hV,hn,?_⟩
  · intro k hk
    let n := (-k-1).toNat
    have hn' : -k-1 = (n : ℤ) := by dsimp [n]; omega
    change P ((A ^ n) x) * LaurentPolynomial.T (-(n : ℤ)-1) = a k
    have he : A = (ψ : C) := hψ.symm
    rw [he, bigJFixed_cap_continuation c t w hw ψ P hP x n]
    dsimp only [a, Q, AddMonoidHom.comp_apply, AddMonoidHom.mulRight_apply]
    rw [hn', zpow_natCast, zpow_natCast, ← smul_mul_assoc]
    change LaurentPolynomial.T (n : ℤ) * ((↑(w ^ n) : ℂ) • P ((↑(u ^ n) : C) x)) *
      LaurentPolynomial.T (-(n : ℤ)-1) = _
    rw [mul_comm (LaurentPolynomial.T (n : ℤ)), mul_assoc, ← LaurentPolynomial.T_add,
      show (n : ℤ) + (-(n : ℤ)-1) = -1 by omega]
  · intro ψ' hψ'
    have e : ψ' = ψ := Units.ext (hψ'.trans hψ.symm)
    subst ψ'
    intro u' k
    rfl

end HodgeAtoms
