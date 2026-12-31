module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.api.singularCohomologyCupPower_succ
import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
import TauCeti.AlgebraicTopology.Cohomology.GradedCommutativity

public section

open CategoryTheory MonoidalCategory

namespace HodgeAtoms

/-- Cupping a cup power against a class and then with `-p` on the right shifts the
power by one and introduces a single minus sign: `(p^l ∪ φ) ∪ (-p) = -(p^(l+1) ∪ φ)`
for `p` of degree two and `φ` of degree `q` over `ℂ`. -/
@[blueprint "HodgeAtoms.singularCohomologyCupPower_cup_neg"]
theorem singularCohomologyCupPower_cup_neg (Y : TopCat.{0})
    (p : Y.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2)
    (q : ℕ) (φ : Y.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q)
    (l : ℕ) :
    Y.singularCup ℂ (λ_ _).inv (λ_ _).hom (2 * l + q) 2 (2 * (l + 1) + q) (by ring)
        (Y.singularCup ℂ (λ_ _).inv (λ_ _).hom (2 * l) q (2 * l + q) (by ring)
          ((singularCohomologyCupPower Y p).val l) φ) (-p)
      = -Y.singularCup ℂ (λ_ _).inv (λ_ _).hom (2 * (l + 1)) q (2 * (l + 1) + q) (by ring)
          ((singularCohomologyCupPower Y p).val (l + 1)) φ := by
  have hμ : (β_ (ModuleCat.of ℂ ℂ) (ModuleCat.of ℂ ℂ)).hom ≫
        (λ_ (ModuleCat.of ℂ ℂ)).hom = (λ_ (ModuleCat.of ℂ ℂ)).hom := by
    show (β_ (𝟙_ (ModuleCat ℂ)) (𝟙_ (ModuleCat ℂ))).hom ≫
        (λ_ (𝟙_ (ModuleCat ℂ))).hom = (λ_ (𝟙_ (ModuleCat ℂ))).hom
    rw [braiding_tensorUnit_left]
    monoidal_coherence
  have hcomm : Y.singularCup ℂ (λ_ _).inv (λ_ _).hom q 2 (2 + q) (by ring) φ p =
      Y.singularCup ℂ (λ_ _).inv (λ_ _).hom 2 q (2 + q) (by ring) p φ := by
    have h := TopCat.singularCup_gradedComm_tensorUnit Y ℂ hμ
      (show 2 + q = 2 + q from rfl) p φ
    have hsign : ((-1 : ℤ) ^ (2 * q)) = 1 := by
      rw [pow_mul]
      simp
    rw [hsign, one_smul] at h
    exact h
  calc Y.singularCup ℂ (λ_ _).inv (λ_ _).hom (2 * l + q) 2 (2 * (l + 1) + q) (by ring)
          (Y.singularCup ℂ (λ_ _).inv (λ_ _).hom (2 * l) q (2 * l + q) (by ring)
            ((singularCohomologyCupPower Y p).val l) φ) (-p)
      = -Y.singularCup ℂ (λ_ _).inv (λ_ _).hom (2 * l + q) 2 (2 * (l + 1) + q) (by ring)
          (Y.singularCup ℂ (λ_ _).inv (λ_ _).hom (2 * l) q (2 * l + q) (by ring)
            ((singularCohomologyCupPower Y p).val l) φ) p := by
        rw [map_neg]
    _ = -Y.singularCup ℂ (λ_ _).inv (λ_ _).hom (2 * l) (2 + q) (2 * (l + 1) + q) (by ring)
          ((singularCohomologyCupPower Y p).val l)
          (Y.singularCup ℂ (λ_ _).inv (λ_ _).hom q 2 (2 + q) (by ring) φ p) :=
        congrArg Neg.neg (TopCat.singularCup_assoc_unit Y ℂ
          (show 2 * l + q = 2 * l + q from rfl)
          (show (2 * l + q) + 2 = 2 * (l + 1) + q by ring) (show q + 2 = 2 + q by ring)
          (show 2 * l + (2 + q) = 2 * (l + 1) + q by ring)
          ((singularCohomologyCupPower Y p).val l) φ p)
    _ = -Y.singularCup ℂ (λ_ _).inv (λ_ _).hom (2 * l) (2 + q) (2 * (l + 1) + q) (by ring)
          ((singularCohomologyCupPower Y p).val l)
          (Y.singularCup ℂ (λ_ _).inv (λ_ _).hom 2 q (2 + q) (by ring) p φ) := by
        rw [hcomm]
    _ = -Y.singularCup ℂ (λ_ _).inv (λ_ _).hom (2 * (l + 1)) q (2 * (l + 1) + q) (by ring)
          (Y.singularCup ℂ (λ_ _).inv (λ_ _).hom (2 * l) 2 (2 * (l + 1)) (by ring)
            ((singularCohomologyCupPower Y p).val l) p) φ :=
        congrArg Neg.neg (TopCat.singularCup_assoc_unit Y ℂ
          (show 2 * l + 2 = 2 * (l + 1) by ring)
          (show 2 * (l + 1) + q = 2 * (l + 1) + q from rfl) (show 2 + q = 2 + q from rfl)
          (show 2 * l + (2 + q) = 2 * (l + 1) + q by ring)
          ((singularCohomologyCupPower Y p).val l) p φ).symm
    _ = -Y.singularCup ℂ (λ_ _).inv (λ_ _).hom (2 * (l + 1)) q (2 * (l + 1) + q) (by ring)
          ((singularCohomologyCupPower Y p).val (l + 1)) φ :=
        congrArg Neg.neg (congrArg
          (fun z => Y.singularCup ℂ (λ_ _).inv (λ_ _).hom (2 * (l + 1)) q
            (2 * (l + 1) + q) (by ring) z φ)
          (singularCohomologyCupPower_succ Y p l).symm)

end HodgeAtoms
