module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.weight_neg_one_rank
import all HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.weight_neg_one_rank
public import HodgeAtoms.Nodes.«def».iritani.ordinary_cohomology_ring_even_comm
public import HodgeAtoms.Nodes.«def».iritani.complex_vector_bundle_grothendieck_chern.coefficient_change_cup
public import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass

public noncomputable section

open CategoryTheory Bundle MonoidalCategory

namespace HodgeAtoms

/-- In ordinary complex cohomology the integral Whitney power becomes a ring power
of the image of the line's first Chern class. -/
theorem eulerClassPower_complex_image {B : Type} [TopologicalSpace B] (E : B → Type)
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)] [∀ b, Module ℝ (E b)]
    [∀ b, IsScalarTower ℝ ℂ (E b)]
    [∀ b, TopologicalSpace (E b)] [TopologicalSpace (TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] (n : ℕ) :
    let X := TopCat.of B
    let H (d : ℕ) := (X.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d : Type)
    let toC (d : ℕ) (x : X.integralCohomology d) : H d :=
      ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) d).mapIso
        (singularCochainULiftIso ℂ X).1).hom
          (((singularCoefficientChange (Int.castRingHom ℂ) X).1.2 d).hom
            ((X.uliftIntegralCohomologyIso d).inv x))
    (DirectSum.of H (2 * n + 2) (toC _ ((X.uliftIntegralCohomologyIso _).hom
        (eulerClassPower E n))) : OrdinaryCohomologyRing B ℂ) =
      (DirectSum.of H 2 (toC 2 ((X.uliftIntegralCohomologyIso 2).hom
        (TauCeti.lineFirstChernClass ℂ E (Module.finrank_self ℂ))))) ^ (n + 1) := by
  intro X H toC
  rw [TauCeti.lineFirstChernClass_def]
  induction n with
  | zero =>
    rw [pow_one]
    rfl
  | succ n ih =>
    rw [pow_succ _ (n + 1), ← ih]
    let a := eulerClassPower E n
    let b := TauCeti.complexEulerClass ℂ E (r := 0) (Module.finrank_self ℂ)
    have h : 2 * n + 2 + 2 = 2 * (n + 1) + 2 := by omega
    have step : (X.uliftIntegralCohomologyIso _).hom (eulerClassPower E (n + 1)) =
        X.integralCup _ _ _ h ((X.uliftIntegralCohomologyIso _).hom a)
          ((X.uliftIntegralCohomologyIso _).hom b) :=
      X.uliftIntegralCohomologyIso_singularCup _ _ _ h a b
    rw [step, ordinaryCohomologyRing_of_mul_of B h]
    exact congrArg (DirectSum.of H _) (coefficientChangeCup X ℂ _ _ _ h
      ((X.uliftIntegralCohomologyIso _).hom a) ((X.uliftIntegralCohomologyIso _).hom b))

end HodgeAtoms
