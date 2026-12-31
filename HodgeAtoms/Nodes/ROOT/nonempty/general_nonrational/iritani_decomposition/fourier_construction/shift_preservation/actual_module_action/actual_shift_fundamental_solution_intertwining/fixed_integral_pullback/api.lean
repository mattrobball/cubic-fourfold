module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«change».localized_fixed_borel_integral
import all HodgeAtoms.Nodes.«change».localized_fixed_borel_integral
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv
public import HodgeAtoms.Nodes.«def».iritani.homogeneous_parameter_translation
public import HodgeAtoms.Nodes.«def».concept.poincare_dual.child2
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
import TauCeti.AlgebraicTopology.Cohomology.Kronecker

public noncomputable section

open AlgebraicTopology.Singular CategoryTheory
open scoped TensorProduct

namespace HodgeAtoms

local notation "A" => HomogeneousParameterLocalization ℂ

/-- Pullback invariance of the localized trivial-action Borel integral along a map that sends the
rational fundamental class to the rational fundamental class. -/
theorem localizedFixedBorelIntegral_pullback
    (b : ℕ) (F G : Type)
    [TopologicalSpace F] [T2Space F] [ChartedSpace (Fin b → ℝ) F] [CompactSpace F]
    [TopologicalSpace G] [T2Space G] [ChartedSpace (Fin b → ℝ) G] [CompactSpace G]
    (oF : TauCeti.HomologicalOrientation F (Fin b → ℝ) b)
    (oG : TauCeti.HomologicalOrientation G (Fin b → ℝ) b)
    (f : C(F, G))
    (hfund : homologyMap ℚ b (TopCat.ofHom f) (coefficientFundamentalClass ℚ b F oF) =
      coefficientFundamentalClass ℚ b G oG) :
    ∀ x : A ⊗[ℚ] OrdinaryCohomologyRing G ℚ,
      localizedFixedBorelIntegral F b oF
          ((ordinaryCohomologyPullback ℚ f).toLinearMap.baseChange A x) =
        localizedFixedBorelIntegral G b oG x := by
  intro x
  have h_eval : ∀ (H : Type) [TopologicalSpace H] [T2Space H]
      [ChartedSpace (Fin b → ℝ) H] [CompactSpace H]
      (o : TauCeti.HomologicalOrientation H (Fin b → ℝ) b)
      (a : A) (z : OrdinaryCohomologyRing H ℚ),
      localizedFixedBorelIntegral H b o (a ⊗ₜ[ℚ] z) =
        (((TopCat.of H).singularKronecker (R := ModuleCat.of ℚ ℚ)
            (M := ModuleCat.of ℚ ℚ) ℚ b (z b)).hom
          (coefficientFundamentalClass ℚ b H o)) • a := by
    intro H _ _ _ _ o a z
    unfold localizedFixedBorelIntegral
    dsimp only
    simp only [LinearMap.comp_apply, DirectSum.component,
      LinearEquiv.coe_toLinearMap, LinearMap.baseChange_tmul,
      TensorProduct.AlgebraTensorModule.rid_tmul]
    rfl
  refine TensorProduct.inductionOn x ?_ ?_
  · intro a y
    rw [LinearMap.baseChange_tmul]
    rw [h_eval F oF a ((ordinaryCohomologyPullback ℚ f).toLinearMap y)]
    rw [h_eval G oG a y]
    have hpull :
        ((ordinaryCohomologyPullback ℚ f).toLinearMap y) b =
          TopCat.singularCohomologyMap (TopCat.ofHom f) b (y b) := by
      simpa [AlgHom.toLinearMap_apply] using
        (HodgeAtoms.Stack.ordinaryCohomologyPullback_apply (K := ℚ)
          (X := TopCat.of F) (Z := TopCat.of G) (f := TopCat.ofHom f) (x := y) (r := b))
    have hnat := TopCat.singularKronecker_naturality
      (C := ModuleCat.{0} ℚ) (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ)
      (X := TopCat.of F) (Y := TopCat.of G) (TopCat.ofHom f) ℚ b (y b)
    have hfund_unfolded :
        ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) b).obj
            (ModuleCat.of ℚ ℚ)).map (TopCat.ofHom f)).hom)
            (coefficientFundamentalClass ℚ b F oF) =
          coefficientFundamentalClass ℚ b G oG := hfund
    have hq :
        (((TopCat.of F).singularKronecker (R := ModuleCat.of ℚ ℚ)
            (M := ModuleCat.of ℚ ℚ) ℚ b
            (((ordinaryCohomologyPullback ℚ f).toLinearMap y) b)).hom
          (coefficientFundamentalClass ℚ b F oF)) =
        (((TopCat.of G).singularKronecker (R := ModuleCat.of ℚ ℚ)
            (M := ModuleCat.of ℚ ℚ) ℚ b (y b)).hom
          (coefficientFundamentalClass ℚ b G oG)) := by
      have h := congrArg
        (fun φ => φ.hom (coefficientFundamentalClass ℚ b F oF)) hnat
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
      rw [← hpull] at h
      rw [hfund_unfolded] at h
      exact h
    rw [hq]
  · intro x y hx hy
    calc
      localizedFixedBorelIntegral F b oF
          ((ordinaryCohomologyPullback ℚ f).toLinearMap.baseChange A (x + y))
          = localizedFixedBorelIntegral F b oF
              ((ordinaryCohomologyPullback ℚ f).toLinearMap.baseChange A x +
                (ordinaryCohomologyPullback ℚ f).toLinearMap.baseChange A y) := by rw [map_add]
      _ = localizedFixedBorelIntegral F b oF
              ((ordinaryCohomologyPullback ℚ f).toLinearMap.baseChange A x) +
            localizedFixedBorelIntegral F b oF
              ((ordinaryCohomologyPullback ℚ f).toLinearMap.baseChange A y) := by rw [map_add]
      _ = localizedFixedBorelIntegral G b oG x +
            localizedFixedBorelIntegral G b oG y := by rw [hx, hy]
      _ = localizedFixedBorelIntegral G b oG (x + y) := by rw [map_add]

end HodgeAtoms
