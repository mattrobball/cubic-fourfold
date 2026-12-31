module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactorX
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactorZPos
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_j_function
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.localizedZ
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterCenterNormalData
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.laurent_coefficient_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.complexPoint_continuousSMul
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.lifted_torus_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_weight_decomposition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.localized_laurent_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.equivariant_big_j_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.restricts_to_twisted_cone
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.center_normal_chern_class

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_string_models
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.masterJ_isBigJPoint.geometric_inputs
public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj
open HodgeAtoms.QRR
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T'" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)

/-- For the master degeneration along a smooth integral centre of codimension at least two, multiplying the master equivariant J function by z gives an equivariant big J point for any ample class and parameter schedule with finite sublevels, with variable degrees 2 minus the frame degree minus twice the descendant index. -/
theorem masterJ_isBigJPoint :
    ∀ (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
      [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
      (r : ℕ) (hr : 2 ≤ r)
      (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
        (m : ℕ∞) = Order.coheight z ∧
        ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
      (g : degenerationGeometry X.over I
        ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩),
      let W := masterEquivariantTarget X I
      letI : ModObj (T).X W.over := g.action
      letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W.over) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
      letI : MulAction ℂˣ (ComplexPoint W.over) :=
        MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
      letI : ContinuousSMul ℂˣ (ComplexPoint W.over) := complexPoint_continuousSMul W.over
      letI : ModObj (T').X W.over := liftedTorusModObj W.over
      ∀ (A : InvertibleSheaf W.over.left), IsAmple W.over.left A →
      ∀ {N : ℕ} (frame : MasterEquivariantFrame X I g N) (pos : Fin N ×ₗ ℕ → ℕ),
        (∀ n, {a | pos a ≤ n}.Finite) →
      ∀ Jfam : effectiveNumericalCurveClasses W.over.hom → ((Fin N ×ₗ ℕ) →₀ ℕ) →
          LocalizedBorelLoopCohomology (ComplexPoint W.over) ℂ,
        MasterEquivariantJFunction X I g frame Jfam →
        let degx : Fin N ×ₗ ℕ → ℤ := fun a =>
          2 - (frame.degree (ofLex a).1 : ℤ) - 2 * ((ofLex a).2 : ℤ)
        let fam := fun d m => localizedZ (ComplexPoint W.over) * Jfam d m
        IsEquivariantBigJPoint W A degx pos fam := by
  intro X I hI hs r hr hc g
  dsimp only
  intro A hA N frame pos hpos Jfam hJ
  let W := masterEquivariantTarget X I
  letI : ModObj (T).X W.over := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W.over) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI units : MulAction ℂˣ (ComplexPoint W.over) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI cont : ContinuousSMul ℂˣ (ComplexPoint W.over) := complexPoint_continuousSMul W.over
  letI lifted : ModObj (T').X W.over := liftedTorusModObj W.over
  refine masterJ_isBigJPoint_of_string X I g A hA frame pos hpos Jfam hJ fun B cor hg => ?_
  have str := @geometricBorelString_stable W lifted units cont N frame.basis frame.degree frame.homogeneous B cor hg
  refine ⟨fun d w hd => (str d 0 w (Or.inl hd)).2, fun d k w h => (str d k w ?_).1⟩
  by_cases hd : d = 0
  · exact Or.inr (Nat.lt_of_not_le fun hw => h ⟨hd, hw⟩)
  · exact Or.inl hd

end HodgeAtoms
