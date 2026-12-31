module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions.child4_weights
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions.child4_weights.api

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice

set_option quotPrecheck false

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "Ttor" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "W[" X "," I "]" => masterBlowup X I

/-- Restricting the two lattice characters to the effective monoid gives the
auxiliary characters, and both Laurent weights vanish. -/
theorem iritaniAuxiliaryCharacters
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I)
    (gKir : degenerationGeometry X.over I
      ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    let Ξ : Type :=
      letI : ModObj (Grp.X Ttor) W[X.over,I] := gKir.action
      letI : MulAction (𝟙_ (Over Base) ⟶ Grp.X Ttor) (ComplexPoint W[X.over,I]) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
      letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
        MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
      letI := complexPoint_continuousSMul W[X.over,I]
      borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X.over,I]) 2
    let QW := (equivariantCurveLattice ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g).2.1.1
    let χx : QW →+ ℂ := (Int.castAddHom ℂ).comp
      ((Pi.evalAddMonoidHom (fun _ : Fin 3 => ℤ) 0).comp ((AddMonoidHom.snd _ _).comp QW.subtype))
    let χy : QW →+ ℂ := (Int.castAddHom ℂ).comp
      (((Pi.evalAddMonoidHom (fun _ : Fin 3 => ℤ) 1) + (Pi.evalAddMonoidHom (fun _ : Fin 3 => ℤ) 2)).comp
        ((AddMonoidHom.snd _ _).comp QW.subtype))

    let weights := divisorChild4Weights X I r hr hcodim g gKir
    ∀ ξ ξY : Ξ, (∀ v, weights.1 ξ v = (v.2 0 : ℂ)) →
      (∀ v, weights.1 ξY v = ((v.2 1 + v.2 2 : ℤ) : ℂ)) →
      weights.2.1 ξ = χx ∧ weights.2.1 ξY = χy ∧ weights.2.2 ξ = 0 ∧ weights.2.2 ξY = 0 := by
  intro Ξ QW χx χy weights ξ ξY hx hy
  have hξ := divisorChild4Weights_chi_w X I r hr hcodim g gKir ξ
  have hξY := divisorChild4Weights_chi_w X I r hr hcodim g gKir ξY
  rw [← divisorChild4Weights_fst X I r hr hcodim g gKir ξ] at hξ
  rw [← divisorChild4Weights_fst X I r hr hcodim g gKir ξY] at hξY
  refine ⟨hξ.1.trans (AddMonoidHom.ext fun c => hx c.val),
    hξY.1.trans (AddMonoidHom.ext fun c => hy c.val), hξ.2.trans ?_, hξY.2.trans ?_⟩
  · apply div_eq_zero_iff.mpr
    exact Or.inl (by simpa using hx (0, ![0, -1, 1]))
  · apply div_eq_zero_iff.mpr
    exact Or.inl (by simpa using hy (0, ![0, -1, 1]))

end HodgeAtoms
