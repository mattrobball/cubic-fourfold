module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing_constants
public import HodgeAtoms.Nodes.def.iritani.master_borel_support_gysin
public import HodgeAtoms.Nodes.def.iritani.master_borel_restriction_public.masterBorelRestriction
import HodgeAtoms.Nodes.def.iritani.master_borel_support_gysin.api
import HodgeAtoms.Nodes.def.iritani.master_borel_restriction_public.masterBorelRestriction.api
import HodgeAtoms.Nodes.def.iritani.master_fourier_homogeneous_input.leading.restriction_compat

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open scoped MonObj TensorProduct

namespace HodgeAtoms

set_option quotPrecheck false
set_option linter.style.haveILetI false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Zc[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Blc[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I
    ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)

/-- In the master blowup, restricting the strict-transform Gysin image of a homogeneous
Borel class from the center to the infinity component gives a class pure of degree
shifted by `2 * r`. -/
@[blueprint "HodgeAtoms.masterComponentIntegralX_center_pure"]
theorem masterComponentIntegralX_center_pure :
    let W := masterBlowup X.over I
    let Xt := Blc[X.over, I]
    let Z := Zc[X.over, I]
    letI := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W) := complexPoint_continuousSMul W
    letI : MulAction ℂˣ (ComplexPoint X.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
    letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
      trivialTorusAction_continuousSMul (ComplexPoint X.over)
    letI : MulAction ℂˣ (ComplexPoint Xt) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Xt))
    letI : ContinuousSMul ℂˣ (ComplexPoint Xt) :=
      trivialTorusAction_continuousSMul (ComplexPoint Xt)
    letI : MulAction ℂˣ (ComplexPoint Z) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z))
    letI : ContinuousSMul ℂˣ (ComplexPoint Z) :=
      trivialTorusAction_continuousSMul (ComplexPoint Z)
    ∀ (k : ℕ) (a : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Z) k),
      let W' := (masterBorelSupportGysin (R := ℂ) X.over I r hr hcodim g).2.2
        (DirectSum.lof ℂ ℕ
          (fun q : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Z) q : Type))
          k a)
      let V := (masterBorelRestriction (R := ℂ) X.over I g W').1
      V = DirectSum.of
        (fun q : ℕ =>
          (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint X.over) q : Type))
        (k + 2 * r) (V (k + 2 * r)) := by
  dsimp only
  classical
  let W := masterBlowup X.over I
  let Xt := Blc[X.over, I]
  let Z := Zc[X.over, I]
  letI := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W) := complexPoint_continuousSMul W
  letI : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint X.over)
  letI : MulAction ℂˣ (ComplexPoint Xt) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Xt))
  letI : ContinuousSMul ℂˣ (ComplexPoint Xt) :=
    trivialTorusAction_continuousSMul (ComplexPoint Xt)
  letI : MulAction ℂˣ (ComplexPoint Z) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z))
  letI : ContinuousSMul ℂˣ (ComplexPoint Z) :=
    trivialTorusAction_continuousSMul (ComplexPoint Z)
  intro k a
  let HZ : ℕ → Type := fun q =>
    (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Z) q : Type)
  let HW : ℕ → Type := fun q =>
    (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W) q : Type)
  let HX : ℕ → Type := fun q =>
    (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint X.over) q : Type)
  let P := masterBorelSupportGysin (R := ℂ) X.over I r hr hcodim g
  let W' := P.2.2 (DirectSum.lof ℂ ℕ HZ k a)
  let V := (masterBorelRestriction (R := ℂ) X.over I g W').1
  change V = DirectSum.of HX (k + 2 * r) (V (k + 2 * r))
  obtain ⟨ξ, hξ⟩ :=
    masterBorelSupportGysin_snd_snd_lof (R := ℂ) X.over I r hr hcodim g k a
  have hWsupp : ∀ j : ℕ, j ≠ k + 2 * r → W' j = 0 := by
    intro j hj
    have h1 : W' = DirectSum.lof ℂ ℕ HW (k + 2 * r) ξ := hξ
    rw [h1, DirectSum.lof_eq_of]
    exact DirectSum.of_eq_of_ne (β := HW) (k + 2 * r) j ξ hj
  have hσ : ∀ (t : ℂˣ) (x : ComplexPoint X.over),
      Point.continuousMap g.infinityComponent (t • x) =
        t • Point.continuousMap g.infinityComponent x :=
    masterFixedInclusion_equivariant g (coprod.inl ≫ coprod.inl)
      (iF := g.infinityComponent) (by simp)
  have hVeq : V =
      borelCohomologyRingPullback (R := ℂ)
        (Point.continuousMap g.infinityComponent) hσ W' :=
    congrArg (fun x => x.1)
      (masterBorelRestriction_apply (R := ℂ) X.over I g W')
  have hVsupp : ∀ j : ℕ, j ≠ k + 2 * r → V j = 0 := by
    intro j hj
    rw [hVeq]
    exact borelCohomologyRingPullback_of_component
      (Point.continuousMap g.infinityComponent) hσ W' (k + 2 * r) hWsupp j hj
  apply DirectSum.ext
  intro j
  by_cases hj : j = k + 2 * r
  · subst j
    simp
  · rw [hVsupp j hj]
    exact (DirectSum.of_eq_of_ne (β := HX) (k + 2 * r) j
      (V (k + 2 * r)) hj).symm

end HodgeAtoms
