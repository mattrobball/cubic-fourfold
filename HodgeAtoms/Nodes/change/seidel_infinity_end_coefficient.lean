module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.is_geometric_stable_map_fixed_end_data
public import HodgeAtoms.Nodes.change.represented_stable_map_numerical_fiber
public import HodgeAtoms.Nodes.change.chow_character_isogeny_normalization
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space_map
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.seidelFibreLoopParameter
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_public.seidelTransport
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.homogeneousParameterTranslationAlgEquiv

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_end_character

public noncomputable section

open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped TensorProduct MonObj BigOperators

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "AS" => Over (AlgSpace.ofScheme.obj S)
set_option quotPrecheck false in
local notation "Space(" V ")" => (Over.post AlgSpace.ofScheme).obj V
set_option quotPrecheck false in
local notation "Torus(" r ")" => TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin r))
set_option quotPrecheck false in
local notation "StackMap(" i ")" => StackOver.ofAlgSpaceMap ((Over.post AlgSpace.ofScheme).map i)
local notation "An(" X ")" => complexAlgebraicSpaceRealization.obj X
local notation "LocH(" X ")" =>
  HomogeneousParameterLocalization ℂ ⊗[ℚ] OrdinaryCohomologyRing (An(X)) ℚ

local notation "BaseTorus" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

/-- Relabel the coordinate rank-two torus by Boolean parameter labels so that
index zero is λ and index one is z. Compose with the actual infinity fibre
character. -/
def seidelCoordinateInfinityCharacter : Torus(2) ⟶ BaseTorus :=
  let relabel : Torus(2) ⟶ TauCeti.SplitTorus.groupScheme ℂ (ULift Bool) :=
    TauCeti.SplitTorus.ofLinearMap ℂ
      { toFun := fun v i => v (ULift.up (decide (i.down = 0)))
        map_add' := by intro a b; rfl
        map_smul' := by intro a b; rfl }
  relabel ≫ seidelEndCharacter 1

/-- Restriction at the unstable infinity end, and the stable localization sum
with the transported bulk insertions preceding the infinity fibre class. -/
@[blueprint "seidel_infinity_end_coefficient"]
def seidelInfinityEndCoefficient (Y : SmoothProjectiveComplexVariety)
    [MulAction ℂˣ (An(Space(Y.over)))] [ContinuousSMul ℂˣ (An(Space(Y.over)))]
    (hT : IsSplitTorusOver BaseTorus) [ModObj (BaseTorus).X Y.over]
    (σ : {σ : Torus(2) ⟶ Torus(2) // TauCeti.GroupScheme.IsIsogeny σ})
    (F : Over S) (i : F ⟶ Y.over)
    (hfixed : ∀ (t : ℂˣ) (x : An(Space(F))),
      let f := complexAlgebraicSpaceRealization.map ((Over.post AlgSpace.ofScheme).map i)
      t • f x = f x)
    [∀ j : ℕ, Module.Finite ℚ (AlgebraicTopology.Singular.Cohomology ℚ (An(Space(F))) j : Type)]
    (m : ℕ) (d : effectiveNumericalCurveClasses Y.structureMap)
    (b : ℕ) [T2Space (An(Space(F)))] [ChartedSpace (Fin b → ℝ) (An(Space(F)))] [CompactSpace (An(Space(F)))]
    (o : TauCeti.HomologicalOrientation (An(Space(F))) (Fin b → ℝ) b)
    (data : ¬ (d = 0 ∧ m = 0) → ∀ β : representedStableMapNumericalFiber Y d,
      Σ R : StableMapFixedPresentation Y BaseTorus hT (m + 2) β.val.2 (σ.val ≫ seidelCoordinateInfinityCharacter),
      let P := stableMapFixedEvaluationPreimage Y BaseTorus hT (m + 2) β.val.2 (σ.val ≫ seidelCoordinateInfinityCharacter)
        (Fin.last m).castSucc F (StackMap(i)) R
      {D : SeidelStableEndBorelData (forget := P.2.1) (attaching := P.2.2)
          (W := Space(Y.over)) m true //
        IsGeometricStableMapFixedEndData Y BaseTorus hT m β.val.2 (σ.val ≫ seidelCoordinateInfinityCharacter) F (StackMap(i)) b o true R D ∧
          ∀ c, ChowCharacterIsogenyNormalization σ.val
            (fun j => decide (j = 0)) (D.components c).coefficients})
    (normalEuler : LocH(Space(F))) (θ : Fin m → BorelCohomologyRing (An(Space(Y.over))) ℂ)
    (α : SeidelFibreCohomology (-1) (An(Space(Y.over)))) : LocH(Space(F)) := by
  classical
  let shift := Algebra.TensorProduct.congr
    ((homogeneousParameterTranslationAlgEquiv ℂ (-1)).restrictScalars ℚ)
    (AlgEquiv.refl (R := ℚ) (A₁ := OrdinaryCohomologyRing (An(Space(F))) ℚ))
  let bulk (j : Fin m) := seidelTransport (-1) (An(Space(Y.over)))
    (seidelFibreFromLoop 0 (An(Space(Y.over))) (Polynomial.C (θ j)))
  exact if h : d = 0 ∧ m = 0 then
    fixedBorelMarkedPullback (-1) (complexAlgebraicSpaceRealization.map ((Over.post AlgSpace.ofScheme).map i)).hom hfixed α
  else
    ∑ β : representedStableMapNumericalFiber Y d, by
      letI := (data h β).2.val.finite
      refine fixedEndBorelDescendantSum (data h β).2.val.components b (m + 1) o ?_
        (shift normalEuler) (data h β).2.val.cotangent true (fun c => by
          by_cases hb : (true : Bool) = true
          · have hc := (data h β).2.val.invertible c
            rw [ite_eq_left hb] at hc
            rwa [ite_eq_left hb]
          · have hc := (data h β).2.val.invertible c
            rw [ite_eq_right hb] at hc
            rwa [ite_eq_right hb])
      intro c j
      letI : ∀ q : ℕ, Module.Finite ℚ
          (AlgebraicTopology.Singular.Cohomology ℚ
            (An(((data h β).2.val.components c).coarse)) q : Type) :=
        (data h β).2.val.finiteCohomology c
      exact ((data h β).2.val.components c).markedBorelPullback (-1)
        ((data h β).2.val.marked j) ((data h β).2.val.marksFixed c j)
        (Fin.lastCases α bulk j)

end HodgeAtoms
