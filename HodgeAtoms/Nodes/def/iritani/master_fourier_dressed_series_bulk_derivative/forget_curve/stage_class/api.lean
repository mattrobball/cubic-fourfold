module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle
public import HodgeAtoms.Nodes.Concepts.is_geometric_stable_map_borel_stage
public import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class
public import HodgeAtoms.Nodes.change.finite_borel_descendant_stage_reindex
import all HodgeAtoms.Nodes.change.finite_borel_descendant_stage_reindex
import HodgeAtoms.Nodes.Concepts.is_geometric_stable_map_borel_stage.api
import HodgeAtoms.Nodes.Concepts.borel_stage_unfold.api
import HodgeAtoms.Nodes.Concepts.is_natural_stable_map_obstruction_theory.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.borel_comparison.associated_cycle.api

public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj MonoidalCategory Bicategory

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- Identify a geometric stage class with a mixed virtual class, retaining the
obstruction arrow for any choice of associated target. -/
theorem mixedForgetStageClass
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) (s : ℕ)
    {C : Type*} (A : FiniteBorelDescendantStage C n s (2 * s)
      (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit s))
    (x : C) (h : IsGeometricStableMapBorelStage Y n β s (A.reindex (fun _ : PUnit.{1} => x))) :
    let hT : IsSplitTorusOver T := ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
    let X := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
    let M := X.toStackOver
    let q := stackActionQuotientForget T X.stack X.action
    let D := absoluteEdidinGrahamMixedSpaces q
    let j := M.chowDimension + 1
    let a := mkStandardStablePair (k := ℂ) (r := 1) j M.chowDimension (s+1) (by dsimp [j]; omega)
    let hM := (X.comparisons j).mixedDM a
    ∃ (sm : SmoothAlgebraicStackOfDimension (a.mixed D.baseAction) (s : ℤ))
      (f : StackOver.Hom (a.mixed q) (a.mixed D.baseAction))
      (E : RelativePerfectObstructionTheory f.left hM.1 sm.1)
      (r₁ r₀ : ℕ) (H : BehrendFantechiConeWitness hM sm f E r₁ r₀),
      (r₀ : ℤ) - r₁ = A.v x ∧
      HEq ((Equiv.ofBijective _ (A.homotopy x)).symm (A.cone x))
        (behrendFantechiVirtualClass hM sm f E H) ∧
      ∀ (Z : Over a.pair.quotient.left)
        (cover : a.pair.torsorObject.E ⊗ Y.over ⟶ (Over.map a.pair.quotient.hom).obj Z),
        (letI := a.pair.torsorObject.act
         IsAlgebraicAssociatedBundle (ModObj.smul (M := (T).X) (X := a.pair.torsorObject.E))
           (((𝟙 T : T ⟶ T).hom.hom ▷ Y.over) ≫ ModObj.smul (M := (T).X) (X := Y.over))
           a.pair.torsorObject.π Z cover) →
        IsMixedStableMapObstructionArrow Y T hT (𝟙 T) n β a Z cover hM
          (a.mixed D.baseAction) sm f E := by
  intro hT X M q D j a hM
  obtain ⟨_, _, _, _, r₁, r₀, R, _, hn, ht, hdim, hb, hsize, sm, W, _, hst⟩ :=
    IsGeometricStableMapBorelStage.unfold Y n β s _ h
  refine ⟨sm, R.diagram.stage a, R.stage a, r₁, r₀, W, hdim.trans (h.v_eq PUnit.unit).symm,
    bigJFixed_associated_cycle Y T hT (𝟙 T) n β a s _ hM _ sm (R.diagram.stage a)
      (R.stage a) r₁ r₀ W hst, ?_⟩
  intro Z cover hass
  have changeDimension (d e : ℤ) (he : d = e)
      (sd : SmoothAlgebraicStackOfDimension (a.mixed D.baseAction) d)
      (se : SmoothAlgebraicStackOfDimension (a.mixed D.baseAction) e)
      (f : StackOver.Hom (a.mixed q) (a.mixed D.baseAction))
      (E : RelativePerfectObstructionTheory f.left hM.1 sd.1)
      (ha : IsMixedStableMapObstructionArrow Y T hT (𝟙 T) n β a Z cover hM
        (a.mixed D.baseAction) sd f E) :
      IsMixedStableMapObstructionArrow Y T hT (𝟙 T) n β a Z cover hM
        (a.mixed D.baseAction) se f E := by
    subst e
    exact ha
  change a.pair.dimension = s + 1 at hsize
  exact changeDimension _ _ (show (0 : ℤ) + a.pair.dimension - 1 = s by rw [hsize]; omega)
    (R.stageBase a) sm (R.diagram.stage a) (R.stage a) (hn.mixed_arrow ht hb a Z cover hass)

end HodgeAtoms
