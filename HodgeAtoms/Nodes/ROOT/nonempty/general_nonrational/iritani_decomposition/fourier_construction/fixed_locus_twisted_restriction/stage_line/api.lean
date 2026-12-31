module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_geometric_stable_map_borel_stage
public import HodgeAtoms.Nodes.Concepts.is_stable_map_associated_borel_stage
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class
import HodgeAtoms.Nodes.Concepts.borel_stage_unfold.api
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.stage_marked_lines
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_zero_section_gysin_commutes.commutation_heq_lemmas
import all HodgeAtoms.Nodes.Concepts.stable_map_finite_borel_stage

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj MonoidalCategory Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S0" => Spec (CommRingCat.of ℂ)

local notation "T1" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- Read off the quotient cotangent lines at all marks of a geometric presentation. -/
theorem bigJFixed_stage_line
    (X : SmoothProjectiveComplexVariety) (T : Grp (Over S0)) (hT : IsSplitTorusOver T)
    [ModObj T.X X.over] [IsAffineHom T.X.hom] [AlgebraicGeometry.Flat T.X.hom] [LocallyOfFinitePresentation T.X.hom]
    [MulAction ℂˣ (ComplexPoint X.over)] (ρ : T1 ⟶ T)
    (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint X.over))
    {v d : ℤ} (a : EdidinGrahamStablePair (K := ℂ) 1 v d) (s : ℕ)
    (stage : FiniteBorelDescendantStage PUnit n s (2 * s)
      (borelApproximation (ComplexPoint X.over) s) (borelApproximation PUnit s)) :
    let M := stableMapEquivariantChowStack X T hT n β ρ
    let q := stackActionQuotientForget T1 M.stack M.action
    ∀ (hM : IsSeparatedDMFiniteType (a.mixed q)) (base : StackOver S0)
      (smooth : SmoothAlgebraicStackOfDimension base (s : ℤ)) (f : StackOver.Hom (a.mixed q) base)
      (E : RelativePerfectObstructionTheory f.left hM.1 smooth.1) (r₁ r₀ : ℕ)
      (H : BehrendFantechiConeWitness hM smooth f E r₁ r₀),
      IsStableMapAssociatedBorelStage X T hT ρ n β a s stage hM base smooth f E r₁ r₀ H →
      stage.M PUnit.unit = a.mixed q ∧
      stage.v PUnit.unit = (r₀ : ℤ) - r₁ ∧
      ∀ i : Fin n, ∃ L : StackFiniteLocallyFreeModule (stackActionQuotient T1 M.stack M.action).X,
        IsStableMapQuotientMarkedLine X T hT n β ρ i L ∧
        let N := stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback (a.toQuotient q).left L)
        ∃ _ : TauCeti.SheafOfModules.IsInvertible
          (R := structureSheaf (a.mixed q).X.toSchPseudofunctor) N,
          HEq (stage.psi PUnit.unit i) (firstChernChowOperation (a.mixed q) hM N) := by
  intro M q hM base smooth f E r₁ r₀ H h
  obtain ⟨_, Y, eB, eY, coordinates, labels, cover, rep, yr, _, _, _, _, hInt, hNoeth,
    hProj, hFT, hP, br, ev, marks, lines, inv, he⟩ :=
    IsStableMapAssociatedBorelStage.unfold X T hT ρ n β a s stage hM base smooth f E r₁ r₀ H h
  rw [he]
  refine ⟨rfl, rfl, fun i => ⟨(lines i).val, (lines i).property, inv i, ?_⟩⟩
  rfl

end HodgeAtoms
