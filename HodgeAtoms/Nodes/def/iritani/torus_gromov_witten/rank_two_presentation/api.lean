module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.rank_two_presentation
import all HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.rank_two_presentation
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.rank_two_stage

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open _root_.AlgebraicGeometry HodgeAtoms.Stack
open AlgebraicTopology.Singular CartesianMonoidalCategory
open scoped MonObj MonoidalCategory Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "G" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 2))

/-- Realize a mixed cone at the standard pair with the marked rank-two charts. -/
theorem exists_rankTwoStagePresentation
    (X : SmoothProjectiveComplexVariety) (T : Grp (Over S)) (hT : IsSplitTorusOver T)
    [ModObj T.X X.over] [IsAffineHom T.X.hom] [Flat T.X.hom] [LocallyOfFinitePresentation T.X.hom]
    (ρ : G ⟶ T) (n s : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint X.over))
    (v d : ℤ) (hc : d - v < ((s + 1 : ℕ) : ℤ))
    [MulAction (Bool → ℂˣ) (ComplexPoint X.over)]
    [ContinuousSMul (Bool → ℂˣ) (ComplexPoint X.over)]
    (hAct : letI := CategoryTheory.Mod.scalarRestriction ρ.hom.hom X.over
      ∀ (g : 𝟙_ (Over S) ⟶ (G).X) (x : ComplexPoint X.over),
        (fun i : Bool => SeidelVarietyHelpers.torusPt (ULift.{0} (Fin 2)) g
          ⟨finTwoEquiv.symm i⟩) • x = lift g x ≫ γ[(G).X, X.over]) :
    let a := mkStandardStablePair (k := ℂ) (r := 2) v d (s + 1) hc
    let B := a.pair.quotient
    let M := stableMapEquivariantChowStack X T hT n β ρ
    let q := stackActionQuotientForget G M.stack M.action
    letI := a.pair.torsorObject.act
    ∀ (Y : Over B.left) (cover : a.pair.torsorObject.E ⊗ X.over ⟶ (Over.map B.hom).obj Y),
      IsAlgebraicAssociatedBundle (ModObj.smul (M := (G).X) (X := a.pair.torsorObject.E))
        ((ρ.hom.hom ▷ X.over) ≫ ModObj.smul (M := T.X) (X := X.over))
        a.pair.torsorObject.π Y cover →
    ∀ (hM : IsSeparatedDMFiniteType (a.mixed q)) (base : StackOver S)
      (smooth : SmoothAlgebraicStackOfDimension base ((2 * s : ℕ) : ℤ))
      (f : StackOver.Hom (a.mixed q) base)
      (E : RelativePerfectObstructionTheory f.left hM.1 smooth.1) (r₁ r₀ : ℕ)
      (H : BehrendFantechiConeWitness hM smooth f E r₁ r₀),
    ∃ D : FiniteBorelDescendantStage PUnit.{1} n (2*s) (2*(2*s))
      (torusBorelApproximation Bool (ComplexPoint X.over) s)
      (torusBorelApproximation Bool PUnit.{1} s),
      D.v PUnit.unit = (r₀ : ℤ) - r₁ ∧
      IsRankTwoStagePresentation X T hT ρ n s β v d hc D hM base smooth f E r₁ r₀ H := by
  intro a B M q Y cover hy hM base smooth f E r₁ r₀ H
  let := a.pair.torsorObject.act
  let := CategoryTheory.Mod.scalarRestriction ρ.hom.hom X.over
  obtain ⟨labels, u, eB, eY, ht, hcpt, b, o, hcoord, heq, hchart, hfund⟩ :=
    standardPairRankTwoCharts s v d hc X hAct Y cover hy
  let N := torusBorelApproximation Bool PUnit.{1} s
  let Z := torusBorelApproximation Bool (ComplexPoint X.over) s
  let P := (Over.map B.hom).obj (∏ᶜ fun _ : Fin n => Y)
  let p₀ : P ⟶ B := Over.homMk (∏ᶜ fun _ : Fin n => Y).hom rfl
  let p : TopCat.of (ComplexPoint P) ⟶ N :=
    TopCat.ofHom ⟨fun x => eB (Point.map p₀ x), eB.continuous.comp (Point.continuous_map p₀)⟩
  let pr (i : Fin n) : TopCat.of (ComplexPoint P) ⟶ Z :=
    let l := (Over.map B.hom).map (Pi.π (fun _ : Fin n => Y) i)
    TopCat.ofHom ⟨fun x => eY (Point.map l x), eY.continuous.comp (Point.continuous_map l)⟩
  have build := @exists_rankTwo_geometricStage X T hT _ _ _ _ ρ n s β v d hc Z N ht hcpt
  rw [show 4 * s = 2 * (2 * s) by omega] at build
  obtain ⟨rep, yr, hP, ev, D, hmixed, hmarks, hb, ho, hprod, hp, hpr, hcone⟩ :=
    @build b o Y cover hy p pr hM base smooth f E r₁ r₀ H
  refine ⟨D, (hcone PUnit.unit).1, ?_⟩
  unfold IsRankTwoStagePresentation
  exact ⟨Y, cover, hy, labels, u, eB, eY, ht, hcpt, b, o, hcoord, heq, hchart, hfund,
    rep, yr, hP, ev, hmixed, hmarks, hb, ho, hprod, hp, hpr, hcone⟩

end HodgeAtoms
