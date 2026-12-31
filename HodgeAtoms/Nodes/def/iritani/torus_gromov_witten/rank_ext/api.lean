module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.predicate
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.rank_two_integral_poly
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.borel_stage_restriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.gwVirtualDimension

public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.natural_stage
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.primary_cartesian
import all HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.natural_stage
import all HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.rank_two_presentation
public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Stack TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T₂" => TauCeti.SplitTorus.groupScheme ℂ (ULift Bool)
local notation "G₂" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 2))

/-- The base and marked projections of a geometric rank-two stage determine
maps into its evaluation product, even when there are no markings. -/
theorem rankTwoEvaluation_ext
    (V : SmoothProjectiveComplexVariety) [ModObj (T₂).X V.over]
    [IsAffineHom (T₂).X.hom] [Smooth (T₂).X.hom] [LocallyOfFinitePresentation (T₂).X.hom]
    [MulAction (Bool → ℂˣ) (ComplexPoint V.over)]
    (hT : IsSplitTorusOver T₂) (ρ : G₂ ⟶ T₂) (n s : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint V.over))
    (D : FiniteBorelDescendantStage PUnit.{1} n (2*s) (2*(2*s))
      (torusBorelApproximation Bool (ComplexPoint V.over) s) (torusBorelApproximation Bool PUnit.{1} s))
    (hd : IsGeometricRankTwoStage V T₂ hT ρ n s β D)
    {Z : TopCat} {f g : Z ⟶ TopCat.of (ComplexPoint D.P)}
    (hb : f ≫ D.p = g ≫ D.p) (hm : ∀ k, f ≫ D.pr k = g ≫ D.pr k) : f = g := by
  let X' := stableMapEquivariantChowStack V T₂ hT n β ρ
  let m' := X'.toStackOver.chowDimension
  have hc2 : m' - (m'+1) < ((s+1 : ℕ) : ℤ) := by omega
  let c := mkStandardStablePair (k := ℂ) (r := 2) (m'+1) m' (s+1) hc2
  let B := c.pair.quotient
  unfold IsGeometricRankTwoStage at hd
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hs2⟩ := hd
  unfold IsRankTwoStagePresentation at hs2
  obtain ⟨Y,_,_,_,_,eB,eY,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hP,hp,hpr,_⟩ := hs2
  let P := ∏ᶜ fun _ : Fin n => Y
  let Q := (Over.map B.hom).obj P
  let p₀ : Q ⟶ B := Over.homMk P.hom rfl
  have inj (R : Over S) (p : TopCat.of (ComplexPoint R) ⟶ torusBorelApproximation Bool PUnit.{1} s)
      (pr : Fin n → (TopCat.of (ComplexPoint R) ⟶ torusBorelApproximation Bool (ComplexPoint V.over) s))
      (eq : R = Q)

      (ep' : HEq p (TopCat.ofHom (⟨fun z => eB (Point.map p₀ z),
        eB.continuous.comp (Point.continuous_map p₀)⟩ : ContinuousMap (ComplexPoint Q) _)))
      (er' : HEq pr (fun k : Fin n =>
        let l := (Over.map B.hom).map (Pi.π (fun _ : Fin n => Y) k)
        TopCat.ofHom (⟨fun z => eY (Point.map l z),
          eY.continuous.comp (Point.continuous_map l)⟩ : ContinuousMap (ComplexPoint Q) _))) :
      ∀ x y : ComplexPoint R, p.hom x = p.hom y →
        (∀ i, (pr i).hom x = (pr i).hom y) → x = y := by
    subst R
    rw [eq_of_heq ep', eq_of_heq er']
    intro x y hx hy
    have hbase : Point.map p₀ x = Point.map p₀ y := eB.injective hx
    have hbaseleft := congrArg Over.Hom.left hbase
    have hleft : x.left ≫ P.hom = y.left ≫ P.hom := hbaseleft
    let A : Over B.left := Over.mk (x.left ≫ P.hom)
    let a : A ⟶ P := Over.homMk x.left rfl
    let b : A ⟶ P := Over.homMk y.left hleft.symm
    have he : a = b := by
      apply Pi.hom_ext
      intro i
      let l := (Over.map B.hom).map (Pi.π (fun _ : Fin n => Y) i)
      have heq : Point.map l x = Point.map l y := eY.injective (hy i)
      have hz := congrArg Over.Hom.left heq
      exact Over.OverMorphism.ext hz
    have hz := congrArg Over.Hom.left he
    exact Over.OverMorphism.ext hz
  apply ConcreteCategory.hom_ext
  intro z
  exact inj D.P D.p D.pr hP hp hpr (f.hom z) (g.hom z)
    (congrArg (fun t => t.hom z) hb) (fun i => congrArg (fun t => t.hom z) (hm i))

end HodgeAtoms
