module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.predicate
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.rank_two_integral_poly
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.borel_stage_restriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.gwVirtualDimension

public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.natural_stage
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.primary_cartesian

import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.graph_marked.api
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.graph_cycle

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular
open HodgeAtoms.Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj

namespace HodgeAtoms

local notation "T₂" => TauCeti.SplitTorus.groupScheme ℂ (ULift Bool)
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

local notation "G₂" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 2))
local notation "𝔼[" n "]" => (Units.nonZeroSubMul ℂ (Fin (n + 1) → ℂ) : Type)

/-- The primary mixed evaluation cycles have a common dual along the power graph. -/
theorem rankTwo_graph_cartesian
    (V : SmoothProjectiveComplexVariety) [ModObj (T₂).X V.over]
    [IsAffineHom (T₂).X.hom] [Smooth (T₂).X.hom] [LocallyOfFinitePresentation (T₂).X.hom]
    [MulAction (Bool → ℂˣ) (ComplexPoint V.over)] [MulAction ℂˣ (ComplexPoint V.over)]
    (hT : IsSplitTorusOver T₂) (ρ : G₂ ⟶ T₂) (n s : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint V.over))
    (hk : 0 ≤ gwVirtualDimension V n β + s)
    (D : FiniteBorelDescendantStage PUnit.{1} n (2*s) (2*(2*s))
      (torusBorelApproximation Bool (ComplexPoint V.over) s) (torusBorelApproximation Bool PUnit.{1} s))
    (hd : IsGeometricRankTwoStage V T₂ hT ρ n s β D)
    (i j : ℕ) (hij : i = 1 ∨ j = 1)
    (e : TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin 2)) ≅
        TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} Bool))
    (he : ∀ (p : (Spec (CommRingCat.of ℂ)).asOver (Spec (CommRingCat.of ℂ)) ⟶
          (TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin 2))).X) (i : Bool),
        TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ)
          (p ≫ e.hom.hom.hom) ⟨i⟩ =
        TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) p
          ⟨finTwoEquiv.symm i⟩)
    (F : 𝔼[s] → TorusVectors Bool s)
    (hF : ∀ z b k, (F z b).val k = (z.val k) ^ (if b then i else j))
    (hact : ∀ (t : ℂˣ) z, F (t • z) = loopCocharacter i j t • F z)
    (u t : ℤ) (hc : (loopTorusCocharacter i j ≫ e.inv) ≫ ρ = loopTorusCocharacter u t) :
    letI := Mod.scalarRestriction (loopTorusCocharacter u t).hom.hom V.over
    ∀ A : FiniteBorelDescendantStage PUnit.{1} n s (2*s)
        (borelApproximation (ComplexPoint V.over) s) (borelApproximation PUnit s),
      IsGeometricStableMapBorelStage V n β s A →
      ∃ (l : borelApproximation PUnit.{1} s ⟶ torusBorelApproximation Bool PUnit.{1} s)
        (g : borelApproximation (ComplexPoint V.over) s ⟶
          torusBorelApproximation Bool (ComplexPoint V.over) s),
        (∀ z y, l.hom (TauCeti.BalancedProduct.mk ℂˣ z y) =
          TauCeti.BalancedProduct.mk (Bool → ℂˣ) (F z) y) ∧
        (∀ z y, g.hom (TauCeti.BalancedProduct.mk ℂˣ z y) =
          TauCeti.BalancedProduct.mk (Bool → ℂˣ) (F z) y) ∧
        IsPrimaryCartesianComparison A D l g := by
  intro A hA
  exact rankTwo_graph_cartesian_of_cycle V hT ρ n s β D hd i j hij e he F hF hact u t hc A hA
    (rankTwo_graph_cycle V hT ρ n s β hk D hd i j hij e he F hF hact u t hc A hA)

end HodgeAtoms
