module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.predicate
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.rank_two_integral_poly
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.borel_stage_restriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.gwVirtualDimension

public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.natural_stage
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.primary_cartesian

import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.graph_virtual_roof
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.rank_ext.api
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.primary_cap.api

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular
open HodgeAtoms.Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj
open MonoidalCategory

namespace HodgeAtoms

local notation "T₂" => TauCeti.SplitTorus.groupScheme ℂ (ULift Bool)
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

local notation "G₂" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 2))
local notation "𝔼[" n "]" => (Units.nonZeroSubMul ℂ (Fin (n + 1) → ℂ) : Type)

/-- At a fixed graph map of the evaluation products, the two primary
cycles are represented by the same dual class and its restriction. -/
theorem rankTwo_graph_cycle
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
      ∀ (l : borelApproximation PUnit.{1} s ⟶ torusBorelApproximation Bool PUnit.{1} s)
        (g : borelApproximation (ComplexPoint V.over) s ⟶
          torusBorelApproximation Bool (ComplexPoint V.over) s),
        (∀ z y, l.hom (TauCeti.BalancedProduct.mk ℂˣ z y) =
          TauCeti.BalancedProduct.mk (Bool → ℂˣ) (F z) y) →
        (∀ z y, g.hom (TauCeti.BalancedProduct.mk ℂˣ z y) =
          TauCeti.BalancedProduct.mk (Bool → ℂˣ) (F z) y) →
    let m := n * TopologicalSpace.dim V.over.left + s
    let m' := n * TopologicalSpace.dim V.over.left + 2*s
    let k := fun _ : Fin n => (0 : ℕ)
    letI := A.hausdorff
    letI := A.charts
    letI := A.compact
    letI := D.hausdorff
    letI := D.charts
    letI := D.compact
    letI := A.integral
    letI := D.integral
    letI := A.projective
    letI := D.projective
    letI : ∀ J : Type, Limits.PreservesColimitsOfShape (Discrete J)
      (tensorLeft (𝟙_ (ModuleCat ℚ))) := fun _ =>
      Limits.preservesColimitsOfShape_of_natIso (leftUnitorNatIso (ModuleCat ℚ)).symm
    (∀ f : A.P ⟶ D.P,
      TopCat.ofHom (Point.continuousMap f) ≫ D.p = A.p ≫ l →
      (∀ l, TopCat.ofHom (Point.continuousMap f) ≫ D.pr l = A.pr l ≫ g) →
      ∀ (_sm : SmoothOfRelativeDimension m A.P.hom) (_sm' : SmoothOfRelativeDimension m' D.P.hom),
    (∀ (c r r' : ℕ) (h : 2 * c + 2 * r = 2 * m) (h' : 2 * c + 2 * r' = 2 * m')
      (hr : (stageCappedCycle A PUnit.unit k).1 = (r : ℤ))
      (hr' : (stageCappedCycle D PUnit.unit k).1 = (r' : ℤ)),
      ∃ u : (TopCat.of (ComplexPoint D.P)).singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (2 * c),
        stageEvaluationCycle A PUnit.unit k r hr =
          ((TopCat.of (ComplexPoint A.P)).singularCap ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv
            (λ_ (ModuleCat.of ℚ ℚ)).hom (2 * c) (2 * r) (2 * m) h
            ((TopCat.singularCohomologyMap (TopCat.ofHom (Point.continuousMap f)) (2 * c)).hom u)).hom
            (rationalFundamentalClass m A.P) ∧
        stageEvaluationCycle D PUnit.unit k r' hr' =
          ((TopCat.of (ComplexPoint D.P)).singularCap ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv
            (λ_ (ModuleCat.of ℚ ℚ)).hom (2 * c) (2 * r') (2 * m') h' u).hom
            (rationalFundamentalClass m' D.P))) := by
  letI := Mod.scalarRestriction (loopTorusCocharacter u t).hom.hom V.over
  intro A hA l g hl hg m m' k
  letI := A.hausdorff
  letI := A.charts
  letI := A.compact
  letI := D.hausdorff
  letI := D.charts
  letI := D.compact
  letI := A.integral
  letI := D.integral
  letI := A.projective
  letI := D.projective
  letI : ∀ J : Type, Limits.PreservesColimitsOfShape (Discrete J)
      (tensorLeft (𝟙_ (ModuleCat ℚ))) := fun _ =>
    Limits.preservesColimitsOfShape_of_natIso (leftUnitorNatIso (ModuleCat ℚ)).symm
  intro F₀ hb hm sm sm' c r r' h h' hr hr'
  obtain ⟨R,e₁,e₂,p,p',σ,W,hW,f,hf,df,f',hf',df',w,hdeg,
    sep,qc,ft,noeth,hR,sp,sp',ov,ov',fp,fp',dp,dp',hσ,base,marks,sq,sq',hx⟩ :=
    rankTwo_graph_virtual_roof V hT ρ n s β hk D hd i j hij e he F hF hact u t hc A hA l g hl hg
  have eq : TopCat.ofHom (Point.continuousMap F₀) = TopCat.ofHom (Point.continuousMap (σ ≫ p')) :=
    rankTwoEvaluation_ext V hT ρ n s β D hd (hb.trans base.symm)
      (fun j => (hm j).trans (marks j).symm)
  rw [eq]
  exact stageEvaluationCycle_primary_cap_of_roof A D PUnit.unit PUnit.unit R m m' e₁ e₂
    p p' σ hσ hW hR f hf df f' hf' df' w sq sq' c r r' h h' hr hr' hdeg hx

end HodgeAtoms
