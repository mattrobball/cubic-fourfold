module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.predicate
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.rank_two_integral_poly
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.borel_stage_restriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.gwVirtualDimension

public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.natural_stage
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.primary_cartesian

import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_pair.evaluation
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.primary_cartesian.charts.api
import all HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.natural_stage
import all HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.rank_two_presentation
import HodgeAtoms.Nodes.«def».chow.good_pair_quotient_smooth
import HodgeAtoms.Nodes.Concepts.is_geometric_stable_map_borel_stage.api
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.stage_orientation
import HodgeAtoms.Nodes.Concepts.borel_stage_unfold.api
import HodgeAtoms.Nodes.Concepts.borel_associated_bundle_chart.api
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.chern_word_ops
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_associated_stage_variety
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_standard_base
import all HodgeAtoms.Nodes.Concepts.stable_map_finite_borel_stage
import all HodgeAtoms.Nodes.change.geometric_borel_evaluation_projections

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
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

local notation "G₂" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 2))
local notation "𝔼[" n "]" => (Units.nonZeroSubMul ℂ (Fin (n + 1) → ℂ) : Type)

/-- Assemble the marked geometric comparison once the two primary evaluation
cycles are known to have a common dual along the graph. -/
theorem rankTwo_graph_cartesian_of_cycle
    (V : SmoothProjectiveComplexVariety) [ModObj (T₂).X V.over]
    [IsAffineHom (T₂).X.hom] [Smooth (T₂).X.hom] [LocallyOfFinitePresentation (T₂).X.hom]
    [MulAction (Bool → ℂˣ) (ComplexPoint V.over)] [MulAction ℂˣ (ComplexPoint V.over)]
    (hT : IsSplitTorusOver T₂) (ρ : G₂ ⟶ T₂) (n s : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint V.over))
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
      (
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
            (rationalFundamentalClass m' D.P)))) →
      ∃ (l : borelApproximation PUnit.{1} s ⟶ torusBorelApproximation Bool PUnit.{1} s)
        (g : borelApproximation (ComplexPoint V.over) s ⟶
          torusBorelApproximation Bool (ComplexPoint V.over) s),
        (∀ z y, l.hom (TauCeti.BalancedProduct.mk ℂˣ z y) =
          TauCeti.BalancedProduct.mk (Bool → ℂˣ) (F z) y) ∧
        (∀ z y, g.hom (TauCeti.BalancedProduct.mk ℂˣ z y) =
          TauCeti.BalancedProduct.mk (Bool → ℂˣ) (F z) y) ∧
        IsPrimaryCartesianComparison A D l g := by
  intro A hA dual
  let := Mod.scalarRestriction (loopTorusCocharacter u t).hom.hom V.over
  let hT₁ : IsSplitTorusOver T₁ := ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
  let X := stableMapEquivariantChowStack V T₁ hT₁ n β (𝟙 T₁)
  let m := X.toStackOver.chowDimension
  let h := X.comparisons (m+1)
  let dim := TopologicalSpace.dim V.over.left
  have := SmoothOfRelativeDimension.of_isIntegral V.over.hom
  have hc1 : m - (m+1) < ((s+1 : ℕ) : ℤ) := by omega
  let a := mkStandardStablePair (k := ℂ) (r := 1) (m+1) m (s+1) hc1
  let := a.pair.action
  let := a.pair.torsorObject.act
  obtain ⟨_, _, _, E1, l1, r1, L1, H1, hn1, hr1, hv1, hd1, dim1, b1, W1, hw1, hs1⟩ :=
    IsGeometricStableMapBorelStage.unfold V n β s A hA
  obtain ⟨ho1, Y1, B1, F1, coord1, lab1, cov1, rep1, yr1, co1, ch1, ha1, hy1,
    int1, no1, proj1, ft1, hP1, br1, ev1, marks1, lines1, inv1, eq1⟩ :=
    IsStableMapAssociatedBorelStage.unfold V T₁ hT₁ (𝟙 T₁) n β a s A _ _ _ _ _ _ _ _ hs1
  let := A.hausdorff
  let := A.compact
  let := A.charts
  let Z1 := stableMapFiniteBorelStage (C := PUnit.{1}) V T₁ hT₁ (𝟙 T₁) n β a s A.orientation
    a.pair.quotient Y1 B1 F1 hP1 (h.mixedDM a) _ b1 (L1.diagram.stage a) (L1.stage a)
    l1 r1 W1 br1 yr1 ev1 marks1 lines1 inv1
  change A = Z1 at eq1
  let X' := stableMapEquivariantChowStack V T₂ hT n β ρ
  let m' := X'.toStackOver.chowDimension
  have hc2 : m' - (m'+1) < ((s+1 : ℕ) : ℤ) := by omega
  let c := mkStandardStablePair (k := ℂ) (r := 2) (m'+1) m' (s+1) hc2
  let := c.pair.action
  let := c.pair.torsorObject.act
  unfold IsGeometricRankTwoStage at hd
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hs2⟩ := hd
  unfold IsRankTwoStagePresentation at hs2
  obtain ⟨Y2,cov2,ha2,lab2,coord2,B2,F2,ht2,cp2,chart2,o2,co2,av,ch2,orient2,
    _,_,_,_,_,_,hb,ho,hP,hp,hpr,_⟩ := hs2
  have ch := ((borelAssociatedBundleChart_iff _ _ _ _ _ _ _ _ _ _).mp ch1).2
  obtain ⟨bi1,hb1,bp1⟩ := standardPairBaseGeometry 1 s (m+1) m hc1
  rw [one_mul] at hb1
  obtain ⟨bi2,hb2,bp2⟩ := standardPairBaseGeometry 2 s (m'+1) m' hc2
  have bn1 := LocallyOfFiniteType.isLocallyNoetherian a.pair.quotient.hom
  have bn2 := LocallyOfFiniteType.isLocallyNoetherian c.pair.quotient.hom
  have bft1 : LocallyOfFiniteType (a.pair.quotient.left ↘ S) :=
    (inferInstance : LocallyOfFiniteType a.pair.quotient.hom)
  have bft2 : LocallyOfFiniteType (c.pair.quotient.left ↘ S) :=
    (inferInstance : LocallyOfFiniteType c.pair.quotient.hom)
  have orient1 := homologyMap_rationalFundamentalClass_eq_stageOrientation (m+1) m s hc1
    lab1 coord1 co1 B1 (fun z => (ch z).1) A.orientation ho1
  let α := (loopTorusCocharacter i j ≫ e.inv).hom.hom
  have hass := ha1
  rw [Grp.id_hom_hom, MonoidalCategory.id_whiskerRight, Category.id_comp] at hass
  let α₁ := γ[(T₁).X,V.over]
  let α₂ := (ρ.hom.hom ▷ V.over) ≫ γ[(T₂).X,V.over]
  have hX : (α ⊗ₘ 𝟙 V.over) ≫ α₂ = α₁ := by
    dsimp only [α₁,α₂]
    rw [MonoidalCategory.tensorHom_id, ← Category.assoc, ← MonoidalCategory.comp_whiskerRight]
    have hh : α ≫ ρ.hom.hom = (loopTorusCocharacter u t).hom.hom :=
      congrArg (fun w : T₁ ⟶ T₂ => w.hom.hom) hc
    rw [hh]
    rfl
  simp only [SeidelVarietyHelpers.torusPt_apply] at av
  obtain ⟨_,j',l,f,b,g,_,_,closed,_,sq,pr,hj,hl,hb',hg⟩ :=
    standardPairGraphEvaluation s i j hij (m+1) m (m'+1) m' hc1 hc2 e he F hF hact n V.over
      α₁ α₂ hX lab1 lab2 coord1 coord2 co1 co2 av B1 B2 Y1 Y2 cov1 cov2 F1 F2 hass ha2 ch ch2
  refine ⟨b,g,hb',hg,?_⟩
  have caps := dual b g hb' hg
  have sm1 := associatedBundle_smooth_dimension ha1 dim
  have sm2 := associatedBundle_smooth_dimension ha2 dim
  let P1 := ∏ᶜ fun _ : Fin n => Y1
  let P2 := ∏ᶜ fun _ : Fin n => Y2
  have rel1 := smoothOfRelativeDimension_pi_over Y1 dim n
  have rel2 := smoothOfRelativeDimension_pi_over Y2 dim n
  have abs1 := smoothOfRelativeDimension_comp (n*dim) s P1.hom a.pair.quotient.hom
  have abs2 := smoothOfRelativeDimension_comp (n*dim) (2*s) P2.hom c.pair.quotient.hom
  let pr₂ (k : Fin n) : TopCat.of (ComplexPoint ((Over.map c.pair.quotient.hom).obj P2)) ⟶
      torusBorelApproximation Bool (ComplexPoint V.over) s :=
    let r := (Over.map c.pair.quotient.hom).map (Pi.π (fun _ : Fin n => Y2) k)
    TopCat.ofHom ⟨fun x => F2 (Point.map r x), F2.continuous.comp (Point.continuous_map r)⟩
  rw [eq1] at caps ⊢
  refine @IsPrimaryCartesianComparison.of_chart_maps _ _ _ _ s (2*s) n Z1 D b g
    a.pair.quotient c.pair.quotient ((Over.map a.pair.quotient.hom).obj P1)
    ((Over.map c.pair.quotient.hom).obj P2) bi1 bn1 bp1 bft1 hb1 bi2 bn2 bp2 bft2 hb2
    j' closed f (Over.homMk P1.hom rfl) (Over.homMk P2.hom rfl) sq (n*dim)
    (n*dim+s) (n*dim+2*s) rel2 abs1 abs2 (Nat.add_comm _ _) (Nat.add_comm _ _)
    B1 B2 hj rfl hP HEq.rfl hp Z1.pr pr₂ HEq.rfl hpr ?_ ht2 cp2 chart2 o2 hb ho orient1 orient2 caps
  intro k
  ext z
  change F2 (Point.map ((Over.map c.pair.quotient.hom).map (Pi.π (fun _ : Fin n => Y2) k))
    (Point.map f z)) = _
  rw [← Point.map_comp_apply, pr, Point.map_comp_apply]
  exact hl _

end HodgeAtoms
