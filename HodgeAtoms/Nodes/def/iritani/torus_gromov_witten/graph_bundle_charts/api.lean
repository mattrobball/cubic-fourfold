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

public import HodgeAtoms.Nodes.Concepts.stable_map_mixed_evaluation_product
public import HodgeAtoms.Nodes.Concepts.mixed_associated_bundle_quotient_chart
public import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle

import all HodgeAtoms.Nodes.Concepts.stable_map_mixed_evaluation_product
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.stage_eval_comparison
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular
open HodgeAtoms.Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj
open MonoidalCategory CartesianMonoidalCategory

namespace HodgeAtoms

local notation "T₂" => TauCeti.SplitTorus.groupScheme ℂ (ULift Bool)
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

local notation "G₂" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 2))
local notation "𝔼[" n "]" => (Units.nonZeroSubMul ℂ (Fin (n + 1) → ℂ) : Type)

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Rep" P:max => (StackOver.mk (schemeStack (Over.left P))
  (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (Over.hom P))) : StackOver S)


open CategoryTheory.Limits TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "P(" B "," Y "," n ")" => CategoryTheory.Functor.obj (Over.map (Over.hom B)) (∏ᶜ fun _ : Fin n => Y)
local notation "T(" B "," Y ")" => CategoryTheory.Functor.obj (Over.map (Over.hom B)) Y
/-- Marked presentations of both products with the algebraic graph inducing
the prescribed maps on the base and on the marked factors. -/
theorem rankTwo_graph_charts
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
    let act₁ := Mod.scalarRestriction (loopTorusCocharacter u t).hom.hom V.over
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
    let h₁ : IsSplitTorusOver T₁ := ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
    let X := stableMapEquivariantChowStack V T₁ h₁ n β (𝟙 T₁)
    let X' := stableMapEquivariantChowStack V T₂ hT n β ρ
    let q := stackActionQuotientForget T₁ X.stack X.action
    let q' := stackActionQuotientForget G₂ X'.stack X'.action
    let m := X.toStackOver.chowDimension
    let m' := X'.toStackOver.chowDimension
    let a := mkStandardStablePair (k := ℂ) (r := 1) (m+1) m (s+1) (by omega)
    let a' := mkStandardStablePair (k := ℂ) (r := 2) (m'+1) m' (s+1) (by omega)
    let B := a.pair.quotient
    let C := a'.pair.quotient
    let L := schemeActionEquivariantChowStack T₁ V.over (𝟙 T₁)
    let L' := schemeActionEquivariantChowStack T₂ V.over ρ
    ∀ (goal : Prop), (∀ (Y : Over B.left) (Z : Over C.left)
      (y : a.pair.torsorObject.E ⊗ V.over ⟶ T(B,Y))
      (z : a'.pair.torsorObject.E ⊗ V.over ⟶ T(C,Z))
      (I : a.pair.torsorObject.E ⟶ a'.pair.torsorObject.E) (J : B ⟶ C)
      (φ : T(B,Y) ⟶ T(C,Z)) (f : P(B,Y,n) ⟶ P(C,Z,n))
      (p₁ : TopCat.of (ComplexPoint P(B,Y,n)) ⟶ borelApproximation PUnit.{1} s)
      (p₂ : TopCat.of (ComplexPoint P(C,Z,n)) ⟶ torusBorelApproximation Bool PUnit.{1} s)
      (pr₁ : Fin n → (TopCat.of (ComplexPoint P(B,Y,n)) ⟶ borelApproximation (ComplexPoint V.over) s))
      (pr₂ : Fin n → (TopCat.of (ComplexPoint P(C,Z,n)) ⟶ torusBorelApproximation Bool (ComplexPoint V.over) s))
      (rep : L.stack.val = Pseudofunctor.ofPresheaf.{1} (yoneda.obj V.over))
      (rep' : L'.stack.val = Pseudofunctor.ofPresheaf.{1} (yoneda.obj V.over))
      (yr : StackOver.Hom (a.mixed (stackActionQuotientForget T₁ L.stack L.action)) (Rep T(B,Y)))
      (zr : StackOver.Hom (a'.mixed (stackActionQuotientForget G₂ L'.stack L'.action)) (Rep T(C,Z)))
      (br : StackOver.Hom (schemeOverStack B) (Rep B)) (br' : StackOver.Hom (schemeOverStack C) (Rep C))
      (hP : IsSeparatedDMFiniteType (Rep P(B,Y,n))) (hP' : IsSeparatedDMFiniteType (Rep P(C,Z,n)))
      (ev : StackOver.Hom (a.mixed q) (Rep P(B,Y,n)))
      (ev' : StackOver.Hom (a'.mixed q') (Rep P(C,Z,n))),
      IsAlgebraicAssociatedBundle a.pair.torsorObject.act.smul
        (((𝟙 T₁ : T₁ ⟶ T₁).hom.hom ▷ V.over) ≫ ModObj.smul (M := (T₁).X) (X := V.over))
        a.pair.torsorObject.π Y y →
      IsAlgebraicAssociatedBundle a'.pair.torsorObject.act.smul
        ((ρ.hom.hom ▷ V.over) ≫ ModObj.smul (M := (T₂).X) (X := V.over))
        a'.pair.torsorObject.π Z z →
      (((loopTorusCocharacter i j ≫ e.inv).hom.hom ⊗ₘ I) ≫ a'.pair.torsorObject.act.smul =
        a.pair.torsorObject.act.smul ≫ I) →
      I ≫ a'.pair.torsorObject.π = a.pair.torsorObject.π ≫ J →
      y ≫ φ = I ▷ V.over ≫ z →
      (f ≫ (Over.homMk (∏ᶜ fun _ : Fin n => Z).hom rfl : P(C,Z,n) ⟶ C) =
        (Over.homMk (∏ᶜ fun _ : Fin n => Y).hom rfl : P(B,Y,n) ⟶ B) ≫ J) →
      (∀ k : Fin n, f ≫ (Over.map C.hom).map (Pi.π (fun _ : Fin n => Z) k) =
        (Over.map B.hom).map (Pi.π (fun _ : Fin n => Y) k) ≫ φ) →
      AlgebraicGeometry.IsIntegral P(B,Y,n).left → IsProjective P(B,Y,n).hom →
      AlgebraicGeometry.IsIntegral P(C,Z,n).left → IsProjective P(C,Z,n).hom →
      MixedAssociatedBundleQuotientChart a L.stack L.action V.over T(B,Y) rep y yr →
      MixedAssociatedBundleQuotientChart a' L'.stack L'.action V.over T(C,Z) rep' z zr →
      IsStableMapMixedEvaluationProduct V T₁ h₁ (𝟙 T₁) n β a B Y ((X.comparisons (m+1)).mixedDM a)
        hP br yr ev →
      IsStableMapMixedEvaluationProduct V T₂ hT ρ n β a' C Z ((X'.comparisons (m'+1)).mixedDM a')
        hP' br' zr ev' →
      ev.left.vcomp (schemeStackMap (∏ᶜ fun _ : Fin n => Y).hom) = (StackOver.twoFibreProductSnd q a.classifying).left →
      ev'.left.vcomp (schemeStackMap (∏ᶜ fun _ : Fin n => Z).hom) = (StackOver.twoFibreProductSnd q' a'.classifying).left →
      A.P = P(B,Y,n) → D.P = P(C,Z,n) → A.M PUnit.unit = a.mixed q → D.M PUnit.unit = a'.mixed q' →
      HEq (A.ev PUnit.unit) ev → HEq (D.ev PUnit.unit) ev' → HEq A.p p₁ → HEq D.p p₂ →
      HEq A.pr pr₁ → HEq D.pr pr₂ →
      TopCat.ofHom (Point.continuousMap f) ≫ p₂ = p₁ ≫ l →
      (∀ idx : Fin n, TopCat.ofHom (Point.continuousMap f) ≫ pr₂ idx = pr₁ idx ≫ g) →
      goal) → goal := by
  intro act₁ A hA l g hl hg h₁ X X' q q' m m' a a' B C L L' goal close
  let h := X.comparisons (m+1)
  let dim := TopologicalSpace.dim V.over.left
  have := SmoothOfRelativeDimension.of_isIntegral V.over.hom
  have hc1 : m - (m+1) < ((s+1 : ℕ) : ℤ) := by omega
  let := a.pair.action
  let := a.pair.torsorObject.act
  obtain ⟨_, _, _, E1, l1, r1, L1, H1, hn1, hr1, hv1, hd1, dim1, b1, W1, hw1, hs1⟩ :=
    IsGeometricStableMapBorelStage.unfold V n β s A hA
  obtain ⟨ho1, Y1, B1, F1, coord1, lab1, cov1, rep1, yr1, co1, ch1, ha1, hy1,
    int1, no1, proj1, ft1, hP1, br1, ev1, marks1, lines1, inv1, eq1⟩ :=
    IsStableMapAssociatedBorelStage.unfold V T₁ h₁ (𝟙 T₁) n β a s A _ _ _ _ _ _ _ _ hs1
  let := A.hausdorff
  let := A.compact
  let := A.charts
  let Z1 := stableMapFiniteBorelStage (C := PUnit.{1}) V T₁ h₁ (𝟙 T₁) n β a s A.orientation
    a.pair.quotient Y1 B1 F1 hP1 (h.mixedDM a) _ b1 (L1.diagram.stage a) (L1.stage a)
    l1 r1 W1 br1 yr1 ev1 marks1 lines1 inv1
  change A = Z1 at eq1
  have hc2 : m' - (m'+1) < ((s+1 : ℕ) : ℤ) := by omega
  let c := a'
  let := c.pair.action
  let := c.pair.torsorObject.act
  unfold IsGeometricRankTwoStage at hd
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hs2⟩ := hd
  unfold IsRankTwoStagePresentation at hs2
  obtain ⟨Y2,cov2,ha2,lab2,coord2,B2,F2,ht2,cp2,chart2,o2,co2,av,ch2,orient2,
    rep2,yr2,hP2,ev2,hy2,marks2,hb,ho,hP,hp,hpr,fields⟩ := hs2
  have ch := ((borelAssociatedBundleChart_iff _ _ _ _ _ _ _ _ _ _).mp ch1).2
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
  obtain ⟨I,J,φ,f,b,g',hi,hj,closed,hφ,sq,pr,hb0,hg0,hb',hg'⟩ :=
    standardPairGraphEvaluation s i j hij (m+1) m (m'+1) m' hc1 hc2 e he F hF hact n V.over
      α₁ α₂ hX lab1 lab2 coord1 coord2 co1 co2 av B1 B2 Y1 Y2 cov1 cov2 F1 F2 hass ha2 ch ch2

  have el : l = b := by
    ext x
    exact Quotient.inductionOn x fun ⟨z,y⟩ => (hl z y).trans (hb' z y).symm
  have eg : g = g' := by
    ext x
    exact Quotient.inductionOn x fun ⟨z,y⟩ => (hg z y).trans (hg' z y).symm
  let P2 := ∏ᶜ fun _ : Fin n => Y2
  let p₀ : P(C,Y2,n) ⟶ C := Over.homMk P2.hom rfl
  let p₂ : TopCat.of (ComplexPoint P(C,Y2,n)) ⟶ torusBorelApproximation Bool PUnit.{1} s :=
    TopCat.ofHom ⟨fun x => B2 (Point.map p₀ x), B2.continuous.comp (Point.continuous_map p₀)⟩
  let pr₂ (k : Fin n) : TopCat.of (ComplexPoint ((Over.map c.pair.quotient.hom).obj P2)) ⟶
      torusBorelApproximation Bool (ComplexPoint V.over) s :=
    let r := (Over.map c.pair.quotient.hom).map (Pi.π (fun _ : Fin n => Y2) k)
    TopCat.ofHom ⟨fun x => F2 (Point.map r x), F2.continuous.comp (Point.continuous_map r)⟩

  let br₂ : StackOver.Hom (schemeOverStack C) (schemeOverStack C) :=
    StackOver.Hom.mk' (Pseudofunctor.StrongTrans.id (schemeStack C.left).toSchPseudofunctor)
      (fun _ _ => rfl)
  have aux : ∀ D₁, A = D₁ → A.P = D₁.P ∧ A.M PUnit.unit = D₁.M PUnit.unit ∧
      HEq (A.ev PUnit.unit) (D₁.ev PUnit.unit) ∧ HEq A.p D₁.p ∧ HEq A.pr D₁.pr := by
    intro D₁ E
    cases E
    exact ⟨rfl,rfl,HEq.rfl,HEq.rfl,HEq.rfl⟩
  obtain ⟨ep,em,ee,eb,er⟩ := aux Z1 eq1
  obtain ⟨_,em',_,_,_,ee',_⟩ := fields PUnit.unit
  refine close Y1 Y2 cov1 cov2 I J φ f Z1.p p₂ Z1.pr pr₂ rep1 rep2 yr1 yr2 br1 br₂
    hP1 hP2 ev1 ev2 ha1 ha2 hi hj hφ sq.w pr int1 proj1 ?_ ?_ hy1 hy2 marks1 marks2
    ?_ ?_ ep hP em em' ee ee' eb hp er hpr ?_ ?_
  · rw [← hP]
    exact D.integral
  · rw [← hP]
    exact D.projective
  · refine marks1.2.2.2.2.1.trans ?_
    apply strongTrans_eq_of_pt (P := yoneda.obj B.left)
    intro W x
    exact mixedAssociatedBundleQuotientChart_br_eq_id V T₁ (𝟙 T₁) a Y1 cov1 rep1 br1 yr1
      ha1 hy1 marks1.1 marks1.2.1 marks1.2.2.1 W _
  · refine marks2.2.2.2.2.1.trans ?_
    apply strongTrans_eq_of_pt (P := yoneda.obj C.left)
    intros
    rfl
  · rw [el]
    ext x
    change B2 (Point.map p₀ (Point.map f x)) = _
    rw [← Point.map_comp_apply]
    dsimp only [p₀,P2]
    rw [sq.w, Point.map_comp_apply]
    exact hb0 _
  · rw [eg]
    intro k
    ext x
    change F2 (Point.map ((Over.map C.hom).map (Pi.π (fun _ : Fin n => Y2) k))
      (Point.map f x)) = _
    rw [← Point.map_comp_apply, pr, Point.map_comp_apply]
    exact hg0 _

end HodgeAtoms
