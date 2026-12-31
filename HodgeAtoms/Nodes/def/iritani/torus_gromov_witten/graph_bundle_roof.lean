module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.predicate
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.rank_two_integral_poly
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.borel_stage_restriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.gwVirtualDimension

public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.natural_stage
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.primary_cartesian

public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.primary_cap.api

public import HodgeAtoms.Nodes.Concepts.stable_map_mixed_evaluation_product
public import HodgeAtoms.Nodes.Concepts.mixed_associated_bundle_quotient_chart
public import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle

import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.graph_bundle_charts.api
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_pair.evaluation_roof
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_pair.mixed
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.standard_pair_dimension.api
import HodgeAtoms.Nodes.Concepts.is_natural_stable_map_obstruction_theory.api
import HodgeAtoms.Nodes.Concepts.is_geometric_stable_map_borel_stage.api
import HodgeAtoms.Nodes.Concepts.borel_stage_unfold.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_stack_over_dm_ft
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension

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
/-- The common scheme of evaluation products and the charts of its two factors. -/
theorem rankTwo_graph_bundle_roof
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
    ∀ (goal : Prop), (∀ (e₁ e₂ : ℕ) (c : EdidinGrahamStablePair (K := ℂ) 1 (m+1) m)
      (Y : Over B.left) (Z : Over C.left) (M : Over c.pair.quotient.left)
      (y : a.pair.torsorObject.E ⊗ V.over ⟶ T(B,Y))
      (z : a'.pair.torsorObject.E ⊗ V.over ⟶ T(C,Z))
      (k : c.pair.torsorObject.E ⊗ V.over ⟶ T(c.pair.quotient,M))
      (l₁ : c.pair.torsorObject.E ⟶ a.pair.torsorObject.E)
      (l₂ : c.pair.torsorObject.E ⟶ a'.pair.torsorObject.E)
      (d : c.pair.quotient ⟶ B) (d' : c.pair.quotient ⟶ C)
      (u₁ : T(c.pair.quotient,M) ⟶ T(B,Y)) (u₂ : T(c.pair.quotient,M) ⟶ T(C,Z))
      (p : P(c.pair.quotient,M,n) ⟶ P(B,Y,n)) (p' : P(c.pair.quotient,M,n) ⟶ P(C,Z,n))
      (pa : P(c.pair.quotient,M,n) ⟶ A.P) (pd : P(c.pair.quotient,M,n) ⟶ D.P)
      (σ : A.P ⟶ P(c.pair.quotient,M,n))
      (rep : L.stack.val = Pseudofunctor.ofPresheaf.{1} (yoneda.obj V.over))
      (rep' : L'.stack.val = Pseudofunctor.ofPresheaf.{1} (yoneda.obj V.over))
      (yr : StackOver.Hom (a.mixed (stackActionQuotientForget T₁ L.stack L.action)) (Rep T(B,Y)))
      (zr : StackOver.Hom (a'.mixed (stackActionQuotientForget G₂ L'.stack L'.action)) (Rep T(C,Z)))
      (br : StackOver.Hom (schemeOverStack B) (Rep B)) (br' : StackOver.Hom (schemeOverStack C) (Rep C))
      (hP : IsSeparatedDMFiniteType (Rep P(B,Y,n))) (hP' : IsSeparatedDMFiniteType (Rep P(C,Z,n)))
      (ev : StackOver.Hom (a.mixed q) (Rep P(B,Y,n)))
      (ev' : StackOver.Hom (a'.mixed q') (Rep P(C,Z,n))),
      let W := c.pair.quotient
      let R := P(W,M,n)
      e₁ = 2*(s+1) → e₂ = s+2 →
      c.pair.dimension = 3*(s+1) →
      IsAlgebraicAssociatedBundle a.pair.torsorObject.act.smul
        (((𝟙 T₁ : T₁ ⟶ T₁).hom.hom ▷ V.over) ≫ ModObj.smul (M := (T₁).X) (X := V.over))
        a.pair.torsorObject.π Y y →
      IsAlgebraicAssociatedBundle a'.pair.torsorObject.act.smul
        ((ρ.hom.hom ▷ V.over) ≫ ModObj.smul (M := (T₂).X) (X := V.over))
        a'.pair.torsorObject.π Z z →
      IsAlgebraicAssociatedBundle c.pair.torsorObject.act.smul
        (((𝟙 T₁ : T₁ ⟶ T₁).hom.hom ▷ V.over) ≫ ModObj.smul (M := (T₁).X) (X := V.over))
        c.pair.torsorObject.π M k →
      SmoothOfRelativeDimension e₁ d.left → SmoothOfRelativeDimension e₂ d'.left →
      l₁ ≫ a.pair.torsorObject.π = c.pair.torsorObject.π ≫ d →
      l₂ ≫ a'.pair.torsorObject.π = c.pair.torsorObject.π ≫ d' →
      k ≫ u₁ = l₁ ▷ V.over ≫ y → k ≫ u₂ = l₂ ▷ V.over ≫ z →
      IsPullback u₁.left M.hom Y.hom d.left → IsPullback u₂.left M.hom Z.hom d'.left →
      IsPullback p.left (∏ᶜ fun _ : Fin n => M).hom (∏ᶜ fun _ : Fin n => Y).hom d.left →
      IsPullback p'.left (∏ᶜ fun _ : Fin n => M).hom (∏ᶜ fun _ : Fin n => Z).hom d'.left →
      (∀ idx : Fin n, p.left ≫ (Pi.π (fun _ : Fin n => Y) idx).left = (Pi.π (fun _ : Fin n => M) idx).left ≫ u₁.left) →
      (∀ idx : Fin n, p'.left ≫ (Pi.π (fun _ : Fin n => Z) idx).left = (Pi.π (fun _ : Fin n => M) idx).left ≫ u₂.left) →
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
      HEq (A.ev PUnit.unit) ev → HEq (D.ev PUnit.unit) ev' → HEq pa p → HEq pd p' →
      IsSeparated R.hom → QuasiCompact R.hom → LocallyOfFiniteType (R.left ↘ S) →
      IsLocallyNoetherian R.left → IsSeparatedDMFiniteType (Rep R) →
      SmoothOfRelativeDimension e₁ pa.left → SmoothOfRelativeDimension e₂ pd.left →
      pa.left.IsOver S → pd.left.IsOver S →
      σ ≫ pa = 𝟙 _ →
      TopCat.ofHom (Point.continuousMap (σ ≫ pd)) ≫ D.p = A.p ≫ l →
      (∀ idx : Fin n, TopCat.ofHom (Point.continuousMap (σ ≫ pd)) ≫ D.pr idx = A.pr idx ≫ g) →
      goal) → goal := by
  intro act₁ A hA l g hl hg h₁ X X' q q' m m' a a' B C L L' goal close
  refine rankTwo_graph_charts V hT ρ n s β hk D hd i j hij e he F hF hact u t hc A hA l g hl hg goal ?_
  intro Y Z y z I J φ f p₁ p₂ pr₁ pr₂ rep rep' yr zr br br' hP hP' ev ev'
  intro hy hz hi hj hφ hf pr intY projY intZ projZ cy cz my mz ey ez ap dp am dm ae de
  intro hb hb' ht ht' base marks
  obtain ⟨_,_,_,_,_,_,_,_,hn,hr,_,ha,_,_,_,_,_⟩ :=
    IsGeometricStableMapBorelStage.unfold V n β s A hA
  have hc1 : m - (m+1) < ((s+1 : ℕ) : ℤ) := by omega
  have hc2 : m' - (m'+1) < ((s+1 : ℕ) : ℤ) := by omega
  obtain ⟨c,isoUV,d,d',σW,dc,sd,sd',tq,tr,hs,al,am',el⟩ :=
    exists_mixedRankRoof s (m+1) m (m'+1) m' hc1 hc2 (loopTorusCocharacter i j ≫ e.inv) I J hi hj
  obtain ⟨M,k,hm⟩ := IsNaturalStableMapObstructionTheory.exists_associated_bundle hn hr ha c
  let W := c.pair.quotient
  let R := P(W,M,n)
  let U := a.pair.torsorObject.E
  let U' := a'.pair.torsorObject.E
  let := a.pair.torsorObject.act
  let := a'.pair.torsorObject.act
  let := c.pair.torsorObject.act
  have : IsFppfGTorsor (G := (T₁).X) a.pair.torsorObject.π := a.pair.torsorObject.isTorsor
  have : IsFppfGTorsor (G := (G₂).X) a'.pair.torsorObject.π := a'.pair.torsorObject.isTorsor
  have : IsFppfGTorsor (G := (T₁).X) c.pair.torsorObject.π := c.pair.torsorObject.isTorsor
  have := c.pair.separated
  have := c.pair.quasiCompact
  have := a.pair.separated
  let α := (loopTorusCocharacter i j ≫ e.inv).hom.hom
  have hass := hy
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
  have hm0 := hm
  rw [Grp.id_hom_hom, MonoidalCategory.id_whiskerRight, Category.id_comp] at hm0
  obtain ⟨u₁,u₂,p,p',τ,ku,kv,pu,pv,pg,pg',sg,sg',sep,qc,ft,tg,tg',gu,gv⟩ :=
    mixedRankEvaluationRoof n a'.pair.dimension (a.pair.dimension+1) sd sd' isoUV al am' el
      hX tq tr hs hass hz hm0 hφ f hf pr
  have noeth := LocallyOfFiniteType.isLocallyNoetherian R.hom
  have dmR : IsSeparatedDMFiniteType (Rep R) := schemeStackOver_dm_ft R
  have da : a.pair.dimension = 1 * max (s+1) 1 := mkStandardStablePair_dimension _ _ _ _
  have db : a'.pair.dimension = 2 * max (s+1) 1 := mkStandardStablePair_dimension _ _ _ _
  have de₁ : a'.pair.dimension = 2*(s+1) := by rw [db]; omega
  have de₂ : a.pair.dimension+1 = s+2 := by rw [da]; omega
  have dim : c.pair.dimension = 3*(s+1) := by
    change c.pair.dimension = a.pair.dimension + a'.pair.dimension at dc
    omega
  have transport : ∀ (P₁ P₂ : Over S)
      (b₁ : TopCat.of (ComplexPoint P₁) ⟶ borelApproximation PUnit.{1} s)
      (b₂ : TopCat.of (ComplexPoint P₂) ⟶ torusBorelApproximation Bool PUnit.{1} s)
      (r₁ : Fin n → (TopCat.of (ComplexPoint P₁) ⟶ borelApproximation (ComplexPoint V.over) s))
      (r₂ : Fin n → (TopCat.of (ComplexPoint P₂) ⟶ torusBorelApproximation Bool (ComplexPoint V.over) s)),
      P₁ = P(B,Y,n) → P₂ = P(C,Z,n) → HEq b₁ p₁ → HEq b₂ p₂ → HEq r₁ pr₁ → HEq r₂ pr₂ →
      ∃ (pa : R ⟶ P₁) (pd : R ⟶ P₂) (σ : P₁ ⟶ R), HEq pa p ∧ HEq pd p' ∧
        SmoothOfRelativeDimension a'.pair.dimension pa.left ∧
        SmoothOfRelativeDimension (a.pair.dimension+1) pd.left ∧ σ ≫ pa = 𝟙 _ ∧
        TopCat.ofHom (Point.continuousMap (σ ≫ pd)) ≫ b₂ = b₁ ≫ l ∧
        ∀ idx : Fin n, TopCat.ofHom (Point.continuousMap (σ ≫ pd)) ≫ r₂ idx = r₁ idx ≫ g := by
    intro P₁ P₂ b₁ b₂ r₁ r₂ e₁ e₂ eb₁ eb₂ er₁ er₂
    subst P₁ P₂
    cases eb₁
    cases eb₂
    cases er₁
    cases er₂
    refine ⟨p,p',τ,HEq.rfl,HEq.rfl,sg,sg',tg,?_,?_⟩
    · rw [tg']
      exact base
    · rw [tg']
      exact marks
  obtain ⟨pa,pd,σ,epa,epd,spa,spd,sec,hbase,hmarks⟩ :=
    transport A.P D.P A.p D.p A.pr D.pr ap dp hb hb' ht ht'
  refine close _ _ c Y Z M y z k (isoUV.hom ≫ fst U U') (isoUV.hom ≫ snd U U') d d' u₁ u₂
    p p' pa pd σ rep rep' yr zr br br' hP hP' ev ev' de₁ de₂ dim hy hz hm sd sd'
    ((Category.assoc _ _ _).trans al) ((Category.assoc _ _ _).trans am') ku kv
    (pu.map (Over.forget S)) (pv.map (Over.forget S)) (pg.map (Over.forget S)) (pg'.map (Over.forget S))
    ?_ ?_ intY projY intZ projZ cy cz my mz ey ez ap dp am dm ae de epa epd sep qc ft noeth
    dmR spa spd ⟨pa.w⟩ ⟨pd.w⟩ sec hbase hmarks
  · exact fun idx => congrArg (fun r => r.left) (gu idx)
  · exact fun idx => congrArg (fun r => r.left) (gv idx)

end HodgeAtoms
