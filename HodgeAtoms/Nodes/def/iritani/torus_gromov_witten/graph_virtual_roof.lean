module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.predicate
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.rank_two_integral_poly
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.borel_stage_restriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.gwVirtualDimension

public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.natural_stage
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.primary_cartesian

public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.primary_cap.api

import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.graph_bundle_roof
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_pair.evaluation_glue
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_pair.evaluation_leg
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.rank_stage_class.api
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.standard_pair_dimension.api
import HodgeAtoms.Nodes.Concepts.is_natural_stable_map_obstruction_theory.api
import HodgeAtoms.Nodes.Concepts.is_geometric_stable_map_borel_stage.api
import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle.api
import HodgeAtoms.Nodes.Concepts.borel_stage_unfold.api
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_zero_section_gysin_commutes.commutation_heq_lemmas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.borel_comparison.associated_cycle.api
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension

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

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Rep" P:max => (StackOver.mk (schemeStack (Over.left P))
  (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (Over.hom P))) : StackOver S)


open CategoryTheory.Limits TauCeti.AlgebraicGeometry CartesianMonoidalCategory
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms smallEtaleHasDerivedCategory
attribute [local irreducible] stackActionQuotientSlicePresentation
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Transport a Cartesian evaluation and a pulled class to an identified stage. -/
theorem Stack.mixedRoofStage_transport
    {U X X' : StackOver S} {R P Q : Over S}
    (hU : IsSeparatedDMFiniteType U) (hX : IsSeparatedDMFiniteType X) (hX' : IsSeparatedDMFiniteType X')
    (w : StackOver.Hom U (Rep R)) {p : R ⟶ P} {q : R ⟶ Q}
    {ev : StackOver.Hom X (Rep P)} {ev' : StackOver.Hom X' (Rep Q)}
    (h₁ : X' = X) (h₂ : Q = P) (he : HEq ev' ev) (hp : HEq q p)
    (f : StackOver.Hom U X) (hf : IsFlatMorphismDMStacks f.left) (e : ℕ)
    (df : IsPureRelativeDimensionDMStacks f.left e)
    (sq : IsTwoCartesian f.left w.left ev.left (schemeStackMap p.left))
    {k l : ℤ} {z : rationalChowGroup X.X k} {z' : rationalChowGroup X'.X l}
    (hk : l = k) (hz : HEq z' z) :
    ∃ (g : StackOver.Hom U X') (hg : IsFlatMorphismDMStacks g.left)
      (dg : IsPureRelativeDimensionDMStacks g.left e),
      IsTwoCartesian g.left w.left ev'.left (schemeStackMap q.left) ∧
      HEq (rationalChowFlatPullback hU hX' g hg e dg l z')
        (rationalChowFlatPullback hU hX f hf e df k z) := by
  subst X' Q l
  cases he
  cases hp
  cases hz
  exact ⟨f,hf,df,sq,HEq.rfl⟩

/-- The algebraic comparison of primary virtual classes over a common
evaluation space, with the graph prescribed on the base and marked factors. -/
theorem rankTwo_graph_virtual_roof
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
    let a := PUnit.unit
    ∃ (R : Over S) (e₁ e₂ : ℕ) (p : R ⟶ A.P) (p' : R ⟶ D.P) (σ : A.P ⟶ R)
      (W : StackOver S) (hW : IsSeparatedDMFiniteType W)
      (f : StackOver.Hom W (A.M a)) (hf : IsFlatMorphismDMStacks f.left)
      (df : IsPureRelativeDimensionDMStacks f.left e₁)
      (f' : StackOver.Hom W (D.M a)) (hf' : IsFlatMorphismDMStacks f'.left)
      (df' : IsPureRelativeDimensionDMStacks f'.left e₂)
      (w : StackOver.Hom W (Rep R))
      (hdeg : D.v a + ↑(2*s) + (e₂ : ℤ) = A.v a + ↑s + (e₁ : ℤ)),
      IsSeparated R.hom ∧ QuasiCompact R.hom ∧ LocallyOfFiniteType (R.left ↘ S) ∧
      IsLocallyNoetherian R.left ∧ IsSeparatedDMFiniteType (Rep R) ∧
      SmoothOfRelativeDimension e₁ p.left ∧ SmoothOfRelativeDimension e₂ p'.left ∧
      p.left.IsOver S ∧ p'.left.IsOver S ∧ Flat p.left ∧ Flat p'.left ∧
      TauCeti.AlgebraicGeometry.PureRelativeDimension e₁ p.left ∧
      TauCeti.AlgebraicGeometry.PureRelativeDimension e₂ p'.left ∧
      σ ≫ p = 𝟙 _ ∧
      TopCat.ofHom (Point.continuousMap (σ ≫ p')) ≫ D.p = A.p ≫ l ∧
      (∀ k, TopCat.ofHom (Point.continuousMap (σ ≫ p')) ≫ D.pr k = A.pr k ≫ g) ∧
      IsTwoCartesian f.left w.left (A.ev a).left (schemeStackMap p.left) ∧
      IsTwoCartesian f'.left w.left (D.ev a).left (schemeStackMap p'.left) ∧
      rationalChowReindex hdeg (rationalChowFlatPullback hW (D.hM a) f' hf' e₂ df' _
        ((Equiv.ofBijective _ (D.homotopy a)).symm (D.cone a))) =
        rationalChowFlatPullback hW (A.hM a) f hf e₁ df _
          ((Equiv.ofBijective _ (A.homotopy a)).symm (A.cone a)) := by
  let act₁ := Mod.scalarRestriction (loopTorusCocharacter u t).hom.hom V.over
  intro A hA l g hl hg
  refine rankTwo_graph_bundle_roof V hT ρ n s β hk D hd i j hij e he F hF hact u t hc A hA l g hl hg _ ?_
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
  intro e₁ e₂ c Y Z M y z k l₁ l₂ d d' u₁ u₂ p p' pa pd σ rep rep' yr zr br br' hP hP' ev ev' W R
  intro he₁ he₂ dc hy hz hm sd sd' hl₁ hl₂ hk₁ hk₂ hu hv hp hp' pr pr' intY projY intZ projZ cy cz my mz ey ez ap dp am dm ae de ap₁ dp₂ sep qc ft noeth dmR spa spd ova ovd sec base marks pt
  obtain ⟨_,_,_,_,r₁,r₀,L₁,H₁,hn,hr,hv₁,ha,da,sa,Va,_,hs₁⟩ :=
    IsGeometricStableMapBorelStage.unfold V n β s A hA
  have ca := bigJFixed_associated_cycle V T₁ h₁ (𝟙 T₁) n β a s A ((X.comparisons (m+1)).mixedDM a)
    _ sa (L₁.diagram.stage a) (L₁.stage a) r₁ r₀ Va hs₁
  obtain ⟨sb,fb,Eb,r₁',r₀',Vb,hdv,hv₂,cb,hb⟩ := rankTwoStageClass V T₂ hT ρ n s β D hd
  have ds : a'.pair.dimension = 2 * max (s+1) 1 := mkStandardStablePair_dimension _ _ _ _
  have ha₁ := hn.mixed_arrow hr ha a Y y hy
  have ha₂ := hn.mixed_arrow hr ha c M k hm
  let hW := (X.comparisons (m+1)).mixedDM c
  let hX := (X.comparisons (m+1)).mixedDM a
  let hX' := (X'.comparisons (m'+1)).mixedDM a'
  let T := absoluteEdidinGrahamMixedSpaces q
  have changeDimension (b b' : ℤ) (h : b = b')
      (sd : SmoothAlgebraicStackOfDimension (a.mixed T.baseAction) b)
      (se : SmoothAlgebraicStackOfDimension (a.mixed T.baseAction) b')
      (f : StackOver.Hom (a.mixed q) (a.mixed T.baseAction))
      (E : RelativePerfectObstructionTheory f.left hX.1 sd.1)
      (h₀ : IsMixedStableMapObstructionArrow V T₁ h₁ (𝟙 T₁) n β a Y y hX
        (a.mixed T.baseAction) sd f E) :
      IsMixedStableMapObstructionArrow V T₁ h₁ (𝟙 T₁) n β a Y y hX
        (a.mixed T.baseAction) se f E := by
    subst b'
    exact h₀
  have ha' := changeDimension _ _ (show (0 : ℤ) + a.pair.dimension - 1 = s by rw [da]; omega)
    (L₁.stageBase a) sa (L₁.diagram.stage a) (L₁.stage a) ha₁
  have py := (((isAlgebraicAssociatedBundle_iff _ _ _ _ _).mp hy).1.map (Over.forget S))
  have pz := (((isAlgebraicAssociatedBundle_iff _ _ _ _ _).mp hz).1.map (Over.forget S))
  have pm := (((isAlgebraicAssociatedBundle_iff _ _ _ _ _).mp hm).1.map (Over.forget S))
  have sc : (0 : ℤ) + c.pair.dimension - 1 = ↑(c.pair.dimension - 1 : ℕ) := by rw [dc]; omega
  have deg₁ : (s : ℤ) + e₁ = 0 + c.pair.dimension - 1 := by rw [dc,he₁]; omega
  have deg₂ : ((2*s : ℕ) : ℤ) + e₂ = 0 + c.pair.dimension - 1 := by rw [dc,he₂]; omega
  have leg := mixedVirtualClass_evaluation_leg V T₁ T₁ n β h₁ h₁ (𝟙 T₁) (𝟙 T₁)
    (.inl rfl) (.inl rfl) c a M Y k y hm pm py l₁ u₁.left d.left d.w hu
    (congrArg CommaMorphism.left hl₁) (congrArg CommaMorphism.left hk₁) sd
    hW hX sa (L₁.stageBase c) (by rw [da]; omega) sc deg₁
    (L₁.diagram.stage a) (L₁.diagram.stage c) (L₁.stage a) (L₁.stage c)
    Va (H₁.stage c) rfl ha' ha₂ rep yr hP br ev cy my
  have leg' := mixedVirtualClass_evaluation_leg V T₁ T₂ n β h₁ hT (𝟙 T₁) ρ
    (.inl rfl) (.inr rfl) c a' M Z k z hm pm pz l₂ u₂.left d'.left d'.w hv
    (congrArg CommaMorphism.left hl₂) (congrArg CommaMorphism.left hk₂) sd'
    hW hX' sb (L₁.stageBase c) (by rw [ds]; omega) sc deg₂
    fb (L₁.diagram.stage c) Eb (L₁.stage c)
    Vb (H₁.stage c) (hv₂.trans hv₁.symm) (hb Z z hz) ha₂ rep' zr hP' br' ev' cz mz
  refine leg.elim fun f h => h.elim fun hf h => h.elim fun df h => ?_
  refine leg'.elim fun f' h' => h'.elim fun hf' h' => h'.elim fun df' h' => ?_
  let data := (isMixedStableMapObstructionArrow_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp ha₂
  have s₁ := (smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension _).mp sd'
  have : Smooth d'.left := s₁.1
  have : PureRelativeDimension e₂ d'.left := s₁.2
  have glue := mixedEvaluationRoof_glue (A := c.mixed q) (X := a.mixed q) (X' := a'.mixed q')
    (B := B) (C := C) (W := W) (R := R) n e₂ M Y Z p p'.left (Over.homMk (∏ᶜ fun _ : Fin n => M).hom rfl)
    d d'.left (Over.homMk (∏ᶜ fun _ : Fin n => Y).hom rfl) u₁.left u₂.left hu hp hp'
    (fun i => (Pi.π (fun _ : Fin n => M) i).left) (fun i => (Pi.π (fun _ : Fin n => Y) i).left)
    (fun i => Over.w (Pi.π (fun _ : Fin n => M) i)) pr pr' f f' ev ev'.left
    (StackOver.twoFibreProductSnd q c.classifying).left (StackOver.twoFibreProductSnd q a.classifying).left
    (StackOver.twoFibreProductSnd q' a'.classifying).left ey ez h.1 h'.1 data.choose_spec.choose
    data.choose_spec.choose_spec.choose h.2.1 h'.2.1
  refine glue.elim fun w hw => ?_
  have g₁ := mixedRoofStage_transport hW hX (A.hM pt) w am ap ae ap₁ f hf e₁ df hw.1
    (show A.v pt + ↑s = ↑s + (r₀ : ℤ) - r₁ by rw [hA.v_eq, ← hv₁]; omega) ca
  have g₂ := mixedRoofStage_transport hW hX' (D.hM pt) w dm dp de dp₂ f' hf' e₂ df' hw.2
    (show D.v pt + ↑(2*s : ℕ) = ↑(2*s : ℕ) + (r₀' : ℤ) - r₁' by change D.v PUnit.unit + _ = _; rw [← hdv]; omega) cb
  obtain ⟨fa,hfa,dfa,sqa,ea⟩ := g₁
  obtain ⟨fd,hfd,dfd,sqd,ed⟩ := g₂
  have deg : D.v pt + ↑(2*s : ℕ) + (e₂ : ℤ) = A.v pt + ↑s + (e₁ : ℤ) := by
    change D.v PUnit.unit + _ + _ = _
    rw [← hdv,hv₂,hA.v_eq]
    omega
  have : Smooth pa.left := SmoothOfRelativeDimension.smooth e₁ pa.left
  have : Smooth pd.left := SmoothOfRelativeDimension.smooth e₂ pd.left
  refine ⟨R,e₁,e₂,pa,pd,σ,c.mixed q,hW,fa,hfa,dfa,fd,hfd,dfd,w,deg,sep,qc,ft,noeth,dmR,
    spa,spd,ova,ovd,inferInstance,inferInstance,inferInstance,inferInstance,sec,base,marks,sqa,sqd,?_⟩
  apply eq_of_heq
  exact (rationalChowReindex_heq _ _).trans (ed.trans
    ((rationalChowReindex_heq _ _).symm.trans (h'.2.2.heq.trans
      (h.2.2.symm.heq.trans ((rationalChowReindex_heq _ _).trans ea.symm)))))

end HodgeAtoms
