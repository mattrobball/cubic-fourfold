module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_block
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_series_chart_of_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_block_of_parts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_reference
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.equivariant_obstruction_perfect
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory

public section

set_option autoImplicit false
set_option cleanup.letToHave false

open CategoryTheory CategoryTheory.Sheaf
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
set_option quotPrecheck false
local notation "R*(" f "," hS "," hX ")" =>
  unboundedTotalDirectImage (inducedEtaleRingedToposMorphism f hS hX)
local notation "adj(" f "," hS "," hX ")" =>
  DerivedPullbackDirectImageAdjunctionData.derivedAdj (derivedPullbackDirectImageAdjunction _ _
    (inducedEtaleRingedToposMorphism f hS hX))

local notation "SDM" T:max =>
  schemeStack_isDeligneMumford T

attribute [-instance] HodgeAtoms.Stack.smallSheafModuleDerivedCategory_dm_derived_base_change_comparison
attribute [local irreducible] groupSchemeActionProjectionPseudofunctor instCategoryDerivedCategory
attribute [local irreducible] RelativeDmCotangentPresentation.cotangentObject
attribute [local irreducible] RelativeDmCotangentPresentation.ofSmoothAtlas inducedEtaleRingedToposMorphism
local notation "pr[" G "," X "]" => groupSchemeActionProjectionPseudofunctor G X
local notation "eqc" => @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _
local notation "Base(" S ")" => (⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩ : StackOver S)

open CategoryTheory.Bicategory
local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "F(" f "," V ")" => ((f).app V).toFunctor
local notation "fst(" p "," q ")" => TauCeti.Stack.twoFiberProduct.fst.{1, 0} p q
local notation "snd(" p "," q ")" => TauCeti.Stack.twoFiberProduct.snd.{1, 0} p q
local notation "Us(" p "," q ")" => twoFibreProductStack p q
open CategoryTheory.Limits
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "value(" Y "," n "," β "," i ")" => Pseudofunctor.StrongTrans.vcomp
  (Over.Hom.left (evaluationProductMorphism Y n β))
  (schemeStackMap (WidePullback.π (fun _ : Fin n => (SmoothProjectiveComplexVariety.over Y).hom) i))

open Opposite MarkedCurveSections
local notation "fib[" f "," T "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f T)
local notation "base" => Spec (CommRingCat.of ℂ)

local notation "YS(" Y ")" =>
  (⟨schemeStack (SmoothProjectiveComplexVariety.scheme Y),schemeStackMap (SmoothProjectiveComplexVariety.structureMap Y)⟩ : StackOver base)
local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local notation "Tor" => splitTorusOver base (ULift.{0} (Fin 1))
attribute [local instance] degreeStableMapProperty_isClosed
local notation "MX(" Y "," k "," degA ")" =>
    (
      ⟨(degreeStableMapProperty Y k degA).fullsubcategory,
        HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y k degA,
        HilbertGraph.homologicalDegreeComponent_isStack.{0} Y k degA⟩ : FppfSliceStack base)


open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
local infixr:80 " ≫ₛ " => Pseudofunctor.StrongTrans.vcomp

local notation "aM(" X "," s ")" => sliceExtensionDmStackGroupAction (X).property.1 (X).property.2 s
local notation "ic(" T "," F "," X "," A "," inc ")" =>
  coherentActionUnderlyingMap T F (trivialCoherentAction (yonedaGrp.obj T) (F).val) X A inc


open scoped MonObj
attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin 1))
local notation "h₀" => (schemeStack_isDeligneMumford base).isAlgebraicStack
local notation "dmM(" Y "," k "," degA ")" => (stableMapDMRealization_properties.{0} Y k degA).2.2.2.1
local notation "dmG(" Y "," k "," degA ")" =>
  groupSchemeActionProduct_isDeligneMumford T₁ M(Y,k,degA) dmM(Y,k,degA)
local notation "algV" => (groupSchemeActionProduct_isDeligneMumford T₁ Base(base) (schemeStack_isDeligneMumford base)).isAlgebraicStack
local notation "T₀" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Iso₀" => splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))
local notation "pt₀" => Base(base)
local notation "out(" F ")" => (StackOver.Hom.mk' (OnBase F).toBase (fun _ _ => rfl) :
  StackOver.Hom (OnBase F) pt₀)
local notation "PB" => stackFiniteLocallyFree_pullback
local notation "up[" κ "]" => Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) κ

local notation "Wt" => ULift.{0} (Fin 1) →₀ ℤ
local notation "ch" => TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)

local notation "Idx" => (Fin 1 →₀ ℤ)
open TauCeti.SheafOfModules (ringCatSheaf)
local notation "FLF[" M "]" => SheafOfModules.isFiniteLocallyFree
  (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor _))) M
local notation "EtaleOf" E:max =>
  (SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
    (stackFiniteLocallyFree_toEtale E)
/-- `Two[K, E₁, E₀]`: the complex `K` lies in degrees `-1` and `0`, its terms are bundles, and `E₁`
and `E₀` realize the duals of its two terms. -/
local notation "Two[" K ", " E₁ ", " E₀ "]" =>
  ((K).IsStrictlyGE (-1) ∧ (K).IsStrictlyLE 0 ∧ FLF[(K).X (-1)] ∧ FLF[(K).X 0] ∧
    Nonempty (EtaleOf E₁ ≅ ((K).X (-1)).dual) ∧ Nonempty (EtaleOf E₀ ≅ ((K).X 0).dual))

open DerivedCategory
local notation "S₀" => base
local notation "C₀(" P ")" => (⟨(P).B,(P).theory.b⟩ : StackOver base)
variable (Y : SmoothProjectiveComplexVariety) [ModObj (T₀).X Y.over]
    (hTor : IsSplitTorusOver T₁) (m : ℕ) (degA : H₂(Y))
    (z₀ : Over.mk (𝟙 base) ⟶ (Tor).X)
    (cover τ δ : T₁ ⟶ T₁)
    (A₀ : RelativeDmCotangentPresentation (schemeStackMap Y.structureMap))
    {K : D[schemeStack Y.scheme]}
    (φ₀ : K ≅ A₀.cotangentObject (SDM Y.scheme) (SDM base).isAlgebraicStack)
    (hT : IsDeligneMumford (groupSchemeActionProduct (T₁).X YS(Y)).X)
    (act : St (groupSchemeActionProduct (T₁).X YS(Y)).X ⟶ St (schemeStack Y.scheme))
      (α : (dmStackDerivedPullback act (SDM Y.scheme) hT).obj (complexDual K) ⟶
        (dmStackDerivedPullback pr[(T₁).X,YS(Y)] (SDM Y.scheme) hT).obj (complexDual K))
    [restricted : ModObj (T₁).X Y.over]
    {D : StackOver base}
    (ev : StackOver.Hom D (stableMapEquivariantChowStack Y T₁ hTor (m+1) degA (𝟙 T₁)).toStackOver)
    {c : ConnectedComponents (StackPoints D.X)}
    (I : FixedComponentLocalizationInclusion (stableMapEquivariantChowStack Y T₁ hTor (m+1) degA (𝟙 T₁)) ev c)
    (parts : BigJAssembly.Arm I.stack I.isDM m)
    (moving : Idx → D[(OnBase I.stack).X])

    (data : BigJFixedSeriesArmData Y hTor m degA z₀ cover τ δ A₀ φ₀ hT act α ev I parts moving)
    (hK : IsBundleComplex K)

include data hK
/-- The retained series data of an arm give its block, for one choice of the relative theory over
the base of prestable curves, with the original virtual class. -/
theorem bigJFixed_arm_block_of_data :
    let J := (T₁).X
    let ρ := (Iso₀).hom.hom.hom
    let σ := (ρ ≫ τ.hom.hom) ≫ (Iso₀).inv.hom.hom
    let pt := (z₀ ≫ ρ) ≫ cover.hom.hom
    let aY := (letI : ModObj (T₁).X Y.over := liftedTorusModObj Y.over; (schemeTargetAction T₁ Y.over).choose)
    ∀ (F₁ : Over base) [Smooth F₁.hom]
    (AF : RelativeDmCotangentPresentation (schemeStackMap F₁.hom))
    (j₁ : StackInGroupoids.Hom (schemeStack F₁.left) (schemeStack Y.scheme))
    (ec : Cell(schemeStack F₁.left, schemeStack base; j₁.vcomp (schemeStackMap Y.structureMap),
      (schemeStackMap F₁.hom).vcomp (Pseudofunctor.StrongTrans.id (St (schemeStack base)))))
    (l : (AF.cotangentObject (SDM F₁.left) (SDM base).isAlgebraicStack) ⟶ (dmStackDerivedPullback j₁ (SDM Y.scheme) (SDM F₁.left)).obj K)
    (_hl : l ≫ (dmStackDerivedPullback j₁ (SDM Y.scheme) (SDM F₁.left)).map φ₀.hom ≫
      (RelativeDmCotangentDescent (SDM Y.scheme) (SDM F₁.left) (SDM base).isAlgebraicStack
        (SDM base).isAlgebraicStack (schemeStackMap Y.structureMap) (schemeStackMap F₁.hom)
        j₁ (𝟙 _) ec A₀ AF).val = (Iso.refl (AF.cotangentObject (SDM F₁.left) (SDM base).isAlgebraicStack)).hom)
    (b₁ : (dmStackDerivedPullback j₁ (SDM Y.scheme) (SDM F₁.left)).obj (complexDual K) ⟶
      (dmStackDerivedPullback j₁ (SDM Y.scheme) (SDM F₁.left)).obj (complexDual K))
    (_hb : bigJFixed_node_action (SDM F₁.left) (SDM Y.scheme) hT pr[J,YS(Y)] act
      (actFst (G := J) YS(Y).toBase) ((schemeStackMap F₁.hom).vcomp (schemeStackMap pt.left))
      (complexDual K) α j₁ b₁)
    (R : Retract (complexDual (AF.cotangentObject (SDM F₁.left) (SDM base).isAlgebraicStack))
      ((dmStackDerivedPullback j₁ (SDM Y.scheme) (SDM F₁.left)).obj (complexDual K)))
    (_hR : R.r = dualPullback (SDM Y.scheme) (SDM F₁.left) j₁ K ≫ complexDualMap l)
    (_hsR : bigJFixed_spectral_retract (b₁ - 𝟙 ((dmStackDerivedPullback j₁ (SDM Y.scheme) (SDM F₁.left)).obj (complexDual K))) R),
    let k := m+1
    let U := stableMapEquivariantChowStack Y T₁ hTor k degA (𝟙 T₁)
    let F := I.stack
    let hF := I.isDM
    let incl := ic(T₁,F,MX(Y,k,degA),U.action,I.equivariant)
    ∃ (P : PrestableTheory Y k degA) (curve : P.CurveModel) (g : StackOver.Hom (OnBase F) C₀(P))
      (R' : RelativePerfectObstructionTheory (X := (OnBase F).X) (Y := P.B) g.left hF.1 P.theory.hB)
      (s₁ s₀ : ℕ) (D : BehrendFantechiConeWitness hF P.theory.hB_dim g R' s₁ s₀)
      (eq : ((k : ℤ) - 3) + (s₀ : ℤ) - s₁ = 0 + (parts.r₀ : ℤ) - parts.r₁),
      rationalChowReindex (X := (OnBase F).X) eq (behrendFantechiVirtualClass hF P.theory.hB_dim g R' D) =
        behrendFantechiVirtualClass hF parts.hA out(F) parts.O parts.H ∧
      BigJFixedArmBlock P curve A₀ φ₀ z₀ (z₀ ≫ σ) cover aY hT act α hF incl parts.weight parts.line g R' AF j₁ R.r := by
  intro J ρ σ pt aY F₁ sm AF j₁ ec l hl b₁ hb R hR hsR
  have chart := bigJFixed_arm_series_chart_of_data Y hTor m degA z₀ cover τ δ A₀ φ₀ hT act α ev I parts
    moving data hK F₁ AF (Iso.refl _) j₁ ec l hl b₁ hb R hR hsR
  whnf at chart
  conv => zeta
  generalize ic(T₁,I.stack,MX(Y,m+1,degA),(stableMapEquivariantChowStack Y T₁ hTor (m+1) degA (𝟙 T₁)).action,I.equivariant) = x at chart ⊢
  refine chart.elim fun actS h => h.elim fun hs h => h.elim fun mu h => h.elim fun E h => ?_
  refine h.elim fun e₁ h => h.elim fun P h => h.elim fun curve h => h.elim fun hf h => ?_
  refine h.elim fun U₁ h => h.elim fun A h => h.elim fun ha h => h.elim fun e₀ h => ?_
  refine h.elim fun hr h => h.elim fun e₂ h => h.elim fun e₃ h => h.elim fun Θ h => ?_
  have test := @h.1
  refine h.2.elim fun loopIso h => ?_
  have active := h.1
  refine h.2.elim fun t h => h.elim fun i h => h.elim fun a h => ?_
  have hi := h.1
  have hia := h.2.1
  have hsp := h.2.2.1
  refine h.2.2.2.elim fun w h => ?_
  have marks := h.1
  refine h.2.2.elim fun S h => ?_
  have hS := h.1
  refine h.2.elim fun Pr h => h.elim fun Kpres h => h.elim fun T h => h.elim fun Z h => ?_
  refine h.elim fun N h => h.elim fun B h => h.elim fun j h => h.elim fun v h => ?_
  refine h.elim fun R' h => h.elim fun splitIso h => h.elim fun s₁ h => h.elim fun s₀ h => ?_
  refine h.elim fun D h => h.elim fun eq h => ?_
  have val := h.1
  have last := h.2.2
  refine ⟨P,curve,_,R',s₁,s₀,D,eq,h.2.1,?_⟩
  refine bigJFixed_arm_block_of_parts P curve A₀ φ₀ z₀ (z₀ ≫ σ) cover aY hT act α I.isDM x parts.weight
    parts.line _ R' AF j₁ R.r hK (Iso.refl _)
    ((Pseudofunctor.StrongTrans.id (St (OnBase I.stack).X)).vcomp ((OnBase I.stack).toBase.vcomp (schemeStackMap (z₀ ≫ σ).left)))
    S splitIso.symm w marks ?_ E.underlying.presentation
    E.underlying.morphism (e₀.hom ≫ A.homotopyFiber.inclusion) U₁.transitivity (A.homotopyFiber.out ≫ e₀.inv⟦(1 : ℤ)⟧') e₁ e₂ e₃ Θ (bigJFixed_equivariant_obstruction_perfect E) test ?_
  · intro m u hu ζ dt
    exact (val m u hu ζ dt).trans ((congrArg (fun q => q ≫ _)
      (CategoryTheory.Functor.map_id (dmStackDerivedPullback u (SDM F₁.left) I.isDM.1) _)).trans (Category.id_comp _))
  · refine ⟨⟨_,i,a,t,hi,hia,hsp,hS⟩,?_⟩
    refine last.elim fun F₀ h => h.elim fun F' h => h.elim fun T' h => h.elim fun _hd h => h.elim fun y h => ?_
    refine h.2.2.2.elim fun I₁ h' => h'.elim fun P' h' => h'.elim fun k' h' => ?_
    exact bigJFixed_arm_reference P curve I.stack I.isDM x A₀ φ₀ pt hT act α loopIso
      E.underlying.presentation E.underlying.morphism (e₀.hom ≫ A.homotopyFiber.inclusion) U₁.transitivity
      (A.homotopyFiber.out ≫ e₀.inv⟦(1 : ℤ)⟧') _ e₁ e₂ e₃ Θ parts.O.presentation active T' y.hom h.1 h.2.1 h.2.2.1 k'
      h'.1 h'.2.1 h'.2.2

end HodgeAtoms.Stack
