module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_arm_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_recovery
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
attribute [local instance_reducible] schemeStack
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

/-- The moving presentation and the arm data can be chosen together. -/
theorem bigJFixed_series_arm_data (comparison : bigJFixed_series_comparison)
    (Y : SmoothProjectiveComplexVariety) [ModObj (T₀).X Y.over]
    (hTor : IsSplitTorusOver T₁) (m : ℕ) (degA : H₂(Y))
    (z₀ : Over.mk (𝟙 base) ⟶ (Tor).X)
    (hz : ∀ v : Fin 1 → ℤ, (Scheme.Γ.map z₀.left.op) (splitTorusMonomial base v) =
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ((2 : ℂ) ^ v 0))
    (cover τ δ : T₁ ⟶ T₁) (hτ : TauCeti.GroupScheme.IsIsogeny τ) (hc : τ ≫ δ = cover)
    (A₀ : RelativeDmCotangentPresentation (schemeStackMap Y.structureMap))
    {K : D[schemeStack Y.scheme]} (hK : IsBundleComplex K)
    (φ₀ : K ≅ A₀.cotangentObject (SDM Y.scheme) (SDM base).isAlgebraicStack) :
    let J := (T₁).X
    let ρ := (Iso₀).hom.hom.hom
    let pt := (z₀ ≫ ρ) ≫ cover.hom.hom
    let _ : ModObj (T₁).X Y.over := liftedTorusModObj Y.over
    let Z := (groupSchemeActionProduct J YS(Y)).X
    let prY : St Z ⟶ St (schemeStack Y.scheme) := pr[J,YS(Y)]
    ∀ (hT : IsDeligneMumford Z)
      (act : St Z ⟶ St (schemeStack Y.scheme))
      (α : (dmStackDerivedPullback act (SDM Y.scheme) hT).obj (complexDual K) ⟶
        (dmStackDerivedPullback prY (SDM Y.scheme) hT).obj (complexDual K))
      (a : StackInGroupoids.Hom (schemeStack Y.scheme) (schemeStack Y.scheme))
      (b : (dmStackDerivedPullback a (SDM Y.scheme) (SDM Y.scheme)).obj (complexDual K) ⟶
        (dmStackDerivedPullback (Pseudofunctor.StrongTrans.id (St (schemeStack Y.scheme)))
          (SDM Y.scheme) (SDM Y.scheme)).obj (complexDual K)),
    bigJFixed_target_covers Y.over z₀ cover A₀ φ₀ a b →
    bigJFixed_target_point (SDM Y.scheme) hT prY act
      (actFst (G := J) YS(Y).toBase) (YS(Y).toBase.vcomp (schemeStackMap pt.left)) (complexDual K) α a b →
    let instRes : ModObj (T₁).X Y.over := CategoryTheory.Mod.scalarRestriction δ.hom.hom Y.over
    let k := m+1
    let U := stableMapEquivariantChowStack Y T₁ hTor k degA (𝟙 T₁)
    ∀ {D : StackOver base} (ev : StackOver.Hom D U.toStackOver)
      {c : ConnectedComponents (StackPoints D.X)} (I : FixedComponentLocalizationInclusion U ev c)
      (parts : BigJAssembly.Arm I.stack I.isDM m),
    (let B₁ := I.stack
     let hX := I.isDM
     let X := OnBase B₁
     let Q := trivialEquivariantDMStack B₁ hX 1
     let ambient := stableMapEquivariantChowStack Y T₁ hTor k degA (𝟙 T₁)
     let M := ambient.toStackOver
     let act := (torusStableMapPostcompositionAction Y T₁ hTor k degA).descendedAction
     let bPt : StackOver base := ⟨schemeStack base, 𝟙 (schemeStack base).toSchPseudofunctor⟩
     let hS := (schemeStack_isDeligneMumford base).isAlgebraicStack
     let hGX := groupSchemeActionProduct_isDeligneMumford T₁ M ambient.isDM.1
     let hGS := (groupSchemeActionProduct_isDeligneMumford T₁ bPt (schemeStack_isDeligneMumford base)).isAlgebraicStack
     letI _conn : ConnectedSpace (StackPoints X.X) := bigJFixed_cap_connected I.isComponent
     ∃ (actS : DmStackGroupAction (G := (T₁).X) bPt.X bPt.toBase)
     (_ : actS.smul = groupSchemeActionProjectionPseudofunctor (T₁).X bPt)
     (mu : EquivariantDmStackMorphism M.X bPt.X M.toBase bPt.toBase M.toBase act actS)
     (E : EquivariantPerfectObstructionTheory (X := M) (Y := bPt) mu ambient.isDM.1 hS hGX hGS
     (inferInstance : Flat (T₁).X.hom))
     (r₁ r₀ : ℕ) (x : LocalizedEquivariantChow Q)
     (lines : Fin k → StackFiniteLocallyFreeModule (stackActionQuotient T₁ ambient.stack ambient.action).X)
     (coh : CoherentFixedComponentContribution 1 B₁ hX ambient.stack rfl ambient.isDM.1 hS
     ambient.action (degreeStableMapStrictSliceAction Y T₁ hTor k degA) act hGX I.equivariant
     E.underlying.presentation E.underlying.morphism E.sourceDescent.descentIso Q x),
     IsMarkedNaturalStableMapObstructionTheory Y T₁ hTor (𝟙 T₁) k degA E ∧
     E.underlying.HasRanks r₁ r₀ ∧ (r₀ : ℤ) - r₁ = gwVirtualDimension Y k degA ∧
     (∀ i, IsStableMapQuotientMarkedLine Y T₁ hTor k degA (𝟙 T₁) i (lines i)) ∧
     let pull := (stackActionQuotientMap T₁ B₁ ambient.stack Q.action ambient.action I.equivariant).left
     BigJAssembly.ArmComparison E.sourceDescent coh τ
     (fun i => stackFiniteLocallyFree_pullback pull (lines i)) parts) →
    ∃ A : Idx → D[(OnBase I.stack).X],
    @BigJFixedSeriesArmData Y _ hTor m degA z₀ cover τ δ A₀ K φ₀ hT act α instRes D ev c I parts A  := by
  refine fun hT act α a b cov hp D ev comp I parts arms => ?_
  let : ModObj (T₁).X Y.over := liftedTorusModObj Y.over
  let : ModObj (T₁).X Y.over := CategoryTheory.Mod.scalarRestriction δ.hom.hom Y.over
  have f := bigJFixed_series_recovery comparison Y hTor m degA z₀ hz cover τ δ hτ hc A₀ hK φ₀
    hT act α a b cov hp ev I parts arms
  refine f.elim fun actS r => r.elim fun hs r => r.elim fun mu r => r.elim fun E r => ?_
  refine r.elim fun e₁ r => r.elim fun P r => r.elim fun curve r => r.elim fun hf r => ?_
  refine r.elim fun U' r => r.elim fun B r => r.elim fun ha r => r.elim fun e₀ r => ?_
  refine r.elim fun hr r => r.elim fun e₂ r => r.elim fun e₃ r => r.elim fun Θ r => ?_
  refine ⟨_, ⟨?_, ⟨actS,hs,mu,E,e₁,rfl,P,curve,hf,U',B,ha,e₀,hr,e₂,e₃,Θ,r⟩⟩⟩
  exact ⟨r.1,r.2.2.1⟩

end HodgeAtoms.Stack

