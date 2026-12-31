module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_arm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_joint
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.survivor_positive
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.target_covers.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_separates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_section
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.stable_map
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.descended_action.api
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

/-- The arm weight decomposition and the full curve comparison on compatible family squares share one obstruction theory and relative pairing. -/
theorem bigJFixed_series_recovery (comparison : bigJFixed_series_comparison)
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
    let σ := (ρ ≫ τ.hom.hom) ≫ (Iso₀).inv.hom.hom
    let pt := (z₀ ≫ ρ) ≫ cover.hom.hom
    letI : ModObj (T₁).X Y.over := liftedTorusModObj Y.over
    let aY := (schemeTargetAction T₁ Y.over).choose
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
    letI : ModObj (T₁).X Y.over := CategoryTheory.Mod.scalarRestriction δ.hom.hom Y.over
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
    let F := I.stack
    let hF := I.isDM
    let Ac := U.action
    let inc := I.equivariant
    let G := Tor
    let z₁ := z₀ ≫ σ
    let i₀ := ic(T₁,F,MX(Y,k,degA),Ac,inc).left
    let H := dmStackDerivedPullback i₀ dmM(Y,k,degA) hF.1
    let hTF := groupSchemeActionProduct_isDeligneMumford G (OnBase F) hF.1
    let hGG := groupSchemeActionTriple_isDeligneMumford G (OnBase F) hF.1
    let Res := fun N : DerivedCategory (DifferentialStackModules M(Y,k,degA).X) =>
      EquivariantActionGroupoidDescent base G.X hF.1 (trivialDmStackGroupAction G F)
        (H.obj N) hTF (smallEtaleHasDerivedCategory _) hGG (smallEtaleHasDerivedCategory _)
    let aM₀ := aM(MX(Y,k,degA),degreeStableMapStrictSliceAction Y T₁ hTor k degA)
    ∃ (actS : DmStackGroupAction (G := (T₁).X) (pt₀).X (pt₀).toBase)
      (_hs : actS.smul = pr[(T₁).X,pt₀])
      (mu : EquivariantDmStackMorphism M(Y,k,degA).X (pt₀).X M(Y,k,degA).toBase (pt₀).toBase M(Y,k,degA).toBase aM₀ actS)
      (E : EquivariantPerfectObstructionTheory (X := M(Y,k,degA)) (Y := pt₀) mu dmM(Y,k,degA) h₀ dmG(Y,k,degA) algV inferInstance)
      (e₁ : Res E.E),
    ∃ (P : PrestableTheory Y k degA) (curve : P.CurveModel)
    (hf : M(Y,k,degA).toBase = P.p.vcomp P.theory.b)
    (U : StackCotangentTransitivityForComposite P.p P.theory.b P.theory.hM P.theory.hB h₀ P.theory.pot.presentation
      (hf ▸ E.underlying.presentation))
    (A : StableMapAbsoluteObstructionTheory P.p P.theory.b M(Y,k,degA).toBase hf P.theory.hM P.theory.hB h₀ P.theory.pot E.underlying.presentation U)
    (_ha' : E.underlying.presentation.base = schemeStackSmoothAtlas base)
    (e₀ : E.E ≅ A.homotopyFiber.fiber)
    (_hr₀ : HEq E.underlying.morphism (e₀.hom ≫ A.morphism)),
    ∃ (e₂ : Res (DerivedCategory.Q.obj P.theory.pot.resolution)) (e₃ : Res (E.underlying.presentation.cotangentObject P.theory.hM h₀)),
    ∃ Θ,
    let wt := fun i : Idx => Finsupp.embDomain
        (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) (-i)
    parts.s 0 = 0 ∧ (∀ i, τ ≫ ch (wt i) = ch (wt (parts.s i))) ∧
    (let C := fun l => Function.extend parts.s (parts.B l) (fun _ => stackFiniteLocallyFree_zero _)
    let A : (Fin 1 →₀ ℤ) → DerivedCategory (DifferentialStackModules (OnBase F).X) := fun χ =>
      ((mkSplitTorusWeightSummandsObjData 1 F hF.1 ((dmStackDerivedPullback i₀ dmM(Y,k,degA) hF.1).obj E.E) e₁).summand (Multiplicative.ofAdd χ))
    ∃ K : (Fin 1 →₀ ℤ) → CochainComplex (DifferentialStackModules (OnBase F).X) ℤ,
      (∀ i, i ≠ 0 → Two[K i, (C (-1) i),
        (C 0 i)]) ∧
      (∀ i, i ≠ 0 → Nonempty (A i ≅ DerivedCategory.Q.obj (K (parts.s i)))) ∧
      (∀ i ∉ Set.range parts.s, Limits.IsZero (DerivedCategory.Q.obj (K i)))) ∧
    (∀ z : StackOver.Hom (OnBase F) pt₀,
      ∃ (cell : (i₀ ≫ (out(MX(Y,k,degA))).left : (OnBase F).X.toSchPseudofunctor ⟶ (pt₀).X.toSchPseudofunctor) ≅
          z.left ≫ (pt₀).toBase),
      ∀ D : RelativeDmCotangentPresentation z.left,
      ∃ (B : RelativePerfectObstructionTheory (X := (OnBase F).X) (Y := schemeStack base)
          z.left hF.1 parts.hA.1)
        (H : BehrendFantechiConeWitness hF parts.hA z B parts.r₁ parts.r₀)
        (R : Retract (DerivedCategory.Q.obj B.resolution : DerivedCategory (DifferentialStackModules (OnBase F).X)) ((dmStackDerivedPullback i₀ dmM(Y,k,degA) hF.1).obj E.E)),
        B.presentation = D ∧
        behrendFantechiVirtualClass hF parts.hA z B H =
          behrendFantechiVirtualClass hF parts.hA out(F) parts.O parts.H ∧
        R.r ≫ R.i = derivedWeightProjector 1 F hF.1 _ e₁ 1 ∧
        let φ := (dmStackDerivedPullback i₀ dmM(Y,k,degA) hF.1).map E.underlying.morphism ≫
          (RelativeDmCotangentDescent dmM(Y,k,degA) hF.1 parts.hA.1 parts.hA.1 M(Y,k,degA).toBase z.left i₀
            (𝟙 _) cell E.underlying.presentation B.presentation).val
        B.morphism = R.i ≫ φ ∧ R.r ≫ R.i ≫ φ = φ ) ∧
    ∀ {Q : StackOver base} (hQ : IsSeparatedDMFiniteType Q)
    (w : StackOver.Hom Q (OnBase F))
    (u₀ : StackInGroupoids.Hom Q.X (groupSchemeActionProduct G.X Q).X),
    u₀.vcomp (actFst (G := G.X) Q.toBase) =
      Q.toBase.vcomp (schemeStackMap (MonObj.one (X := G.X)).left) →
    ∀ (sQ : StackInGroupoids.Hom Q.X (groupSchemeActionProduct G.X Q).X),
    sQ ≫ₛ actFst (G := G.X) Q.toBase = Q.toBase ≫ₛ schemeStackMap z₀.left →
    ∀ (hq : sQ ≫ₛ groupSchemeActionProjectionPseudofunctor G.X Q = Pseudofunctor.StrongTrans.id (St Q.X))
    (x : StackOver.Hom Q M(Y,k,degA)) (c : Cell(Q.X,M(Y,k,degA).X; w.left.vcomp i₀, x.left)),
    let tgt := actFst (G := G.X) Q.toBase ≫ₛ schemeStackMap (ρ.left ≫ cover.hom.hom.left)
    let us := @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ hq
    let g₁ := w.left.vcomp ((OnBase F).toBase.vcomp (schemeStackMap z₁.left))
    ∃ V₀, @bigJFixed_section_loops Y k degA Q _ pr[G.X,Q] u₀ sQ us J inferInstance aY tgt x P V₀ ∧
    ∃ v, V₀ v ∧ bigJFixed_series_active P curve hQ x A₀ φ₀ pt hT act α v E.underlying.presentation E.underlying.morphism
      (e₀.hom ≫ A.homotopyFiber.inclusion) U.transitivity (A.homotopyFiber.out ≫ e₀.inv⟦(1 : ℤ)⟧')
      F hF.1 i₀ w.left c g₁ e₁ e₂ e₃ Θ ∧
    (u₀.vcomp pr[G.X,Q] = Pseudofunctor.StrongTrans.id (St Q.X) →
    ∀ {B C : StackInGroupoids.{0}} (j : StackInGroupoids.Hom Q.X B)
      (pK : StackInGroupoids.Hom B C) (projA : StackInGroupoids.Hom C (OnBase F).X)
      (_ : Cell(Q.X,(OnBase F).X; w.left, (j.vcomp pK).vcomp projA)),
    ∀ (i : Fin k) (κ : Fin 1 →₀ ℤ), up[κ] = parts.weight i →
    BigJFixedSurvivor (x.left.vcomp P.p) v curve.b i
      (PB j (PB pK (PB projA (parts.line i))))
      (fun R y => (Scheme.Γ.map (((Q.toBase.vcomp (schemeStackMap z₀.left)).app
        ⟨op (Spec R)⟩).toFunctor.obj y).down.as.op) (splitTorusMonomial base κ))) := by
  intro J ρ σ pt aY Z prY hT act α a b cov hp k U D ev comp I parts arms F hF Ac inc G z₁
    i₀ H hTF hGG Res aM₀
  let : ModObj (T₁).X Y.over := liftedTorusModObj Y.over
  let : ModObj (T₁).X Y.over := CategoryTheory.Mod.scalarRestriction δ.hom.hom Y.over
  let _conn : ConnectedSpace (StackPoints (OnBase F).X) := bigJFixed_cap_connected I.isComponent
  have hc' := degreeStableMap_strictCoherentComparison Y T₁ hTor k degA
  have arms' := arms
  dsimp only at arms'
  erw [torusStableMapPostcompositionAction_descendedAction Y T₁ hTor k degA] at arms' hc'
  erw [← CoherentGroupPresheafAction.restrictGroup_yonedaGrp_id T₁
    (degreeStableMapCoherentAction Y T₁ hTor k degA)] at hc'
  refine arms'.elim fun actS h => h.elim fun hs h => h.elim fun mu h => h.elim fun E h => ?_
  refine h.elim fun r₁ h => h.elim fun r₀ h => h.elim fun x h => h.elim fun lines h =>
    h.elim fun coh h => ?_
  have abs := BigJAssembly.ArmComparison.joint (F := F) (hF := hF) (X := MX(Y,k,degA))
    (hX := U.isDM.1) (A := Ac) (act := aM₀) (α := inc) (mu := mu) (ar := parts)
    hs E coh τ _ h.2.2.2.2
  refine abs.elim fun θ r => r.2.elim fun desc d => ?_
  have cov' := (bigJFixed_target_covers_iff ..).mp cov τ δ hc
  refine cov'.2.elim fun s₀ t => t.elim fun hs₀ t => t.elim fun p₀ t =>
    t.elim fun P₀ t => t.elim fun hGY t => t.elim fun hGS t => t.elim fun β t => ?_
  have family := bigJFixed_series_arm comparison (Y := Y) (k := k) («Δ» := degA) hTor F Ac inc
    (degreeStableMapStrictSliceAction Y T₁ hTor k degA) θ r.1 ρ
    hc' hs E h.1 A₀ s₀ hs₀ p₀ P₀ hK φ₀
    hGY hGS pt hT act α a b hF.1 desc d.1 β t.1 δ.hom.hom aY cov'.1
  refine ⟨actS,hs,mu,E,desc,?_⟩
  refine family.elim fun P f => f.elim fun curve f => f.elim fun hf f => f.elim fun U' f =>
    f.elim fun A f => f.elim fun ha f => f.elim fun e₀ f => f.elim fun hr f =>
    f.elim fun e₂ f => f.elim fun e₃ f => f.elim fun Θ f => ?_
  refine ⟨P,curve,hf,U',A,ha,e₀,hr,e₂,e₃,Θ,d.2.1,d.2.2.1,d.2.2.2.1,d.2.2.2.2,?_⟩
  intro Q hQ w u₀ hu sQ hq hq' x' c tgt us g₁
  obtain ⟨sF,hsF,hfst⟩ := bigJFixed_point_section (OnBase F) G.X z₁
  have sep := (bigJFixed_point_separates z₀ hz).2 τ hτ
  rw [Category.assoc z₀,Category.assoc z₀] at sep
  have par := bigJFixed_family_parameter (Iso₀) τ δ cover hc w ic(T₁,F,MX(Y,k,degA),Ac,inc)
  have hout := f (G₀ := G) σ z₀ sF hfst hsF sep t.2 hp hQ w u₀ hu sQ hq hq' x' c tgt par.1
  refine hout.elim fun V h => h.2.elim fun v r => ⟨V,h.1,v,r.1,r.2,?_⟩
  intro hu' B C j pK projA hw i κ hκ
  have ht : (ρ ≫ τ.hom.hom).left ≫ δ.hom.hom.left = ρ.left ≫ cover.hom.hom.left := by
    change ((ρ ≫ τ.hom.hom) ≫ δ.hom.hom).left = (ρ ≫ cover.hom.hom).left
    rw [Category.assoc,show τ.hom.hom ≫ δ.hom.hom = cover.hom.hom from
      congrArg (fun u => u.hom.hom) hc]
  exact bigJFixed_survivor_positive Y hTor m degA ev I parts τ arms curve j pK projA w hw
    u₀ hu hu' aY δ.hom.hom cov'.1 tgt (congrArg (fun f => actFst (G := G.X) Q.toBase ≫ₛ schemeStackMap f) ht)
    sQ us x' (whiskerLeftIso (B := SchPseudofunctor.{0}) w.left I.overEvaluation.symm ≪≫ c)
    V h.1 _ hq v r.1 i κ hκ
end HodgeAtoms.Stack

