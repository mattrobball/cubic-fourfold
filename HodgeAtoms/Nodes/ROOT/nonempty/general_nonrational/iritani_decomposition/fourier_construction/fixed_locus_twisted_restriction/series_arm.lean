module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.prestable_trivial
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_comparison.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_prestable
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_changes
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
  algebraicSpace_isDeligneMumford (Spaces.AlgSpace.ofScheme.obj T)

attribute [-instance] HodgeAtoms.Stack.smallSheafModuleDerivedCategory_dm_derived_base_change_comparison
attribute [local irreducible] groupSchemeActionProjectionPseudofunctor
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
local notation "MX(" Y "," k "," Δ ")" =>
    (
      ⟨(degreeStableMapProperty Y k Δ).fullsubcategory,
        HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y k Δ,
        HilbertGraph.homologicalDegreeComponent_isStack.{0} Y k Δ⟩ : FppfSliceStack base)


open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
local infixr:80 " ≫ₛ " => Pseudofunctor.StrongTrans.vcomp

local notation "aM(" X "," s ")" => sliceExtensionDmStackGroupAction (X).property.1 (X).property.2 s
local notation "ic(" T "," F "," X "," A "," inc ")" =>
  coherentActionUnderlyingMap T F (trivialCoherentAction (yonedaGrp.obj T) (F).val) X A inc


open scoped MonObj
attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin 1))
local notation "h₀" => (schemeStack_isDeligneMumford base).isAlgebraicStack
local notation "dmM(" Y "," k "," Δ ")" => (stableMapDMRealization_properties.{0} Y k Δ).2.2.2.1
local notation "dmG(" Y "," k "," Δ ")" =>
  groupSchemeActionProduct_isDeligneMumford T₁ M(Y,k,Δ) dmM(Y,k,Δ)
local notation "algV" => (groupSchemeActionProduct_isDeligneMumford T₁ Base(base) (schemeStack_isDeligneMumford base)).isAlgebraicStack

variable (comparison : bigJFixed_series_comparison)
    {Y : SmoothProjectiveComplexVariety} {k : ℕ} {Δ : H₂(Y)}
    (hTor : IsSplitTorusOver T₁) [ModObj (T₁).X Y.over]
    (F : FppfSliceStack base)
    (Ac : CoherentGroupPresheafAction (yonedaGrp.obj T₁) MX(Y,k,Δ).val)
    (inc : (trivialCoherentAction (yonedaGrp.obj T₁) F.val).action ⟶ Ac.action)
    (s : StrictSliceGroupAction T₁ MX(Y,k,Δ).val)
    (θ : Cell((groupSchemeActionProduct (T₁).X (OnBase MX(Y,k,Δ))).X, (OnBase MX(Y,k,Δ)).X;
      (coherentActionMorphism Ac).left,
      (sliceExtensionDmStackGroupAction MX(Y,k,Δ).property.1 MX(Y,k,Δ).property.2 s).smul))
    (_hθ : IsStrictCoherentActionComparison Ac s
      (sliceExtensionDmStackGroupAction MX(Y,k,Δ).property.1 MX(Y,k,Δ).property.2 s).smul θ)
    (ρ : (Tor).X ⟶ (T₁).X) [IsMonHom ρ]
    (hc : HasStrictCoherentComparison MX(Y,k,Δ) Ac s aM(MX(Y,k,Δ),s))
    {actS : DmStackGroupAction (G := (T₁).X) (Base(base)).X (Base(base)).toBase}
    {m : EquivariantDmStackMorphism M(Y,k,Δ).X (Base(base)).X M(Y,k,Δ).toBase (Base(base)).toBase M(Y,k,Δ).toBase aM(MX(Y,k,Δ),s) actS}
    (hs : actS.smul = pr[(T₁).X,Base(base)])

    (E : EquivariantPerfectObstructionTheory (X := M(Y,k,Δ)) (Y := Base(base)) m dmM(Y,k,Δ) h₀ dmG(Y,k,Δ) algV inferInstance)
    (marked : IsMarkedNaturalStableMapObstructionTheory Y T₁ hTor (𝟙 T₁) k Δ E)

    (A₀ : RelativeDmCotangentPresentation (schemeStackMap Y.structureMap))
    (s₀ : DmStackGroupAction (G := (T₁).X) Base(base).X Base(base).toBase)
    (hs₀ : s₀.smul = pr[(T₁).X,Base(base)])
    (p₀ : EquivariantDmStackMorphism (schemeStack Y.scheme) Base(base).X (schemeStackMap Y.structureMap) Base(base).toBase
      (schemeStackMap Y.structureMap) (schemeTargetAction T₁ Y.over).choose s₀)
    (P₀ : RelativeDmCotangentPresentation p₀.onProduct)
    {K : D[schemeStack Y.scheme]} (hK : IsBundleComplex K)
    (φ₀ : K ≅ A₀.cotangentObject (SDM Y.scheme) (SDM base).isAlgebraicStack)
    (hGY : IsDeligneMumford (groupSchemeActionProduct (T₁).X ⟨schemeStack Y.scheme,schemeStackMap Y.structureMap⟩).X)
    (hGS : IsAlgebraicStack (groupSchemeActionProduct (T₁).X Base(base)).X)

    {J : Over base} (pt : Over.mk (𝟙 base) ⟶ J)
      (hT : IsDeligneMumford (groupSchemeActionProduct J YS(Y)).X)
      (act : StackInGroupoids.Hom (groupSchemeActionProduct J YS(Y)).X (schemeStack Y.scheme))
      (α : (dmStackDerivedPullback act (SDM Y.scheme) hT).obj (complexDual K) ⟶
        (dmStackDerivedPullback pr[J,YS(Y)] (SDM Y.scheme) hT).obj (complexDual K))
      (a : StackInGroupoids.Hom (schemeStack Y.scheme) (schemeStack Y.scheme))
      (b : (dmStackDerivedPullback a (SDM Y.scheme) (SDM Y.scheme)).obj (complexDual K) ⟶
        (dmStackDerivedPullback (Pseudofunctor.StrongTrans.id (St (schemeStack Y.scheme)))
          (SDM Y.scheme) (SDM Y.scheme)).obj (complexDual K))
include comparison _hθ hc hs marked hs₀ hK
/-- Keep the three actions, their arbitrary scalar tests and the absolute squares
on a single prestable model of an arm. -/
theorem bigJFixed_series_arm
    (hF : IsDeligneMumford (OnBase F).X) :
    let G := Tor
    let sep := fun (z₁ : Over.mk (𝟙 base) ⟶ G.X) => (∀ χ : TauCeti.SplitTorus.characterGroup (Fin 1), χ ≠ 1 →
      IsUnit ((Scheme.Γ.map z₁.left.op) (splitTorusMonomial base χ) - 1))
    let i₀ := ic(T₁,F,MX(Y,k,Δ),Ac,inc).left
    let H := dmStackDerivedPullback i₀ dmM(Y,k,Δ) hF
    let hTF := groupSchemeActionProduct_isDeligneMumford G (OnBase F) hF
    let hGG := groupSchemeActionTriple_isDeligneMumford G (OnBase F) hF
    let Res := fun N : DerivedCategory (DifferentialStackModules M(Y,k,Δ).X) =>
      EquivariantActionGroupoidDescent base G.X hF (trivialDmStackGroupAction G F)
        (H.obj N) hTF (smallEtaleHasDerivedCategory _) hGG (smallEtaleHasDerivedCategory _)
    ∀ (e₁ : Res E.E),
      IsChangeGroupDescent ρ F MX(Y,k,Δ) ic(T₁,F,MX(Y,k,Δ),Ac,inc) aM(MX(Y,k,Δ),s) (coherentFixingCell T₁ F MX(Y,k,Δ) Ac inc) θ dmM(Y,k,Δ) hF dmG(Y,k,Δ) hTF E.E E.sourceDescent.descentIso e₁.descentIso →

    let Z : StackOver base := ⟨schemeStack Y.scheme, schemeStackMap Y.structureMap⟩
    let pZ : St (groupSchemeActionProduct (T₁).X Z).X ⟶ St (schemeStack Y.scheme) := pr[(T₁).X,Z]
    let PY := dmStackDerivedPullback pZ (SDM Y.scheme) hGY
    let AY := dmStackDerivedPullback (schemeTargetAction T₁ Y.over).choose.smul (SDM Y.scheme) hGY
    let lin : PY.obj K ≅ AY.obj K := PY.mapIso φ₀ ≪≫ dmCotangentTorusLinearization
      (X := Z) (Y := Base(base)) (G := (T₁).X) (f := schemeStackMap Y.structureMap) (actX := (schemeTargetAction T₁ Y.over).choose) (actY := s₀)
      p₀ (SDM Y.scheme) (SDM base).isAlgebraicStack hGY hGS A₀ P₀ inferInstance ≪≫ AY.mapIso φ₀.symm
    ∀ β : AY.obj (complexDual K) ⟶ PY.obj (complexDual K),
      β ≫ dualPullback (SDM Y.scheme) hGY pZ K = dualPullback (SDM Y.scheme) hGY (schemeTargetAction T₁ Y.over).choose.smul K ≫ complexDualMap lin.hom →
    ∀ {L : Over base} [hL : GrpObj L] (δ : (T₁).X ⟶ L)
    (aY : DmStackGroupAction (G := L) (schemeStack Y.scheme) (schemeStackMap Y.structureMap)),
    (schemeTargetAction T₁ Y.over).choose.smul = (groupSchemeActionProductChangeGroup δ YS(Y)).vcomp aY.smul →
    ∃ (P : PrestableTheory Y k Δ) (curve : P.CurveModel)
    (hf : M(Y,k,Δ).toBase = P.p.vcomp P.theory.b)
    (U : StackCotangentTransitivityForComposite P.p P.theory.b P.theory.hM P.theory.hB h₀ P.theory.pot.presentation
      (hf ▸ E.underlying.presentation))
    (A : StableMapAbsoluteObstructionTheory P.p P.theory.b M(Y,k,Δ).toBase hf P.theory.hM P.theory.hB h₀ P.theory.pot E.underlying.presentation U)
    (_ha' : E.underlying.presentation.base = schemeStackSmoothAtlas base)
    (e₀ : E.E ≅ A.homotopyFiber.fiber)
    (_hr₀ : HEq E.underlying.morphism (e₀.hom ≫ A.morphism)),
    ∃ (e₂ : Res (DerivedCategory.Q.obj P.theory.pot.resolution)) (e₃ : Res (E.underlying.presentation.cotangentObject P.theory.hM h₀)), ∃ Θ,
    ∀ {G₀ : Grp (Over base)} (σ : G₀.X ⟶ G.X) [IsMonHom σ] (z₀ : Over.mk (𝟙 base) ⟶ G₀.X)
    (sF : StackInGroupoids.Hom (OnBase F).X (groupSchemeActionProduct G.X (OnBase F)).X),
    let z₁ := z₀ ≫ σ
    sF ≫ₛ actFst (G := G.X) (OnBase F).toBase =
      (OnBase F).toBase ≫ₛ schemeStackMap z₁.left →
    sF ≫ₛ groupSchemeActionProjectionPseudofunctor G.X (OnBase F) =
      Pseudofunctor.StrongTrans.id (OnBase F).X.toSchPseudofunctor →
    sep z₁ →
      bigJFixed_target_point (SDM Y.scheme) hGY pZ (schemeTargetAction T₁ Y.over).choose.smul
        (actFst (G := (T₁).X) Z.toBase) (Z.toBase.vcomp (schemeStackMap (z₁.left ≫ ρ.left))) (complexDual K) β a b →
      bigJFixed_target_point (SDM Y.scheme) hT pr[J,YS(Y)] act
        (actFst (G := J) YS(Y).toBase) (YS(Y).toBase.vcomp (schemeStackMap pt.left)) (complexDual K) α a b →
    ∀ {Q : StackOver base} (hQ : IsSeparatedDMFiniteType Q)
    (w : StackOver.Hom Q (OnBase F))
    (u₀ : StackInGroupoids.Hom Q.X (groupSchemeActionProduct G₀.X Q).X),
    u₀.vcomp (actFst (G := G₀.X) Q.toBase) =
      Q.toBase.vcomp (schemeStackMap (MonObj.one (X := G₀.X)).left) →
    ∀ (sQ : StackInGroupoids.Hom Q.X (groupSchemeActionProduct G₀.X Q).X),
    sQ ≫ₛ actFst (G := G₀.X) Q.toBase = Q.toBase ≫ₛ schemeStackMap z₀.left →
    ∀ (hq : sQ ≫ₛ groupSchemeActionProjectionPseudofunctor G₀.X Q = Pseudofunctor.StrongTrans.id (St Q.X))
    (x : StackOver.Hom Q M(Y,k,Δ)) (c : Cell(Q.X,M(Y,k,Δ).X; w.left.vcomp i₀, x.left))
    (tgt : St (groupSchemeActionProduct G₀.X Q).X ⟶ St (schemeStack L.left)),
    let l := (groupSchemeActionProductChangeGroup σ Q).vcomp (groupSchemeActionProductMap G.X w).left
    let h := (groupSchemeActionProductChangeGroup ρ (OnBase F)).vcomp (groupSchemeActionProductMap (T₁).X ic(T₁,F,MX(Y,k,Δ),Ac,inc)).left
    ((l ≫ₛ h).vcomp (actFst (G := (T₁).X) M(Y,k,Δ).toBase)).vcomp (schemeStackMap δ.left) = tgt →
    let us := @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ hq
    let g₁ := w.left.vcomp ((OnBase F).toBase.vcomp (schemeStackMap z₁.left))
    ∃ V₀, @bigJFixed_section_loops Y k Δ Q _ pr[G₀.X,Q] u₀ sQ us L hL aY tgt x P V₀ ∧
    ∃ v, V₀ v ∧ bigJFixed_series_active P curve hQ x A₀ φ₀ pt hT act α v E.underlying.presentation E.underlying.morphism
      (e₀.hom ≫ A.homotopyFiber.inclusion) U.transitivity (A.homotopyFiber.out ≫ e₀.inv⟦(1 : ℤ)⟧')
      F hF i₀ w.left c g₁ e₁ e₂ e₃ Θ := by

  intro G sep i₀ H hTF hGG Res e₁ he₁ Z pZ PY AY lin β hb₀ L hL δ aY ha
  refine (bigJFixed_arm_prestable Y hTor k Δ E marked).elim fun P h₁ => ?_
  refine h₁.elim fun curve h₂ => ?_
  refine h₂.elim fun hf h₃ => ?_
  refine h₃.elim fun U h₄ => ?_
  refine h₄.elim fun A h₅ => ?_
  refine h₅.elim fun e₀ h₆ => ?_
  refine h₆.elim fun dE h₇ => ?_
  have hb := h₇.2.1
  have ha' := h₇.2.2.1
  have hr₀ := h₇.2.2.2.1
  have hi₀ := h₇.2.2.2.2
  refine ⟨P,curve,hf,U,A,ha',e₀,hr₀,?_⟩
  refine h₇.1.elim fun p' r₁ => ?_
  refine r₁.elim fun ψ r₂ => ?_
  refine r₂.elim fun hi r₃ => ?_
  refine r₃.elim fun pack r₄ => ?_
  refine r₄.elim fun mF src => ?_
  have cells := bigJFixed_arm_changes hc _hθ G ρ F inc
  let presM := RelativeDmCotangentPresentation.ofSmoothAtlas (f := m.onProduct)
    dmG(Y,k,Δ) algV (Classical.choice (algV).nonempty_smoothAtlas)
  have actions := P.trivialActions T₁ hb
  refine actions.1.elim fun actB hB => ?_
  refine actions.2.elim fun t ht => ?_
  have mark := (bigJFixed_series_comparison_iff.mp comparison) (M := M(Y,k,Δ))
    T₁ pack P.theory t ht mF dmG(Y,k,Δ) hB hf hs h₀ algV E presM U A ha' e₀ hr₀ dE src hi₀
  have family := bigJFixed_series_family P curve T₁ F Ac inc s θ _hθ ρ pack t ht dmG(Y,k,Δ)
    mF hB hf algV E presM U A e₀ dE src hF cells A₀ s₀ hs₀ p₀ P₀ hK φ₀
    hGY hGS pt hT act α a b β hb₀ mark e₁ he₁
  refine family.elim fun e₂ he => ?_
  refine he.elim fun e₃ r => ?_
  refine r.elim fun Θ he' => ⟨e₂,e₃,Θ,?_⟩
  exact he'.2.2 δ aY ha

end HodgeAtoms.Stack
