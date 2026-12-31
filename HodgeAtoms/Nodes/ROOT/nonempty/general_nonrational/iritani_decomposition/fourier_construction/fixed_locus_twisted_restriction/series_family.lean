module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_active
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_active.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_equiv.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.source_face
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.domain_loop.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cartesian_actual
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixing_orbit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_relative
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_actions

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_pointwise
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_pointwise.api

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
local notation "MX(" Y "," k "," Δ ")" =>
    (show FppfSliceStack base from
      letI := degreeStableMapProperty_isClosed Y k Δ
      ⟨(degreeStableMapProperty Y k Δ).fullsubcategory,
        HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y k Δ,
        HilbertGraph.homologicalDegreeComponent_isStack.{0} Y k Δ⟩)


open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
local infixr:80 " ≫ₛ " => Pseudofunctor.StrongTrans.vcomp

local notation "aM(" X "," s ")" => sliceExtensionDmStackGroupAction (X).property.1 (X).property.2 s
local notation "ic(" T "," F "," X "," A "," inc ")" =>
  coherentActionUnderlyingMap T F (trivialCoherentAction (yonedaGrp.obj T) (F).val) X A inc

attribute [local irreducible] instCategoryDerivedCategory

/-- A comparison at every compatible loop gives a single family of
descents whose section pairing realizes all three marked actions. -/
theorem bigJFixed_series_family
    {Y : SmoothProjectiveComplexVariety} {k : ℕ} {Δ : H₂(Y)}
    (P : PrestableTheory Y k Δ) (μ : P.CurveModel)
    (T : Grp (Over base)) [Flat T.X.hom]
    (F : FppfSliceStack base)
    (Ac : CoherentGroupPresheafAction (yonedaGrp.obj T) MX(Y,k,Δ).val)
    (inc : (trivialCoherentAction (yonedaGrp.obj T) F.val).action ⟶ Ac.action)
    (s : StrictSliceGroupAction T MX(Y,k,Δ).val)
    (θ : Cell((groupSchemeActionProduct T.X (OnBase MX(Y,k,Δ))).X, (OnBase MX(Y,k,Δ)).X;
      (coherentActionMorphism Ac).left,
      (sliceExtensionDmStackGroupAction MX(Y,k,Δ).property.1 MX(Y,k,Δ).property.2 s).smul))
    (_hθ : IsStrictCoherentActionComparison Ac s
      (sliceExtensionDmStackGroupAction MX(Y,k,Δ).property.1 MX(Y,k,Δ).property.2 s).smul θ)
    (ρ : (Tor).X ⟶ T.X) [IsMonHom ρ]
    {p' : St M(Y,k,Δ).X ⟶ St P.B} {ψ : (show St M(Y,k,Δ).X ⟶ St P.B from P.p) ≅ p'}
    {actY : DmStackGroupAction (G := T.X) (schemeStack Y.scheme) (schemeStackMap Y.structureMap)}
    {hi : aM(MX(Y,k,Δ),s).smul.vcomp p' = (pr[T.X,M(Y,k,Δ)]).vcomp p'}
    (pack : TwoFiberProductActionPackage (M := M(Y,k,Δ)) (B := P.B) (C := P.C) P.p p' P.q ψ aM(MX(Y,k,Δ),s) hi)
    {actB : DmStackGroupAction (G := T.X) P.B P.theory.b}
    (t : DmStackGroupAction (G := T.X) P.C P.theory.h)
    (ht : t.smul = pr[T.X,⟨P.C,P.theory.h⟩])
    (hGM : IsDeligneMumford (groupSchemeActionProduct T.X M(Y,k,Δ)).X)
    (mF : EquivariantDmStackMorphism Us(P.p,P.q) (schemeStack Y.scheme) (fst(P.p,P.q).vcomp M(Y,k,Δ).toBase)
      (schemeStackMap Y.structureMap) P.theory.F pack.action actY)
    (hb : actB.smul = pr[T.X,⟨P.B,P.theory.b⟩])
    (hf : M(Y,k,Δ).toBase = P.p.vcomp P.theory.b)
    {actS : DmStackGroupAction (G := T.X) (Base(base)).X (Base(base)).toBase}
    {m : EquivariantDmStackMorphism M(Y,k,Δ).X (Base(base)).X M(Y,k,Δ).toBase (Base(base)).toBase M(Y,k,Δ).toBase aM(MX(Y,k,Δ),s) actS}
    (hV : IsAlgebraicStack (groupSchemeActionProduct T.X (Base(base))).X)
    (E : EquivariantPerfectObstructionTheory (X := M(Y,k,Δ)) (Y := Base(base)) m P.theory.hM (SDM base).isAlgebraicStack hGM hV inferInstance)
    (presM : RelativeDmCotangentPresentation m.onProduct)
    (U : StackCotangentTransitivityForComposite P.p P.theory.b P.theory.hM P.theory.hB (SDM base).isAlgebraicStack P.theory.pot.presentation
      (hf ▸ E.underlying.presentation))
    (A : StableMapAbsoluteObstructionTheory P.p P.theory.b M(Y,k,Δ).toBase hf P.theory.hM P.theory.hB (SDM base).isAlgebraicStack P.theory.pot E.underlying.presentation U)
    (e₀ : E.E ≅ A.homotopyFiber.fiber)
    (dE : EquivariantActionGroupoidDescent base T.X P.theory.hM aM(MX(Y,k,Δ),s) (DerivedCategory.Q.obj P.theory.pot.resolution)
      hGM (smallEtaleHasDerivedCategory _) E.linearization.hTriple (smallEtaleHasDerivedCategory _))
    (src : IsMarkedPostcompositionSource T hGM E.linearization.hTriple P.theory pack.projection mF dE)
    (hF : IsDeligneMumford (OnBase F).X)
    (hc : HasChangeGroupCells (X := MX(Y,k,Δ)) ρ ic(T,F,MX(Y,k,Δ),Ac,inc) aM(MX(Y,k,Δ),s) (coherentFixingCell T F MX(Y,k,Δ) Ac inc) θ)
    (A₀ : RelativeDmCotangentPresentation (schemeStackMap Y.structureMap))
    (s₀ : DmStackGroupAction (G := T.X) Base(base).X Base(base).toBase)
    (hs₀ : s₀.smul = pr[T.X,Base(base)])
    (p₀ : EquivariantDmStackMorphism (schemeStack Y.scheme) Base(base).X (schemeStackMap Y.structureMap) Base(base).toBase
      (schemeStackMap Y.structureMap) actY s₀)
    (P₀ : RelativeDmCotangentPresentation p₀.onProduct)
    {K : D[schemeStack Y.scheme]} (hK : IsBundleComplex K)
    (φ₀ : K ≅ A₀.cotangentObject (SDM Y.scheme) (SDM base).isAlgebraicStack)
    (hGY : IsDeligneMumford (groupSchemeActionProduct T.X ⟨schemeStack Y.scheme,schemeStackMap Y.structureMap⟩).X)
    (hGS : IsAlgebraicStack (groupSchemeActionProduct T.X Base(base)).X)

    {J : Over base} (pt : Over.mk (𝟙 base) ⟶ J)
      (hT : IsDeligneMumford (groupSchemeActionProduct J YS(Y)).X)
      (act : StackInGroupoids.Hom (groupSchemeActionProduct J YS(Y)).X (schemeStack Y.scheme))
      (α : (dmStackDerivedPullback act (SDM Y.scheme) hT).obj (complexDual K) ⟶
        (dmStackDerivedPullback pr[J,YS(Y)] (SDM Y.scheme) hT).obj (complexDual K))
      (a : StackInGroupoids.Hom (schemeStack Y.scheme) (schemeStack Y.scheme))
      (b : (dmStackDerivedPullback a (SDM Y.scheme) (SDM Y.scheme)).obj (complexDual K) ⟶
        (dmStackDerivedPullback (Pseudofunctor.StrongTrans.id (St (schemeStack Y.scheme)))
          (SDM Y.scheme) (SDM Y.scheme)).obj (complexDual K)) :
    let Z : StackOver base := ⟨schemeStack Y.scheme, schemeStackMap Y.structureMap⟩
    let pZ : St (groupSchemeActionProduct T.X Z).X ⟶ St (schemeStack Y.scheme) := pr[T.X,Z]
    let PY := dmStackDerivedPullback pZ (SDM Y.scheme) hGY
    let AY := dmStackDerivedPullback actY.smul (SDM Y.scheme) hGY
    let lin : PY.obj K ≅ AY.obj K := PY.mapIso φ₀ ≪≫ dmCotangentTorusLinearization
      (X := Z) (Y := Base(base)) (G := T.X) (f := schemeStackMap Y.structureMap) (actX := actY) (actY := s₀)
      p₀ (SDM Y.scheme) (SDM base).isAlgebraicStack hGY hGS A₀ P₀ inferInstance ≪≫ AY.mapIso φ₀.symm
    ∀ β : AY.obj (complexDual K) ⟶ PY.obj (complexDual K),
      β ≫ dualPullback (SDM Y.scheme) hGY pZ K = dualPullback (SDM Y.scheme) hGY actY.smul K ≫ complexDualMap lin.hom →
    let G := Tor
    let i₀ := ic(T,F,MX(Y,k,Δ),Ac,inc).left
    let H := dmStackDerivedPullback i₀ P.theory.hM hF
    let hTF := groupSchemeActionProduct_isDeligneMumford G (OnBase F) hF
    let hGG := groupSchemeActionTriple_isDeligneMumford G (OnBase F) hF
    let V := DerivedCategory.Q.obj P.theory.pot.resolution
    let C₀ := E.underlying.presentation.cotangentObject P.theory.hM (SDM base).isAlgebraicStack
    let dK := (dmCotangentActionDescent (X := M(Y,k,Δ)) (Y := Base(base)) (actX := aM(MX(Y,k,Δ),s)) (actY := actS)
      (f := M(Y,k,Δ).toBase) m P.theory.hM (SDM base).isAlgebraicStack hGM hV E.underlying.presentation presM inferInstance E.linearization.hTriple)
    bigJFixed_series_pointwise (M := M(Y,k,Δ)) T ψ hi P.theory hGM hf (SDM base).isAlgebraicStack hV E presM U A e₀ dE →
    let Res := fun N : DerivedCategory (DifferentialStackModules M(Y,k,Δ).X) =>
      EquivariantActionGroupoidDescent base G.X hF (trivialDmStackGroupAction G F)
        (H.obj N) hTF (smallEtaleHasDerivedCategory _) hGG (smallEtaleHasDerivedCategory _)
    ∀ (e₁ : Res E.E),
      IsChangeGroupDescent ρ F MX(Y,k,Δ) ic(T,F,MX(Y,k,Δ),Ac,inc) aM(MX(Y,k,Δ),s) (coherentFixingCell T F MX(Y,k,Δ) Ac inc) θ P.theory.hM hF hGM hTF E.E E.sourceDescent.descentIso e₁.descentIso →
    ∃ (e₂ : Res V) (e₃ : Res C₀), ∃ Θ,
      IsChangeGroupDescent ρ F MX(Y,k,Δ) ic(T,F,MX(Y,k,Δ),Ac,inc) aM(MX(Y,k,Δ),s) (coherentFixingCell T F MX(Y,k,Δ) Ac inc) θ P.theory.hM hF hGM hTF V dE.descentIso e₂.descentIso ∧
      IsChangeGroupDescent ρ F MX(Y,k,Δ) ic(T,F,MX(Y,k,Δ),Ac,inc) aM(MX(Y,k,Δ),s) (coherentFixingCell T F MX(Y,k,Δ) Ac inc) θ P.theory.hM hF hGM hTF C₀ dK.descentIso e₃.descentIso ∧
    ∀ {L : Over base} [GrpObj L] (δ : T.X ⟶ L)
    (aY : DmStackGroupAction (G := L) (schemeStack Y.scheme) (schemeStackMap Y.structureMap)),
    actY.smul = (groupSchemeActionProductChangeGroup δ YS(Y)).vcomp aY.smul →
    ∀ {G₀ : Grp (Over base)} (σ : G₀.X ⟶ G.X) [IsMonHom σ] (z₀ : Over.mk (𝟙 base) ⟶ G₀.X)
    (sF : StackInGroupoids.Hom (OnBase F).X (groupSchemeActionProduct G.X (OnBase F)).X),
    let z₁ := z₀ ≫ σ
    sF ≫ₛ actFst (G := G.X) (OnBase F).toBase =
      (OnBase F).toBase ≫ₛ schemeStackMap z₁.left →
    sF ≫ₛ groupSchemeActionProjectionPseudofunctor G.X (OnBase F) =
      Pseudofunctor.StrongTrans.id (OnBase F).X.toSchPseudofunctor →
    (∀ χ : TauCeti.SplitTorus.characterGroup (Fin 1), χ ≠ 1 →
      IsUnit ((Scheme.Γ.map z₁.left.op) (splitTorusMonomial base χ) - 1)) →
      bigJFixed_target_point (SDM Y.scheme) hGY pZ actY.smul
        (actFst (G := T.X) Z.toBase) (Z.toBase.vcomp (schemeStackMap (z₁.left ≫ ρ.left))) (complexDual K) β a b →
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
    let h := (groupSchemeActionProductChangeGroup ρ (OnBase F)).vcomp (groupSchemeActionProductMap T.X ic(T,F,MX(Y,k,Δ),Ac,inc)).left
    ((l ≫ₛ h).vcomp (actFst (G := T.X) M(Y,k,Δ).toBase)).vcomp (schemeStackMap δ.left) = tgt →
    let us := @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ hq
    let g₁ := w.left.vcomp ((OnBase F).toBase.vcomp (schemeStackMap z₁.left))
    ∃ V₀, bigJFixed_section_loops pr[G₀.X,Q] u₀ us aY tgt x P V₀ ∧
    ∃ v, V₀ v ∧ bigJFixed_series_active P μ hQ x A₀ φ₀ pt hT act α v E.underlying.presentation E.underlying.morphism
      (e₀.hom ≫ A.homotopyFiber.inclusion) U.transitivity (A.homotopyFiber.out ≫ e₀.inv⟦(1 : ℤ)⟧')
      F hF i₀ w.left c g₁ e₁ e₂ e₃ Θ := by
  intro Z pZ PY AY lin β hb₀ G i₀ H hTF hGG V C₀ dK mark Res e₁ he₁
  let i := ic(T,F,MX(Y,k,Δ),Ac,inc)
  let fix := coherentFixingCell T F MX(Y,k,Δ) Ac inc
  let actM := aM(MX(Y,k,Δ),s)
  refine (bigJFixed_series_actions (X := MX(Y,k,Δ)) T actM P.theory.hM hGM E.linearization.hTriple
    E.sourceDescent dE dK ρ F i fix θ hF hc e₁ he₁).elim fun e₂ he => ?_
  refine he.elim fun e₃ he' => ?_
  have fam := bigJFixed_cartesian_actual P μ T pack hGM E.linearization.hTriple mF dE src
    A₀ s₀ hs₀ p₀ P₀ hK φ₀ hGY hGS pt hT act α a b β hb₀
  refine fam.elim fun Θ testΘ => ⟨e₂,e₃,Θ,he'.1,he'.2.1,?_⟩
  intro L hL δ aY ha G₀ σ hσ z₀ sF z₁ fstF sndF hz hz₁ hp Q hQ w u₀ hu sQ fstQ hq x c tgt l h hg us g₁
  have src₀ := bigJFixed_fixing_orbit P T F Ac inc s θ _hθ ρ σ w u₀ hu z₀ sQ sF fstQ hq fstF sndF
    x c ψ hi pack aY actY δ ha mF tgt hg
  refine src₀.elim fun V₀ hV₀ => ⟨V₀,hV₀.1,?_⟩
  refine hV₀.2.elim fun v hv => ⟨v,hv.1,?_⟩
  let ue := @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ sndF
  have test := he'.2.2 z₁ sF ue fstF hz hQ.1 w.left x.left c
  have hj := test.1.trans ((Category.assoc (obj := StackInGroupoids.{0}) x.left M(Y,k,Δ).toBase
      (schemeStackMap (z₁.left ≫ ρ.left))).symm.trans
    (congrArg (fun k => Pseudofunctor.StrongTrans.vcomp k (schemeStackMap (z₁.left ≫ ρ.left))) (Over.w x)))
  have orb := testΘ hQ x _ _ _ (z₁ ≫ ρ) hj v hv.2 hz₁ hp
  have hmark := (bigJFixed_series_pointwise_iff ..).mp mark hQ.1 _ x.left _ _ (z₁ ≫ ρ) test.1 v hv.2
  have hface := bigJFixed_source_face (M := M(Y,k,Δ)) T pack P.theory t ht mF hGM
    E.linearization.hTriple hb hf dE src hQ.1 _ x.left _ _ (z₁ ≫ ρ) test.1
    (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) (x.left.vcomp P.p)).symm v
    ((bigJFixed_domain_loop_iff ..).mp hv.2)
  refine (bigJFixed_series_active_iff ..).mpr ⟨_,_,_,_,hmark,?_,orb,test.2.1,test.2.2.1,test.2.2.2⟩
  exact (bigJFixed_series_equiv_iff ..).mpr hface

end HodgeAtoms.Stack
