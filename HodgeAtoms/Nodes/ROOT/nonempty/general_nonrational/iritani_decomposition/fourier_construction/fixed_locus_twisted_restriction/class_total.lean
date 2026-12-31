module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_arm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.assembly_evaluation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_piece
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.domain_amplitude
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_weights
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_rank
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_retract
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_absolute
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.survivor_twist
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.target_covers.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_cap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_holds
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.total_piece
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.component_joint
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_connected
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.weight_summand_perfect
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.equivariant_obstruction_perfect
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

open scoped ZeroObject
open CategoryTheory.Pretriangulated DerivedCategory
local notation "Rk(" hQ "," x "," M ")" => bigJFixed_point_rank hQ x M

/-- The total curve of the big J function at any test over a fixed component whose virtual class is
given by the actual equivariant theory: the loops, the based piece with its operators and its summands
at the trivial character, with a rank which does not depend on the test. When the test is a finite
cover of the component which splits on an étale atlas, the summands form the fixed triangle of a
theory compatible with that of the component. -/
theorem bigJFixed_class_total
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
    let _ : ModObj (T₁).X Y.over := liftedTorusModObj Y.over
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
    let _ : ModObj (T₁).X Y.over := CategoryTheory.Mod.scalarRestriction δ.hom.hom Y.over
    let k := m+1
    let U := stableMapEquivariantChowStack Y T₁ hTor k degA (𝟙 T₁)
    ∀ {D : StackOver base} (ev : StackOver.Hom D U.toStackOver)
      {c : ConnectedComponents (StackPoints D.X)} (I : FixedComponentLocalizationInclusion U ev c),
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
    let aM₀ := (torusStableMapPostcompositionAction Y T₁ hTor k degA).descendedAction
    let Mb := U.toStackOver
    let hSb := (schemeStack_isDeligneMumford base).isAlgebraicStack
    let hGX := groupSchemeActionProduct_isDeligneMumford T₁ Mb U.isDM.1
    let hGS := (groupSchemeActionProduct_isDeligneMumford T₁ pt₀ (schemeStack_isDeligneMumford base)).isAlgebraicStack
    ∀ (actS : DmStackGroupAction (G := (T₁).X) (pt₀).X (pt₀).toBase)
      (_hs : actS.smul = pr[(T₁).X,pt₀])
      (mu : EquivariantDmStackMorphism Mb.X (pt₀).X Mb.toBase (pt₀).toBase Mb.toBase aM₀ actS)
      (E : EquivariantPerfectObstructionTheory (X := Mb) (Y := pt₀) mu U.isDM.1 hSb hGX hGS
        (inferInstance : Flat (T₁).X.hom))
      (_ : IsMarkedNaturalStableMapObstructionTheory Y T₁ hTor (𝟙 T₁) k degA E),
    ∀ {xc : LocalizedEquivariantChow (trivialEquivariantDMStack F hF 1)}
      (coh : CoherentFixedComponentContribution 1 F hF U.stack rfl U.isDM.1 hSb Ac
        (degreeStableMapStrictSliceAction Y T₁ hTor k degA) aM₀ hGX inc E.underlying.presentation
        E.underlying.morphism E.sourceDescent.descentIso (trivialEquivariantDMStack F hF 1) xc)
      (proper : dmFiniteTypeProperStacks.IsProperStack (OnBase F))
      {Mc : Over (Spaces.AlgSpace.ofScheme.obj (Spec (CommRingCat.of ℂ)))}
      (πc : StackOver.Hom (OnBase F) (StackOver.ofAlgSpace Mc))
      (hcs : coarseModuliSpaceDMStack (OnBase F) hF.1 hF.2.1 hF.2.2 Mc.left πc.left)
      (coeff : Localization (equivariantChowDenominators.{0} 1) →+* LaurentPolynomial ℂ)
      (poly : Polynomial (OrdinaryCohomologyRing (complexAlgebraicSpaceRealization.obj Mc) ℂ))
      (word : Module.End (Localization (equivariantChowDenominators.{0} 1))
        (LocalizedEquivariantChow (trivialEquivariantDMStack F hF 1)))
      {f : BigJAssembly.Fixed D c}
      (_ : BigJAssembly.ComponentEvaluation E.sourceDescent coh proper πc hcs coeff poly word I.component
        I.isComponent f)
      (emb : (Fin 1 →₀ ℤ) ↪ (Fin 1 →₀ ℤ))
      (_ : ∀ i, τ ≫ TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ) (Finsupp.embDomain
          (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) (-i)) =
        TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ) (Finsupp.embDomain
          (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) (-(emb i)))),
    ∃ (P : PrestableTheory Y k degA) (curve : P.CurveModel) (rk₀ : ℤ),
    ∀ {Q : StackOver base} (hQ : IsSeparatedDMFiniteType Q)
    (w : StackOver.Hom Q (OnBase F))
    (u₀ : StackInGroupoids.Hom Q.X (groupSchemeActionProduct G.X Q).X),
    u₀.vcomp (actFst (G := G.X) Q.toBase) =
      Q.toBase.vcomp (schemeStackMap (MonObj.one (X := G.X)).left) →
    ∀ (sQ : StackInGroupoids.Hom Q.X (groupSchemeActionProduct G.X Q).X),
    sQ ≫ₛ actFst (G := G.X) Q.toBase = Q.toBase ≫ₛ schemeStackMap z₀.left →
    ∀ (hq : sQ ≫ₛ groupSchemeActionProjectionPseudofunctor G.X Q = Pseudofunctor.StrongTrans.id (St Q.X))
    (x : StackOver.Hom Q M(Y,k,degA)) (_ : Cell(Q.X,M(Y,k,degA).X; w.left.vcomp i₀, x.left))
    (O : RelativeDmCotangentPresentation Q.toBase),
    let tgt := actFst (G := G.X) Q.toBase ≫ₛ schemeStackMap (ρ.left ≫ cover.hom.hom.left)
    let us := @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ hq
    let sI := fun (i : Fin 1 →₀ ℤ) (X : D[Q.X]) => derivedUnitAction (Z := Q.X)
      (dmMonomialEndo (Q.toBase.vcomp (schemeStackMap z₀.left)) i) X
    ∃ V₀, @bigJFixed_section_loops Y k degA Q _ pr[G.X,Q] u₀ sQ us J inferInstance aY tgt x P V₀ ∧
    ∃ v, V₀ v ∧
    ∃ (B : D[Q.X]) (s : B ⟶ B)
      (evs : ∀ (j : Fin k) (t : StackInGroupoids.Hom Q.X (schemeStack Y.scheme)),
        Cell(Q.X,schemeStack Y.scheme; x.left.vcomp (value(Y,k,degA,j).vcomp (schemeStackMap (𝟙 Y.scheme))), t) →
          (B ⟶ (dmStackDerivedPullback t (SDM Y.scheme) hQ.1).obj (complexDual K)))
      (Ft : BigJFixedBasedPiece (O.cotangentObject hQ.1 (SDM base).isAlgebraicStack) B)
      (y : Ft.P ⟶ Ft.P) (Y₀ X₀ : D[Q.X]) (Pf : Retract Y₀ B) (Pt : Retract X₀ Ft.P),
    (∃ ew, bigJFixed_cartesian_orbit hQ (complexDual K) pt hT act α x P curve v B s evs ew ∧
      bigJFixed_based_model hQ A₀ φ₀ P x ew v Ft.t Ft.l Ft.ψ O Ft.p Ft.m) ∧
    Triangle.mk Ft.p Ft.t Ft.m ∈ distTriang D[Q.X] ∧
    complexDualMap s ≫ Ft.ψ = Ft.ψ ≫ Ft.l ∧
    (Ft.p ≫ Ft.l = Ft.p ∧ Ft.t ≫ y = Ft.l ≫ Ft.t ∧ y ≫ Ft.m = Ft.m) ∧
    Epi ((homologyFunctor (DifferentialStackModules Q.X) 0).map Ft.t) ∧
    PerfectAmplitudeComplex Q.X hQ.1 Ft.P ∧
    (∃ K : (etaleLocallyPerfect Q.X.toSchPseudofunctor).FullSubcategory,
      Nonempty (B ≅ (etaleDerivedModuleEquivalence Q.X hQ.1).functor.obj K.obj.obj)) ∧
    bigJFixed_spectral_retract (s - sI 0 B) Pf ∧
    bigJFixed_spectral_retract ((fun v : Ft.P ⟶ Ft.P => v ≫ v)^[2] (y - sI 0 Ft.P)) Pt ∧
    (∀ q : GeometricPoint Q.X, Rk(hQ.1,q,X₀) = rk₀) ∧
    ∀ (f₀ : StackOver.Hom Q f.Z) (_ : HEq w f₀)
      (I : Type) [Fintype I] {V : Scheme.{0}} (v : StackInGroupoids.Hom (schemeStack V) f.Z.X)
      (_ : IsRepresentableWith (HoldsViaSome @Etale) v)
      (_ : IsRepresentableWith (HoldsViaSome @Surjective) v)
      (Sp : SpaceRep f₀.left v)
      (_ : Nonempty (Over.mk (yoneda.map (Sigma.desc fun _ : I => 𝟙 V)) ≅ Over.mk Sp.toBase))
      {D₀ : StackOver base} {t : ℤ} (hD : SmoothAlgebraicStackOfDimension D₀ t)
      (q : StackOver.Hom Q D₀) (a : SmoothAtlas D₀.X.toSchPseudofunctor),
      let P₀ := RelativeDmCotangentPresentation.ofSmoothAtlas (f := q.left) hQ.1 hD.1 a
      ∃ (p₁ : StackOver.Hom Q pt₀) (hf : p₁.left = q.left.vcomp D₀.toBase)
        (E' : RelativePerfectObstructionTheory (X := Q.X) (Y := schemeStack base) p₁.left hQ.1 f.hA.1)
        (_ : BehrendFantechiConeWitness hQ f.hA p₁ E' f.r₁ f.r₀)
        (_ : StackCotangentTransitivityForComposite (X := Q.X) (B := D₀.X) (S := schemeStack base)
          q.left D₀.toBase hQ.1 hD.1 f.hA.1 P₀ (hf ▸ E'.presentation))
        (e₀ : (f₀.left ≫ (StackOver.Hom.mk' f.Z.toBase (fun _ _ => rfl) : StackOver.Hom f.Z pt₀).left :
            Q.X.toSchPseudofunctor ⟶ (schemeStack base).toSchPseudofunctor) ≅
          p₁.left ≫ (𝟙 (schemeStack base) : StackInGroupoids.Hom (schemeStack base) (schemeStack base))),
        f.H.IsBaseChangeCompatible E' f₀.left (𝟙 (schemeStack base)) e₀ ∧
        E'.presentation.base = schemeStackSmoothAtlas base ∧
        ∃ (β : (DerivedCategory.Q.obj E'.resolution : D[Q.X]) ⟶ complexDual Y₀)
          (δ : X₀ ⟶ (shiftFunctor D[Q.X] (1 : ℤ)).obj (DerivedCategory.Q.obj E'.resolution))
          (φ' : (DerivedCategory.Q.obj E'.resolution : D[Q.X]) ⟶ O.cotangentObject hQ.1 (SDM base).isAlgebraicStack),
          Triangle.mk β (complexDualMap Pf.r ≫ (Ft.ψ ≫ Ft.t) ≫ Pt.r) δ ∈ distTriang D[Q.X] ∧
          β ≫ complexDualMap Pf.r ≫ Ft.ψ = φ' ≫ Ft.p ∧
          δ ≫ (shiftFunctor D[Q.X] (1 : ℤ)).map φ' = Pt.i ≫ Ft.m ∧
          IsIso ((DerivedCategory.homologyFunctor (DifferentialStackModules Q.X) 0).map φ') ∧
          ∀ n : ℤ, n = -1 → Epi ((DerivedCategory.homologyFunctor (DifferentialStackModules Q.X) n).map φ') := by
  conv => zeta
  intro hT act α a b cov hp D ev comp I actS hs mu E marked xc coh proper Mc πc hcs coeff poly word f h emb he
  have jt := BigJAssembly.ComponentEvaluation.joint (X := MX(Y,m+1,degA))
    E.sourceDescent coh proper πc hcs coeff poly word I.component I.isComponent h
  refine jt.elim fun θ r => r.elim fun hθ r => r.elim fun desc r => r.elim fun hdesc rest => ?_
  let i₀ := ic(T₁,I.stack,MX(Y,m+1,degA),_,I.equivariant).left
  have fam := bigJFixed_series_cap bigJFixed_series_holds Y hTor m degA z₀ hz cover τ δ hτ hc A₀ hK φ₀
    hT act α a b cov hp ev I actS hs mu E marked θ hθ desc hdesc
  refine fam.elim fun P fm => fm.elim fun curve fm => fm.elim fun hf fm =>
    fm.elim fun U' fm => fm.elim fun A fm => fm.elim fun ha fm => fm.elim fun e₀ fm =>
    fm.elim fun hr fm => fm.elim fun e₂ fm => fm.elim fun e₃ fm => fm.elim fun Θ fam => ?_
  have : ConnectedSpace (StackPoints (OnBase I.stack).X) := bigJFixed_cap_connected I.isComponent
  obtain ⟨rk₀,piece⟩ := bigJFixed_total_piece P curve A₀ φ₀ ((z₀ ≫ (Iso₀).hom.hom.hom) ≫ cover.hom.hom) hT act α E.underlying.presentation
    E.underlying.morphism (e₀.hom ≫ A.homotopyFiber.inclusion) U'.transitivity
    (A.homotopyFiber.out ≫ e₀.inv⟦(1 : ℤ)⟧') I.stack I.isDM.1 i₀ desc e₂ e₃ Θ hK z₀ hz τ emb he
    (fun l => bigJFixed_pulled_summand_perfect P.theory.hM I.isDM.1 i₀ (bigJFixed_obstruction_perfect E.underlying) _ _)
    (fun l => bigJFixed_pulled_summand_perfect P.theory.hM I.isDM.1 i₀
      (bigJFixed_obstruction_perfect P.theory.pot) _ _)
  refine ⟨P,curve,rk₀,fun {Q} hQ w u₀ hu sQ hsQ hq x cl O => ?_⟩
  obtain ⟨V₀,hV,v,hv,act'⟩ := fam hQ w u₀ hu sQ hsQ hq x cl
  obtain ⟨B,s,evs,Ft,y,Y₀,X₀,Pf,Pd,orb,tri,h1,h2,h3,h4,h5,h6,h7,h8,fix⟩ := piece hQ x O w cl v act'
  refine ⟨V₀,hV,v,hv,B,s,evs,Ft,y,Y₀,X₀,Pf,Pd,orb,tri,h1,h2,h3,h4,h5,h6,h7,h8,?_⟩
  intro f₀ hw Ix _ V vV hvV hsV Sp hSp D₀ t hD q a₁
  refine (rest hQ hD w f₀ hw Ix vV hvV hsV Sp hSp q a₁).elim fun p' r => r.elim fun hf' r =>
    r.elim fun E' r => r.elim fun HE r => r.elim fun Tr r => r.elim fun e' r =>
    ⟨p',hf',E',HE,Tr,e',r.1,r.2.1,?_⟩
  have wF : (x.left ≫ M(Y,m+1,degA).toBase : St Q.X ⟶ St (schemeStack base)) ≅
      p'.left ≫ 𝟙 (St (schemeStack base)) := eqToIso ((Over.w x).trans (Over.w p').symm)
  refine (r.2.2 x.left cl wF).elim fun Rx hRx => ?_
  exact (fix E' Rx hRx.1 wF hRx.2).elim fun β r => r.elim fun δ' r => r.elim fun φ' r =>
    ⟨β,δ',φ',r.1,r.2.1,r.2.2.1,r.2.2.2.1,fun n hn => hn ▸ r.2.2.2.2⟩

end HodgeAtoms.Stack
