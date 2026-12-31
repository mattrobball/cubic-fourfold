module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_block
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_fixed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_test_of_active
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

local notation "SDA" T:max =>
  algebraicSpace_isDeligneMumford (Spaces.AlgSpace.ofScheme.obj T)
local notation "Res(" F "," hF "," N ")" =>
  EquivariantActionGroupoidDescent _ (Tor).X hF (trivialDmStackGroupAction (Tor) F)
    N (groupSchemeActionProduct_isDeligneMumford (Tor) (OnBase F) hF)
    (smallEtaleHasDerivedCategory _) (groupSchemeActionTriple_isDeligneMumford (Tor) (OnBase F) hF)
    (smallEtaleHasDerivedCategory _)
variable {Y : SmoothProjectiveComplexVariety} {k : ℕ} {Δ : H₂(Y)}
    (P : PrestableTheory Y k Δ) (curve : P.CurveModel)
    (A₀ : RelativeDmCotangentPresentation (schemeStackMap Y.structureMap))
    {K : D[schemeStack Y.scheme]}
    (φ₀ : K ≅ A₀.cotangentObject (SDM Y.scheme) (SDM base).isAlgebraicStack)
    (z₀ z₁ : Over.mk (𝟙 base) ⟶ (Tor).X) (cover : T₁ ⟶ T₁)
    (aY : DmStackGroupAction (G := (T₁).X) (schemeStack Y.scheme) (schemeStackMap Y.structureMap))
    (hT : IsDeligneMumford (groupSchemeActionProduct (T₁).X YS(Y)).X)
    (act : St (groupSchemeActionProduct (T₁).X YS(Y)).X ⟶ St (schemeStack Y.scheme))
    (α : (dmStackDerivedPullback act (SDM Y.scheme) hT).obj (complexDual K) ⟶
      (dmStackDerivedPullback pr[(T₁).X,YS(Y)] (SDM Y.scheme) hT).obj (complexDual K))
    {F : FppfSliceStack base} (hF : IsSeparatedDMFiniteType (OnBase F))
    (i₀ : StackOver.Hom (OnBase F) M(Y,k,Δ))
    (weight : Fin k → (ULift.{0} (Fin 1) →₀ ℤ)) (line : Fin k → StackFiniteLocallyFreeModule (OnBase F).X)
    (g : StackOver.Hom (OnBase F) C₀(P))
    (R' : RelativePerfectObstructionTheory (X := (OnBase F).X) (Y := P.B) g.left hF.1 P.theory.hB)
    {F₁ : Over base} [Smooth F₁.hom]
    (AF : RelativeDmCotangentPresentation (schemeStackMap F₁.hom))
    (j₁ : StackInGroupoids.Hom (schemeStack F₁.left) (schemeStack Y.scheme))
    (r : (dmStackDerivedPullback j₁ (SDM Y.scheme) (SDM F₁.left)).obj (complexDual K) ⟶
      complexDual (AF.cotangentObject (SDM F₁.left) (SDM base).isAlgebraicStack))

open TauCeti.SheafOfModules (ringCatSheaf)
omit [Smooth F₁.hom] in
/-- The block of an arm from its series data at every test stack, the splitting of its relative
theory with the evaluation identity, and the moving part of the domain on the arm itself. -/
theorem bigJFixed_arm_block_of_parts (hK : IsBundleComplex K) (cg : Cell((OnBase F).X,P.B; i₀.left.vcomp P.p,g.left))
    (g₀ : St (OnBase F).X ⟶ St (schemeStack (Tor).X.left)) :
    let π₀ : St Us(P.p,P.q) ⟶ St M(Y,k,Δ).X := fst(P.p,P.q)
    let V := (dmStackDerivedPullback i₀.left P.theory.hM hF.1).obj ((R*(π₀,P.theory.hM,P.theory.hU)).obj
      ((dmStackDerivedPullback P.theory.F (SDM Y.scheme) P.theory.hU).obj (complexDual K)))
    ∀ {X₁ N₁ : D[(OnBase F).X]} (S : Retract X₁ V)
      (kk : complexDual X₁ ⊞ N₁ ≅ Q.obj R'.resolution)
      (w : ∀ (j : Fin k) (t : StackInGroupoids.Hom (OnBase F).X (schemeStack Y.scheme)),
        Cell((OnBase F).X,schemeStack Y.scheme; i₀.left.vcomp (value(Y,k,Δ,j).vcomp (schemeStackMap (𝟙 Y.scheme))), t) →
          (V ⟶ (dmStackDerivedPullback t (SDM Y.scheme) hF.1).obj (complexDual K))),
    bigJFixed_model_marks hF (complexDual K) (𝟙 Y.over) i₀ V w P curve P.theory.F (Iso.refl _) →
    (∀ (m : Fin k) (u : StackInGroupoids.Hom (OnBase F).X (schemeStack F₁.left))
      (_hu : Cell((OnBase F).X, schemeStack base; u.vcomp (schemeStackMap F₁.hom),(OnBase F).toBase))
      (ζ : Cell((OnBase F).X,schemeStack Y.scheme;
        i₀.left.vcomp (value(Y,k,Δ,m).vcomp (schemeStackMap (𝟙 Y.scheme))),u.vcomp j₁))
      (dt : Cell((OnBase F).X, schemeStack base; u.vcomp (schemeStackMap F₁.hom),
        g.left.vcomp P.theory.b)),
      let L := dmStackDerivedPullback u (SDM F₁.left) hF.1
      let C := dmDerivedPullbackCompIso j₁ u (SDM Y.scheme) (SDM F₁.left) hF.1
      pullbackToDual hF.1 (SDM F₁.left) u (AF.cotangentObject (SDM F₁.left) (SDM base).isAlgebraicStack) ≫
        complexDualMap (S.i ≫ w m (u.vcomp j₁) ζ ≫ C.hom.app (complexDual K) ≫ L.map r) ≫
        ((biprod.inl : complexDual X₁ ⟶ complexDual X₁ ⊞ N₁) ≫ kk.hom ≫ R'.morphism) =
      (RelativeDmCotangentDescent (SDM F₁.left) hF.1 (SDM base).isAlgebraicStack P.theory.hB
        (schemeStackMap F₁.hom) g.left u P.theory.b dt AF R'.presentation).val) →
    ∀ (J : RelativeDmCotangentPresentation M(Y,k,Δ).toBase) {N L : D[M(Y,k,Δ).X]}
      (r₀ : N ⟶ (J.cotangentObject P.theory.hM (SDA base).isAlgebraicStack))
      (a : N ⟶ DerivedCategory.Q.obj P.theory.pot.resolution)
      (tr : P.theory.pot.presentation.cotangentObject P.theory.hM P.theory.hB ⟶ L⟦(1 : ℤ)⟧)
      (out : L⟦(1 : ℤ)⟧ ⟶ N⟦(1 : ℤ)⟧)
      (e₁ : Res(F,hF.1,((dmStackDerivedPullback i₀.left P.theory.hM hF.1).obj N)))
      (e₂ : Res(F,hF.1,((dmStackDerivedPullback i₀.left P.theory.hM hF.1).obj (DerivedCategory.Q.obj P.theory.pot.resolution))))
      (e₃ : Res(F,hF.1,((dmStackDerivedPullback i₀.left P.theory.hM hF.1).obj (J.cotangentObject P.theory.hM (SDA base).isAlgebraicStack))))
      (Θ : _),
    PerfectAmplitudeComplex M(Y,k,Δ).X P.theory.hM N →
    (∀ {Q : StackOver base} (hQ : IsSeparatedDMFiniteType Q)
    (w : StackOver.Hom Q (OnBase F))
    (u₀ : StackInGroupoids.Hom Q.X (groupSchemeActionProduct (Tor).X Q).X),
    u₀.vcomp (actFst (G := (Tor).X) Q.toBase) =
      Q.toBase.vcomp (schemeStackMap (MonObj.one (X := (Tor).X)).left) →
    ∀ (sQ : StackInGroupoids.Hom Q.X (groupSchemeActionProduct (Tor).X Q).X),
    sQ ≫ₛ actFst (G := (Tor).X) Q.toBase = Q.toBase ≫ₛ schemeStackMap z₀.left →
    ∀ (hq : sQ ≫ₛ groupSchemeActionProjectionPseudofunctor (Tor).X Q = Pseudofunctor.StrongTrans.id (St Q.X))
    (x : StackOver.Hom Q M(Y,k,Δ)) (c : Cell(Q.X,M(Y,k,Δ).X; w.left.vcomp i₀.left, x.left)),
    let tgt := actFst (G := (Tor).X) Q.toBase ≫ₛ schemeStackMap (((Iso₀).hom.hom.hom).left ≫ cover.hom.hom.left)
    let us := @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ hq
    let g₁ := w.left.vcomp ((OnBase F).toBase.vcomp (schemeStackMap z₁.left))
    ∃ V₀, @bigJFixed_section_loops Y k Δ Q _ pr[(Tor).X,Q] u₀ sQ us (T₁).X inferInstance aY tgt x P V₀ ∧
    ∃ v, V₀ v ∧ bigJFixed_series_active P curve hQ x A₀ φ₀ ((z₀ ≫ (Iso₀).hom.hom.hom) ≫ cover.hom.hom) hT act α v J r₀ a tr out
      F hF.1 i₀.left w.left c g₁ e₁ e₂ e₃ Θ ∧
    (u₀.vcomp pr[(Tor).X,Q] = Pseudofunctor.StrongTrans.id (St Q.X) →
    ∀ {B C : StackInGroupoids.{0}} (j : StackInGroupoids.Hom Q.X B)
      (pK : StackInGroupoids.Hom B C) (projA : StackInGroupoids.Hom C (OnBase F).X)
      (_ : Cell(Q.X,(OnBase F).X; w.left, (j.vcomp pK).vcomp projA)),
    ∀ (i : Fin k) (κ : Fin 1 →₀ ℤ), up[κ] = weight i →
    BigJFixedSurvivor (x.left.vcomp P.p) v curve.b i
      (PB j (PB pK (PB projA (line i))))
      (fun R y => (Scheme.Γ.map (((Q.toBase.vcomp (schemeStackMap z₀.left)).app
        ⟨op (Spec R)⟩).toFunctor.obj y).down.as.op) (splitTorusMonomial base κ)))) →
    BigJFixedArmFixed P J a F hF.1 i₀.left e₁ e₂ e₃ Θ g₀ N₁ S →
    BigJFixedArmBlock P curve A₀ φ₀ z₀ z₁ cover aY hT act α hF i₀ weight line g R' AF j₁ r := by
  intro π₀ V X₁ N₁ S kk w marks val J N L r₀ a tr out e₁ e₂ e₃ Θ perf test fixed
  obtain ⟨⟨σ,i,a₀,b₀,hi,ha,hp,hs⟩,Tz,X₀,B,u₀,d₀,t₀,y₀,P₀,k₀,m₁,m₂,m₃,mov,s₀,q₀,iso⟩ := fixed.out
  refine ⟨X₁,N₁,S,kk,w,marks,val,J,N,L,r₀,a,tr,out,e₁,e₂,e₃,Θ,perf,?_⟩
  intro Q hQ w' u₁ hu sQ hsQ hq x c tgt us g₁
  obtain ⟨V₀,hV,v,hv,active,surv⟩ := test hQ w' u₁ hu sQ hsQ hq x c
  exact ⟨V₀,hV,v,hv,active,fun O => bigJFixed_arm_test_of_active P curve hQ x A₀ φ₀ _ hT act α v J r₀ a tr out
    F hF.1 i₀.left w'.left c g₁ e₁ e₂ e₃ Θ O g.left S hK active cg g₀ σ i a₀ b₀ hi ha hp hs
    u₀ d₀ t₀ y₀ P₀ k₀ m₁ m₂ m₃ mov s₀ q₀ iso,surv⟩

end HodgeAtoms.Stack
