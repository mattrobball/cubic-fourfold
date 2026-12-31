module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_active
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_forget
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_recovered_cycle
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

    (hK : IsBundleComplex K)

include hK
/-- One choice of theory on an arm, taken from tests with the operators and
marked triangles of the actual series, gives the arm sections with the original
virtual cycle and keeps the full series data at every test. -/
theorem bigJFixed_arm_series_chart :
    let J := (T₁).X
    let ρ := (Iso₀).hom.hom.hom
    let σ := (ρ ≫ τ.hom.hom) ≫ (Iso₀).inv.hom.hom
    let pt := (z₀ ≫ ρ) ≫ cover.hom.hom
    let aY := (letI : ModObj (T₁).X Y.over := liftedTorusModObj Y.over; (schemeTargetAction T₁ Y.over).choose)
    ∀ (F₁ : Over base) [Smooth F₁.hom]
    (AF : RelativeDmCotangentPresentation (schemeStackMap F₁.hom))
    {J₁ : D[schemeStack F₁.left]} (φ : J₁ ≅ AF.cotangentObject (SDM F₁.left) (SDM base).isAlgebraicStack)
    (j₁ : StackInGroupoids.Hom (schemeStack F₁.left) (schemeStack Y.scheme))
    (ec : Cell(schemeStack F₁.left, schemeStack base; j₁.vcomp (schemeStackMap Y.structureMap),
      (schemeStackMap F₁.hom).vcomp (Pseudofunctor.StrongTrans.id (St (schemeStack base)))))
    (l : J₁ ⟶ (dmStackDerivedPullback j₁ (SDM Y.scheme) (SDM F₁.left)).obj K)
    (_hl : l ≫ (dmStackDerivedPullback j₁ (SDM Y.scheme) (SDM F₁.left)).map φ₀.hom ≫
      (RelativeDmCotangentDescent (SDM Y.scheme) (SDM F₁.left) (SDM base).isAlgebraicStack
        (SDM base).isAlgebraicStack (schemeStackMap Y.structureMap) (schemeStackMap F₁.hom)
        j₁ (𝟙 _) ec A₀ AF).val = φ.hom)
    (b₁ : (dmStackDerivedPullback j₁ (SDM Y.scheme) (SDM F₁.left)).obj (complexDual K) ⟶
      (dmStackDerivedPullback j₁ (SDM Y.scheme) (SDM F₁.left)).obj (complexDual K))
    (_hb : bigJFixed_node_action (SDM F₁.left) (SDM Y.scheme) hT pr[J,YS(Y)] act
      (actFst (G := J) YS(Y).toBase) ((schemeStackMap F₁.hom).vcomp (schemeStackMap pt.left))
      (complexDual K) α j₁ b₁)
    (R : Retract (complexDual J₁)
      ((dmStackDerivedPullback j₁ (SDM Y.scheme) (SDM F₁.left)).obj (complexDual K)))
    (_hR : R.r = dualPullback (SDM Y.scheme) (SDM F₁.left) j₁ K ≫ complexDualMap l)
    (_hsR : bigJFixed_spectral_retract (b₁ - 𝟙 ((dmStackDerivedPullback j₁ (SDM Y.scheme) (SDM F₁.left)).obj (complexDual K))) R),
    let k := m+1
    let _U := stableMapEquivariantChowStack Y T₁ hTor k degA (𝟙 T₁)
    let F := I.stack
    let hF := I.isDM
    let G := Tor
    let z₁ := z₀ ≫ σ
    ∀ incl₀ : StackOver.Hom (OnBase F) M(Y,k,degA),
    let i₀ := incl₀.left
    let H := dmStackDerivedPullback i₀ dmM(Y,k,degA) hF.1
    let hTF := groupSchemeActionProduct_isDeligneMumford G (OnBase F) hF.1
    let hGG := groupSchemeActionTriple_isDeligneMumford G (OnBase F) hF.1
    let Res := fun N : DerivedCategory (DifferentialStackModules M(Y,k,degA).X) =>
      EquivariantActionGroupoidDescent base G.X hF.1 (trivialDmStackGroupAction G F)
        (H.obj N) hTF (smallEtaleHasDerivedCategory _) hGG (smallEtaleHasDerivedCategory _)
    let aM₀ := aM(MX(Y,k,degA),degreeStableMapStrictSliceAction Y T₁ hTor k degA)
    (∃ (actS : DmStackGroupAction (G := (T₁).X) (pt₀).X (pt₀).toBase)
      (_hs : actS.smul = pr[(T₁).X,pt₀])
      (mu : EquivariantDmStackMorphism M(Y,k,degA).X (pt₀).X M(Y,k,degA).toBase (pt₀).toBase M(Y,k,degA).toBase aM₀ actS)
      (E : EquivariantPerfectObstructionTheory (X := M(Y,k,degA)) (Y := pt₀) mu dmM(Y,k,degA) h₀ dmG(Y,k,degA) algV inferInstance)
      (e₁ : Res E.E),
    moving = (fun χ =>
      ((mkSplitTorusWeightSummandsObjData 1 F hF.1 ((dmStackDerivedPullback i₀ dmM(Y,k,degA) hF.1).obj E.E) e₁).summand (Multiplicative.ofAdd χ))) ∧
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
        ⟨op (Spec R)⟩).toFunctor.obj y).down.as.op) (splitTorusMonomial base κ)))) →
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
    (∀ {Q : StackOver base} (hQ : IsSeparatedDMFiniteType Q)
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
        ⟨op (Spec R)⟩).toFunctor.obj y).down.as.op) (splitTorusMonomial base κ)))) ∧
    let incl := incl₀
    let p : StackOver.Hom M(Y,k,degA) C₀(P) := Over.homMk P.p hf.symm
    let τ : St (OnBase F).X ⟶ St M(Y,k,degA).X := i₀
    let g : StackOver.Hom (OnBase F) C₀(P) := Over.homMk (τ.vcomp p.left) (Over.w (incl₀ ≫ p))
    let _d := (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) (τ ≫ p.left : St (OnBase F).X ⟶ St P.B)).symm
    let _z : StackOver.Hom (OnBase F) Base(base) := Over.homMk (g.left.vcomp P.theory.b) ((Category.comp_id _).trans (Over.w g))
    let H := dmStackDerivedPullback τ P.theory.hM hF.1
    let E₀ := E
    let _K₀ := E.underlying.presentation.cotangentObject P.theory.hM parts.hA.1
    let E : D[M(Y,k,degA).X] := Q.obj P.theory.pot.resolution
    let gOne := (Pseudofunctor.StrongTrans.id (St (OnBase F).X)).vcomp
      ((OnBase F).toBase.vcomp (schemeStackMap z₁.left))
    let σ := dmMonomialEndo gOne (1 : TauCeti.SplitTorus.characterGroup (Fin 1))
    ∃ loopIso : Cell((OnBase F).X,P.B; incl.left.vcomp P.p,incl.left.vcomp P.p),
    bigJFixed_series_active P curve hF incl A₀ φ₀ pt hT act α loopIso E₀.underlying.presentation E₀.underlying.morphism
      (e₀.hom ≫ A.homotopyFiber.inclusion) U.transitivity (A.homotopyFiber.out ≫ e₀.inv⟦(1 : ℤ)⟧')
      F hF.1 i₀ (Pseudofunctor.StrongTrans.id (St (OnBase F).X))
      (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) i₀) gOne e₁ e₂ e₃ Θ ∧
    let π₀ : St Us(P.p,P.q) ⟶ St M(Y,k,degA).X := fst(P.p,P.q)
    let N := (R*(π₀,P.theory.hM,P.theory.hU)).obj
      ((dmStackDerivedPullback P.theory.F (SDM Y.scheme) P.theory.hU).obj (complexDual K))
    let V := H.obj N
    let W₂ := mkSplitTorusWeightSummandsObjData 1 F hF.1 (H.obj E) e₂
    ∃ (t : V ⟶ V) (i : H.obj (complexDual N) ≅ complexDual V) (a : H.obj E ⟶ H.obj E),
      i.hom = dualPullback P.theory.hM hF.1 i₀ N ∧
      a ≫ (H.mapIso Θ ≪≫ i).hom = (H.mapIso Θ ≪≫ i).hom ≫ complexDualMap t ∧
      bigJFixed_spectral_retract (a - derivedUnitAction (Z := (OnBase F).X) σ (H.obj E)) (W₂.split 1) ∧
  ∃ w : ∀ (j : Fin k) (t : StackInGroupoids.Hom (OnBase F).X (schemeStack Y.scheme)),
      Cell((OnBase F).X,schemeStack Y.scheme; incl.left.vcomp (value(Y,k,degA,j).vcomp (schemeStackMap (𝟙 Y.scheme))), t) →
        (V ⟶ (dmStackDerivedPullback t (SDM Y.scheme) hF.1).obj (complexDual K)),
    bigJFixed_model_marks hF (complexDual K) (𝟙 Y.over) incl₀ V w P curve P.theory.F (Iso.refl _) ∧
    bigJFixed_marked_orbit hF (complexDual K) pt hT act α incl₀ P curve loopIso V
      t w ∧
    let G := W₂.summand 1
      ∃ S : Retract (complexDual G) V,
        bigJFixed_spectral_retract (t - derivedUnitAction (Z := (OnBase F).X) σ V) S ∧
      ∃ (Pr : RelativeDmCotangentPresentation (X := (OnBase F).X) (S := P.B) g.left)
        (Kpres : RelativeDmCotangentPresentation (g.left.vcomp P.theory.b))
        (T : StackCotangentTransitivityForComposite g.left P.theory.b hF.1 P.theory.hB parts.hA.1 Pr Kpres)
        (Z : D[(OnBase F).X]) (_N : Retract Z (T.pullback⟦(1 : ℤ)⟧))
        (B : D[(OnBase F).X]) (_j : Z ⊞ B ≅ T.pullback⟦(1 : ℤ)⟧)
        (_v : B ⟶ Pr.cotangentObject hF.1 P.theory.hB)
        (R' : RelativePerfectObstructionTheory (X := (OnBase F).X) (Y := P.B) g.left hF.1 P.theory.hB)
        (splitIso : Q.obj R'.resolution ≅ complexDual (complexDual G) ⊞ B) (s₁ s₀ : ℕ)
        (D : BehrendFantechiConeWitness hF P.theory.hB_dim g R' s₁ s₀)
        (eq : ((k : ℤ) - 3) + (s₀ : ℤ) - s₁ = 0 + (parts.r₀ : ℤ) - parts.r₁),
        (∀ (m : Fin k) (u : StackInGroupoids.Hom (OnBase F).X (schemeStack F₁.left))
          (_hu : Cell((OnBase F).X, schemeStack base; u.vcomp (schemeStackMap F₁.hom),(OnBase F).toBase))
          (ζ : Cell((OnBase F).X,schemeStack Y.scheme;
            incl.left.vcomp (value(Y,k,degA,m).vcomp (schemeStackMap (𝟙 Y.scheme))),u.vcomp j₁))
          (dt : Cell((OnBase F).X, schemeStack base; u.vcomp (schemeStackMap F₁.hom),
            g.left.vcomp P.theory.b)),
          let L := dmStackDerivedPullback u (SDM F₁.left) hF.1
          let C := dmDerivedPullbackCompIso j₁ u (SDM Y.scheme) (SDM F₁.left) hF.1
          pullbackToDual hF.1 (SDM F₁.left) u J₁ ≫
            complexDualMap (S.i ≫ w m (u.vcomp j₁) ζ ≫ C.hom.app (complexDual K) ≫ L.map R.r) ≫
            ((biprod.inl : complexDual (complexDual G) ⟶ complexDual (complexDual G) ⊞ B) ≫ splitIso.inv ≫ R'.morphism) =
          L.map φ.hom ≫ (RelativeDmCotangentDescent (SDM F₁.left) hF.1 (SDM base).isAlgebraicStack P.theory.hB
            (schemeStackMap F₁.hom) g.left u P.theory.b dt AF R'.presentation).val) ∧
        rationalChowReindex (X := (OnBase F).X) eq (behrendFantechiVirtualClass hF P.theory.hB_dim g R' D) = behrendFantechiVirtualClass hF parts.hA out(F) parts.O parts.H ∧
        let f := (τ ≫ p.left : St (OnBase F).X ⟶ St P.B)
        let t₀ := (λ_ f) ≪≫ loopIso ≪≫ (ρ_ f).symm
        ∃ (F₀ : RelativeDmCotangentPresentation f) (F' : RelativeDmCotangentPresentation (f ≫ P.theory.b))
          (T' : StackCotangentTransitivityForComposite f P.theory.b hF.1 P.theory.hB parts.hA.1 F₀ F')
          (_hd : F'.base = schemeStackSmoothAtlas S₀) (y : T'.pullback ≅ T'.pullback),
          let v₀ := (dmDerivedPullbackIdentityIso (OnBase F).X hF.1).inv.app (F₀.cotangentObject hF.1 P.theory.hB) ≫
            (RelativeDmCotangentDescent hF.1 hF.1 P.theory.hB P.theory.hB f f (𝟙 _) (𝟙 _) t₀ F₀ F₀).val
          let x := y.hom⟦(1 : ℤ)⟧' - derivedUnitAction (Z := (OnBase F).X) σ (T'.pullback⟦(1 : ℤ)⟧)
          let g₀ := relativeDmCotangentChangeBaseMap P.theory.b _ T'.chartComparison hF.1 P.theory.hB parts.hA.1
          𝟙 _ ≫ g₀ = g₀ ≫ v₀ ∧
          v₀ ≫ T'.transitivity = T'.transitivity ≫ y.hom⟦(1 : ℤ)⟧' ∧
          y.hom⟦(1 : ℤ)⟧' ≫ T'.middle = T'.middle ≫ (𝟙 _)⟦(1 : ℤ)⟧' ∧
          ∃ (I : D[(OnBase F).X]) (P' : Retract I (T'.pullback⟦(1 : ℤ)⟧))
            (k' : I ⊞ B ≅ T'.pullback⟦(1 : ℤ)⟧),
            bigJFixed_spectral_retract ((x ≫ x) ≫ x ≫ x) P' ∧
            biprod.inl ≫ k'.hom = P'.i ∧ k'.inv ≫ biprod.fst = P'.r := by

  intro J ρ σ pt aY F₁ sm AF J₁ φ j₁ ec l hl b₁ hb R hR hsR k U F hF G z₁ incl₀ i₀ H hTF hGG Res aM₀ h
  let _conn : ConnectedSpace (StackPoints (OnBase F).X) := bigJFixed_cap_connected I.isComponent
  refine h.imp fun actS h => h.imp fun hs h => h.imp fun mu h => h.imp fun E h => ?_
  refine h.imp fun e₁ h => h.2.imp fun P h => h.imp fun curve h => h.imp fun hf h => ?_
  refine h.imp fun U₁ h => h.imp fun A h => h.imp fun ha h => h.imp fun e₀ h => ?_
  refine h.imp fun hr h => h.imp fun e₂ h => h.imp fun e₃ h => h.imp fun Θ h => ?_
  refine ⟨h.2.2.2.2,?_⟩
  intro x p τ₁ g d z H₁ E₂ K₀ E₁ gOne σ₁
  refine (bigJFixed_point_section (OnBase F) G.X (MonObj.one (X := G.X))).elim fun u₀ hu => ?_
  refine (bigJFixed_point_section (OnBase F) G.X z₀).elim fun sQ hq => ?_
  refine (h.2.2.2.2 hF (𝟙 (OnBase F)) u₀ hu.2 sQ hq.2 hq.1 x
    (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) i₀)).elim fun V₀ H => H.2.elim fun v hv => ⟨v,hv.2.1,?_⟩
  have ans := bigJFixed_arm_recovered_cycle (Fₐ := F) (r₁ := parts.r₁) (r₀ := parts.r₀)
    P curve hF x A₀ φ₀ pt hT act α hK parts.hA hf E.underlying U₁ A ha e₀ hr
    (behrendFantechiVirtualClass hF parts.hA out(F) parts.O parts.H) Θ v z₁
    (complexDual_isBundleComplex hK) F₁ AF φ j₁ ec l hl b₁ hb R hR hsR e₁ e₂ e₃
  refine ans ?_ ?_
  · exact bigJFixed_series_forget P curve hF x A₀ φ₀ pt hT act α v E.underlying.presentation
      E.underlying.morphism _ _ _ _ _ _ _ _ _ _ _ _ _ hv.2.1
  · exact h.2.2.2.1

end HodgeAtoms.Stack
