module
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_monomial.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_ambient_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.positive_lines
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.nocut_spectrum
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.lifted_fix
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.prestable_central
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_ambient_relative
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_absolute
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.survivor_twist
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


open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped ZeroObject
local notation "Quo[" F "]" => stackActionQuotient T₁ (F).stack (F).action
local notation "ch" => TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
local notation "Sg(" X ")" => DerivedCategory.singleFunctor (DifferentialStackModules X) 0
local notation "idx" χ:max j:max => Finsupp.embDomain
  (Equiv.ulift.toEmbedding : ULift.{0} (Fin 1) ↪ Fin 1) (-((j : ℤ) • χ))

/-- For a family with no arms, the same section identifies the ambient moving
summands with the central index and supplies the reweighted marked lines. -/
theorem bigJFixed_nocut_output (Y : SmoothProjectiveComplexVariety) [ModObj (T₀).X Y.over]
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
      {c : ConnectedComponents (StackPoints D.X)} (I : FixedComponentLocalizationInclusion U ev c),
    let F := I.stack
    let hF := I.isDM
    let Ac := U.action
    let inc := I.equivariant
    let G := Tor
    let i₀ := ic(T₁,F,MX(Y,k,degA),Ac,inc).left
    let H := dmStackDerivedPullback i₀ dmM(Y,k,degA) hF.1
    let hTF := groupSchemeActionProduct_isDeligneMumford G (OnBase F) hF.1
    let hGG := groupSchemeActionTriple_isDeligneMumford G (OnBase F) hF.1
    let Res := fun N : DerivedCategory (DifferentialStackModules M(Y,k,degA).X) =>
      EquivariantActionGroupoidDescent base G.X hF.1 (trivialDmStackGroupAction G F)
        (H.obj N) hTF (smallEtaleHasDerivedCategory _) hGG (smallEtaleHasDerivedCategory _)
    let aM₀ := (torusStableMapPostcompositionAction Y T₁ hTor k degA).descendedAction
    ∀ (actS : DmStackGroupAction (G := (T₁).X) (pt₀).X (pt₀).toBase)
      (_hs : actS.smul = pr[(T₁).X,pt₀])
      (mu : EquivariantDmStackMorphism M(Y,k,degA).X (pt₀).X M(Y,k,degA).toBase (pt₀).toBase M(Y,k,degA).toBase aM₀ actS)
      (E : EquivariantPerfectObstructionTheory (X := M(Y,k,degA)) (Y := pt₀) mu dmM(Y,k,degA) h₀ dmG(Y,k,degA) algV inferInstance)
      (_ : IsMarkedNaturalStableMapObstructionTheory Y T₁ hTor (𝟙 T₁) k degA E)
      (θ : Cell((groupSchemeActionProduct (T₁).X (OnBase MX(Y,k,degA))).X, (OnBase MX(Y,k,degA)).X;
        (coherentActionMorphism Ac).left, aM₀.smul))
      (_ : IsStrictCoherentActionComparison Ac (degreeStableMapStrictSliceAction Y T₁ hTor k degA) aM₀.smul θ)
      (e₁ : Res E.E),
      IsChangeGroupDescent ρ F MX(Y,k,degA) ic(T₁,F,MX(Y,k,degA),Ac,inc) aM₀
        (coherentFixingCell T₁ F MX(Y,k,degA) Ac inc) θ dmM(Y,k,degA) hF.1 dmG(Y,k,degA) hTF
        E.E E.sourceDescent.descentIso e₁.descentIso →
    ∀ {Q : StackOver base} (hQ : IsSeparatedDMFiniteType Q)
    (w : StackOver.Hom Q (OnBase F))
    (x : StackOver.Hom Q M(Y,k,degA)) (_c : Cell(Q.X,M(Y,k,degA).X; w.left.vcomp i₀, x.left)),

    ∀ {C₀ : SmoothProjectiveComplexVariety} (i : C₀.over ⟶ Y.over)
      (_fix : ∀ (V : Scheme.{0}) (y : (St Z).obj ⟨op V⟩) (f : V ⟶ C₀.scheme),
        y.snd.down.as = f ≫ i.left →
          ((aY.smul.app ⟨op V⟩).toFunctor.obj y).down.as = y.snd.down.as)
      {n : ℕ} {β : H₂(C₀)} (x₂ : StackOver.Hom Q M(C₀,n+1,β))
      (marks : Fin m → Fin n)
      (C : Fin (n+1) → StackFiniteLocallyFreeModule M(C₀,n+1,β).X)
      (_hC : ∀ j, Nonempty (stackFiniteLocallyFree_toEtale (C j) ≅ stableMapPsiPowerCotangentModule C₀ (n+1) β
        (stableMapDMRealization_dm C₀ (n+1) β).1
        (chosenStableMapMarkedCotangentPresentation C₀ (n+1) β (stableMapDMRealization_dm C₀ (n+1) β).1) j))
      (UC : StableMapUniversalCurve C₀ (n+1) β)
    {Wt : Finset ℤ} (_hWt : 0 ∉ Wt) (Vn : Wt → FiniteLocallyFreeSheaf C₀.scheme)
    (χ : ULift.{0} (Fin 1) →₀ ℤ) (_hχ : χ ≠ 0)
    (emb : (Fin 1 →₀ ℤ) ↪ (Fin 1 →₀ ℤ)) (_hemb0 : emb 0 = 0)
    (_hemb : ∀ i : Fin 1 →₀ ℤ, τ ≫ TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
        (Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) (-i)) =
      TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
        (Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) (-(emb i)))),

    let hM := (stableMapDMRealization_dm C₀ (n+1) β).1
    let lab := Fin.snoc (α := fun _ => Fin (n+1)) (fun a => (marks a).castSucc) (Fin.last n)
    let j : StackInGroupoids.Hom (schemeStack C₀.scheme) (schemeStack Y.scheme) := schemeStackMap i.left
    let Kc := (dmStackDerivedPullback j (SDM Y.scheme) (SDM C₀.scheme)).obj (complexDual K)
    let point := (schemeStackMap C₀.structureMap).vcomp (schemeStackMap pt.left)
    ∀ l : Kc ⟶ Kc,
      bigJFixed_node_action (SDM C₀.scheme) (SDM Y.scheme) hT pr[J,YS(Y)] act
        (actFst (G := J) YS(Y).toBase) point (complexDual K) α j l →
      (∀ a : Wt, ∃ R : Retract (complexDual ((Sg(schemeStack C₀.scheme)).obj
          ((normalChartEtaleModule C₀.scheme).obj (Vn a).dual.obj))) Kc,
        bigJFixed_spectral_retract (l - derivedUnitAction (Z := schemeStack C₀.scheme)
          (dmMonomialEndo ((schemeStackMap C₀.structureMap).vcomp (schemeStackMap z₀.left))
            (idx χ a)) Kc) R) →
      (∀ v : Fin 1 →₀ ℤ, v ≠ 0 → v ∉ Set.range (fun a : Wt => idx χ a) →
        ∃ R : Retract (complexDual (0 : D[schemeStack C₀.scheme])) Kc,
        bigJFixed_spectral_retract (l - derivedUnitAction (Z := schemeStack C₀.scheme)
          (dmMonomialEndo ((schemeStackMap C₀.structureMap).vcomp (schemeStackMap z₀.left))
            v) Kc) R) →
      (let Lx := CoGrothendieck.map x.left
       let Rx := CoGrothendieck.map x₂.left
       ∃ u : Lx ⋙ stableMapCurve Y k degA ≅ Rx ⋙ stableMapCurve C₀ (n+1) β,
        (∀ z, u.hom.app z ≫ stableMapCurveBase (Rx.obj z) = stableMapCurveBase (Lx.obj z)) ∧
        (∀ z, u.hom.app z ≫ ((stableMapFamily C₀ (n+1) β).obj (Rx.obj z)).fiber.of.obj.map ≫
          pullback.fst _ _ ≫ i.left =
          ((stableMapFamily Y k degA).obj (Lx.obj z)).fiber.of.obj.map ≫ pullback.fst _ _) ∧
        ∀ z l, (stableMapCurveMark l (Lx.obj z)).1 ≫ u.hom.app z =
          (stableMapCurveMark (lab l) (Rx.obj z)).1) →
      let Ax : Wt → D[M(C₀,n+1,β).X] := fun a =>
        complexDual ((R*(UC.proj,hM,UC.isDeligneMumford)).obj
          ((dmStackDerivedPullback UC.f (SDM C₀.scheme) UC.isDeligneMumford).obj
            ((Sg(schemeStack C₀.scheme)).obj ((normalChartEtaleModule C₀.scheme).obj (Vn a).obj))))
      let Zp : (Fin 1 →₀ ℤ) → D[M(C₀,n+1,β).X] :=
        Function.extend (fun a : Wt => idx χ a) Ax (fun _ => 0)

    let Z := trivialEquivariantDMStack F hF 1
    ∀ (_gp : GeometricPoint Q.X) {d : _} (hd : IsTorsorQuotientCoconeEvaluation (𝟙 T₁) F F Z.action (𝟙 _) d),
    let π := (trivialActionQuotientProjection T₁ F d hd).left
    let pull := (stackActionQuotientMap T₁ F U.stack Z.action U.action I.equivariant).left
    ∀ (L : Fin k → StackFiniteLocallyFreeModule (Quo[U]).X),
    (∀ l, IsStableMapQuotientMarkedLine Y T₁ hTor k degA (𝟙 T₁) l (L l)) →
    let M := fun l => PB pull (L l)
    ∀ (X R : AffineEquivariantDMStack ℂ 1) {A : StackInGroupoids.{0}}
    (q : StackInGroupoids.Hom (Quo[X]).X Q.X) (πQ : StackInGroupoids.Hom (Quo[R]).X A)
    (inc : StackInGroupoids.Hom Q.X A)
    (i : X.action.action ⟶ R.action.action) (f : X.action.action ⟶ Z.action.action)
    (_ : @Iso _ Pseudofunctor.StrongTrans.homCategory (q.vcomp inc)
      ((equivariantQuotientMap X R i).vcomp πQ))
    (_ : @Iso _ Pseudofunctor.StrongTrans.homCategory (q.vcomp w.left)
      ((equivariantQuotientMap X Z f).vcomp π)),

    ∀ B : Fin (n+1) → StackFiniteLocallyFreeModule A,
      (∀ l x t, ((B l).pullback x).rank t = 1) →
      (∀ j, Nonempty ((PB inc (B j)).carrier ≅ (PB x₂.left (C j)).carrier)) →
      (∀ (W₁ : SplitTorusWeightSummandsObjData 1 F hF.1 (H.obj E.E) e₁)
        (j : Fin 1 →₀ ℤ), j ≠ 0 →
        Nonempty ((dmStackDerivedPullback w.left hF.1 hQ.1).obj (W₁.summand (Multiplicative.ofAdd j)) ≅
          (dmStackDerivedPullback x₂.left hM hQ.1).obj (Zp (emb j)))) ∧
    let eu := fun E a => localizedEquivariantChowCap Z (characterWeightEulerFactor Z (PB π E) 1 a)
    ∃ L₀ : Fin (m+1) → StackFiniteLocallyFreeModule (Quo[Z]).X,
    (∀ l x t, ((L₀ l).pullback x).rank t = 1) ∧
    let pb := fun l => PB (equivariantQuotientMap X Z f) (L₀ l)
    let p := equivariantQuotientMap X R i
    (∀ l : Fin m,
      Nonempty ((pb l.castSucc).carrier ≅ (PB p (PB πQ (B (marks l).castSucc))).carrier)) ∧
    Nonempty ((pb (Fin.last m)).carrier ≅ (PB p (PB πQ (B (Fin.last n)))).carrier) ∧
    ∀ l, ∃ E a b, τ ≫ ch a = ch b ∧ localizedEquivariantChernCap Z (M l) 1 = eu E a ∧
      localizedEquivariantChernCap Z (L₀ l) 1 = eu E b := by

  refine fun hT act α a b cov hp {D} ev {comp} I actS hs mu E marked θ hθ desc hd {Q} hQ w x c =>
    fun {C₀} i fix {n} {β} x₂ marks C hC UC {Wt} hWt Vn χ hχ emb hemb0 hemb l hl h1 h0 curves =>
    fun gp {d} hdπ L hL X R {A} q πQ inc j f sq sf B rb he => ?_
  let : ModObj (T₁).X Y.over := liftedTorusModObj Y.over
  let aY := (schemeTargetAction T₁ Y.over).choose
  have ha := ((bigJFixed_target_covers_iff Y.over z₀ cover A₀ φ₀ a b).mp cov τ δ hc).1
  let : ModObj (T₁).X Y.over := CategoryTheory.Mod.scalarRestriction δ.hom.hom Y.over
  have fam := bigJFixed_cap_ambient_point Y hTor m degA z₀ hz cover τ δ hτ hc A₀ hK φ₀
    hT act α a b cov hp ev I actS hs mu E marked θ hθ desc hd hQ w x c
  refine fam.elim fun P p => p.elim fun curve p => p.elim fun hf p => p.elim fun U p =>
    p.elim fun T p => p.elim fun ha₀ p => p.elim fun e p => p.elim fun hr p =>
    p.elim fun e₂ p => p.elim fun e₃ p => p.elim fun u hu => hu.elim fun hu p =>
    p.elim fun hu' p => p.elim fun s p => p.elim fun hs p => p.elim fun hq p =>
    p.elim fun V out => out.2.elim fun v test => ?_
  let lab := Fin.snoc (α := fun _ => Fin (n+1)) (fun a => (marks a).castSucc) (Fin.last n)
  let P₂ := (bigJFixed_prestable_ranked C₀ (n+1) β).choose
  have spec := bigJFixed_nocut_spectrum P curve hQ x A₀ φ₀ _ hT act α _ _ _ _ _ _ _ _ c _
    desc e₂ e₃ _ u _ hK hu hu' out.1 v test.1 test.2 i fix x₂ lab C hC (fun l => PB inc (B l))
    he P₂ UC (stableMapDMRealization_dm C₀ (n+1) β).1 x₂.left (Iso.refl _) z₀ hz hWt Vn χ hχ
    τ hτ emb hemb0 hemb w rfl (by simp only [Category.assoc]; rfl) l hl h1 h0 curves
  refine ⟨fun W => spec.2.2 W (mkSplitTorusWeightSummandsObjData 1 I.stack I.isDM.1 _ e₂)
    (mkSplitTorusWeightSummandsObjData 1 I.stack I.isDM.1 _ e₃), ?_⟩
  have lines := bigJFixed_positive_lines Y hTor m degA z₀ hz cover τ δ hτ hc aY ha ev I hdπ curve gp w
    u hu hu' s hs hq x c V out.1 (Iso.refl _) spec.1 L hL X R q πQ inc j f sq sf marks Finset.univ
    B (fun l => B (marks l).castSucc) (fun _ => 0) (fun _ _ => ⟨rfl,rfl⟩)
    (fun l => rb (marks l).castSucc) (rb (Fin.last n))
  have surv := spec.2.1
  refine (lines ?_ ?_).elim fun L₀ data => ⟨L₀,data.1,fun l => data.2.1 l (Finset.mem_univ _),
    data.2.2.1,data.2.2.2.2⟩
  · intro l
    have h := surv l.castSucc
    simp only [lab, Fin.snoc_castSucc] at h
    simp only [Finsupp.embDomain_zero,Finsupp.coe_zero,splitTorusMonomial_zero_eq_one,map_one]
    exact h
  · have h := surv (Fin.last m)
    simp only [lab, Fin.snoc_last] at h
    exact h

end HodgeAtoms.Stack
