module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.positive_series_apply
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.centre_weights
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_positive_product_inclusion
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public section

set_option autoImplicit false
set_option cleanup.letToHave false

open CategoryTheory CategoryTheory.Sheaf
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms
open HodgeAtoms.Stack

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
local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin 1))
local notation "SpecC" => Spec (CommRingCat.of ℂ)
local notation "chr" => TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
  (Finsupp.single (⟨0⟩ : ULift.{0} (Fin 1)) (1 : ℤ))
local notation "IsoT" => (Iso₀).hom.hom.hom
local notation "TV" => (Torus).X
local notation "TZ" => (splitTorusOver SpecC (ULift.{0} (Fin 1))).X
local notation "Rep(" Y ")" => (⟨schemeStack (Over.left Y),schemeStackMap (Over.hom Y)⟩ : StackOver SpecC)
local notation "sd(" Y ")" => schemeStack_isDeligneMumford Y
local notation "bas" => (sd(SpecC)).isAlgebraicStack

open TauCeti.SheafOfModules
open scoped ZeroObject
local notation "L(" X ")" => DerivedCategory.singleFunctor (DifferentialStackModules X) 0

local notation "wt" => Fin 1 →₀ ℤ
local notation "idx" χ:max j:max => Finsupp.embDomain
  (Equiv.ulift.toEmbedding : ULift.{0} (Fin 1) ↪ Fin 1) (-((j : ℤ) • χ))

local notation "FLF[" M "]" => SheafOfModules.isFiniteLocallyFree
  (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor _))) M
local notation "EtaleOf" E:max =>
  (SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
    (stackFiniteLocallyFree_toEtale E)
attribute [local instance] degreeStableMapProperty_isClosed
local notation "Degree(" Y "," h "," d ")" =>
  (degreeStableMapProperty Y h d).fullsubcategory

local notation "real(" X "," Y "," n "," β "," p ")" =>
  StackOver.ofSliceMap (X).property.1 (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y n β)
    (X).property.2 (HilbertGraph.homologicalDegreeComponent_isStack.{0} Y n β) p

open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Pretriangulated AlgebraicTopology.Singular
open HodgeAtoms.BigJAssembly
attribute [local instance] Abelian.hasFiniteBiproducts
local notation "cmp" => @CategoryStruct.comp (Over (schemeStack base)) inferInstance _ _ _
local notation "dn[" b "]" => Finsupp.embDomain (Equiv.ulift.toEmbedding : ULift.{0} (Fin 1) ↪ Fin 1) b
local notation "mon(" Q "," z "," κ ")" => fun R u =>
    (Scheme.Γ.map ((((Q).toBase.vcomp (schemeStackMap (Over.Hom.left z))).app
      ⟨op (Spec R)⟩).toFunctor.obj u).down.as.op) (splitTorusMonomial base κ)

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Quo[" F "]" => stackActionQuotient Tgrp (F).stack (F).action
local notation "tw(" Q "," π "," E "," b ")" => stackFiniteLocallyFree_tensor (PB π E)
    (PB (stackActionQuotientForget Tgrp (Q).stack (Q).action).left
      (torusCharacterLine (splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))).symm b))


local notation "ch" => TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)

local notation "Two[" K ", " E₁ ", " E₀ "]" =>
  ((K).IsStrictlyGE (-1) ∧ (K).IsStrictlyLE 0 ∧ FLF[(K).X (-1)] ∧ FLF[(K).X 0] ∧
    Nonempty (EtaleOf E₁ ≅ ((K).X (-1)).dual) ∧ Nonempty (EtaleOf E₀ ≅ ((K).X 0).dual))
/-- `Presented B₁ B₀ A`: the object `A` is given by a complex of two bundles in degrees `-1` and `0`,
whose duals are `B₁` and `B₀`. -/
structure BigJAssembly.Presented {X : StackInGroupoids.{0}} (B₁ B₀ : StackFiniteLocallyFreeModule X)
    (A : DerivedCategory (DifferentialStackModules X)) : Prop where
  out : ∃ K : CochainComplex (DifferentialStackModules X) ℤ,
    Two[K,B₁,B₀] ∧ Nonempty (DerivedCategory.Q.obj K ≅ A)

/-- `PresentedSum B₁ B₀ A`: the sum of the objects `A j` is given by a complex of two bundles in degrees
`-1` and `0`, whose duals are `B₁` and `B₀`. -/
structure BigJAssembly.PresentedSum {X : StackInGroupoids.{0}} {n : ℕ} (B₁ B₀ : StackFiniteLocallyFreeModule X)
    (A : Fin n → DerivedCategory (DifferentialStackModules X)) : Prop where
  out : ∃ K : CochainComplex (DifferentialStackModules X) ℤ,
    Two[K,B₁,B₀] ∧ Nonempty (DerivedCategory.Q.obj K ≅ ⨁ A)

/-- The bundles `leftB`, `rightB` on the product present the sum of the pullbacks of objects on the arms,
as soon as the bundles of each arm present its object. -/
structure BigJAssembly.ArmProduct {n : ℕ} (J : Fin n → FppfSliceStack SpecC)
    (hJ : ∀ i, IsSeparatedDMFiniteType (OnBase (J i))) (count : Fin n → ℕ)
    (parts : ∀ i, Arm (J i) (hJ i) (count i)) {P : StackInGroupoids.{0}}
    (leftB rightB : wt → StackFiniteLocallyFreeModule P)
    (projA : ∀ i, StackInGroupoids.Hom P (OnBase (J i)).X) : Prop where
  out :
    let B := fun i => OnBase (J i)
    let B₁ := fun i => Function.extend (parts i).s ((parts i).B (-1)) (fun _ => stackFiniteLocallyFree_zero _)
    let B₀ := fun i => Function.extend (parts i).s ((parts i).B 0) (fun _ => stackFiniteLocallyFree_zero _)
    ∀ (χ : wt) (A : ∀ i, DerivedCategory (DifferentialStackModules (B i).X)),
      (∀ i, ∃ K : CochainComplex (DifferentialStackModules (B i).X) ℤ,
        Two[K,B₁ i χ,B₀ i χ] ∧ Nonempty (DerivedCategory.Q.obj K ≅ A i)) →
      ∀ {D : StackInGroupoids.{0}} (hD : IsDeligneMumford D) (j : StackInGroupoids.Hom D P)
        (gammaMap : ∀ i, StackInGroupoids.Hom D (B i).X),
      (∀ i, Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory (j.vcomp (projA i)) (gammaMap i))) →
      ∃ R : CochainComplex (DifferentialStackModules D) ℤ,
        Two[R,PB j (leftB χ),PB j (rightB χ)] ∧
        Nonempty (DerivedCategory.Q.obj R ≅ ⨁ fun i =>
          (dmStackDerivedPullback (gammaMap i) (hJ i).1 hD).obj (A i))

/-- The comparison on the ordered gluing family, with the pieces of the arms and of the centre given only
through the diagram and their two-term presentations. -/
structure BigJAssembly.PositiveSeriesPieces : Prop where
  out :
    ∀ (Y F : SmoothProjectiveComplexVariety)
    [ModObj (T₀).X Y.over] (i : F.over ⟶ Y.over) [AlgebraicGeometry.IsClosedImmersion i.left]
    {Wt : Finset ℤ} (_hWt : 0 ∉ Wt) (V : Wt → FiniteLocallyFreeSheaf F.scheme)
    (_hV : IsNormalWeightDecomposition Y F i Wt V)
    (ρ : Torus ⟶ Torus) (χ : ULift.{0} (Fin 1) →₀ ℤ) (_hχ : χ ≠ 0)
    (_hρ : ρ ≫ chr = TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ) χ),
    ∀ (z : Over.mk (𝟙 SpecC) ⟶ TZ)
    (_hz : ∀ v : Fin 1 → ℤ, (Scheme.Γ.map z.left.op) (splitTorusMonomial SpecC v) =
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ((2 : ℂ) ^ v 0))
    (AX : RelativeDmCotangentPresentation (schemeStackMap Y.structureMap))
    (AF : RelativeDmCotangentPresentation (schemeStackMap F.structureMap)),
    IsBundleComplex (AX.cotangentObject sd(Y.scheme) bas) →
    IsBundleComplex (AF.cotangentObject sd(F.scheme) bas) →
    let hX := sd(Y.scheme)
    let hF := sd(F.scheme)
    let hS := sd(SpecC)
    let g := schemeStackMap i.left
    let b := Pseudofunctor.StrongTrans.id (St (schemeStack SpecC))
    let pt := (z ≫ IsoT) ≫ ρ.hom.hom
    let K := AX.cotangentObject hX bas
    let M := Rep(Y.over)
    let Z := (groupSchemeActionProduct TV M).X
    let p : St Z ⟶ St (schemeStack Y.scheme) := pr[TV,M]
    let group := actFst (G := TV) M.toBase
    ∀ cell : Cell(schemeStack F.scheme, schemeStack SpecC; g.vcomp M.toBase,(schemeStackMap F.structureMap).vcomp b),
    ∀ (hZ : IsDeligneMumford Z)
      (q : St Z ⟶ St (schemeStack Y.scheme))
      (α : (dmStackDerivedPullback q hX hZ).obj (complexDual K) ⟶
        (dmStackDerivedPullback p hX hZ).obj (complexDual K))
      (u : St (schemeStack Y.scheme) ⟶ St (schemeStack Y.scheme))
      (β : (dmStackDerivedPullback u hX hX).obj (complexDual K) ⟶
        (dmStackDerivedPullback (Pseudofunctor.StrongTrans.id (St (schemeStack Y.scheme))) hX hX).obj (complexDual K)),
      bigJFixed_target_covers Y.over z ρ AX (Iso.refl K) u β →
      bigJFixed_target_point hX hZ p q group (M.toBase.vcomp (schemeStackMap pt.left)) (complexDual K) α u β →
    (let G := dmStackDerivedPullback g hX hF
    let A := G.obj K
    let C := G.obj (complexDual K)
    let x := fun v : wt => dmMonomialEndo
      ((schemeStackMap F.structureMap).vcomp (schemeStackMap z.left)) v
    let δ := (RelativeDmCotangentDescent hX hF hS.isAlgebraicStack hS.isAlgebraicStack
          (schemeStackMap Y.structureMap) (schemeStackMap F.structureMap) g b cell AX AF).val
    ∃ l : C ⟶ C, bigJFixed_node_action hF hX hZ p q group
      ((schemeStackMap F.structureMap).vcomp (schemeStackMap pt.left)) (complexDual K) α g l ∧
    ∃ e : C ≅ complexDual A, e.hom = dualPullback hX hF g K ∧
    let sep := fun (v : wt) {D : D[schemeStack F.scheme]} (R : Retract D C) =>
      bigJFixed_spectral_retract (l - derivedUnitAction (Z := schemeStack F.scheme) (x v) C) R
    (∃ (P : Retract (AF.cotangentObject hF hS.isAlgebraicStack) A)
      (R : Retract (complexDual (AF.cotangentObject hF hS.isAlgebraicStack)) C),
      P.r = δ ∧ R.i = complexDualMap P.r ≫ e.inv ∧ R.r = e.hom ≫ complexDualMap P.i ∧ sep 0 R) ∧
    (∀ j : Wt, ∃ R : Retract (complexDual ((L((schemeStack F.scheme))).obj
      ((normalChartEtaleModule F.scheme).obj (V j).dual.obj))) C, sep (idx χ j) R) ∧
    ∀ v : wt, v ≠ 0 → v ∉ Set.range (fun j : Wt => idx χ j) →
      ∃ R : Retract (complexDual (0 : D[schemeStack F.scheme])) C, sep v R) →

    ∀ (hTor : IsSplitTorusOver T₁) {n m h : ℕ} (u : Fin (n+1) ↪ Fin m) (σ : Fin h → Fin m)
      (d : H₂(F)) (β : Fin (n+1) → H₂(Y)) (total : H₂(Y)),
    let slots := fun i => Finset.univ.filter fun a => σ a = i
    let ord := fun i => (slots i).orderEmbOfFin rfl
    let count := fun j => (slots (u j)).card
    (∀ l, l ∉ Set.range u → (slots l).card = 1) →
    (show H₂(Y) from IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map i) d) + ∑ j, β j = total →
    let _instY : ModObj (T₁).X Y.over := liftedTorusModObj Y.over
    ∀ (change refineA : Fin (n+1) → (T₁ ⟶ T₁))
      (_ : ∀ j, TauCeti.GroupScheme.IsIsogeny (change j))
      (_ : ∀ j, change j ≫ refineA j = ρ),
    let mods := fun j => CategoryTheory.Mod.scalarRestriction (refineA j).hom.hom Y.over
    let Xₐ := fun j => letI := mods j
      stableMapEquivariantChowStack Y T₁ hTor (count j+1) (β j) (𝟙 T₁)
    ∀ (Dₐ : Fin (n+1) → StackOver base)
      (evA : ∀ j, StackOver.Hom (Dₐ j) (Xₐ j).toStackOver)
      (compA : ∀ j, ConnectedComponents (StackPoints (Dₐ j).X))
      (arm : ∀ j, FixedComponentLocalizationInclusion (Xₐ j) (evA j) (compA j))
      (parts : ∀ j, Arm (arm j).stack (arm j).isDM (count j))
      (sums : ∀ j, wt → D[(OnBase (arm j).stack).X]),
    (∀ j, letI := mods j
      BigJFixedSeriesArmData Y hTor (count j) (β j) z ρ (change j) (refineA j) AX (Iso.refl K)
        hZ q α (evA j) (arm j) (parts j) (sums j)) →
    let cen : FppfSliceStack base := ⟨Degree(F,m+1,d),
      HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} F (m+1) d,
      HilbertGraph.homologicalDegreeComponent_isStack.{0} F (m+1) d⟩
    let hReal := (stableMapDMRealization_dm F (m+1) d).1
    ∀ (UC : StableMapUniversalCurve F (m+1) d)
      (E₀ : Wt → StackFiniteLocallyFreeModule (schemeStack F.scheme))
      (p : StackOver.Hom M(F,m+1,d) (OnBase cen))
      (e : M(F,m+1,d) = OnBase cen) (_ : p = eqToHom (congrArg StackOver.toOver e))
      (cot : Fin (m+1) → StackFiniteLocallyFreeModule (OnBase cen).X),
    (∀ j, Nonempty (stackFiniteLocallyFree_toEtale (PB p.left (cot j)) ≅
      stableMapPsiPowerCotangentModule F (m+1) d hReal
        (chosenStableMapMarkedCotangentPresentation F (m+1) d hReal) j)) →
    (∀ j, Nonempty ((SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
      (stackFiniteLocallyFree_toEtale (E₀ j)) ≅ (normalChartEtaleModule F.scheme).obj (V j).obj)) →
    ∀ (X : FppfSliceStack base) (_hXX : IsSeparatedDMFiniteType (OnBase X))
      (cn : StackOver.Hom (OnBase X) (OnBase cen))
      (a : ∀ j, StackOver.Hom (OnBase X) (OnBase (arm j).stack))
      {ProdA : StackInGroupoids.{0}} (pK : StackInGroupoids.Hom (OnBase X).X ProdA)
      (projA : ∀ j, StackInGroupoids.Hom ProdA (OnBase (arm j).stack).X)
      (pD : StackInGroupoids.Hom (OnBase X).X (OnBase cen).X),
    Nonempty Cell((OnBase X).X,(OnBase cen).X;cn.left,pD) →
    (∀ j, Nonempty Cell((OnBase X).X,(OnBase (arm j).stack).X;(a j).left,pK.vcomp (projA j))) →
    ∀ (normals : Fin (m+1) → Wt → StackFiniteLocallyFreeModule (OnBase cen).X),
    (∀ l j, PB p.left (normals l j) = PB (evaluationProductMorphism F (m+1) d).left
      (PB (schemeStackMap (WidePullback.π (fun _ : Fin (m+1) => F.over.hom) l)) (E₀ j))) →
    ∀ (leftB rightB : wt → StackFiniteLocallyFreeModule ProdA),
    ArmProduct (fun j => (arm j).stack) (fun j => (arm j).isDM) count parts leftB rightB projA →
    ∀ (RR : ∀ a, StableMapIndexResolution UC hReal ((normalChartEtaleModule F.scheme).obj (V a).obj))
      (EE GG : Wt → StackFiniteLocallyFreeModule (OnBase cen).X),
    (∀ a, Nonempty (stackFiniteLocallyFree_toEtale (PB p.left (EE a)) ≅
      stackFiniteLocallyFree_toEtale (RR a).EA)) →
    (∀ a, Nonempty (stackFiniteLocallyFree_toEtale (PB p.left (GG a)) ≅
      stackFiniteLocallyFree_toEtale (RR a).EB)) →
    let pc := sliceMapOfStackOverHom (F := X) (H := cen) cn
    let pa := fun j => sliceMapOfStackOverHom (F := X) (H := (Xₐ j).stack)
      (cmp (cmp (a j) (arm j).component) (evA j))
    ∀ (gl : X.val ⟶ Degree(Y,h+1,total))
      (tag : ∀ j, MarkedMapObject Y.over.hom (𝟙 base) (count j+1) → Prop)
      (lift : ∀ (U : Over base) j, MarkedMapObject Y.over.hom U.hom (count j+1) → Prop),
    bigJFixed_isOrderedGluing i u σ d β total X pc pa gl tag lift →
    ∀ (τ δ : T₁ ⟶ T₁) (_ : TauCeti.GroupScheme.IsIsogeny τ) (_ : τ ≫ δ = ρ)
      (emb : wt ↪ wt) (_ : emb 0 = 0),
    let up := fun j : wt => up[-j]
    (∀ j, τ ≫ TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ) (up j) =
      TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ) (up (emb j))) →
    let ρ := IsoT
    let degA := total
    let _instTotal : ModObj (T₁).X Y.over := CategoryTheory.Mod.scalarRestriction δ.hom.hom Y.over
    let k := h+1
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
    ∀ (Q : StackOver base) (hQ : IsSeparatedDMFiniteType Q) (_gp : GeometricPoint Q.X)
      (w : StackOver.Hom Q (OnBase F)) (inclQ : StackOver.Hom Q (OnBase X)),
    let x : StackOver.Hom Q M(Y,k,degA) := cmp inclQ real(X,Y,k,degA,gl)
    ∀ (_c : Cell(Q.X,M(Y,k,degA).X; w.left.vcomp i₀, x.left)),
    let C := fun j => PB pD (cot j)
    let Earm := fun j l => PB pK (PB (projA j) ((parts j).line l))
    let ω := fun j => (parts j).weight
    let ZF := trivialEquivariantDMStack F hF 1
    ∀ {desc₀ : _} (hd : IsTorsorQuotientCoconeEvaluation (𝟙 T₁) F F ZF.action (𝟙 _) desc₀),
    let πF := (trivialActionQuotientProjection Tgrp F desc₀ hd).left
    let pull := (stackActionQuotientMap Tgrp F U.stack ZF.action U.action I.equivariant).left
    ∀ (L : Fin k → StackFiniteLocallyFreeModule (Quo[U]).X),
    (∀ l, IsStableMapQuotientMarkedLine Y Tgrp hTor k total (𝟙 Tgrp) l (L l)) →
    let M := fun l => PB pull (L l)
    ∀ (XG RQ : AffineEquivariantDMStack ℂ 1)
      (qG : StackInGroupoids.Hom (Quo[XG]).X Q.X)
      (πQ : StackInGroupoids.Hom (Quo[RQ]).X (OnBase X).X)
      (incl : XG.action.action ⟶ RQ.action.action) (f : XG.action.action ⟶ ZF.action.action)
      (_ : @Iso _ Pseudofunctor.StrongTrans.homCategory (qG.vcomp inclQ.left)
        ((equivariantQuotientMap XG RQ incl).vcomp πQ))
      (_ : @Iso _ Pseudofunctor.StrongTrans.homCategory (qG.vcomp w.left)
        ((equivariantQuotientMap XG ZF f).vcomp πF)),
    let free := (Finset.univ.map u)ᶜ
    ∀ (B : Fin h → StackFiniteLocallyFreeModule (OnBase X).X)
      (chars : Fin h → ULift.{0} (Fin 1) →₀ ℤ),
    (∀ j (a : Fin (count j)), B (ord (u j) a) = Earm j a.castSucc ∧ chars (ord (u j) a) = ω j a.castSucc) →
    (∀ l, σ l ∈ free → B l = C (σ l).castSucc ∧ chars l = 0) →
    (∀ l x t, ((B l).pullback x).rank t = 1) →
    (∀ x t, ((C (Fin.last m)).pullback x).rank t = 1) →
    let κ := fun j => dn[ω j (Fin.last (count j))]
    let iN := fun a : Wt => dn[-(a.val • χ)]
    let N := fun j => Function.extend iN (fun a => PB inclQ.left (PB pD (normals (u j).castSucc a)))
      (fun _ => stackFiniteLocallyFree_zero _)
    let S := fun j i => if i = κ j then stackFiniteLocallyFree_dual
      (stackFiniteLocallyFree_tensor (PB inclQ.left (C (u j).castSucc))
        (PB inclQ.left (Earm j (Fin.last (count j))))) else stackFiniteLocallyFree_zero _
    let iC := fun (G : Wt → StackFiniteLocallyFreeModule (OnBase cen).X) =>
      Function.extend iN G (fun _ => stackFiniteLocallyFree_zero _)
    ∃ (R : wt → Fin (n+1) → DerivedCategory (DifferentialStackModules Q.X))
      (T : wt → DerivedCategory (DifferentialStackModules Q.X)),
    (∀ i ≠ 0, PresentedSum (PB (inclQ.left.vcomp pK) (leftB i)) (PB (inclQ.left.vcomp pK) (rightB i)) (R i)) ∧
    (∀ i, Presented (PB (inclQ.left.vcomp pD) (iC GG i)) (PB (inclQ.left.vcomp pD) (iC EE i)) (T i)) ∧
    (let D := DifferentialStackModules Q.X
    ∀ i : Fin 1 →₀ ℤ, i ≠ 0 →
      ∃ (A₀ A₁ : DerivedCategory D),
        (∀ j, emb j = i → Nonempty ((dmStackDerivedPullback w.left hF.1 hQ.1).obj
          ((mkSplitTorusWeightSummandsObjData 1 F hF.1 (H.obj E.E) e₁).summand (Multiplicative.ofAdd j)) ≅ A₀)) ∧
        (i ∉ Set.range emb → IsZero A₀) ∧
        Nonempty (A₁ ≅ ⨁ (Fin.cons (α := fun _ => DerivedCategory D) (T i) (R i))) ∧
        ∃ (NT : DerivedCategory D) (WN : Fin (n+1) → DerivedCategory D)
          (P R₀ : Fin (n+1) → D) (V W X Y : DerivedCategory D)
          (n : NT ⟶ V) (a : V ⟶ W) (δ : W ⟶ NT⟦(1 : ℤ)⟧)
          (l : A₀ ⟶ W) (t : W ⟶ X) (u : X ⟶ A₀⟦(1 : ℤ)⟧)
          (j : A₁ ⟶ V) (b : V ⟶ Y) (v : Y ⟶ A₁⟦(1 : ℤ)⟧) (d : X ⟶ Y),
          Triangle.mk n a δ ∈ distTriang (DerivedCategory D) ∧
          Triangle.mk l t u ∈ distTriang (DerivedCategory D) ∧
          Triangle.mk j b v ∈ distTriang (DerivedCategory D) ∧
          TrianglePath ((List.ofFn fun k => (DerivedCategory.singleFunctor D 0).obj (R₀ k)).map
            fun O => O⟦(1 : ℤ)⟧) d ∧ a ≫ t ≫ d = b ∧
          Nonempty (NT ≅ ⨁ WN) ∧
          (∀ j, Nonempty (WN j ≅ (DerivedCategory.singleFunctor D 0).obj (P j))) ∧
          (∀ j, FLF[P j]) ∧ (∀ j, FLF[R₀ j]) ∧
          (∀ j, Nonempty (EtaleOf (N j i) ≅ (P j).dual)) ∧
          (∀ j, Nonempty (EtaleOf (S j i) ≅ (R₀ j).dual))) ∧
    let eu := fun E a => localizedEquivariantChowCap ZF (characterWeightEulerFactor ZF (PB πF E) 1 a)
    ∃ L₀ : Fin (h+1) → StackFiniteLocallyFreeModule (Quo[ZF]).X,
    (∀ l x t, ((L₀ l).pullback x).rank t = 1) ∧
    let pb := fun l => PB (equivariantQuotientMap XG ZF f) (L₀ l)
    let p := equivariantQuotientMap XG RQ incl
    (∀ l : Fin h, σ l ∈ free →
      Nonempty ((pb l.castSucc).carrier ≅ (PB p (PB πQ (C (σ l).castSucc))).carrier)) ∧
    Nonempty ((pb (Fin.last h)).carrier ≅ (PB p (PB πQ (C (Fin.last m)))).carrier) ∧
    (∀ l : Fin h, σ l ∉ free →
      Nonempty ((pb l.castSucc).carrier ≅ (PB p tw(RQ,πQ,B l,chars l)).carrier)) ∧
    ∀ l, ∃ E a b, τ ≫ ch a = ch b ∧ localizedEquivariantChernCap ZF (M l) 1 = eu E a ∧
      localizedEquivariantChernCap ZF (L₀ l) 1 = eu E b

/-- The pieces of the comparison have the presentations of the arms and of the centre. -/
theorem BigJAssembly.PositiveSeriesResult.pieces (h : PositiveSeriesResult) : PositiveSeriesPieces := by
  constructor
  refine fun Y F actBase i hi Wt hw V hv cover ζ hzeta hcover z hz AX AF hk hkF cell hZ actY αY aY bY cov hp node
    hTor n m h' u σ d β total card sumEq change refineA hch hrr Dₐ evA compA arm parts sums data
    UC E₀ p e ep cot hcot isoE X hXX cn a prod pK projA pD cellC cellA normals en
    leftB rightB ordered RR EE GG ea eb gl tag lift glued
    τ δ hτ hc emb hem hwt D ev comp I actS hs mu E marked θ hθ desc hd
    Q hQ gp w inc c desc₀ hdπ L hL XG RQ qG πQ incl f sq sf B chars armEq cenEq rb rc => ?_
  have both := h.out Y F i hw V hv cover ζ hzeta hcover z hz AX AF hk hkF cell hZ actY αY aY bY cov hp node
    hTor u σ d β total card sumEq change refineA hch hrr Dₐ evA compA arm parts sums data
    UC E₀ p e ep cot hcot isoE X hXX cn a pK projA pD cellC cellA normals en gl tag lift glued
    τ δ hτ hc emb hem hwt ev I actS hs mu E marked θ hθ desc hd
    Q hQ gp w inc c hdπ L hL XG RQ qG πQ incl f sq sf B chars armEq cenEq rb rc
  refine ⟨_, _, ?arms, ?centre, both.1, both.2⟩
  case centre =>
    intro l
    constructor
    exact bigJFixed_centre_weights UC (stableMapDMRealization_dm F (m+1) d).1 hw ζ hzeta
      (fun a => (normalChartEtaleModule F.scheme).obj (V a).obj) RR p e ep EE GG ea eb hQ.1 (inc.left.vcomp pD) l
  case arms =>
    intro i hi
    constructor
    let : ModObj (T₁).X Y.over := liftedTorusModObj Y.over
    let mods := fun j => CategoryTheory.Mod.scalarRestriction (refineA j).hom.hom Y.over
    exact capPositiveProductOfInclusion arm (fun l => (arm l).isDM)
      _ parts leftB rightB projA ordered.out hQ.1 inc.left pK sums
      (fun l => letI := mods l; (data l).presentation.1) (fun l => letI := mods l; (data l).presentation.2) i hi _ (fun _ => rfl)

end HodgeAtoms
