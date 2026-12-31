module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.splitTorus_quotientDerivedPullbackDescent_exists
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands_public.mkSplitTorusWeightSummandsObjData

public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u v

set_option backward.isDefEq.respectTransparency false

set_option synthInstance.maxSize 512
set_option warn.classDefReducibility false in
attribute [local instance] HodgeAtoms.Stack.smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor





set_option quotPrecheck false in
local notation "Weights" r:max => TauCeti.SplitTorus.characterGroup (Fin r)



/-- Compatibility properties of `SplitTorusWeightSummandsObjData`: agreement on cohomology
sheaves with the module weight projectors, affine-chart agreement of those module projectors
with the comodule coefficient projectors, termwise weight-`χ` subbundle presentations for
equivariant vector-bundle presentations, and two-term presentations in degrees `[-1, 0]` for
`K_0`. -/
structure SplitTorusWeightSummandsCompat {S : Scheme.{u}} (r : ℕ)
    (Y : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S))
    (hY : IsDeligneMumford (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X)
    {K : DerivedCategory.{u + 1}
      (DifferentialStackModules (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X)}
    {desc : EquivariantActionGroupoidDescent S (splitTorusOver S (ULift.{u} (Fin r))).X hY
      (trivialDmStackGroupAction (splitTorusOver S (ULift.{u} (Fin r))) Y) K
      (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
        ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
         (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ hY)
      (HodgeAtoms.Stack.smallEtaleHasDerivedCategory (groupSchemeActionProduct
        (splitTorusOver S (ULift.{u} (Fin r))).X
        ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
         (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩).X)
      (groupSchemeActionTriple_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
        ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
         (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ hY)
      (HodgeAtoms.Stack.smallEtaleHasDerivedCategory (tripDom (S := S) (G := (splitTorusOver S (ULift.{u} (Fin r))).X)
        (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase))}
    (W : SplitTorusWeightSummandsObjData r Y hY K desc) : Prop where
  /-- The global projectors induce the corresponding module weight projectors on every
  cohomology sheaf `H^n(K)`. -/
  cohomology_compat : DerivedWeightCohomologyCompat r Y hY K desc
  /-- Affine-chart compatibility of the module projectors: on every affine étale chart
  `Spec A ⟶ Y` the module projector is the comodule coefficient projector
  `TauCeti.Comodule.weightProj` with image the weight space
  `TauCeti.DiagonalizableGroup.weightSpace`, commuting with chart restriction. -/
  chart_compat : ModuleWeightChartCompat r Y hY
  /-- If `K` has a global presentation `V` by equivariant vector bundles, then for every `χ`
  the termwise weight-`χ` subbundle complex `V_χ` with restricted differential is a global
  vector-bundle presentation of `K_χ`. -/
  bundle_presentation :
    let T := splitTorusOver S (ULift.{u} (Fin r))
    let YOver := StackOver.ofSlice Y.val Y.property.1 Y.property.2
    let Y' : StackOver S := ⟨YOver.X, YOver.toBase⟩
    let hTY := groupSchemeActionProduct_isDeligneMumford T Y' hY
    let hTTY := groupSchemeActionTriple_isDeligneMumford T Y' hY
    let RY := structureSheafCommRing YOver.X.toSchPseudofunctor
    let act := trivialDmStackGroupAction T Y
    ∀ (V : EquivariantVectorBundlePresentation hY act hTY hTTY K desc)
      (χ : TauCeti.SplitTorus.characterGroup (Fin r)),
      (∀ n : ℤ, SheafOfModules.isFiniteLocallyFree (ringCatSheaf RY)
        ((V.weightSubbundleComplex χ).X n)) ∧
      ∃ e : DerivedCategory.Q.obj (V.weightSubbundleComplex χ) ≅ W.summand χ,
        e.hom ≫ (W.split χ).i = DerivedCategory.Q.map (V.weightSubbundleInclusion χ) ≫ V.iso.hom
  /-- In particular, a global equivariant two-term vector-bundle presentation of `K` in degrees
  `[-1, 0]` gives a global two-term presentation of `K_0` in degrees `[-1, 0]` by taking
  weight-zero subbundles term by term with the restricted differential. -/
  twoTerm_fixed_presentation :
    let T := splitTorusOver S (ULift.{u} (Fin r))
    let YOver := StackOver.ofSlice Y.val Y.property.1 Y.property.2
    let Y' : StackOver S := ⟨YOver.X, YOver.toBase⟩
    let hTY := groupSchemeActionProduct_isDeligneMumford T Y' hY
    let hTTY := groupSchemeActionTriple_isDeligneMumford T Y' hY
    let RY := structureSheafCommRing YOver.X.toSchPseudofunctor
    let act := trivialDmStackGroupAction T Y
    let hDerivedProd := HodgeAtoms.Stack.smallEtaleHasDerivedCategory (groupSchemeActionProduct T.X Y').X
    ∀ (pres : GlobalTwoTermPresentation YOver.X hY K)
      (lin : EquivariantTwoTermLinearization S T.X hY act K pres hTY),
      EquivariantTwoTermLinearization.PresentationSquare S T.X hY lin hDerivedProd desc →
      (hNegQc : (SheafOfModules.isQuasicoherent (ringCatSheaf RY)) pres.neg) →
      (hZeroQc : (SheafOfModules.isQuasicoherent (ringCatSheaf RY)) pres.zero) →
      let linNeg : DmStackModuleLinearization S T.X hY act hTY hTTY pres.neg :=
        lin.linNeg
      let linZero : DmStackModuleLinearization S T.X hY act hTY hTTY pres.zero :=
        lin.linZero
      let d₀ := moduleWeightSubsheafMap r Y hY hNegQc hZeroQc linNeg linZero pres.differential 1
      ∃ pres₀ : GlobalTwoTermPresentation YOver.X hY W.fixedSummand,
        pres₀.neg = moduleWeightSubsheaf r Y hY pres.neg hNegQc linNeg 1 ∧
        pres₀.zero = moduleWeightSubsheaf r Y hY pres.zero hZeroQc linZero 1 ∧
        HEq pres₀.differential d₀


/-- Verify cohomology compatibility and equivariant vector-bundle presentation compatibility for
`mkSplitTorusWeightSummandsObjData`. -/
theorem mkSplitTorusWeightSummandsCompat {S : Scheme.{u}} (r : ℕ)
    (Y : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S))
    (hY : IsDeligneMumford (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X)
    (K : DerivedCategory.{u + 1}
      (DifferentialStackModules (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X))
    (desc : EquivariantActionGroupoidDescent S (splitTorusOver S (ULift.{u} (Fin r))).X hY
      (trivialDmStackGroupAction (splitTorusOver S (ULift.{u} (Fin r))) Y) K
      (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
        ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
         (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ hY)
      (HodgeAtoms.Stack.smallEtaleHasDerivedCategory (groupSchemeActionProduct
        (splitTorusOver S (ULift.{u} (Fin r))).X
        ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
         (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩).X)
      (groupSchemeActionTriple_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
        ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
         (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ hY)
      (HodgeAtoms.Stack.smallEtaleHasDerivedCategory (tripDom (S := S) (G := (splitTorusOver S (ULift.{u} (Fin r))).X)
        (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase))) :
    SplitTorusWeightSummandsCompat r Y hY (desc := desc)
      (mkSplitTorusWeightSummandsObjData r Y hY K desc) := by
  let T := splitTorusOver S (ULift.{u} (Fin r))
  let YOver := StackOver.ofSlice Y.val Y.property.1 Y.property.2
  let Y' : StackOver S := ⟨YOver.X, YOver.toBase⟩
  let hTY := groupSchemeActionProduct_isDeligneMumford T Y' hY
  let hTTY := groupSchemeActionTriple_isDeligneMumford T Y' hY
  let act := trivialDmStackGroupAction T Y
  let W := mkSplitTorusWeightSummandsObjData r Y hY K desc
  let hDecomp := splitTorus_derivedWeightDecomposition r Y hY
  let hMod := splitTorus_moduleWeightProjectors r Y hY
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hDecomp.2.2.2.1 K desc
  · exact hMod.2.2.2.2.2.2
  · dsimp only
    intro V χ
    refine ⟨fun n => (hMod.2.2.2.2.2.1 (V.complex.X n) (V.locallyFree n) (V.quasicoherent n)
        (V.lin n)).1 χ, ?_⟩
    exact hDecomp.2.2.2.2.2.1 K desc V χ (W.summand χ) ((W.split χ).i) ((W.split χ).r)
      ((W.split χ).retract) (W.split_r_i χ)
  · dsimp only
    intro pres lin hSq hNegQc hZeroQc
    let linNeg : DmStackModuleLinearization S T.X hY act hTY hTTY pres.neg :=
      lin.linNeg
    let linZero : DmStackModuleLinearization S T.X hY act hTY hTTY pres.zero :=
      lin.linZero
    let d₀ := moduleWeightSubsheafMap r Y hY hNegQc hZeroQc linNeg linZero pres.differential 1
    have hIso : Nonempty (DerivedCategory.Q.obj
        (HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0)
          d₀ (by decide)) ≅ W.fixedSummand) := by
      rw [W.fixedSummand_eq]
      exact hDecomp.2.2.2.2.2.2 K desc pres lin hSq hNegQc hZeroQc 1 (W.summand 1) ((W.split 1).i)
        ((W.split 1).r) ((W.split 1).retract) (W.split_r_i 1)
    exact
      ⟨{ neg := moduleWeightSubsheaf r Y hY pres.neg hNegQc linNeg 1
         zero := moduleWeightSubsheaf r Y hY pres.zero hZeroQc linZero 1
         differential := d₀
         neg_locallyFree := (hMod.2.2.2.2.2.1 pres.neg pres.neg_locallyFree hNegQc linNeg).1 1
         zero_locallyFree := (hMod.2.2.2.2.2.1 pres.zero pres.zero_locallyFree hZeroQc linZero).1 1
         iso := Classical.choice hIso }, rfl, rfl, HEq.rfl⟩

/-- Functorial splittings and fixed and moving functors over an underlying functor. -/
structure SplitTorusWeightSummandFunctors
    {C D : Type*} [Category C] [Category.{v} D] {r : ℕ}
    (F : C ⥤ D)
    (summand : Weights r → C → D)
    (incl : ∀ χ E, summand χ E ⟶ F.obj E)
    (retract : ∀ χ E, F.obj E ⟶ summand χ E) where
  summandFunctor : Weights r → (C ⥤ D)
  summandFunctor_obj : ∀ χ E, (summandFunctor χ).obj E = summand χ E
  inclNat : ∀ χ, summandFunctor χ ⟶ F
  retractNat : ∀ χ, F ⟶ summandFunctor χ
  inclNat_app : ∀ χ E, (inclNat χ).app E = eqToHom (summandFunctor_obj χ E) ≫ incl χ E
  retractNat_app : ∀ χ E,
    (retractNat χ).app E = retract χ E ≫ eqToHom (summandFunctor_obj χ E).symm
  fixedFunctor : C ⥤ D
  fixedFunctor_eq : fixedFunctor = summandFunctor 1
  /-- The moving functor is the coproduct of the nontrivial weight functors. -/
  movingCoproduct : ColimitCocone (Discrete.functor
    (fun χ : ULift.{v} {χ : Weights r // χ ≠ 1} => summandFunctor χ.down.1))
  movingInclNat : movingCoproduct.cocone.pt ⟶ F
  /-- The moving inclusion is induced by the inclusions of the nontrivial weights. -/
  movingι_incl : ∀ χ : ULift.{v} {χ : Weights r // χ ≠ 1},
    movingCoproduct.cocone.ι.app ⟨χ⟩ ≫ movingInclNat = inclNat χ.down.1

set_option backward.isDefEq.respectTransparency true in
set_option genInjectivity false in
set_option genSizeOf false in
/-- The functorial weight-summand decomposition package on the equivariant quasi-coherent derived
category `EquivariantQcohDerivedCategory T Q hQ` for a split torus `T = 𝔾_{m,S}^r` acting on a
Deligne–Mumford stack `Y` over `S` with a coherent identification with the trivial action. -/
structure SplitTorusWeightSummands {S : Scheme.{u}} (r : ℕ)
    (Y : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S))
    (hY : IsDeligneMumford (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X)
    {A : CoherentGroupPresheafAction (yonedaGrp.obj (splitTorusOver S (ULift.{u} (Fin r)))) Y.val}
    (triv : CoherentActionTrivialization A)
    (Q : CoherentStackActionQuotient A)
    (hQ : IsAlgebraicStack
      (StackOver.ofSlice Q.stack.val Q.stack.property.1 Q.stack.property.2).X)
    (quotient : QuotientDerivedPullbackDescentData r Y hY triv Q hQ) where
  /-- Object-level weight-summand decomposition data for `K = Lq^* E`. -/
  atObj : ∀ E, SplitTorusWeightSummandsObjData r Y hY (quotient.pullback.obj E)
    (quotient.descent E)
  /-- Cohomology, affine-chart, and vector-bundle presentation compatibilities for each `E`. -/
  compat : ∀ E, SplitTorusWeightSummandsCompat r Y hY (desc := quotient.descent E) (atObj E)
  /-- The weight inclusions and retractions are natural in the equivariant object. -/
  functorial : SplitTorusWeightSummandFunctors (r := r) quotient.pullback
    (fun χ E => (atObj E).summand χ)
    (fun χ E => ((atObj E).split χ).i)
    (fun χ E => ((atObj E).split χ).r)

/-- Choose the descent data specified by the labelled quotient comparison. -/
@[irreducible]
def splitTorusQuotientDescent {S : Scheme.{u}} (r : ℕ)
    (Y : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S))
    (hY : IsDeligneMumford (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X)
    {A : CoherentGroupPresheafAction (yonedaGrp.obj (splitTorusOver S (ULift.{u} (Fin r)))) Y.val}
    (triv : CoherentActionTrivialization A)
    (Q : CoherentStackActionQuotient A)
    (hQ : IsAlgebraicStack
      (StackOver.ofSlice Q.stack.val Q.stack.property.1 Q.stack.property.2).X) :
    QuotientDerivedPullbackDescentData r Y hY triv Q hQ :=
  (splitTorus_quotientDerivedPullbackDescent_exists r Y hY triv Q hQ).some

set_option backward.isDefEq.respectTransparency true in
/-- Given any scheme `S`, the rank-`r` split torus `T = 𝔾_{m,S}^r` with character lattice `Λ = ℤ^r`,
any Deligne–Mumford stack `Y` over `S` with a coherent `T`-action identified coherently with the
trivial action, and an algebraic quotient stack `Q = [Y/T]`, construct the functorial split-torus
weight-summand decomposition on `EquivariantQcohDerivedCategory T Q hQ`: derived pullback `K`,
descent data, coaction `K ⟶ Rp_* Lp^* K`, projection formula `Rp_* Lp^* K ≅ K ⊗^L 𝒪_Y[Λ]`,
orthogonal idempotent global weight projectors `e_χ`, weight summands `K_χ`, `K_0`, and `K_mov`,
functorial direct sum isomorphism `⨁_{χ ∈ Λ} K_χ ≅ K`, cohomology and affine-chart compatibility,
and termwise equivariant vector-bundle presentations (including two-term presentations in degrees
`[-1, 0]` for `K_0`). -/
@[blueprint "def.split_torus_weight_summands"]
def splitTorusWeightSummands {S : Scheme.{u}} (r : ℕ)
    (Y : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S))
    (hY : IsDeligneMumford (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X)
    {A : CoherentGroupPresheafAction (yonedaGrp.obj (splitTorusOver S (ULift.{u} (Fin r)))) Y.val}
    (triv : CoherentActionTrivialization A)
    (Q : CoherentStackActionQuotient A)
    (hQ : IsAlgebraicStack
      (StackOver.ofSlice Q.stack.val Q.stack.property.1 Q.stack.property.2).X) :
    let pullData := splitTorusQuotientDescent r Y hY triv Q hQ
    SplitTorusWeightSummands r Y hY triv Q hQ pullData := by
  let T := splitTorusOver S (ULift.{u} (Fin r))
  let YOver := StackOver.ofSlice Y.val Y.property.1 Y.property.2
  letI : HasCoproducts.{u + 1} (DerivedCategory.{u + 1} (DifferentialStackModules YOver.X)) :=
    dmSmallHasCoproducts YOver.X
  let pullData := splitTorusQuotientDescent r Y hY triv Q hQ
  let atObj (E : EquivariantQcohDerivedCategory T Q hQ) :=
    mkSplitTorusWeightSummandsObjData r Y hY (pullData.pullback.obj E) (pullData.descent E)
  have hProjNat : ∀ {E₁ E₂ : EquivariantQcohDerivedCategory T Q hQ} (f : E₁ ⟶ E₂)
      (χ : TauCeti.SplitTorus.characterGroup (Fin r)),
      pullData.pullback.map f ≫ derivedWeightProjector r Y hY (pullData.pullback.obj E₂) (pullData.descent E₂) χ =
        derivedWeightProjector r Y hY (pullData.pullback.obj E₁) (pullData.descent E₁) χ ≫ pullData.pullback.map f := by
    intro E₁ E₂ f χ
    exact (splitTorus_derivedWeightDecomposition r Y hY).2.2.1
      (pullData.descent E₁) (pullData.descent E₂)
      (pullData.pullback.map f) (pullData.descent_natural f) χ
  let F := pullData.pullback
  let summand (χ : Weights r) (E : EquivariantQcohDerivedCategory T Q hQ) :=
    (atObj E).summand χ
  let weightSplit (χ : Weights r) (E : EquivariantQcohDerivedCategory T Q hQ) :
      Retract (summand χ E) (F.obj E) := (atObj E).split χ
  have hSplitNat (χ : Weights r) {E₁ E₂ : EquivariantQcohDerivedCategory T Q hQ} (f : E₁ ⟶ E₂) :
      F.map f ≫ ((weightSplit χ E₂).r ≫ (weightSplit χ E₂).i) =
        ((weightSplit χ E₁).r ≫ (weightSplit χ E₁).i) ≫ F.map f := by
    simpa only [weightSplit, (atObj E₂).split_r_i χ, (atObj E₁).split_r_i χ] using hProjNat f χ
  let buildFunctors {C : Type _} {D : Type _} [Category C] [Category.{u + 1} D]
      [HasCoproducts.{u + 1} D] (F : C ⥤ D) (summand : Weights r → C → D)
      (split : ∀ χ E, Retract (summand χ E) (F.obj E))
      (comm : ∀ χ {E₁ E₂ : C} (f : E₁ ⟶ E₂),
        F.map f ≫ ((split χ E₂).r ≫ (split χ E₂).i) =
          ((split χ E₁).r ≫ (split χ E₁).i) ≫ F.map f) :
      SplitTorusWeightSummandFunctors (r := r) F summand
        (fun χ E => (split χ E).i) (fun χ E => (split χ E).r) := by
    have incl_natural (χ : Weights r) {E₁ E₂ : C} (f : E₁ ⟶ E₂) :
        ((split χ E₁).i ≫ F.map f ≫ (split χ E₂).r) ≫ (split χ E₂).i =
          (split χ E₁).i ≫ F.map f := by
      calc
        _ = (split χ E₁).i ≫ (F.map f ≫ ((split χ E₂).r ≫ (split χ E₂).i)) := by
          simp only [Category.assoc]
        _ = (split χ E₁).i ≫ (((split χ E₁).r ≫ (split χ E₁).i) ≫ F.map f) := by
          rw [comm χ f]
        _ = _ := by
          rw [← Category.assoc, ← Category.assoc, (split χ E₁).retract, Category.id_comp]
    let summandFunctor (χ : Weights r) : C ⥤ D :=
      { obj := summand χ
        map := fun {E₁ E₂} f => (split χ E₁).i ≫ F.map f ≫ (split χ E₂).r
        map_id := fun E => by rw [F.map_id, Category.id_comp, (split χ E).retract]
        map_comp := fun {E₁ E₂ E₃} f g => by
          rw [F.map_comp]
          calc
            _ = ((split χ E₁).i ≫ F.map f) ≫ F.map g ≫ (split χ E₃).r := by
              simp only [Category.assoc]
            _ = (((split χ E₁).i ≫ F.map f ≫ (split χ E₂).r) ≫ (split χ E₂).i) ≫
                F.map g ≫ (split χ E₃).r := by rw [incl_natural χ f]
            _ = _ := by simp only [Category.assoc] }
    let inclNat (χ : Weights r) : summandFunctor χ ⟶ F :=
      { app := fun E => (split χ E).i
        naturality := fun {E₁ E₂} f => incl_natural χ f }
    let retractNat (χ : Weights r) : F ⟶ summandFunctor χ :=
      { app := fun E => (split χ E).r
        naturality := fun {E₁ E₂} f => by
          dsimp [summandFunctor]
          calc
            _ = (F.map f ≫ ((split χ E₂).r ≫ (split χ E₂).i)) ≫ (split χ E₂).r := by
              rw [Category.assoc, Category.assoc, (split χ E₂).retract, Category.comp_id]
            _ = _ := by rw [comm χ f] <;> simp only [Category.assoc] }
    let movIdx := ULift.{u + 1} {χ : Weights r // χ ≠ 1}
    let movingFamily (χ : movIdx) := summandFunctor χ.down.1
    let moving : ColimitCocone (Discrete.functor movingFamily) :=
      getColimitCocone (Discrete.functor movingFamily)
    let movingToPullback : Cofan movingFamily :=
      Cofan.mk F (fun χ => inclNat χ.down.1)
    exact
      { summandFunctor := summandFunctor
        summandFunctor_obj := fun _ _ => rfl
        inclNat := inclNat
        retractNat := retractNat
        inclNat_app := fun _ _ => (Category.id_comp _).symm
        retractNat_app := fun _ _ => (Category.comp_id _).symm
        fixedFunctor := summandFunctor 1
        fixedFunctor_eq := rfl
        movingCoproduct := moving
        movingInclNat := moving.isColimit.desc movingToPullback
        movingι_incl := fun χ => moving.isColimit.fac movingToPullback ⟨χ⟩ }
  exact
    { atObj := atObj
      compat := fun E => mkSplitTorusWeightSummandsCompat r Y hY
        (pullData.pullback.obj E) (pullData.descent E)
      functorial := buildFunctors F summand weightSplit hSplitNat }

end HodgeAtoms
