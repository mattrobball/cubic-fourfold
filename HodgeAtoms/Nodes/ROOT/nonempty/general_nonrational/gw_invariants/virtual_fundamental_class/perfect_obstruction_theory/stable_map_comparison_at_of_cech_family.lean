module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.stableMapCotangentComparisonAt
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.fixedSourceGlobalLiftTorsorActionLaw.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.fixedSourceClassComparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.stableMapCotangentComparisonAt.api

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] _root_.Child1

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option cleanup.letToHave false

local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Modules" X => DifferentialStackModules X

/-- Evaluation and both class laws on a single curve model suffice for the comparison. -/
theorem stableMapComparisonAtOfTests
    {K : Type} [CommRing K] {Y : Scheme.{0}} (y : Y ⟶ Spec (CommRingCat.of K)) [Smooth y]
    {moduli : StackOver (Spec (CommRingCat.of K))}
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom moduli.X B) (q : StackInGroupoids.Hom C B)
    (b : StackInGroupoids.Hom B (schemeStack (Spec (CommRingCat.of K))))
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y))
    (hM : IsDeligneMumford moduli.X) (hB : IsAlgebraicStack B)
    (hU : IsDeligneMumford (twoFibreProductStack p q))
    (hp : HasSeparatedUnramifiedDiagonal p) (I : RelativeDmCotangentPresentation p)
    (E : DerivedCategory (Modules moduli.X)) (φ : E ⟶ I.cotangentObject hM hB)
    (TY : Modules (schemeStack Y)) :
    let U := twoFibreProductStack p q
    let π : StackInGroupoids.Hom U moduli.X := TauCeti.Stack.twoFiberProduct.fst p q
    ∀ (e : DmObstructionGroupEquivalences (moduli := moduli) π F hM hU (SDM Y) E TY)
    (t : SquareZeroLiftingTest p b)
    (model : StableMapCurveModel y p q F t.T t.g)
    (w : StableMapLiftWitness y p q b F hM hU TY t model),
    stableMapEvaluateFormula y p q b F hM hU TY t model w →
    stableMapCotangentComparisonClasses y p q b F hM hB hU hp I E φ TY t model w e →
    ∃ hJ : SheafOfModules.isQuasicoherent
          (ringCatSheaf (structureSheafCommRing (schemeStack t.T.left).toSchPseudofunctor))
          (comparisonIdeal t.i),
        stableMapCotangentComparisonAt p q F (Spec (CommRingCat.of K)) y hM hB hU hp I E φ TY
          t.i t.hi t.b' t.g.left t.h' t.γ
          (e.equivAt t.T t.g (comparisonIdeal t.i) hJ 0)
          (e.equivAt t.T t.g (comparisonIdeal t.i) hJ 1) := by
  intro U π e t model w hEval hClasses
  refine ⟨w.hJ, ?_⟩
  obtain ⟨hBij₀, hBij₁, hTorsorLaw, hAllPres⟩ :=
    (stableMapCotangentComparisonClasses_iff y p q b F hM hB hU hp I E φ TY t model w e).mp
      hClasses
  have hEval' := (stableMapEvaluateFormula_iff y p q b F hM hU TY t model w).mp hEval
  have bicat_app_equiv : ∀ {F₁ G₁ : SchPseudofunctor.{0}}
      (Eeq : Bicategory.Equivalence F₁ G₁) (V : Scheme.{0}),
      (Eeq.hom.app ⟨Opposite.op V⟩).toFunctor.IsEquivalence := fun Eeq V =>
    (CategoryTheory.Equivalence.mk
      (Eeq.hom.app ⟨Opposite.op V⟩).toFunctor
      (Eeq.inv.app ⟨Opposite.op V⟩).toFunctor
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp Eeq.unit ⟨Opposite.op V⟩))
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp Eeq.counit ⟨Opposite.op V⟩))).isEquivalence_functor
  have hr_equiv : ∀ V : Scheme.{0}, (model.r.app ⟨Opposite.op V⟩).toFunctor.IsEquivalence := by
    have hAux : ∀ {X₀ : AlgSpace.{0}} (hX₀ : X₀ = ⟨model.R.space, model.R.isAlgebraicSpace⟩)
        (r₀ : StackInGroupoids.Hom (ofAlgSpace X₀)
          (twoFibreProductStack (X := twoFibreProductStack p q) (Y := moduli.X)
            (Z := schemeStack t.T.left) (TauCeti.Stack.twoFiberProduct.fst.{1, 0} p q) t.g.left))
        (hr₀ : r₀ = (by
          have h : (ofAlgSpace X₀).toSchPseudofunctor =
              CategoryTheory.Pseudofunctor.ofPresheaf.{1} model.R.space := by
            cases hX₀; rfl
          exact Eq.ndrec (motive := fun F₀ : SchPseudofunctor.{0} =>
            Pseudofunctor.StrongTrans F₀
              (TauCeti.Stack.twoFiberProduct (TauCeti.Stack.twoFiberProduct.fst.{1, 0} p q) t.g.left))
            model.R.bicategoricalEquivalence.hom h.symm)),
        ∀ V : Scheme.{0}, (r₀.app ⟨Opposite.op V⟩).toFunctor.IsEquivalence := by
      intro X₀ hX₀ r₀ hr₀ V
      cases hX₀
      rw [hr₀]
      exact bicat_app_equiv model.R.bicategoricalEquivalence V
    exact hAux model.hX model.r model.hr
  have hr'_equiv : ∀ V : Scheme.{0}, (w.r'.app ⟨Opposite.op V⟩).toFunctor.IsEquivalence := by
    have hAux : ∀ {X₀ : AlgSpace.{0}} (hX₀ : X₀ = ⟨w.R'.space, w.R'.isAlgebraicSpace⟩)
        (r₀ : StackInGroupoids.Hom (ofAlgSpace X₀) (twoFibreProductStack q t.h'))
        (hr₀ : r₀ = (by
          have h : (ofAlgSpace X₀).toSchPseudofunctor =
              CategoryTheory.Pseudofunctor.ofPresheaf.{1} w.R'.space := by
            cases hX₀; rfl
          exact Eq.ndrec (motive := fun F₀ : SchPseudofunctor.{0} =>
            Pseudofunctor.StrongTrans F₀ (TauCeti.Stack.twoFiberProduct q t.h'))
            w.R'.bicategoricalEquivalence.hom h.symm)),
        ∀ V : Scheme.{0}, (r₀.app ⟨Opposite.op V⟩).toFunctor.IsEquivalence := by
      intro X₀ hX₀ r₀ hr₀ V
      cases hX₀
      rw [hr₀]
      exact bicat_app_equiv w.R'.bicategoricalEquivalence V
    exact hAux w.hX' w.r' w.hr'
  rw [stableMapCotangentComparisonAt_iff]
  intro A' Bpres AΔ
  obtain ⟨hVan, hAct, hClassComp⟩ := hAllPres A' Bpres AΔ
  refine ⟨hVan, hAct, ?_⟩
  let hf := model.hf.trans (congrArg (fun u => model.π ≫ AlgSpace.ofScheme.map u) t.hbT.symm)
  refine ⟨model.X, w.X', w.j, model.π, w.π', model.r, w.r', model.f, hf, w.sq, model.proper,
    w.flat, hr_equiv, hr'_equiv, ⟨model.eπ⟩, ⟨w.eπ'⟩, ⟨model.ef⟩,
    ⟨(Pseudofunctor.StrongTrans.associator (algebraicSpaceStackMap w.j) w.r'
      (TauCeti.Stack.twoFiberProduct.fst q t.h')).symm ≪≫ w.eC⟩, ?_⟩
  refine ⟨w.coeffModule, w.evaluate, hEval', hBij₀, hBij₁, ?_⟩
  rw [fixedSourceClassComparison_iff] at hClassComp ⊢
  refine ⟨hClassComp.1, ?_⟩
  intro x y'
  have hxy := hClassComp.2 x y'
  dsimp only at hxy ⊢
  let globalLifts := fixedSourceObstructionClass_eq_zero_iff_exists_global_lift
    t.i t.hi t.b' y w.j model.π w.π' w.sq model.proper w.flat model.f hf
  let hne : Nonempty {k : w.X' ⟶ AlgSpace.ofScheme.obj Y //
      w.j ≫ k = model.f ∧ k ≫ AlgSpace.ofScheme.map y = w.π' ≫ AlgSpace.ofScheme.map t.b'} :=
    ⟨w.evaluate y'⟩
  let _ : HasExt.{1} (CategoryTheory.Sheaf (schemeObjectSite (ofAlgSpace model.X).toSchPseudofunctor)
      AddCommGrpCat.{1}) := hasExt_of_enoughInjectives _
  let OX : CategoryTheory.Sheaf (schemeObjectSite (ofAlgSpace model.X).toSchPseudofunctor) RingCat :=
    ⟨_, chartRealizationStructureRingPresheaf_isSheaf model.X⟩
  let FJ := (SheafOfModules.toSheaf OX).obj
    (fixedSourceChartCoefficientModule t.i t.b' y model.X model.π model.f hf)
  let torsor₁ : AddTorsor (CategoryTheory.Sheaf.H FJ 0)
      {k : w.X' ⟶ AlgSpace.ofScheme.obj Y //
        w.j ≫ k = model.f ∧ k ≫ AlgSpace.ofScheme.map y = w.π' ≫ AlgSpace.ofScheme.map t.b'} :=
    (globalLifts.2 hne.some).choose
  let torsor₂ : AddTorsor (CategoryTheory.Sheaf.H FJ 0)
      {k : w.X' ⟶ AlgSpace.ofScheme.obj Y //
        w.j ≫ k = model.f ∧ k ≫ AlgSpace.ofScheme.map y = w.π' ≫ AlgSpace.ofScheme.map t.b'} :=
    w.liftTorsor hne
  have hvadd_eq :
      ∀ (g : {k : w.X' ⟶ AlgSpace.ofScheme.obj Y //
          w.j ≫ k = model.f ∧ k ≫ AlgSpace.ofScheme.map y = w.π' ≫ AlgSpace.ofScheme.map t.b'})
        (D : CategoryTheory.Sheaf.H FJ 0),
        (let _ := torsor₁; D +ᵥ g) =
        (let _ := torsor₂; D +ᵥ g) := by
    intro g D
    let P := canonicalDerivationPseudoTorsor t.i t.hi t.b' y w.j model.π w.π' w.sq w.flat model.f hf
    let e := canonicalDerivationPseudoTorsor_sheaf t.i t.hi t.b' y w.j model.π w.π' w.sq w.flat model.f hf
    have h1 := (globalLifts.2 hne.some).choose_spec g D
    have h2 := ((fixedSourceGlobalLiftTorsorActionLaw_iff t.i t.hi t.b' y w.j model.π w.π' w.sq
      model.f hf (w.liftTorsor hne)).mp (hTorsorLaw hne))
      P e (affineChartSquareZeroLiftAction_chartFormula t.i t.hi t.b' y w.j model.π w.π' w.sq w.flat model.f hf) g D
    let pY := AlgSpace.ofScheme.map y
    let X₀ := Over.mk (model.π ≫ AlgSpace.ofScheme.map (t.i ≫ t.b'))
    let X₁ := Over.mk (w.π' ≫ AlgSpace.ofScheme.map t.b')
    let f₀ : X₀ ⟶ Over.mk pY := Over.homMk model.f hf
    let j₀ : X₀ ⟶ X₁ := Over.homMk w.j (by
      change w.j ≫ w.π' ≫ AlgSpace.ofScheme.map t.b' = model.π ≫ AlgSpace.ofScheme.map (t.i ≫ t.b')
      rw [Functor.map_comp, ← Category.assoc, ← Category.assoc, w.sq.w])
    let hj := squareZeroBaseChange_nilpotent t.i t.hi w.j model.π w.π' w.sq
    let restrictLifts := Equiv.ofBijective _ (HodgeAtoms.sheaf_of_local_lifts pY f₀ j₀ hj).2
    let asOver (k : {k : w.X' ⟶ AlgSpace.ofScheme.obj Y //
        w.j ≫ k = model.f ∧ k ≫ AlgSpace.ofScheme.map y = w.π' ≫ AlgSpace.ofScheme.map t.b'}) :
        {g' : X₁ ⟶ Over.mk pY // j₀ ≫ g' = f₀} :=
      ⟨Over.homMk k.val k.property.2, Over.OverMorphism.ext k.property.1⟩
    have hsec : restrictLifts (asOver (let _ := torsor₁; D +ᵥ g)) =
        restrictLifts (asOver (let _ := torsor₂; D +ᵥ g)) := by
      apply Subtype.ext
      funext V
      exact (h1 V.unop).trans (h2 V.unop).symm
    have hover := restrictLifts.injective hsec
    exact Subtype.ext (congrArg Over.Hom.left (congrArg Subtype.val hover))
  exact (hvadd_eq (w.evaluate y') _).trans hxy

/-- Read the fixed-source obstruction, chartwise lift difference and point evaluation
from a coherent family at the prescribed test, with its given coefficient isomorphisms. -/
@[blueprint "stable_map_comparison_at_of_cech_family"]
theorem stableMapComparisonAtOfCechFamily
    {K : Type} [CommRing K] {Y : Scheme.{0}} (y : Y ⟶ Spec (CommRingCat.of K)) [Smooth y]
    {moduli : StackOver (Spec (CommRingCat.of K))}
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom moduli.X B) (q : StackInGroupoids.Hom C B)
    (b : StackInGroupoids.Hom B (schemeStack (Spec (CommRingCat.of K))))
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y))
    (hM : IsDeligneMumford moduli.X) (hB : IsAlgebraicStack B)
    (hU : IsDeligneMumford (twoFibreProductStack p q))
    (hp : HasSeparatedUnramifiedDiagonal p) (I : RelativeDmCotangentPresentation p)
    (E : DerivedCategory (Modules moduli.X)) (φ : E ⟶ I.cotangentObject hM hB)
    (TY : Modules (schemeStack Y))
    (hTY : TY = (ihom (sheafDifferentialPair
      (inducedEtaleRingedToposMorphism (schemeStackMap y) (SDM (Spec (CommRingCat.of K))) (SDM Y)).structureMap).1).obj
        (𝟙_ (Modules (schemeStack Y)))) :
    let U := twoFibreProductStack p q
    let π : StackInGroupoids.Hom U moduli.X := TauCeti.Stack.twoFiberProduct.fst p q
    ∀ (e : DmObstructionGroupEquivalences (moduli := moduli) π F hM hU (SDM Y) E TY)
    (hFamily : stableMapCotangentComparisonFamily y p q b F hM hB hU hp I E φ TY hTY e)
    (t : SquareZeroLiftingTest p b),
    ∃ hJ : SheafOfModules.isQuasicoherent
          (ringCatSheaf (structureSheafCommRing (schemeStack t.T.left).toSchPseudofunctor))
          (comparisonIdeal t.i),
        stableMapCotangentComparisonAt p q F (Spec (CommRingCat.of K)) y hM hB hU hp I E φ TY
          t.i t.hi t.b' t.g.left t.h' t.γ
          (e.equivAt t.T t.g (comparisonIdeal t.i) hJ 0)
          (e.equivAt t.T t.g (comparisonIdeal t.i) hJ 1) := by
  intro U π e hFamily t
  obtain ⟨models, witnesses, hPointwise, -, -⟩ :=
    (stableMapCotangentComparisonFamily_iff y p q b F hM hB hU hp I E φ TY hTY e).mp hFamily
  let model := models t.T t.g
  let w := witnesses t
  obtain ⟨-, -, hEval, hClasses⟩ :=
    (stableMapCotangentComparisonPointwise_iff y p q b F hM hB hU hp I E φ TY hTY t model w e).mp
      (hPointwise t)
  exact stableMapComparisonAtOfTests y p q b F hM hB hU hp I E φ TY e t model w hEval hClasses

end HodgeAtoms.Stack
