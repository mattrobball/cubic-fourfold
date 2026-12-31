module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.marked
import HodgeAtoms.Nodes.Concepts.good_pair_principal_cover_classified

public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.transfer.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.rigid
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.reflect
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.cover
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.two_fibre_product_fst_is_representable_with
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.comparison
public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped MonoidalCategory Bicategory Pseudofunctor.StrongTrans MonObj
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
attribute [local instance 2000] SheafOfModules.instAbelian
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
section
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "GTor(" r ")" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))

/-- Relative model with a prescribed test of the three arrows in its obstruction square. -/
def MixedTestSquare {B : Scheme.{0}} (Y : Over B) [Smooth Y.hom] (n : ℕ)
    (curveDim : ℤ) (moduli : StackOver B)
    (Φ : moduli.X.toSchPseudofunctor ⟶ sliceExtension (stableMapSlicePseudofunctor Y.hom n))
    (p₀ : stableMapSlicePseudofunctor Y.hom n ⟶ prestableCurveStack n B)
    (mp : liftStrongTrans.{1} p₀ ≫ markedCurveStackLiftToFamilies n B ≅
      forgetfulMorphism Y.hom n)
    (hBG : ∀ V : (Over B)ᵒᵖ, IsGroupoid ((prestableCurveStack n B).obj ⟨V⟩))
    (hBS : (prestableCurveStack n B).IsStack (Scheme.fppfTopology.over B))
    (hCG : ∀ V : (Over B)ᵒᵖ, IsGroupoid (((universalPrestableCurve.{0} n).over B).obj ⟨V⟩))
    (hCS : ((universalPrestableCurve.{0} n).over B).IsStack (Scheme.fppfTopology.over B))
    {base : StackOver S} (hN : IsDeligneMumford moduli.X) (hbase : IsAlgebraicStack base.X)
    (fl : StackInGroupoids.Hom moduli.X base.X)
    (E : RelativePerfectObstructionTheory fl hN hbase) (test : ∀ {W E L K : DerivedCategory (DifferentialStackModules moduli.X)},
      (W ⟶ L) → (E ⟶ K) → (L ⟶ K) → Prop) : Prop :=
  let hB₀ := (schemeStack_isDeligneMumford B).isAlgebraicStack
  let BB := StackOver.ofSlice (prestableCurveStack n B) hBG hBS
  let CC := StackOver.ofSlice ((universalPrestableCurve.{0} n).over B) hCG hCS
  let pp : StackInGroupoids.Hom moduli.X BB.X :=
    Pseudofunctor.StrongTrans.vcomp Φ (sliceExtensionMap p₀)
  let qq : StackInGroupoids.Hom CC.X BB.X :=
    sliceExtensionMap ((universalPrestableCurve.{0} n).projectionOver B)
  ∃ (D : StableMapRelativePOTData (U := twoFibreProductStack pp qq) Y.hom curveDim
        moduli pp qq (TauCeti.Stack.twoFiberProduct.fst pp qq)
        (TauCeti.Stack.twoFiberProduct.snd pp qq) (twoFibreProductComm pp qq)
        (fun _ F => IsMixedStableMapTargetMap Y n Φ p₀ mp F))
      (_ : D.b = BB.toBase)
      (hf : moduli.toBase = pp.vcomp D.b)
      (pres : RelativeDmCotangentPresentation moduli.toBase)
      (trans : StackCotangentTransitivityForComposite pp D.b D.hM D.hB hB₀
        D.pot.presentation (hf ▸ pres))
      (e : StackInGroupoids.Hom base.X (schemeStack B))
      (_ : ∀ V, (e.app V).toFunctor.IsEquivalence)
      (he : moduli.toBase = fl.vcomp e)
      (trans₂ : StackCotangentTransitivityForComposite fl e hN hbase hB₀
        E.presentation (he ▸ pres)),
      have transport : ∀ {g g' : StackInGroupoids.Hom moduli.X (schemeStack B)}
          (eqn : g = g') (P : RelativeDmCotangentPresentation g),
          (eqn ▸ P : RelativeDmCotangentPresentation g').cotangentObject hN hB₀ =
            P.cotangentObject hN hB₀ := by
        intro g g' eqn P
        cases eqn
        rfl
      ∃ u : DerivedCategory.Q.obj E.resolution ⟶
          (hf ▸ pres : RelativeDmCotangentPresentation (pp.vcomp D.b)).cotangentObject D.hM hB₀,
        test u D.pot.morphism
          (relativeDmCotangentChangeBaseMap D.b _ trans.chartComparison D.hM D.hB hB₀) ∧
        E.morphism = u ≫ eqToHom (transport hf pres) ≫
          eqToHom (transport he pres).symm ≫
          relativeDmCotangentChangeBaseMap e _ trans₂.chartComparison hN hbase hB₀

/-- A natural associated family with a relative obstruction square satisfying the test. -/
def MixedTestStage (X : SmoothProjectiveComplexVariety) (T : Grp (Over S))
    (hT : IsSplitTorusOver T) [ModObj T.X X.over] {r : ℕ} (ρ : GTor(r) ⟶ T) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint X.over))
    {v d : ℤ} (a : EdidinGrahamStablePair (K := ℂ) r v d)
    (Y : Over a.pair.quotient.left)
    (cover : a.pair.torsorObject.E ⊗ X.over ⟶ (Over.map a.pair.quotient.hom).obj Y)
    (hM : IsSeparatedDMFiniteType (a.mixed (stackActionQuotientForget GTor(r)
      (stableMapEquivariantChowStack X T hT n β ρ).stack
      (stableMapEquivariantChowStack X T hT n β ρ).action)))
    (base : StackOver S) {s : ℤ} (smooth : SmoothAlgebraicStackOfDimension base s)
    (f : StackOver.Hom (a.mixed (stackActionQuotientForget GTor(r)
      (stableMapEquivariantChowStack X T hT n β ρ).stack
      (stableMapEquivariantChowStack X T hT n β ρ).action)) base)
    (E : RelativePerfectObstructionTheory f.left hM.1 smooth.1) (test : ∀ {W E L K : DerivedCategory (DifferentialStackModules (a.mixed (stackActionQuotientForget GTor(r)
      (stableMapEquivariantChowStack X T hT n β ρ).stack
      (stableMapEquivariantChowStack X T hT n β ρ).action)).X)},
      (W ⟶ L) → (E ⟶ K) → (L ⟶ K) → Prop) : Prop :=
  let M := stableMapEquivariantChowStack X T hT n β ρ
  let q := stackActionQuotientForget GTor(r) M.stack M.action
  let B := a.pair.quotient.left
  let bm := (StackOver.twoFibreProductSnd q a.classifying).left
  ∃ (_ : Smooth Y.hom)
    (Φ : (a.mixed q).X.toSchPseudofunctor ⟶ sliceExtension (stableMapSlicePseudofunctor Y.hom n))
    (_ : Nonempty ((Φ ≫ sliceToBase (stableMapSlicePseudofunctor Y.hom n)) ≅ bm))
    (_ : IsNaturalMixedStableMap X T hT ρ n β a Y cover Φ)
    (p₀ : stableMapSlicePseudofunctor Y.hom n ⟶ prestableCurveStack n B)
    (mp : liftStrongTrans.{1} p₀ ≫ markedCurveStackLiftToFamilies n B ≅
      forgetfulMorphism Y.hom n)
    (hBG : ∀ V : (Over B)ᵒᵖ, IsGroupoid ((prestableCurveStack n B).obj ⟨V⟩))
    (hBS : (prestableCurveStack n B).IsStack (Scheme.fppfTopology.over B))
    (hCG : ∀ V : (Over B)ᵒᵖ, IsGroupoid (((universalPrestableCurve.{0} n).over B).obj ⟨V⟩))
    (hCS : ((universalPrestableCurve.{0} n).over B).IsStack (Scheme.fppfTopology.over B)),
    MixedTestSquare Y n ((n : ℤ) - 3 + s)
      (StackOver.mk (a.mixed q).X bm) Φ p₀ mp hBG hBS hCG hCS hM.1 smooth.1 f.left E test

end
end HodgeAtoms
