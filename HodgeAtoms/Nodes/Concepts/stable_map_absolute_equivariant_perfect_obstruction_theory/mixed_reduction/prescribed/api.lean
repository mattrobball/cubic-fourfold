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
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.joint.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.family.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.resolve
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_map_obstruction_complex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_square.of_family
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.intrinsic
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.charts
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.charts
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.intrinsic
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_relative_data
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.prescribed
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.prescribed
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
open TauCeti.SheafOfModules (ringCatSheaf)
set_option quotPrecheck false
local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "GTor(" r ")" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))
local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Modules" X => DifferentialStackModules X
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Der[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

attribute [local irreducible] stableMapEquivariantChowStack stackActionQuotientForget
  stackActionQuotientSlicePresentation sliceExtension sliceExtensionTotalComparison
  instCategoryDerivedCategory
/-- Produce the mixed obstruction theory from its natural family, intrinsic
comparison and a two-term resolution of each marked complex. -/
theorem mixedIntrinsicFamily_chart (X : SmoothProjectiveComplexVariety) (T : Grp (Over S₀))
    (hT : IsSplitTorusOver T) [ModObj T.X X.over] {r : ℕ} (ρ : GTor(r) ⟶ T) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint X.over))
    {v d : ℤ} (a : EdidinGrahamStablePair (K := ℂ) r v d)
    (Y : Over a.pair.quotient.left)
    (cover : a.pair.torsorObject.E ⊗ X.over ⟶ (Over.map a.pair.quotient.hom).obj Y)
    (hM : IsSeparatedDMFiniteType (a.mixed (stackActionQuotientForget GTor(r)
      (stableMapEquivariantChowStack X T hT n β ρ).stack
      (stableMapEquivariantChowStack X T hT n β ρ).action)))
    (base : StackOver S₀) (smooth : SmoothAlgebraicStackOfDimension base (0 + a.pair.dimension - r))
    (f : StackOver.Hom (a.mixed (stackActionQuotientForget GTor(r)
      (stableMapEquivariantChowStack X T hT n β ρ).stack
      (stableMapEquivariantChowStack X T hT n β ρ).action)) base)
    (pot : RelativePerfectObstructionTheory f.left hM.1 smooth.1)
    (e : StackInGroupoids.Hom base.X (schemeStack a.pair.quotient.left))
    (he : (StackOver.twoFibreProductSnd (stackActionQuotientForget GTor(r)
      (stableMapEquivariantChowStack X T hT n β ρ).stack
      (stableMapEquivariantChowStack X T hT n β ρ).action) a.classifying).left = f.left.vcomp e)
    (mark : Der[(a.mixed (stackActionQuotientForget GTor(r)
      (stableMapEquivariantChowStack X T hT n β ρ).stack
      (stableMapEquivariantChowStack X T hT n β ρ).action)).X] → Prop)
    (test : ∀ {W E L K : DerivedCategory (DifferentialStackModules (a.mixed (stackActionQuotientForget GTor(r)
      (stableMapEquivariantChowStack X T hT n β ρ).stack
      (stableMapEquivariantChowStack X T hT n β ρ).action)).X)},
      (W ⟶ L) → (E ⟶ K) → (L ⟶ K) → Prop)
    (heq : ∀ V, (e.app V).toFunctor.IsEquivalence)
    (ha : letI := a.pair.torsorObject.act
          IsAlgebraicAssociatedBundle (ModObj.smul (M := (GTor(r)).X) (X := a.pair.torsorObject.E))
            ((ρ.hom.hom ▷ X.over) ≫ ModObj.smul (M := T.X) (X := X.over)) a.pair.torsorObject.π Y cover)
    [hs : Smooth Y.hom]
    (hresolve : let M := stableMapEquivariantChowStack X T hT n β ρ
                let q := stackActionQuotientForget GTor(r) M.stack M.action
                ∀ E, mark E → ∃ R : CochainComplex (Modules (a.mixed q).X) ℤ,
                  R.IsStrictlyGE (-1) ∧ R.IsStrictlyLE 0 ∧ (∀ n : ℤ, n = -1 ∨ n = 0 →
                    SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[(a.mixed q).X])) (R.X n)) ∧
                  Nonempty (DerivedCategory.Q.obj R ≅ E))
    (hI : mixedIntrinsicFamily X T hT ρ n β a Y cover hM base smooth f pot e he mark test) :
    MixedChartStage X T hT ρ n β a Y cover hM base smooth f pot test := by
  refine (naturalMixedStableMap_exists_relativePOTData X T hT ρ n β).elim fun tr h =>
    h.elim fun system hdata => ?_
  have htr := hdata.1
  dsimp only [mixedIntrinsicFamily] at hI
  refine (hI system htr).elim fun Φ hΦ => hΦ.2.2.elim fun p hpi => ?_
  have hb := hΦ.1
  have hnat := hΦ.2.1
  have hp := hpi.1
  have hcomp := hpi.2.1
  have hi := hpi.2.2
  refine (Stack.mixedFamilyForgetful Y n).elim fun p₀ h => h.elim fun mp h =>
    h.elim fun hBG h => h.elim fun hBS h => h.elim fun hCG hCS => ?_
  unfold MixedChartStage
  refine ⟨hs, Φ, hb, hnat, p₀, mp, hBG, hBS, hCG, hCS, ?_⟩
  unfold MixedChartSquare
  have := degreeStableMapProperty_isClosed X n β
  have := stableMapObjectProperty_isClosed Y.hom n
  let M := stableMapEquivariantChowStack X T hT n β ρ
  let q := stackActionQuotientForget GTor(r) M.stack M.action
  let moduli : StackOver a.pair.quotient.left :=
    StackOver.mk (a.mixed q).X (StackOver.twoFibreProductSnd q a.classifying).left
  let BB := StackOver.ofSlice (prestableCurveStack n a.pair.quotient.left) hBG hBS
  let CC := StackOver.ofSlice ((universalPrestableCurve.{0} n).over a.pair.quotient.left) hCG hCS
  let pp : StackInGroupoids.Hom moduli.X BB.X :=
    Pseudofunctor.StrongTrans.vcomp Φ (sliceExtensionMap p₀)
  refine (hdata.2 a Y cover ha hM Φ hb hnat p hp hcomp p₀ mp hBG hBS hCG hCS).elim fun F h₁ =>
    h₁.elim fun hF h₂ => h₂.elim fun hN h₃ => h₃.elim fun hU h₄ =>
    h₄.elim fun hB h₅ => h₅.elim fun hC h₆ => h₆.elim fun hρ h₇ =>
    h₇.elim fun eF h₈ => h₈.elim fun hc build => ?_
  have hf : moduli.toBase = pp.vcomp BB.toBase :=
    (vcomp_sliceExtensionMap_vcomp_sliceToBase (M := moduli.X) Φ p₀ moduli.toBase hb).symm
  have hcompared := hi p₀ mp hBG hBS hCG hCS F hF hN hU hB hC hρ eF hc hf
  have marked := hcompared.1
  have compat := hcompared.2
  obtain ⟨R, ge, le, free, ⟨iso⟩⟩ := hresolve _ marked
  refine ⟨hB,hf,e,heq,he,?_⟩
  intro aB
  let a' := hC.nonempty_smoothAtlas.some
  let aS := (schemeStack_isDeligneMumford a.pair.quotient.left).isAlgebraicStack.nonempty_smoothAtlas.some
  let Good (I : RelativeDmCotangentPresentation pp) (R : CochainComplex (Modules moduli.X) ℤ)
      (ψ : DerivedCategory.Q.obj R ⟶ I.cotangentObject hN hB) : Prop :=
      ∀ P : RelativeDmCotangentPresentation moduli.toBase,
      let c := (RelativeDmCotangentDescent hN hN (schemeStack_isDeligneMumford a.pair.quotient.left).isAlgebraicStack smooth.1 moduli.toBase f.left
        (𝟙 _) e (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) moduli.toBase ≪≫
          eqToIso (C := moduli.X.toSchPseudofunctor ⟶ (schemeStack a.pair.quotient.left).toSchPseudofunctor) he)
        P pot.presentation).val
      let d := (RelativeDmCotangentDescent hN hN (schemeStack_isDeligneMumford a.pair.quotient.left).isAlgebraicStack hB moduli.toBase pp
        (𝟙 _) BB.toBase (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) moduli.toBase ≪≫
          eqToIso (C := moduli.X.toSchPseudofunctor ⟶ (schemeStack a.pair.quotient.left).toSchPseudofunctor) hf)
        P I).val
      ∃ b : pot.presentation.cotangentObject hN smooth.1 ⟶ I.cotangentObject hN hB,
        c ≫ b = d ∧ test pot.morphism ψ b
  refine Exists.elim (build R ge le free ⟨iso⟩ aB a' aS Good ?_) ?_
  · intro I E φ hE hφ
    let i := iso ≪≫ hE.some.symm
    exact ⟨R,ge,le,free,i,compat aB a' aS I E φ hE hφ R i⟩
  · rintro D ⟨db, _, da, _, _, ok⟩
    exact ⟨D, db, da, ok⟩

end HodgeAtoms
