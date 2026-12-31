module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_restricted_line
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_stage_word_of_mixed_chern.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.infinity_gysin_chern

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_mixed_geometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_coordinate_smul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_mixed_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_borel_fibres
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_cover_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_euler_transport
import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf
import HodgeAtoms.Nodes.Concepts.EquivariantComplexGysinPushforward.disjoint
import HodgeAtoms.Nodes.Concepts.borel_associated_bundle_chart.api
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory Opposite Limits TopologicalSpace
open HodgeAtoms.Stack TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped MonObj MonoidalCategory

namespace HodgeAtoms

attribute [local instance high] Pi.mulAction SubMulAction.mulAction

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "T₀" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

/-- The change of indexing used by the master target action. -/
abbrev contactTorusTransport : T ⟶ T₀ :=
  TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
    (Finsupp.single (⟨0⟩ : ULift.{0} (Fin 1)) (1 : ℤ)) ≫
  TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := Fin 1)
    (((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)).toAddEquiv.trans
      (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))).toMultiplicative.toMonoidHom)

local notation "Hβ(" X ")" =>
  (fun j => (TopCat.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) X j : Type))

/-- Compare the Chern classes once the orbit cover is identified. -/
theorem contact_associated_chern
    (X : Over S) (act : ModObj (T₀).X X)
    (L : InvertibleSheaf X.left)
    (lin : @CoherentLinearizationGeneral S (T₀).X inferInstance X.left X.hom act L.obj)
    (A : AnalyticLineLinearization X.hom act L lin) :
    letI := act
    letI : MulAction (𝟙_ (Over S) ⟶ (T₀).X) (ComplexPoint X) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint X) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    ∀ [ContinuousSMul ℂˣ (ComplexPoint X)],
    ∀ (s : ℕ) (U W : Over S)
      (coordinates : ComplexPoint U ≃ₜ Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ))
      (cover : U ⊗ X ⟶ W) (M : InvertibleSheaf W.left)
      (eY : ComplexPoint W ≃ₜ borelApproximation (ComplexPoint X) s),
    (∀ u x, eY (Point.map cover (CartesianMonoidalCategory.lift u x)) =
      TauCeti.BalancedProduct.mk ℂˣ (coordinates u) x) →
    ContactCoverLine X act L lin s U W coordinates cover M →
    2 ≤ s → ∀ (m : ℕ) [SmoothOfRelativeDimension m W.hom]
      [T2Space (ComplexPoint W)] [SecondCountableTopology (ComplexPoint W)] [CompactSpace (ComplexPoint W)],
    ∃ c : Hβ(borelApproximation (ComplexPoint X) s) 2,
      DirectSum.of (Hβ(borelApproximation (ComplexPoint X) s)) 2 c =
        borelStageRestriction (ComplexPoint X) s (
        DirectSum.lof ℂ ℕ (borelRingFamily (ComplexPoint X)) 2
          (equivariantFirstChernClass (ComplexPoint X)
            (topologicalLineBundleOnPoints X L.obj
              (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj)).Fiber
            A.lift A.lift_one A.lift_mul A.lift_continuous)) ∧
      complexIntegralClass (TopCat.of (ComplexPoint W)) 2
        (algebraicLineBundleFirstChernClass W m M) =
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
          (TopCat.ofHom eY.toContinuousMap) 2).hom c := by
  let := act
  let : MulAction (𝟙_ (Over S) ⟶ (T₀).X) (ComplexPoint X) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint X) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  intro inst s U W coord cover M eY hpt hcov hs m sm sep sc cmp
  have hcvr := contact_cover_equiv X act L lin A s U W coord cover M eY
    hpt hcov
  let F := (topologicalLineBundleOnPoints X L.obj
    (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj)).Fiber
  have hstage := contact_borel_fibres F A.lift A.lift_one A.lift_mul A.lift_continuous
    s hs W M eY hcvr
  exact contact_euler_transport F A.lift A.lift_one A.lift_mul A.lift_continuous s hs W m M eY hstage

/-- On a smooth projective representative, combine the algebraic identification
of the line with the fibre comparison over a single labelled chart. -/
theorem contact_mixed_stage_glue
    (X : SmoothProjectiveComplexVariety) (act : ModObj (T₀).X X.over)
    (L : InvertibleSheaf X.over.left)
    (lin : @CoherentLinearizationGeneral S (T₀).X inferInstance X.over.left X.over.hom act L.obj)
    (A : AnalyticLineLinearization X.over.hom act L lin) :
    letI := act
    letI : MulAction (𝟙_ (Over S) ⟶ (T₀).X) (ComplexPoint X.over) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint X.over) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    ∀ [ContinuousSMul ℂˣ (ComplexPoint X.over)] (s : ℕ), 2 ≤ s →
    ∀ (U W : Over S) (coord : ComplexPoint U ≃ₜ Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ))
      (cover : U ⊗ X.over ⟶ W) (eY : ComplexPoint W ≃ₜ borelApproximation (ComplexPoint X.over) s)
      (P Q : StackInGroupoids.{0}) (q : StackInGroupoids.Hom P Q)
      (y : StackInGroupoids.Hom P (schemeStack W.left)) (N : StackFiniteLocallyFreeModule Q),
      (∃ m, SmoothOfRelativeDimension m W.hom ∧ IsProjective W.hom) →
      (∀ u x, eY (Point.map cover (CartesianMonoidalCategory.lift u x)) =
        TauCeti.BalancedProduct.mk ℂˣ (coord u) x) →
      (∃ (D : StackFiniteLocallyFreeModule (schemeStack W.left)) (M : InvertibleSheaf W.left),
        (∀ x t, (D.pullback x).rank t = 1) ∧
        Nonempty ((D.pullback ⟨W.left, ⟨⟨𝟙 W.left⟩⟩⟩).obj ≅ M.obj) ∧
        Nonempty ((stackFiniteLocallyFree_pullback q N).carrier ≅
          (stackFiniteLocallyFree_pullback y D).carrier) ∧
        ContactCoverLine X.over act L lin s U W coord cover M) →
      ∃ (m : ℕ) (sm : SmoothOfRelativeDimension m W.hom)
        (sep : T2Space (ComplexPoint W)) (sc : SecondCountableTopology (ComplexPoint W))
        (D : StackFiniteLocallyFreeModule (schemeStack W.left)) (M : InvertibleSheaf W.left)
        (c : Hβ(borelApproximation (ComplexPoint X.over) s) 2),
        letI := sm
        letI := sep
        letI := sc
        (∀ x t, (D.pullback x).rank t = 1) ∧
        Nonempty ((D.pullback ⟨W.left, ⟨⟨𝟙 W.left⟩⟩⟩).obj ≅ M.obj) ∧
        Nonempty ((stackFiniteLocallyFree_pullback q N).carrier ≅
          (stackFiniteLocallyFree_pullback y D).carrier) ∧
        DirectSum.of (Hβ(borelApproximation (ComplexPoint X.over) s)) 2 c =
          borelStageRestriction (ComplexPoint X.over) s (
        DirectSum.lof ℂ ℕ (borelRingFamily (ComplexPoint X.over)) 2
          (equivariantFirstChernClass (ComplexPoint X.over)
            (topologicalLineBundleOnPoints X.over L.obj
              (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj)).Fiber
            A.lift A.lift_one A.lift_mul A.lift_continuous)) ∧
        complexIntegralClass (TopCat.of (ComplexPoint W)) 2
            (algebraicLineBundleFirstChernClass W m M) =
          (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
            (TopCat.ofHom eY.toContinuousMap) 2).hom c := by
  let := act
  let : MulAction (𝟙_ (Over S) ⟶ (T₀).X) (ComplexPoint X.over) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint X.over) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  intro inst s hs U W coord cover eY P Q q y N geom hpt alg
  let m := geom.choose
  have sm : SmoothOfRelativeDimension m W.hom := geom.choose_spec.1
  have hp : IsProjective W.hom := geom.choose_spec.2
  have sep : T2Space (ComplexPoint W) := inferInstance
  have sc : SecondCountableTopology (ComplexPoint W) :=
    generalAnalyticLineBundle_finite_type_second_countable W
  have cmp : CompactSpace (ComplexPoint W) :=
    by
      have := compactSpace_borelApproximation (ComplexPoint X.over) s
      exact eY.symm.compactSpace
  obtain ⟨D, M, hD, hM, hDM, hcov⟩ := alg
  obtain ⟨c, hc₁, hc₂⟩ := contact_associated_chern X.over act L lin A s U W coord cover M eY
    hpt hcov hs m
  exact ⟨m, sm, sep, sc, D, M, c, hD, hM, hDM, hc₁, hc₂⟩

theorem contact_mixed_chern_of_charts
    (X : SmoothProjectiveComplexVariety) [ModObj (T).X X.over]
    [MulAction ℂˣ (ComplexPoint X.over)] [ContinuousSMul ℂˣ (ComplexPoint X.over)]
    (E : BorelCohomologyRing (ComplexPoint X.over) ℂ)
    (K : ∀ (s : ℕ) (U W : Over S), (ComplexPoint U ≃ₜ Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) →
      (U ⊗ X.over ⟶ W) → InvertibleSheaf W.left → Prop)
    (glue : ∀ (s : ℕ), 2 ≤ s →
    ∀ (U W : Over S) (coord : ComplexPoint U ≃ₜ Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ))
      (cover : U ⊗ X.over ⟶ W) (eY : ComplexPoint W ≃ₜ borelApproximation (ComplexPoint X.over) s)
      (P Q : StackInGroupoids.{0}) (q : StackInGroupoids.Hom P Q)
      (y : StackInGroupoids.Hom P (schemeStack W.left)) (N : StackFiniteLocallyFreeModule Q),
      (∃ m, SmoothOfRelativeDimension m W.hom ∧ IsProjective W.hom) →
      (∀ u x, eY (Point.map cover (CartesianMonoidalCategory.lift u x)) =
        TauCeti.BalancedProduct.mk ℂˣ (coord u) x) →
      (∃ (D : StackFiniteLocallyFreeModule (schemeStack W.left)) (M : InvertibleSheaf W.left),
        (∀ x t, (D.pullback x).rank t = 1) ∧
        Nonempty ((D.pullback ⟨W.left, ⟨⟨𝟙 W.left⟩⟩⟩).obj ≅ M.obj) ∧
        Nonempty ((stackFiniteLocallyFree_pullback q N).carrier ≅
          (stackFiniteLocallyFree_pullback y D).carrier) ∧
        K s U W coord cover M) →
      ∃ (m : ℕ) (sm : SmoothOfRelativeDimension m W.hom)
        (sep : T2Space (ComplexPoint W)) (sc : SecondCountableTopology (ComplexPoint W))
        (D : StackFiniteLocallyFreeModule (schemeStack W.left)) (M : InvertibleSheaf W.left)
        (c : Hβ(borelApproximation (ComplexPoint X.over) s) 2),
        letI := sm
        letI := sep
        letI := sc
        (∀ x t, (D.pullback x).rank t = 1) ∧
        Nonempty ((D.pullback ⟨W.left, ⟨⟨𝟙 W.left⟩⟩⟩).obj ≅ M.obj) ∧
        Nonempty ((stackFiniteLocallyFree_pullback q N).carrier ≅
          (stackFiniteLocallyFree_pullback y D).carrier) ∧
        DirectSum.of (Hβ(borelApproximation (ComplexPoint X.over) s)) 2 c =
          borelStageRestriction (ComplexPoint X.over) s E ∧
        complexIntegralClass (TopCat.of (ComplexPoint W)) 2
            (algebraicLineBundleFirstChernClass W m M) =
          (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
            (TopCat.ofHom eY.toContinuousMap) 2).hom c) :
    let Z := schemeActionEquivariantChowStack T X.over (𝟙 T)
    let z := stackActionQuotientForget T Z.stack Z.action
    ∀ (N : StackFiniteLocallyFreeModule (stackActionQuotient T Z.stack Z.action).X),
    (    ∀ (s : ℕ) (v d : ℤ) (hc : d - v < ((s + 1 : ℕ) : ℤ)),
    let a := mkStandardStablePair (k := ℂ) (r := 1) v d (s + 1) hc
    let B := a.pair.quotient
    let U := a.pair.torsorObject.E
    letI := a.pair.action
    ∀ (Y : Over B.left)
      (coordinates : ComplexPoint U ≃ₜ Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ))
      (labels : ULift.{0} (Fin a.pair.dimension) ≃ ULift.{0} (Fin 1) × ULift.{0} (Fin (s + 1)))
      (cover : U ⊗ X.over ⟶ (Over.map B.hom).obj Y)
      (rep : Z.stack.val = CategoryTheory.Pseudofunctor.ofPresheaf.{1} (yoneda.obj X.over))
      (yr : StackOver.Hom (a.mixed z) (schemeOverStack ((Over.map B.hom).obj Y))),
      (∀ u : ComplexPoint U, ∀ j : Fin (s + 1),
        (coordinates u).val j = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
          ((u ≫ a.pair.openTorsor.eps).left.appTop (AffineSpace.coord S (labels.symm (⟨0⟩, ⟨j⟩))))) →
      IsAlgebraicAssociatedBundle (ModObj.smul (M := (T).X) (X := U))
        (((show T ⟶ T from 𝟙 T).hom.hom ▷ X.over) ≫ ModObj.smul (M := (T).X) (X := X.over))
        a.pair.torsorObject.π Y cover →
      MixedAssociatedBundleQuotientChart a Z.stack Z.action X.over
        ((Over.map B.hom).obj Y) rep cover yr →
      (∀ V, (yr.left.app V).toFunctor.IsEquivalence) →
      let W := (Over.map B.hom).obj Y
      ∃ (D : StackFiniteLocallyFreeModule (schemeStack W.left)) (M : InvertibleSheaf W.left),
        (∀ x t, (D.pullback x).rank t = 1) ∧
        Nonempty ((D.pullback ⟨W.left, ⟨⟨𝟙 W.left⟩⟩⟩).obj ≅ M.obj) ∧
        Nonempty ((stackFiniteLocallyFree_pullback (a.toQuotient z).left N).carrier ≅
          (stackFiniteLocallyFree_pullback yr.left D).carrier) ∧
        K s U W coordinates cover M) → ContactMixedChern X E N := by
  refine fun N hh s hs v d hc hd Y eB eY coord labels cover rep yr hcoord hb halg hz he => ?_
  exact glue s hs _ _ coord cover eY _ _
      ((mkStandardStablePair (k := ℂ) (r := 1) v d (s+1) hc).toQuotient
        (stackActionQuotientForget T (schemeActionEquivariantChowStack T X.over (𝟙 T)).stack
          (schemeActionEquivariantChowStack T X.over (𝟙 T)).action)).left yr.left N
      (contact_mixed_geometry X v d (s+1) hc Y cover halg)
      (fun u => (((borelAssociatedBundleChart_iff _ _ _ _ _ _ _ _ _ _).mp hb).2 u).2)
      (hh s v d hc Y coord labels cover rep yr hcoord halg hz he)

theorem contact_mixed_chern
    (X : SmoothProjectiveComplexVariety) (act : ModObj (T₀).X X.over)
    (L : InvertibleSheaf X.over.left)
    (lin : @CoherentLinearizationGeneral S (T₀).X inferInstance X.over.left X.over.hom act L.obj)
    (A : AnalyticLineLinearization X.over.hom act L lin) :
    letI := act
    letI : MulAction (𝟙_ (Over S) ⟶ (T₀).X) (ComplexPoint X.over) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint X.over) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ModObj (T).X X.over := Mod.scalarRestriction contactTorusTransport.hom.hom X.over
    ∀ [ContinuousSMul ℂˣ (ComplexPoint X.over)],
    let Z := schemeActionEquivariantChowStack T X.over (𝟙 T)
    ∀ (B : StackFiniteLocallyFreeModule (stackActionQuotient T Z.stack Z.action).X),
      (∀ x t, (B.pullback x).rank t = 1) →
      ContactTargetChart contactTorusTransport X.over L lin B →
      ContactMixedChern X (
        DirectSum.lof ℂ ℕ (borelRingFamily (ComplexPoint X.over)) 2
          (equivariantFirstChernClass (ComplexPoint X.over)
            (topologicalLineBundleOnPoints X.over L.obj
              (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj)).Fiber
            A.lift A.lift_one A.lift_mul A.lift_continuous)) B := by
  let := act
  let : MulAction (𝟙_ (Over S) ⟶ (T₀).X) (ComplexPoint X.over) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint X.over) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ModObj (T).X X.over := Mod.scalarRestriction contactTorusTransport.hom.hom X.over
  intro inst Z B hr ht
  exact contact_mixed_chern_of_charts X _ (ContactCoverLine X.over act L lin)
    (contact_mixed_stage_glue X act L lin A) B
    (contact_mixed_cover X act L lin contactTorusTransport rfl B hr ht)

end HodgeAtoms
