module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.iritani.master_fourier_dressed_series_bulk_derivative.forget_curve.stage_class.api
import HodgeAtoms.Nodes.def.iritani.master_fourier_dressed_series_bulk_derivative.forget_curve.marked_line.api
public import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.families.api
import all HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map
import all HodgeAtoms.Nodes.def.chow.equivariant_chow_homology_public.mkStandardStablePair
import all HodgeAtoms.Nodes.def.chow.edidin_graham_equivariant_chow_group_public.mixed

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans MonoidalCategory
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)

namespace HodgeAtoms

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- Realize the stage class and its underlying natural family using the
same standard pair for all integral degrees. -/
theorem verticalMixedRealization
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)] (n : ℕ) (i : Fin n)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) (s : ℕ)
    {C : Type*} (A : FiniteBorelDescendantStage C n s (2 * s)
      (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit s))
    (x : C) (h : IsGeometricStableMapBorelStage Y n β s (A.reindex (fun _ : PUnit.{1} => x))) :
    let hT : IsSplitTorusOver T := ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
    let X := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
    let q := stackActionQuotientForget T X.stack X.action
    let a := mkStandardStablePair (k := ℂ) (r := 1) 1 0 (s+1) (by omega)
    let B := a.pair.quotient.left
    let bm := (StackOver.twoFibreProductSnd q a.classifying).left
    letI := a.pair.torsorObject.act
    ∀ (Z : Over B)
      (cover : a.pair.torsorObject.E ⊗ Y.over ⟶ (Over.map a.pair.quotient.hom).obj Z),
      IsAlgebraicAssociatedBundle (ModObj.smul (M := (T).X) (X := a.pair.torsorObject.E))
        (ModObj.smul (M := (T).X) (X := Y.over)) a.pair.torsorObject.π Z cover →
      A.M x = a.mixed q ∧
      ∃ (hM : IsSeparatedDMFiniteType (a.mixed q))
        (base : StackOver (Spec (CommRingCat.of ℂ)))
        (sm : SmoothAlgebraicStackOfDimension base (s : ℤ))
        (f : StackOver.Hom (a.mixed q) base)
        (E : RelativePerfectObstructionTheory f.left hM.1 sm.1)
        (r₁ r₀ : ℕ) (H : BehrendFantechiConeWitness hM sm f E r₁ r₀)
        (_ : Smooth Z.hom)
        (Φ : (a.mixed q).X.toSchPseudofunctor ⟶ sliceExtension (stableMapSlicePseudofunctor Z.hom n))
        (_ : Nonempty ((Φ ≫ sliceToBase (stableMapSlicePseudofunctor Z.hom n)) ≅ bm))
        (_ : IsNaturalMixedStableMap Y T hT (𝟙 T) n β a Z cover Φ)
    (p₀ : stableMapSlicePseudofunctor Z.hom n ⟶ prestableCurveStack n B)
    (mp : liftStrongTrans.{1} p₀ ≫ markedCurveStackLiftToFamilies n B ≅
      forgetfulMorphism Z.hom n)
    (hBG : ∀ V : (Over B)ᵒᵖ, IsGroupoid ((prestableCurveStack n B).obj ⟨V⟩))
    (hBS : (prestableCurveStack n B).IsStack (Scheme.fppfTopology.over B))
    (hCG : ∀ V : (Over B)ᵒᵖ, IsGroupoid (((universalPrestableCurve.{0} n).over B).obj ⟨V⟩))
    (hCS : ((universalPrestableCurve.{0} n).over B).IsStack (Scheme.fppfTopology.over B)),
      (r₀ : ℤ) - r₁ = A.v x ∧
      HEq ((Equiv.ofBijective _ (A.homotopy x)).symm (A.cone x))
        (behrendFantechiVirtualClass hM sm f E H) ∧
      IsStableMapSquareObstructionArrow Z n ((n : ℤ) - 3 + s)
        (StackOver.mk (a.mixed q).X bm) Φ p₀ mp hBG hBS hCG hCS hM.1 sm.1 f.left E := by
  intro hT X q a B bm
  let := a.pair.torsorObject.act
  intro Z cover ha
  obtain ⟨L, _, hl, _⟩ := geometricBorelStage_markedLine Y n s β i A x h
  refine ⟨((isMixedMarkedLine_iff Y n s β i L).mp hl).1, ?_⟩
  let M := X.toStackOver
  let j := M.chowDimension + 1
  let b := mkStandardStablePair (k := ℂ) (r := 1) j M.chowDimension (s+1) (by dsimp [j]; omega)
  let hM := (X.comparisons j).mixedDM b
  obtain ⟨sm,f,E,r₁,r₀,H,hd,he,hm⟩ := mixedForgetStageClass Y n β s A x h
  have hb := hm Z cover (by
    change IsAlgebraicAssociatedBundle _ (((𝟙 (T).X) ▷ Y.over) ≫ _) _ _ _
    rw [MonoidalCategory.id_whiskerRight, Category.id_comp]
    exact ha)
  obtain ⟨hz,Φ,hΦ,hn,p₀,mp,hBG,hBS,hCG,hCS,hs⟩ :=
    (isMixedStableMapObstructionArrow_iff Y T hT (𝟙 T) n β b Z cover hM _ sm f E).mp hb
  exact ⟨hM,_,sm,f,E,r₁,r₀,H,hz,Φ,hΦ,hn,p₀,mp,hBG,hBS,hCG,hCS,hd,he,hs⟩

end HodgeAtoms
