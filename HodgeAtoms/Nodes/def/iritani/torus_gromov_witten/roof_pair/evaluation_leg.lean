module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_pair.virtual_roof_families
public import HodgeAtoms.Nodes.Concepts.stable_map_mixed_evaluation_product
public import HodgeAtoms.Nodes.Concepts.mixed_associated_bundle_quotient_chart
public import HodgeAtoms.Nodes.def.chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_pair.twist_roof
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_pair.chart_align
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_pair.mark_basechange
import HodgeAtoms.Nodes.def.chow.refined_gysin_flat_helpers.lift_with_cells
import HodgeAtoms.Nodes.def.chow.edidin_graham_equivariant_chow_group_public.mixed.api
public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] stableMapObjectProperty_isClosed smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "GT(" r ")" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))

local notation "Rep" P:max => (StackOver.mk (schemeStack (Over.left P))
  (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (Over.hom P))) : StackOver S)
attribute [local irreducible] stackActionQuotientSlicePresentation

/-- A comparison with a geometric stage preserving both the virtual class
and all marked values of the fixed source family. -/
theorem mixedVirtualClass_evaluation_leg
    (X : SmoothProjectiveComplexVariety) (G H : Grp (Over S))
    [ModObj G.X X.over] [ModObj H.X X.over] [IsAffineHom H.X.hom] [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint X.over))
    (hG : IsSplitTorusOver G) (hH : IsSplitTorusOver H)
    {m r : ℕ} (σ : GT(m) ⟶ G) (ρ : GT(r) ⟶ H) (hm : m = 1 ∨ m = 2) (hr : r = 1 ∨ r = 2)
    {v d v' d' : ℤ} (a : EdidinGrahamStablePair (K := ℂ) m v d)
    (b : EdidinGrahamStablePair (K := ℂ) r v' d')
    (Y : Over a.pair.quotient.left) (Z : Over b.pair.quotient.left)
    (c : a.pair.torsorObject.E ⊗ X.over ⟶ (Over.map a.pair.quotient.hom).obj Y)
    (c' : b.pair.torsorObject.E ⊗ X.over ⟶ (Over.map b.pair.quotient.hom).obj Z)
    {K : Over S} {actU : K ⊗ a.pair.torsorObject.E ⟶ a.pair.torsorObject.E}
    {actX : K ⊗ X.over ⟶ X.over}
    (hassoc : IsAlgebraicAssociatedBundle actU actX a.pair.torsorObject.π Y c)
    (hsqA : IsPullback c.left (fst a.pair.torsorObject.E X.over).left Y.hom a.pair.torsorObject.π.left)
    (hsq : IsPullback c'.left (fst b.pair.torsorObject.E X.over).left Z.hom b.pair.torsorObject.π.left)
    (l : a.pair.torsorObject.E ⟶ b.pair.torsorObject.E) (u : Y.left ⟶ Z.left)
    (b₀ : a.pair.quotient.left ⟶ b.pair.quotient.left)
    (hb₀ : b₀ ≫ b.pair.quotient.hom = a.pair.quotient.hom)
    (hu : IsPullback u Y.hom Z.hom b₀)
    (hl : l.left ≫ b.pair.torsorObject.π.left = a.pair.torsorObject.π.left ≫ b₀)
    (hc : c.left ≫ u = (l ▷ X.over).left ≫ c'.left)
    {s : ℕ} (hs : SmoothOfRelativeDimension s b₀) :
    let M := stableMapEquivariantChowStack X G hG n β σ
    let N := stableMapEquivariantChowStack X H hH n β ρ
    let p := stackActionQuotientForget GT(m) M.stack M.action
    let q := stackActionQuotientForget GT(r) N.stack N.action
    ∀ (hA : IsSeparatedDMFiniteType (a.mixed p)) (hB : IsSeparatedDMFiniteType (b.mixed q))
      {base base' : StackOver S} {e e' : ℤ} (smooth : SmoothAlgebraicStackOfDimension base e)
      (smooth' : SmoothAlgebraicStackOfDimension base' e')
      (_ : e = ((b.pair.dimension - r : ℕ) : ℤ)) (_ : e' = ((a.pair.dimension - m : ℕ) : ℤ))
      (degree : e + s = e')
      (f₁ : StackOver.Hom (b.mixed q) base) (f₂ : StackOver.Hom (a.mixed p) base')
      (E₁ : RelativePerfectObstructionTheory f₁.left hB.1 smooth.1)
      (E₂ : RelativePerfectObstructionTheory f₂.left hA.1 smooth'.1)
      {r₁ r₀ s₁ s₀ : ℕ} (H₁ : BehrendFantechiConeWitness hB smooth f₁ E₁ r₁ r₀)
      (H₂ : BehrendFantechiConeWitness hA smooth' f₂ E₂ s₁ s₀)
      (hd : (r₀ : ℤ) - r₁ = (s₀ : ℤ) - s₁),
      IsMixedStableMapObstructionArrow X H hH ρ n β b Z c' hB base smooth f₁ E₁ →
      ∀ h₂ : IsMixedStableMapObstructionArrow X G hG σ n β a Y c hA base' smooth' f₂ E₂,
      let Φ := ((isMixedStableMapObstructionArrow_iff X G hG σ n β a Y c hA base' smooth' f₂ E₂).mp
        h₂).choose_spec.choose
      let L := schemeActionEquivariantChowStack H X.over ρ
      let B := b.pair.quotient
      let P := (Over.map B.hom).obj (∏ᶜ fun _ : Fin n => Z)
      ∀ [AlgebraicGeometry.IsIntegral P.left] [IsProjective P.hom]
        (rep : L.stack.val = Pseudofunctor.ofPresheaf.{1} (yoneda.obj X.over))
        (yr : StackOver.Hom (b.mixed (stackActionQuotientForget GT(r) L.stack L.action))
          (Rep ((Over.map B.hom).obj Z)))
        (hP : IsSeparatedDMFiniteType (Rep P)) (br : StackOver.Hom (schemeOverStack B) (Rep B))
        (ev : StackOver.Hom (b.mixed q) (Rep P)),
        MixedAssociatedBundleQuotientChart b L.stack L.action X.over ((Over.map B.hom).obj Z) rep c' yr →
        IsStableMapMixedEvaluationProduct X H hH ρ n β b B Z hB hP br yr ev →
        ∃ (τ : StackOver.Hom (a.mixed p) (b.mixed q)) (flat : IsFlatMorphismDMStacks τ.left)
          (pure : IsPureRelativeDimensionDMStacks τ.left s),
          IsTwoCartesian τ.left (StackOver.twoFibreProductSnd p a.classifying).left
            (StackOver.twoFibreProductSnd q b.classifying).left (schemeStackMap b₀) ∧
          (∀ (i : Fin n) (V : Scheme.{0}) (x : (a.mixed p).X.toSchPseudofunctor.obj ⟨op V⟩),
            let y := (Φ.app ⟨op V⟩).toFunctor.obj x
            let ξ := y.val.fiber.obj.of.obj
            ((ev.left.app ⟨op V⟩).toFunctor.obj ((τ.left.app ⟨op V⟩).toFunctor.obj x)).down.as ≫
              (Pi.π (fun _ : Fin n => Z) i).left =
              (eqToHom y.property.symm ≫ ξ.curve.marking i ≫ ξ.map ≫ pullback.fst Y.hom y.val.base.hom) ≫ u) ∧
        rationalChowReindex (X := (a.mixed p).X)
          (show e + (r₀ : ℤ) - r₁ + s = e' + s₀ - s₁ by omega)
          (rationalChowFlatPullback hA hB τ flat s pure _
            (behrendFantechiVirtualClass hB smooth f₁ E₁ H₁)) =
          behrendFantechiVirtualClass hA smooth' f₂ E₂ H₂ := by
  intro M N p q hA hB base base' e e' smooth smooth' he he' degree f₁ f₂ E₁ E₂
    r₁ r₀ s₁ s₀ H₁ H₂ hd h₁ h₂
  intro Φ L B P int proj rep yr hP br ev chart marks
  have main := mixedVirtualClass_roof_fixed_source X G H n β hG hH σ ρ hm hr a b Y Z c c'
    hassoc hsqA hsq l u b₀ hb₀ hu hl hc hs hA hB smooth smooth' he he' degree f₁ f₂ E₁ E₂
    H₁ H₂ hd h₁ h₂
  refine main.elim fun Ψ h => ?_
  obtain ⟨_,_,_,hΨ,α,⟨R,hR,k,_,hk⟩,τ,flat,pure,t,ht,⟨j⟩,hv⟩ := h
  have cart := isTwoCartesian_of_withCell ht
  by_cases hn : 0 < n
  · let i₀ : Fin n := ⟨0,hn⟩
    let πP : P ⟶ (Over.map B.hom).obj Z := (Over.map B.hom).map (Pi.π (fun _ : Fin n => Z) i₀)
    let ΔP : (Over.map B.hom).obj Z ⟶ P := (Over.map B.hom).map (Pi.lift fun _ : Fin n => 𝟙 Z)
    have hret : ΔP ≫ πP = 𝟙 _ := by
      dsimp only [ΔP,πP]
      rw [← CategoryTheory.Functor.map_comp, Pi.lift_comp_π (fun _ : Fin n => 𝟙 Z) i₀,
        CategoryTheory.Functor.map_id]
    have align := mixedEvaluationChart_alignment X H hH ρ n β b Z c' Ψ hΨ hr yr
      marks.2.1 P πP ΔP hret rep chart
    refine align.elim fun δ hd => ?_
    have roof := mixedProjectionTwist_roof r hr q b.classifying hB δ hd.1 hd.2.1 hd.2.2.1
      hA τ flat s pure (StackOver.twoFibreProductSnd p a.classifying).left (schemeStackMap b₀) cart
    let τ' : StackOver.Hom (a.mixed p) (b.mixed q) :=
      Over.homMk (τ.left ≫ δ.left) (by rw [Category.assoc]; exact (congrArg (τ.left ≫ ·) (Over.w δ)).trans (Over.w τ))
    refine roof.2.elim fun hf h => h.elim fun dp hh => ⟨τ',hf,dp,roof.1,?_,?_⟩
    · intro i V x
      let x' := (τ.left.app ⟨op V⟩).toFunctor.obj x
      let x'' := (δ.left.app ⟨op V⟩).toFunctor.obj x'
      have hmark := congrArg (fun f : StackInGroupoids.Hom (b.mixed q).X (schemeStack Z.left) =>
        ((f.app ⟨op V⟩).toFunctor.obj x'').down.as) (marks.2.2.2.2.2 i)
      exact hmark.trans ((hd.2.2.2 i V x').trans (mixedMark_basechange Y.hom b₀ Z.hom u n
        α R hR k hk V ((Φ.app ⟨op V⟩).toFunctor.obj x) ((Ψ.app ⟨op V⟩).toFunctor.obj x')
        ((j.hom.as.app ⟨op V⟩).toNatTrans.app x) i))
    · exact (congrArg (rationalChowReindex _) (hh _ _)).trans hv
  · exact ⟨τ,flat,pure,cart,fun i => (hn (Nat.zero_lt_of_lt i.isLt)).elim,hv⟩

end HodgeAtoms
