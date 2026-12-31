module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.reduction_to_bundle_cycles_rhs
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_comp
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.fiberwise_equiv_flat_zero

public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

/-- Compare the actual cone classes on the pulled-back presenting bundle.
The equivalence intertwines the given map to the original bundle. -/
theorem regularSpecialization_iff_coneGysin
    {K : Type} [Field K]
    {X B T' T : StackOver (Spec (CommRingCat.of K))} {b : ℤ} {r₁ r₀ c : ℕ}
    (hX : IsSeparatedDMFiniteType X) (hT' : IsSeparatedDMFiniteType T')
    (hT : IsSeparatedDMFiniteType T) (hB : SmoothAlgebraicStackOfDimension B b)
    (p : StackOver.Hom X B) (t : StackOver.Hom B T) (i : StackOver.Hom T' T)
    (hi : IsStackRegularClosedImmersionOfCodimension c i.left)
    (E : RelativePerfectObstructionTheory p.left hX.1 hB.1)
    (hE : BehrendFantechiConeWitness (E := E) hX hB p r₁ r₀)
    (hB' : SmoothAlgebraicStackOfDimension (StackOver.twoFibreProduct t i) (b - (c : ℤ)))
    (p' : StackOver.Hom
      (StackOver.twoFibreProduct (@CategoryStruct.comp _ _ X.toOver B.toOver T.toOver p t)
        i)
      (StackOver.twoFibreProduct t i))
    (F : RelativePerfectObstructionTheory p'.left
      (twoFibreProduct_dmFiniteType hT' hT hX i
        (@CategoryStruct.comp _ _ X.toOver B.toOver T.toOver p t)).1 hB'.1)
    (hF : BehrendFantechiConeWitness (E := F)
      (twoFibreProduct_dmFiniteType hT' hT hX i
        (@CategoryStruct.comp _ _ X.toOver B.toOver T.toOver p t)) hB' p' r₁ r₀) :
    let S : Scheme.{0} := Spec (CommRingCat.of K)
    let test : StackOver.Hom X T := @CategoryStruct.comp _ _ X.toOver B.toOver T.toOver p t
    let X' := StackOver.twoFibreProduct test i
    let g := StackOver.twoFibreProductFst test i
    let hX' := twoFibreProduct_dmFiniteType hT' hT hX i test
    let V : StackOver S := ⟨hE.V₁.total, hE.V₁.proj.vcomp X.toBase⟩
    let W : StackOver S := ⟨hF.V₁.total, hF.V₁.proj.vcomp X'.toBase⟩
    let hV := (hE.bundle_geometry hX hB p E).1
    let hW := (hF.bundle_geometry hX' hB' p' F).1
    let π : StackOver.Hom V X := Over.homMk hE.V₁.proj rfl
    let testV : StackOver.Hom V T := @CategoryStruct.comp _ _ V.toOver X.toOver T.toOver π test
    let P := StackOver.twoFibreProduct testV i
    let hP := twoFibreProduct_dmFiniteType hT' hT hV i testV
    let CE : ClosedSubstack V.X :=
      cast (congrArg (fun Y : StackOver S => ClosedSubstack Y.X) hE.bundleEq)
        (hE.presentation.cone.subcone.inverseImage hE.presentation.quotient.left)
    let CF : ClosedSubstack W.X :=
      cast (congrArg (fun Y : StackOver S => ClosedSubstack Y.X) hF.bundleEq)
        (hF.presentation.cone.subcone.inverseImage hF.presentation.quotient.left)
    let a := b + (r₀ : ℤ) - r₁
    let d := a + (r₁ : ℤ)
    let k := (b - (c : ℤ)) + r₀ - r₁
    ∀ (gV : StackOver.Hom W V),
      IsTwoCartesian gV.left hF.V₁.proj hE.V₁.proj g.left →
      ∃ (φ : StackOver.Hom W P) (hf : IsFlatMorphismDMStacks φ.left)
        (hn : IsPureRelativeDimensionDMStacks φ.left 0),
        φ.left.IsFiberwiseEquiv ∧
        Nonempty (@Iso (W.X.toSchPseudofunctor ⟶ V.X.toSchPseudofunctor)
          Pseudofunctor.StrongTrans.homCategory
          (φ.left.vcomp (StackOver.twoFibreProductFst testV i).left) gV.left) ∧
        (rationalChowReindex (X := X'.X) (show a - c = k by omega)
          (refinedGysin hT' hT hX i test c hi a (behrendFantechiVirtualClass hX hB p E hE)) =
            behrendFantechiVirtualClass hX' hB' p' F hF ↔
         rationalChowReindex (X := W.X) (show d - c + (0 : ℤ) = k + r₁ by omega)
           (rationalChowFlatPullback hW hP φ hf 0 hn (d - c)
             (refinedGysin hT' hT hV i testV c hi d
               (closedSubstackFundamentalChowClass V hV CE d))) =
           closedSubstackFundamentalChowClass W hW CF (k + r₁)) := by
  classical
  dsimp only
  intro gV hsq1
  let S : Scheme.{0} := Spec (CommRingCat.of K)
  let test : StackOver.Hom X T :=
    @CategoryStruct.comp _ _ X.toOver B.toOver T.toOver p t
  let X' : StackOver S := StackOver.twoFibreProduct test i
  let B' : StackOver S := StackOver.twoFibreProduct t i
  let g : StackOver.Hom X' X := StackOver.twoFibreProductFst test i
  let j : StackOver.Hom B' B := StackOver.twoFibreProductFst t i
  let hX' : IsSeparatedDMFiniteType X' :=
    twoFibreProduct_dmFiniteType hT' hT hX i test
  let V₁Over : StackOver S := ⟨hE.V₁.total, hE.V₁.proj.vcomp X.toBase⟩
  let π₁ : StackOver.Hom V₁Over X := Over.homMk hE.V₁.proj rfl
  let testV₁ : StackOver.Hom V₁Over T :=
    @CategoryStruct.comp _ _ V₁Over.toOver X.toOver T.toOver π₁ test
  obtain ⟨hV₁, hFlat₁, hDim₁, hConeDim₁⟩ := hE.bundle_geometry hX hB p E
  let C₁ : ClosedSubstack V₁Over.X :=
    cast (congrArg (fun Y : StackOver S => ClosedSubstack Y.X) hE.bundleEq)
      (hE.presentation.cone.subcone.inverseImage hE.presentation.quotient.left)
  let W₁ : StackOver S := StackOver.twoFibreProduct testV₁ i
  let hW₁ : IsSeparatedDMFiniteType W₁ :=
    twoFibreProduct_dmFiniteType hT' hT hV₁ i testV₁
  let a : ℤ := b + (r₀ : ℤ) - (r₁ : ℤ)
  let d : ℤ := a + (r₁ : ℤ)
  let k : ℤ := (b - (c : ℤ)) + (r₀ : ℤ) - (r₁ : ℤ)
  let WOver : StackOver S := ⟨hF.V₁.total, hF.V₁.proj.vcomp X'.toBase⟩
  obtain ⟨hWf, hFlatf, hDimf, hCFdim⟩ := hF.bundle_geometry hX' hB' p' F
  let CF : ClosedSubstack WOver.X :=
    cast (congrArg (fun Y : StackOver S => ClosedSubstack Y.X) hF.bundleEq)
      (hF.presentation.cone.subcone.inverseImage hF.presentation.quotient.left)
  let πW : StackOver.Hom WOver X' := Over.homMk hF.V₁.proj rfl
  obtain ⟨q, hq, hqn, hcart, hRG⟩ :=
    refinedGysin_flat hT' hT hX hV₁ i test c hi π₁ hFlat₁ r₁ hDim₁ a
  have hsq2 : IsTwoCartesian
      (StackOver.twoFibreProductFst testV₁ i).left q.left hE.V₁.proj g.left :=
    isTwoCartesian_swap hcart
  obtain ⟨φ_W, hφ_equiv, ⟨i_mod, hi_iso⟩, ⟨j_iso⟩⟩ :=
    exists_equiv_over_of_isTwoCartesian (S := S) (A := WOver) (P' := W₁) (W := X')
      (P := hE.V₁.total) (D := X.X) (r := hE.V₁.proj) (b := g.left)
      gV.left πW (StackOver.twoFibreProductFst testV₁ i).left q hsq1 hsq2
  obtain ⟨ψ, hψ_equiv, ⟨cellψφ⟩, ⟨cellφψ⟩⟩ :=
    StackOver.exists_inverse_of_isFiberwiseEquiv φ_W hφ_equiv
  obtain ⟨hφFlat, hφDim, hφBij⟩ :=
    flatPullback_bijective_of_mutualTwoIso hWf hW₁ φ_W ψ cellφψ cellψφ
  refine ⟨φ_W, hφFlat, hφDim, hφ_equiv, ⟨j_iso⟩, ?_⟩
  have hpiLHS :
      rationalChowFlatPullback hV₁ hX π₁ hFlat₁ r₁ hDim₁ a
        (behrendFantechiVirtualClass hX hB p E hE) =
      closedSubstackFundamentalChowClass V₁Over hV₁ C₁ d := by
    rw [behrendFantechiVirtualClass_eq_coneChart hX hB p E hE hV₁ hFlat₁ hDim₁]
    exact rationalChowFlatPullback_rationalChowZeroSectionGysin X hX r₁ hE.M₁ hE.V₁
      hV₁ hFlat₁ hDim₁ a (closedSubstackFundamentalChowClass V₁Over hV₁ C₁ d)
  have hA := LinearMap.congr_fun hRG (behrendFantechiVirtualClass hX hB p E hE)
  simp only [LinearMap.comp_apply] at hA
  rw [hpiLHS] at hA
  have hWproj_RHS :
      rationalChowFlatPullback hWf hX' πW hFlatf r₁ hDimf k
        (behrendFantechiVirtualClass hX' hB' p' F hF) =
      closedSubstackFundamentalChowClass WOver hWf CF (k + (r₁ : ℤ)) := by
    rw [behrendFantechiVirtualClass_eq_coneChart hX' hB' p' F hF hWf hFlatf hDimf]
    exact rationalChowFlatPullback_rationalChowZeroSectionGysin X' hX' r₁ hF.M₁ hF.V₁
      hWf hFlatf hDimf k (closedSubstackFundamentalChowClass WOver hWf CF (k + (r₁ : ℤ)))
  let fg : StackOver.Hom WOver X' :=
    Over.homMk (φ_W.left ≫ q.left) (by rw [Category.assoc, Over.w q, Over.w φ_W])
  let cell_i : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := WOver.X.toSchPseudofunctor) (G := X'.X.toSchPseudofunctor))
      (φ_W.left.vcomp q.left) πW.left :=
    Pseudofunctor.StrongTrans.isoMk
      (fun a => @asIso _ _ _ _ (i_mod.app a) (hi_iso a))
      (fun h => i_mod.naturality h)
  have hφq_gen : ∀ z : rationalChowGroup X'.X k,
      rationalChowReindex (X := WOver.X) (Int.add_zero (k + (r₁ : ℤ)))
        (rationalChowFlatPullback hWf hW₁ φ_W hφFlat 0 hφDim (k + (r₁ : ℤ))
          (rationalChowFlatPullback hW₁ hX' q hq r₁ hqn k z)) =
      rationalChowFlatPullback hWf hX' πW hFlatf r₁ hDimf k z := by
    intro z
    obtain ⟨hfgFlat, hfgDim, hcomp⟩ :=
      rationalChowFlatPullback_comp hWf hW₁ hX' φ_W q hφFlat hq 0 r₁ hφDim hqn k
    have hcompRHS := hcomp z
    have hcomp' := congrArg
      (fun w => rationalChowReindex (X := WOver.X)
        (Int.add_zero (k + (r₁ : ℤ))) w) hcompRHS
    have hsimp : ∀ w : rationalChowGroup WOver.X (k + (r₁ : ℤ)),
        rationalChowReindex (X := WOver.X) (Int.add_zero (k + (r₁ : ℤ)))
          (rationalChowReindex (X := WOver.X)
            (show k + ((r₁ + 0 : ℕ) : ℤ) = (k + (r₁ : ℤ)) + (0 : ℤ) by omega) w) = w := by
      intro w
      rw [rationalChowReindex_trans_apply]
      exact (rationalChowReindex_eq_proof _ rfl _).trans (rationalChowReindex_rfl _)
    rw [hsimp] at hcomp'
    have hmap := dmFlatPullbackIsoInvariance hWf hX' fg πW cell_i hfgFlat hFlatf
      (r₁ + 0) hfgDim hDimf k
    have hmap' := LinearMap.congr_fun hmap z
    exact hcomp'.symm.trans hmap'
  let orig := refinedGysin hT' hT hX i test c hi a (behrendFantechiVirtualClass hX hB p E hE)
  have e0 : a - (c : ℤ) = k := by omega
  have e1 : a - (c : ℤ) + r₁ = d - c := by omega
  have e2 : d - (c : ℤ) + 0 = k + r₁ := by omega
  have hcompare :
      rationalChowReindex (X := WOver.X) e2
        (rationalChowFlatPullback hWf hW₁ φ_W hφFlat 0 hφDim (d - c)
          (refinedGysin hT' hT hV₁ i testV₁ c hi d
            (closedSubstackFundamentalChowClass V₁Over hV₁ C₁ d))) =
      rationalChowFlatPullback hWf hX' πW hFlatf r₁ hDimf k
        (rationalChowReindex (X := X'.X) e0 orig) := by
    rw [hA, ← hφq_gen, rationalChowFlatPullback_reindex hW₁ hX' q hq r₁ hqn e0]
    rw [rationalChowFlatPullback_reindex hWf hW₁ φ_W hφFlat 0 hφDim e1,
        rationalChowFlatPullback_reindex hWf hW₁ φ_W hφFlat 0 hφDim (congrArg (· + (r₁ : ℤ)) e0)]
    rw [rationalChowReindex_trans_apply, rationalChowReindex_trans_apply]
  have hinj := (rationalChowVectorBundleHomotopy X' hX' r₁ hF.M₁ hF.V₁
    hWf hFlatf hDimf k).1
  rw [hcompare, ← hWproj_RHS]
  exact hinj.eq_iff.symm

end HodgeAtoms.Stack
