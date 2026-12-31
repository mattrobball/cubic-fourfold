module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Manifold.VectorBundle.MaximalAtlas
public import HodgeAtoms.Nodes.def.concept.smooth_exponential_sequence_and_transition_class.child3
public import HodgeAtoms.Nodes.def.concept.smooth_exponential_sequence_and_transition_class.child4
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.CategoryTheory.Preadditive.Projective.Resolution
public import Mathlib.CategoryTheory.Sites.SheafCohomology.ExactSequences

@[expose] public section

open CategoryTheory TopologicalSpace Opposite Bundle
open scoped ContDiff Manifold

namespace HodgeAtoms

/-- For a smooth manifold `M`, let `A_M` be the sheaf of smooth complex-valued functions and let
`A_M^*` be its sheaf of nowhere-zero functions under multiplication. The canonical inclusion
`smoothIntegerInclusion` of locally constant integer-valued functions and the exponential morphism
`smoothExponential` sending `f ↦ exp(2πif)` form the short exact smooth exponential sequence
`0 → ℤ_M → A_M → A_M^* → 0`; its connecting homomorphism `Sheaf.H.δ` sends `H¹(M, A_M^*)` to
`H²(M, ℤ_M)`, and a smooth complex line bundle `E`'s transition functions determine its class
`smoothLineBundleTransitionClass` in `H¹(M, A_M^*)` independently of the chosen smooth
complex-linear trivializations compatible with the bundle's maximal smooth atlas. The coefficient field ℂ
is fixed because the function sheaf and line bundle in this statement are complex. -/
@[blueprint "def.concept.smooth_exponential_sequence_and_transition_class"]
noncomputable def smoothExponentialSequenceAndTransitionClass
    (d : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (Fin d → ℝ) M]
    [IsManifold 𝓘(ℝ, Fin d → ℝ) ∞ M]
    (E : M → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E]
    [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ, Fin d → ℝ)]
    (hline : ∀ x, Module.finrank ℂ (E x) = 1) :
    let I := 𝓘(ℝ, Fin d → ℝ)
    let J := Opens.grothendieckTopology (TopCat.of M)
    let Z := (constantSheaf J AddCommGrpCat).obj (AddCommGrpCat.of ℤ)
    let A := smoothSheafAddCommGroup I (𝓘(ℝ, ℂ)) M ℂ
    let S := smoothSheafCommRing I (𝓘(ℝ, ℂ)) M ℂ
    let F := (CategoryTheory.Sheaf.additiveUnitsFunctor J).obj S
    let hT : Limits.IsTerminal (⊤_ (Opens (TopCat.of M))) := Limits.terminalIsTerminal
    let adj := constantSheafAdj J AddCommGrpCat hT
    { data :
        ShortComplex (Sheaf J AddCommGrpCat) ×
        (Sheaf.H F 1 →+ Sheaf.H Z 2) ×
        Sheaf.H F 1 //
      ∃ (hzero : smoothIntegerInclusion d M ≫ smoothExponential d M = 0)
        (hSE : (ShortComplex.mk (smoothIntegerInclusion d M) (smoothExponential d M) hzero).ShortExact),
        data.1 = ShortComplex.mk (smoothIntegerInclusion d M) (smoothExponential d M) hzero ∧
        (∀ (k : ℤ) (x : ↥(⊤_ (Opens (TopCat.of M)))),
          ((Additive.toMul ((adj.homEquiv (AddCommGrpCat.of ℤ) A
            (smoothIntegerInclusion d M)).hom k)).1 x : ℂ) = (k : ℂ)) ∧
        (∀ (U : Opens (TopCat.of M)) (f : A.obj.obj (op U)) (x : U),
          (((Additive.toMul ((smoothExponential d M).hom.app (op U) f)).val).1 x : ℂ) =
            Complex.exp (2 * Real.pi * Complex.I *
              ((Additive.toMul f).1 x : ℂ))) ∧
        data.2.1 = Sheaf.H.δ hSE 1 2 rfl ∧
        data.2.2 = smoothLineBundleTransitionClass 𝓘(ℝ, Fin d → ℝ) M ℂ E hline ∧
        ∀ (ι₁ ι₂ : Type) (U₁ : ι₁ → Opens M) (hU₁ : ∀ x : M, ∃ i, x ∈ U₁ i)
          (e₁ : ι₁ → Trivialization ℂ (Bundle.TotalSpace.proj : Bundle.TotalSpace ℂ E → M))
          [∀ i : ι₁, (e₁ i).IsLinear ℂ]
    (_he₁_smooth : ∀ i : ι₁,
      (e₁ i).toOpenPartialHomeomorph ∈
        (contMDiffFiberwiseLinear M ℂ 𝓘(ℝ, Fin d → ℝ) ∞).maximalAtlas
          (TotalSpace ℂ E))
          (_hbase₁ : ∀ i : ι₁, (e₁ i).baseSet = (U₁ i : Set M))
          (cocycle₁ : TopCat.Presheaf.CechCochain (X := TopCat.of M) U₁ F.obj 1)
          (_hcocycle₁_val : ∀ (i j : ι₁) (x : ↥(U₁ i ⊓ U₁ j)),
            (((Additive.toMul (cechPair cocycle₁ i j)).val).1 x : ℂ) =
              (e₁ i).coordChangeL ℂ (e₁ j) x.1 1)
          (hcocycle₁ : ∀ i j k : ι₁,
            F.obj.map (homOfLE (show U₁ i ⊓ U₁ j ⊓ U₁ k ≤ U₁ i ⊓ U₁ j from inf_le_left)).op
              (cechPair cocycle₁ i j) +
            F.obj.map (homOfLE (show U₁ i ⊓ U₁ j ⊓ U₁ k ≤ U₁ j ⊓ U₁ k from
              le_inf (inf_le_left.trans inf_le_right) inf_le_right)).op (cechPair cocycle₁ j k) =
            F.obj.map (homOfLE (show U₁ i ⊓ U₁ j ⊓ U₁ k ≤ U₁ i ⊓ U₁ k from
              le_inf (inf_le_left.trans inf_le_left) inf_le_right)).op (cechPair cocycle₁ i k))
          (U₂ : ι₂ → Opens M) (hU₂ : ∀ x : M, ∃ i, x ∈ U₂ i)
          (e₂ : ι₂ → Trivialization ℂ (Bundle.TotalSpace.proj : Bundle.TotalSpace ℂ E → M))
          [∀ i : ι₂, (e₂ i).IsLinear ℂ]
    (_he₂_smooth : ∀ i : ι₂,
      (e₂ i).toOpenPartialHomeomorph ∈
        (contMDiffFiberwiseLinear M ℂ 𝓘(ℝ, Fin d → ℝ) ∞).maximalAtlas
          (TotalSpace ℂ E))
          (_hbase₂ : ∀ i : ι₂, (e₂ i).baseSet = (U₂ i : Set M))
          (cocycle₂ : TopCat.Presheaf.CechCochain (X := TopCat.of M) U₂ F.obj 1)
          (_hcocycle₂_val : ∀ (i j : ι₂) (x : ↥(U₂ i ⊓ U₂ j)),
            (((Additive.toMul (cechPair cocycle₂ i j)).val).1 x : ℂ) =
              (e₂ i).coordChangeL ℂ (e₂ j) x.1 1)
          (hcocycle₂ : ∀ i j k : ι₂,
            F.obj.map (homOfLE (show U₂ i ⊓ U₂ j ⊓ U₂ k ≤ U₂ i ⊓ U₂ j from inf_le_left)).op
              (cechPair cocycle₂ i j) +
            F.obj.map (homOfLE (show U₂ i ⊓ U₂ j ⊓ U₂ k ≤ U₂ j ⊓ U₂ k from
              le_inf (inf_le_left.trans inf_le_right) inf_le_right)).op (cechPair cocycle₂ j k) =
            F.obj.map (homOfLE (show U₂ i ⊓ U₂ j ⊓ U₂ k ≤ U₂ i ⊓ U₂ k from
              le_inf (inf_le_left.trans inf_le_left) inf_le_right)).op (cechPair cocycle₂ i k)),
          TopCat.Sheaf.cechToH (X := TopCat.of M) (U := U₁) (top_unique fun x _ => Opens.mem_iSup.mpr (hU₁ x)) F (-cocycle₁)
            (cechD_neg_eq_zero_of_pairs (Y := TopCat.of M) U₁ F.obj cocycle₁ hcocycle₁) =
            TopCat.Sheaf.cechToH (X := TopCat.of M) (U := U₂) (top_unique fun x _ => Opens.mem_iSup.mpr (hU₂ x)) F (-cocycle₂)
              (cechD_neg_eq_zero_of_pairs (Y := TopCat.of M) U₂ F.obj cocycle₂ hcocycle₂) ∧
          TopCat.Sheaf.cechToH (X := TopCat.of M) (U := U₁) (top_unique fun x _ => Opens.mem_iSup.mpr (hU₁ x)) F (-cocycle₁)
            (cechD_neg_eq_zero_of_pairs (Y := TopCat.of M) U₁ F.obj cocycle₁ hcocycle₁) = data.2.2 } :=
  ⟨(ShortComplex.mk (smoothIntegerInclusion d M) (smoothExponential d M)
      (smoothExponentialSequence_shortExact d M).choose,
    Sheaf.H.δ (smoothExponentialSequence_shortExact d M).choose_spec 1 2 rfl,
    smoothLineBundleTransitionClass 𝓘(ℝ, Fin d → ℝ) M ℂ E hline),
   ⟨(smoothExponentialSequence_shortExact d M).choose,
    (smoothExponentialSequence_shortExact d M).choose_spec,
    rfl,
    fun k x =>
      congr_arg
        (fun φ : AddCommGrpCat.of ℤ ⟶
            (smoothSheafAddCommGroup 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, ℂ) M ℂ).obj.obj
              (op (⊤_ (Opens (TopCat.of M)))) =>
          ((Additive.toMul (φ.hom k)).1 x : ℂ))
        (Equiv.apply_symm_apply
          ((constantSheafAdj (Opens.grothendieckTopology (TopCat.of M)) AddCommGrpCat
            Limits.terminalIsTerminal).homEquiv (AddCommGrpCat.of ℤ)
            (smoothSheafAddCommGroup 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, ℂ) M ℂ)) _),
    fun _ _ _ => rfl,
    rfl,
    rfl,
    fun ι₁ ι₂ U₁ hU₁ e₁ _ he₁_smooth hbase₁ cocycle₁ hcocycle₁_val hcocycle₁
        U₂ hU₂ e₂ _ he₂_smooth hbase₂ cocycle₂ hcocycle₂_val hcocycle₂ =>
      smoothLineBundleTransitionClass_independent_of_trivializations d M E hline
        ι₁ ι₂ U₁ hU₁ e₁ he₁_smooth hbase₁ cocycle₁ hcocycle₁_val hcocycle₁
        U₂ hU₂ e₂ he₂_smooth hbase₂ cocycle₂ hcocycle₂_val hcocycle₂⟩⟩

end HodgeAtoms
