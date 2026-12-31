module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.EquivariantFirstChernClass
public import Mathlib.Topology.VectorBundle.Constructions
public import Mathlib.Topology.VectorBundle.Hom
import HodgeAtoms.Nodes.Concepts.EquivariantFirstChernClass.api
import HodgeAtoms.Nodes.Concepts.EquivariantFirstChernClassChild3
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.borel_associated_pullback_thom_pair
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.borel_associated_pullback_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap.api
import TauCeti.Topology.VectorBundle.EulerClass
import TauCeti.Topology.VectorBundle.Pullback
import Mathlib.Topology.FiberBundle.Constructions
import Mathlib.Topology.Category.TopPair

public section

open Bundle CategoryTheory
open scoped Bundle

namespace HodgeAtoms

/-- Pullback of the Borel equivariant first Chern class along an equivariant map is the
equivariant first Chern class of the pullback bundle, for any lifted action on the pullback
bundle agreeing heterogeneously with the original lifted action along the map. -/
theorem borelAssociatedPullbackEuler
    {Y Y' : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    [TopologicalSpace Y'] [MulAction ℂˣ Y'] [ContinuousSMul ℂˣ Y']
    (f : C(Y, Y')) (hf : ∀ (t : ℂˣ) (y : Y), f (t • y) = t • f y)
    (L : Y' → Type) [addL : ∀ y, AddCommGroup (L y)]
    [moduleL : ∀ y, Module ℂ (L y)]
    [∀ y, TopologicalSpace (L y)] [TopologicalSpace (TotalSpace ℂ L)]
    [FiberBundle ℂ L] [VectorBundle ℂ ℂ L]
    (ρ : ∀ (t : ℂˣ) (y : Y'), L y →L[ℂ] L (t • y))
    (h₁ : ∀ (y : Y') (v : L y),
      (⟨(1 : ℂˣ) • y, ρ 1 y v⟩ : TotalSpace ℂ L) = ⟨y, v⟩)
    (hₘ : ∀ (s t : ℂˣ) (y : Y') (v : L y),
      (⟨(s * t) • y, ρ (s * t) y v⟩ : TotalSpace ℂ L) =
        ⟨s • t • y, ρ s (t • y) (ρ t y v)⟩)
    (hcont : Continuous (fun p : ℂˣ × TotalSpace ℂ L =>
      (⟨p.1 • p.2.1, ρ p.1 p.2.1 p.2.2⟩ : TotalSpace ℂ L)))
    (ρP : ∀ (t : ℂˣ) (y : Y), ((⇑f) *ᵖ L) y →L[ℂ] ((⇑f) *ᵖ L) (t • y))
    (hHEqP : ∀ (t : ℂˣ) (y : Y) (v : ((⇑f) *ᵖ L) y), HEq (ρP t y v) (ρ t (f y) v))
    (hP₁ : ∀ (y : Y) (v : ((⇑f) *ᵖ L) y),
      (⟨(1 : ℂˣ) • y, ρP 1 y v⟩ : TotalSpace ℂ ((⇑f) *ᵖ L)) = ⟨y, v⟩)
    (hPₘ : ∀ (s t : ℂˣ) (y : Y) (v : ((⇑f) *ᵖ L) y),
      (⟨(s * t) • y, ρP (s * t) y v⟩ : TotalSpace ℂ ((⇑f) *ᵖ L)) =
        ⟨s • t • y, ρP s (t • y) (ρP t y v)⟩)
    (hPcont : Continuous (fun p : ℂˣ × TotalSpace ℂ ((⇑f) *ᵖ L) =>
      (⟨p.1 • p.2.1, ρP p.1 p.2.1 p.2.2⟩ : TotalSpace ℂ ((⇑f) *ᵖ L)))) :
    ConcreteCategory.hom (borelRestriction (ModuleCat.of ℂ ℂ) f hf 2)
        (equivariantFirstChernClass Y' L ρ h₁ hₘ hcont) =
      @equivariantFirstChernClass Y _ _ _ ((⇑f) *ᵖ L) (fun y => addL (f y))
        (fun y => moduleL (f y)) _ _ _
        (VectorBundle.pullback (𝕜 := ℂ) (F := ℂ) (E := L) f) ρP hP₁ hPₘ hPcont := by
  obtain ⟨hbaseSet, _hcoordEq⟩ := borelAssociatedPullbackComparison f hf L ρ h₁ hₘ hcont
    ρP hHEqP hP₁ hPₘ hPcont 2
  obtain ⟨ΦThom, _hΦcont, hΦfst, hzeroThom, hchart_eq⟩ :=
    borelAssociatedPullbackThomPairMap f hf L ρ h₁ hₘ hcont ρP hHEqP hP₁ hPₘ hPcont
  have heuler_nat := @TauCeti.eulerClass_naturality _ _ _ _ (ModuleCat.of ℂ ℂ) ℂ _ _
    (ModuleCat.of ℂ ℂ) _ _ ℂ _ _ _ _ _ _ _ (VectorBundleCore.fiberBundle _)
    (VectorBundleCore.vectorBundle _) _ _ ℂ _ _ _ _ _ _ _
    (VectorBundleCore.fiberBundle _) (VectorBundleCore.vectorBundle _)
    ΦThom (borelApproximationMap f hf 2) hzeroThom (Module.finrank ℝ ℂ)
  -- The chosen Thom classes.
  obtain ⟨u', hu', huniq'⟩ := complexCoeffOrientationThomClass_exists_unique
    (borelAssociatedLineBundle Y' L ρ h₁ hₘ hcont 2)
  obtain ⟨u, _hu, huniq⟩ := complexCoeffOrientationThomClass_exists_unique
    (@borelAssociatedLineBundle Y _ _ _ ((⇑f) *ᵖ L) (fun y => addL (f y))
      (fun y => moduleL (f y)) _ _ _
      (VectorBundle.pullback (𝕜 := ℂ) (F := ℂ) (E := L) f) ρP hP₁ hPₘ hPcont 2)
  have hψ : ∀ q : borelApproximation Y 2,
      TauCeti.fiberThomPairMap ℂ
          (HodgeAtoms.underlyingRealVectorBundleCore (E := ℂ) (F := ℂ)
            (@borelAssociatedLineBundle Y _ _ _ ((⇑f) *ᵖ L) (fun y => addL (f y))
              (fun y => moduleL (f y)) _ _ _
              (VectorBundle.pullback (𝕜 := ℂ) (F := ℂ) (E := L) f)
              ρP hP₁ hPₘ hPcont 2)).Fiber q ≫ ΦThom =
        (Iso.refl (TopPair.ofSubset
          (X := TopCat.of
            ((HodgeAtoms.underlyingRealVectorBundleCore (E := ℂ) (F := ℂ)
              (@borelAssociatedLineBundle Y _ _ _ ((⇑f) *ᵖ L) (fun y => addL (f y))
                (fun y => moduleL (f y)) _ _ _
                (VectorBundle.pullback (𝕜 := ℂ) (F := ℂ) (E := L) f)
                ρP hP₁ hPₘ hPcont 2)).Fiber q))
          ({0}ᶜ : Set
            ((HodgeAtoms.underlyingRealVectorBundleCore (E := ℂ) (F := ℂ)
              (@borelAssociatedLineBundle Y _ _ _ ((⇑f) *ᵖ L) (fun y => addL (f y))
                (fun y => moduleL (f y)) _ _ _
                (VectorBundle.pullback (𝕜 := ℂ) (F := ℂ) (E := L) f)
                ρP hP₁ hPₘ hPcont 2)).Fiber q)))).hom ≫
          TauCeti.fiberThomPairMap ℂ
            (HodgeAtoms.underlyingRealVectorBundleCore (E := ℂ) (F := ℂ)
              (borelAssociatedLineBundle Y' L ρ h₁ hₘ hcont 2)).Fiber
            (borelApproximationMap f hf 2 q) := by
    intro q
    refine TopPair.hom_ext_of_fst _ (TopCat.ext fun v => ?_)
    change (TopPair.Hom.fst ΦThom)
        ((TopPair.Hom.fst (TauCeti.fiberThomPairMap ℂ
          (HodgeAtoms.underlyingRealVectorBundleCore (E := ℂ) (F := ℂ)
            (@borelAssociatedLineBundle Y _ _ _ ((⇑f) *ᵖ L) (fun y => addL (f y))
              (fun y => moduleL (f y)) _ _ _
              (VectorBundle.pullback (𝕜 := ℂ) (F := ℂ) (E := L) f)
              ρP hP₁ hPₘ hPcont 2)).Fiber q)) v) =
      (TopPair.Hom.fst ((Iso.refl (TopPair.ofSubset
          (X := TopCat.of
            ((HodgeAtoms.underlyingRealVectorBundleCore (E := ℂ) (F := ℂ)
              (@borelAssociatedLineBundle Y _ _ _ ((⇑f) *ᵖ L) (fun y => addL (f y))
                (fun y => moduleL (f y)) _ _ _
                (VectorBundle.pullback (𝕜 := ℂ) (F := ℂ) (E := L) f)
                ρP hP₁ hPₘ hPcont 2)).Fiber q))
          ({0}ᶜ : Set
            ((HodgeAtoms.underlyingRealVectorBundleCore (E := ℂ) (F := ℂ)
              (@borelAssociatedLineBundle Y _ _ _ ((⇑f) *ᵖ L) (fun y => addL (f y))
                (fun y => moduleL (f y)) _ _ _
                (VectorBundle.pullback (𝕜 := ℂ) (F := ℂ) (E := L) f)
                ρP hP₁ hPₘ hPcont 2)).Fiber q)))).hom ≫
          TauCeti.fiberThomPairMap ℂ
            (HodgeAtoms.underlyingRealVectorBundleCore (E := ℂ) (F := ℂ)
              (borelAssociatedLineBundle Y' L ρ h₁ hₘ hcont 2)).Fiber
            (borelApproximationMap f hf 2 q))) v
    rw [TauCeti.fiberThomPairMap_fst_apply ℂ
        (HodgeAtoms.underlyingRealVectorBundleCore (E := ℂ) (F := ℂ)
          (@borelAssociatedLineBundle Y _ _ _ ((⇑f) *ᵖ L) (fun y => addL (f y))
            (fun y => moduleL (f y)) _ _ _
            (VectorBundle.pullback (𝕜 := ℂ) (F := ℂ) (E := L) f)
            ρP hP₁ hPₘ hPcont 2)).Fiber q v, hΦfst]
    exact (TauCeti.fiberThomPairMap_fst_apply ℂ
      (HodgeAtoms.underlyingRealVectorBundleCore (E := ℂ) (F := ℂ)
        (borelAssociatedLineBundle Y' L ρ h₁ hₘ hcont 2)).Fiber
      (borelApproximationMap f hf 2 q) v).symm
  have hThom_pull : TauCeti.IsThomClass ℂ
      (HodgeAtoms.underlyingRealVectorBundleCore (E := ℂ) (F := ℂ)
        (@borelAssociatedLineBundle Y _ _ _ ((⇑f) *ᵖ L) (fun y => addL (f y))
          (fun y => moduleL (f y)) _ _ _
          (VectorBundle.pullback (𝕜 := ℂ) (F := ℂ) (E := L) f)
          ρP hP₁ hPₘ hPcont 2)).Fiber
      (TopPair.singularCohomologyMap ΦThom (Module.finrank ℝ ℂ) u') :=
    hu'.1.singularCohomologyMap ΦThom (fun q => borelApproximationMap f hf 2 q)
      (fun q => Iso.refl (TopPair.ofSubset
        (X := TopCat.of
          ((HodgeAtoms.underlyingRealVectorBundleCore (E := ℂ) (F := ℂ)
            (@borelAssociatedLineBundle Y _ _ _ ((⇑f) *ᵖ L) (fun y => addL (f y))
              (fun y => moduleL (f y)) _ _ _
              (VectorBundle.pullback (𝕜 := ℂ) (F := ℂ) (E := L) f)
              ρP hP₁ hPₘ hPcont 2)).Fiber q))
        ({0}ᶜ : Set
          ((HodgeAtoms.underlyingRealVectorBundleCore (E := ℂ) (F := ℂ)
            (@borelAssociatedLineBundle Y _ _ _ ((⇑f) *ᵖ L) (fun y => addL (f y))
              (fun y => moduleL (f y)) _ _ _
              (VectorBundle.pullback (𝕜 := ℂ) (F := ℂ) (E := L) f)
              ρP hP₁ hPₘ hPcont 2)).Fiber q)))) hψ
  have hΦu : TopPair.singularCohomologyMap ΦThom (Module.finrank ℝ ℂ) u' = u := by
    refine huniq _ ⟨hThom_pull, fun i q hq => ?_⟩
    have hq' : borelApproximationMap f hf 2 q ∈
        (borelAssociatedLineBundle Y' L ρ h₁ hₘ hcont 2).baseSet (i.1, f i.2) := by
      have h := hq
      rw [hbaseSet i] at h
      exact h
    have step1 := (TopPair.singularCohomologyMap_comp_apply
      (TauCeti.fiberThomPairMap ℂ
        (HodgeAtoms.underlyingRealVectorBundleCore (E := ℂ) (F := ℂ)
          (@borelAssociatedLineBundle Y _ _ _ ((⇑f) *ᵖ L) (fun y => addL (f y))
            (fun y => moduleL (f y)) _ _ _
            (VectorBundle.pullback (𝕜 := ℂ) (F := ℂ) (E := L) f)
            ρP hP₁ hPₘ hPcont 2)).Fiber q) ΦThom (Module.finrank ℝ ℂ) u').symm
    rw [hψ q] at step1
    have step2 := TopPair.singularCohomologyMap_comp_apply
      (Iso.refl (TopPair.ofSubset
        (X := TopCat.of
          ((HodgeAtoms.underlyingRealVectorBundleCore (E := ℂ) (F := ℂ)
            (@borelAssociatedLineBundle Y _ _ _ ((⇑f) *ᵖ L) (fun y => addL (f y))
              (fun y => moduleL (f y)) _ _ _
              (VectorBundle.pullback (𝕜 := ℂ) (F := ℂ) (E := L) f)
              ρP hP₁ hPₘ hPcont 2)).Fiber q))
        ({0}ᶜ : Set
          ((HodgeAtoms.underlyingRealVectorBundleCore (E := ℂ) (F := ℂ)
            (@borelAssociatedLineBundle Y _ _ _ ((⇑f) *ᵖ L) (fun y => addL (f y))
              (fun y => moduleL (f y)) _ _ _
              (VectorBundle.pullback (𝕜 := ℂ) (F := ℂ) (E := L) f)
              ρP hP₁ hPₘ hPcont 2)).Fiber q)))).hom
      (TauCeti.fiberThomPairMap ℂ
        (HodgeAtoms.underlyingRealVectorBundleCore (E := ℂ) (F := ℂ)
          (borelAssociatedLineBundle Y' L ρ h₁ hₘ hcont 2)).Fiber
        (borelApproximationMap f hf 2 q)) (Module.finrank ℝ ℂ) u'
    rw [step2] at step1
    simp only [Iso.refl_hom, TopPair.singularCohomologyMap_id,
      ConcreteCategory.id_apply] at step1
    refine step1.trans ((hu'.2 (i.1, f i.2) (borelApproximationMap f hf 2 q) hq').trans ?_)
    congr 3
    refine TopPair.hom_ext_of_fst _ (TopCat.ext fun v => ?_)
    erw [TopPair.ofSubsetMap_fst_apply, TopPair.ofSubsetMap_fst_apply, TopCat.ofHom_apply,
      TopCat.ofHom_apply]
    show (((HodgeAtoms.underlyingRealVectorBundleCore (E := ℂ) (F := ℂ)
        (borelAssociatedLineBundle Y' L ρ h₁ hₘ hcont 2)).localTriv
        (i.1, f i.2)).continuousLinearEquivAt ℝ
        (borelApproximationMap f hf 2 q) hq') v =
      (((HodgeAtoms.underlyingRealVectorBundleCore (E := ℂ) (F := ℂ)
        (@borelAssociatedLineBundle Y _ _ _ ((⇑f) *ᵖ L) (fun y => addL (f y))
          (fun y => moduleL (f y)) _ _ _
          (VectorBundle.pullback (𝕜 := ℂ) (F := ℂ) (E := L) f)
          ρP hP₁ hPₘ hPcont 2)).localTriv i).continuousLinearEquivAt ℝ q hq) v
    simp only [Bundle.Trivialization.continuousLinearEquivAt_apply]
    exact hchart_eq i q hq v
  have heuler : ConcreteCategory.hom
        (TauCeti.eulerClass (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) ℂ
          (HodgeAtoms.underlyingRealVectorBundleCore (E := ℂ) (F := ℂ)
            (@borelAssociatedLineBundle Y _ _ _ ((⇑f) *ᵖ L) (fun y => addL (f y))
              (fun y => moduleL (f y)) _ _ _
              (VectorBundle.pullback (𝕜 := ℂ) (F := ℂ) (E := L) f)
              ρP hP₁ hPₘ hPcont 2)).Fiber
          (Module.finrank ℝ ℂ)) u =
      ConcreteCategory.hom (TopCat.singularCohomologyMap (borelApproximationMap f hf 2)
          (Module.finrank ℝ ℂ))
        (ConcreteCategory.hom
          (TauCeti.eulerClass (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) ℂ
            (HodgeAtoms.underlyingRealVectorBundleCore (E := ℂ) (F := ℂ)
              (borelAssociatedLineBundle Y' L ρ h₁ hₘ hcont 2)).Fiber
            (Module.finrank ℝ ℂ)) u') := by
    calc ConcreteCategory.hom
          (TauCeti.eulerClass (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) ℂ
            (HodgeAtoms.underlyingRealVectorBundleCore (E := ℂ) (F := ℂ)
              (@borelAssociatedLineBundle Y _ _ _ ((⇑f) *ᵖ L) (fun y => addL (f y))
                (fun y => moduleL (f y)) _ _ _
                (VectorBundle.pullback (𝕜 := ℂ) (F := ℂ) (E := L) f)
                ρP hP₁ hPₘ hPcont 2)).Fiber
            (Module.finrank ℝ ℂ)) u
        = ConcreteCategory.hom
          (TauCeti.eulerClass (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) ℂ
            (HodgeAtoms.underlyingRealVectorBundleCore (E := ℂ) (F := ℂ)
              (@borelAssociatedLineBundle Y _ _ _ ((⇑f) *ᵖ L) (fun y => addL (f y))
                (fun y => moduleL (f y)) _ _ _
                (VectorBundle.pullback (𝕜 := ℂ) (F := ℂ) (E := L) f)
                ρP hP₁ hPₘ hPcont 2)).Fiber
            (Module.finrank ℝ ℂ))
          (ConcreteCategory.hom (TopPair.singularCohomologyMap ΦThom (Module.finrank ℝ ℂ)) u') := by
          rw [hΦu]
      _ = ConcreteCategory.hom (TopPair.singularCohomologyMap ΦThom (Module.finrank ℝ ℂ) ≫
            TauCeti.eulerClass (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) ℂ
              (HodgeAtoms.underlyingRealVectorBundleCore (E := ℂ) (F := ℂ)
                (@borelAssociatedLineBundle Y _ _ _ ((⇑f) *ᵖ L) (fun y => addL (f y))
                  (fun y => moduleL (f y)) _ _ _
                  (VectorBundle.pullback (𝕜 := ℂ) (F := ℂ) (E := L) f)
                  ρP hP₁ hPₘ hPcont 2)).Fiber
              (Module.finrank ℝ ℂ)) u' :=
          (ConcreteCategory.comp_apply _ _ _).symm
      _ = ConcreteCategory.hom
            (TauCeti.eulerClass (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) ℂ
              (HodgeAtoms.underlyingRealVectorBundleCore (E := ℂ) (F := ℂ)
                (borelAssociatedLineBundle Y' L ρ h₁ hₘ hcont 2)).Fiber
              (Module.finrank ℝ ℂ) ≫
            TopCat.singularCohomologyMap (borelApproximationMap f hf 2) (Module.finrank ℝ ℂ)) u' := by
          rw [heuler_nat]
      _ = ConcreteCategory.hom (TopCat.singularCohomologyMap (borelApproximationMap f hf 2)
            (Module.finrank ℝ ℂ))
          (ConcreteCategory.hom
            (TauCeti.eulerClass (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) ℂ
              (HodgeAtoms.underlyingRealVectorBundleCore (E := ℂ) (F := ℂ)
                (borelAssociatedLineBundle Y' L ρ h₁ hₘ hcont 2)).Fiber
              (Module.finrank ℝ ℂ)) u') :=
          ConcreteCategory.comp_apply _ _ _
  -- The cast in `equivariantFirstChernClass` (a single `▸`, elaborating to a stage
  -- cast followed by a degree cast) equals the explicit double cast, by equality
  -- induction; and the explicit double cast commutes with the Borel pullback.
  have hcast_eq : ∀ {W : Type} [TopologicalSpace W] [MulAction ℂˣ W] [ContinuousSMul ℂˣ W]
      {n : ℕ} (h : n = 2)
      (x : (borelApproximation W 2).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n),
      (h ▸ x : ↥(borelCohomology (ModuleCat.of ℂ ℂ) W 2)) =
        cast (congrArg (fun k => ↥(borelCohomology (ModuleCat.of ℂ ℂ) W k)) h)
          (cast (congrArg (fun k => ↥((borelApproximation W k).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n)) h).symm x) := by
    intro W _ _ _ n h x
    subst h
    rfl
  have hcast_mapA : ∀ {n : ℕ} (h : n = 2)
      (x : (borelApproximation Y' 2).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n),
      ConcreteCategory.hom (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ)
            (k := ℂ) (M := ModuleCat.of ℂ ℂ) (borelApproximationMap f hf 2) 2)
          (cast (congrArg (fun k => ↥(borelCohomology (ModuleCat.of ℂ ℂ) Y' k)) h)
            (cast (congrArg (fun k => ↥((borelApproximation Y' k).singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n)) h).symm x)) =
        cast (congrArg (fun k => ↥(borelCohomology (ModuleCat.of ℂ ℂ) Y k)) h)
          (cast (congrArg (fun k => ↥((borelApproximation Y k).singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n)) h).symm
            (ConcreteCategory.hom (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ)
              (k := ℂ) (M := ModuleCat.of ℂ ℂ) (borelApproximationMap f hf 2) n) x)) := by
    intro n h x
    subst h
    rfl
  have hchoose : Classical.choose (complexCoeffOrientationThomClass_exists_unique
        (@borelAssociatedLineBundle Y _ _ _ ((⇑f) *ᵖ L) (fun y => addL (f y))
          (fun y => moduleL (f y)) _ _ _
          (VectorBundle.pullback (𝕜 := ℂ) (F := ℂ) (E := L) f)
          ρP hP₁ hPₘ hPcont 2)).exists = u :=
    huniq _ (Classical.choose_spec
      (complexCoeffOrientationThomClass_exists_unique
        (@borelAssociatedLineBundle Y _ _ _ ((⇑f) *ᵖ L) (fun y => addL (f y))
          (fun y => moduleL (f y)) _ _ _
          (VectorBundle.pullback (𝕜 := ℂ) (F := ℂ) (E := L) f)
          ρP hP₁ hPₘ hPcont 2)).exists)
  have hchoose' : Classical.choose (complexCoeffOrientationThomClass_exists_unique
        (borelAssociatedLineBundle Y' L ρ h₁ hₘ hcont 2)).exists = u' :=
    huniq' _ (Classical.choose_spec
      (complexCoeffOrientationThomClass_exists_unique
        (borelAssociatedLineBundle Y' L ρ h₁ hₘ hcont 2)).exists)
  have hborel : borelRestriction (ModuleCat.of ℂ ℂ) f hf 2 =
      TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) (borelApproximationMap f hf 2) 2 := rfl
  rw [equivariantFirstChernClass_eq_neg_eulerClass_choose Y' L ρ h₁ hₘ hcont,
    @equivariantFirstChernClass_eq_neg_eulerClass_choose Y _ _ _ ((⇑f) *ᵖ L)
      (fun y => addL (f y)) (fun y => moduleL (f y)) _ _ _
      (VectorBundle.pullback (𝕜 := ℂ) (F := ℂ) (E := L) f) ρP hP₁ hPₘ hPcont,
    hborel, hchoose, hchoose']
  refine (map_neg _ _).trans (congrArg Neg.neg ?_)
  rw [hcast_eq Complex.finrank_real_complex, hcast_eq Complex.finrank_real_complex]
  erw [hcast_mapA Complex.finrank_real_complex]
  congr 1
  congr 1
  exact heuler.symm

end HodgeAtoms
