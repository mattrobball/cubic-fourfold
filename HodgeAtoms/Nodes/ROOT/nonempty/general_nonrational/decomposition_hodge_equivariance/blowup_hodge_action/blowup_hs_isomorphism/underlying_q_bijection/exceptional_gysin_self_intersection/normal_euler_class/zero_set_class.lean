module

public meta import HodgeAtoms.Blueprint.Attr
public import SymplecticGeometry.Geometry.Manifold.Orientation.NormalOrientation
public import SymplecticGeometry.Geometry.Manifold.TubularNeighborhood.Normalized
public import SymplecticGeometry.Geometry.Manifold.SmoothEmbedding.NormalSpace.DualClass.Basic
public import SymplecticGeometry.Topology.VectorBundle.Orientation.ThomClass
public import SymplecticGeometry.AlgebraicTopology.Cohomology.LinearCongr
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Relative
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import TauCeti.Topology.VectorBundle.EulerClass
public import TauCeti.Topology.VectorBundle.Orientation.Complex.Basic
public import TauCeti.Topology.VectorBundle.RestrictScalars
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.kunneth_map_bijective.finite_projective_cohomology_kunneth.topological_power_gysin_thom_class
import SymplecticGeometry.Geometry.Manifold.ContMDiff.RestrictScalars
import SymplecticGeometry.Geometry.Manifold.VectorBundle.ZeroSet.DualClass
import TauCeti.Geometry.Manifold.VectorBundle.RestrictScalars
import TauCeti.Topology.VectorBundle.Thom.FiberwiseEquiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.kunneth_map_bijective.finite_projective_cohomology_kunneth.topological_power_gysin_thom_transfer
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.holomorphic_divisor_transverse_cap.dual_class_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.holomorphic_divisor_transverse_cap.thom_fibre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.holomorphic_divisor_transverse_cap.tube_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.exceptional_gysin_self_intersection.normal_euler_class.normal_fibre

public section

open CategoryTheory Manifold Bundle Module Set TauCeti MonoidalCategory
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- The unit class of the ambient space is a left unit for the cup product with classes of a
pair. -/
private theorem relativeCup_one_left (P : TopPair.{0}) {q s : ℕ} (h : 0 + q = s) (hs : q = s)
    (u : P.singularCohomology (𝟙_ (ModuleCat.{0} ℂ)) ℂ (𝟙_ (ModuleCat.{0} ℂ)) q) :
    P.singularCup ℂ (λ_ (𝟙_ (ModuleCat.{0} ℂ))).inv (ρ_ (𝟙_ (ModuleCat.{0} ℂ))).hom 0 q s h
      (TopCat.singularCohomologyZeroOne P.fst) u = hs ▸ u := by
  subst hs
  rw [TopCat.singularCohomologyZeroOne_def]
  exact P.singularCup_constSingularCocycle_left ℂ (u := (λ_ (𝟙_ (ModuleCat.{0} ℂ))).inv)
    (μ := (ρ_ (𝟙_ (ModuleCat.{0} ℂ))).hom) (e := 𝟙 _) (η := 𝟙 _) rfl
    (by rw [id_whiskerRight, Category.id_comp, unitors_equal]) h u

variable {c : ℕ} {N X : Type}
  [TopologicalSpace N] [ChartedSpace (Fin c → ℂ) N]
  [TopologicalSpace X] [ChartedSpace (Fin (c + 1) → ℂ) X]
  {L : X → Type} [∀ x, AddCommGroup (L x)] [∀ x, Module ℂ (L x)] [∀ x, Module ℝ (L x)]
  [∀ x, IsScalarTower ℝ ℂ (L x)] [∀ x, TopologicalSpace (L x)]
  [TopologicalSpace (TotalSpace ℂ L)] [FiberBundle ℂ L] [VectorBundle ℂ ℂ L] [VectorBundle ℝ ℂ L]

/-- **The class supported on the zero set of a holomorphic section.** Let `f : N → X` be the
underlying real embedding of a closed complex submanifold of codimension one which is the zero set of
a holomorphic section `s` of a complex line bundle `L`, with nonzero derivative in a trivialization
at each zero. There is a class of `(X, X ∖ f(N))` which restricts to the complex Thom class
`1 ⌣ u` on every normalized tube, for the complex orientation of the normal bundle, and whose image
in the cohomology of `X` is the complex image of the Euler class of `L` with its complex
orientation. -/
theorem exists_zeroSet_class [T2Space X] [SecondCountableTopology X]
    [IsManifold 𝓘(ℂ, Fin c → ℂ) 1 N] [IsManifold 𝓘(ℂ, Fin (c + 1) → ℂ) 1 X]
    [IsManifold 𝓘(ℝ, Fin c → ℂ) ∞ N] [IsManifold 𝓘(ℝ, Fin (c + 1) → ℂ) ∞ X]
    [ContMDiffVectorBundle ω ℂ L 𝓘(ℂ, Fin (c + 1) → ℂ)]
    (f : SmoothEmbedding 𝓘(ℝ, Fin c → ℂ) 𝓘(ℝ, Fin (c + 1) → ℂ) ∞ N X) (hn : (∞ : ℕ∞ω) ≠ 0)
    (hdim : finrank ℝ ℂ = finrank ℝ (Fin (c + 1) → ℂ) - finrank ℝ (Fin c → ℂ))
    (hfc : IsClosed (range f)) {s : ∀ x, L x}
    (hf : ∀ p, MDifferentiableAt 𝓘(ℂ, Fin c → ℂ) 𝓘(ℂ, Fin (c + 1) → ℂ) f p)
    (hs : ContMDiff 𝓘(ℂ, Fin (c + 1) → ℂ) (𝓘(ℂ, Fin (c + 1) → ℂ).prod 𝓘(ℂ)) ω
      fun x ↦ TotalSpace.mk' ℂ x (s x))
    (hzero : ∀ x, s x = 0 ↔ x ∈ range f)
    (hreg : ∀ x, s x = 0 → mfderiv 𝓘(ℂ, Fin (c + 1) → ℂ) 𝓘(ℂ)
      (fun y ↦ (trivializationAt ℂ L x ⟨y, s y⟩).2) x ≠ 0)
    (hX : 2 * finrank ℂ (Fin (c + 1) → ℂ) = 2 * c + finrank ℝ ℂ)
    (hN : 2 * finrank ℂ (Fin c → ℂ) = 2 * c)
    {r : ℕ} (hr : finrank ℝ ℂ = r) (hL : 2 * finrank ℂ ℂ = r) (h₀ : 0 + finrank ℝ ℂ = r) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    ∃ Θ : (TopPair.ofSubset (X := TopCat.of X) (range f)ᶜ).singularCohomology
        (𝟙_ (ModuleCat.{0} ℂ)) ℂ (𝟙_ (ModuleCat.{0} ℂ)) r,
      (∀ {W : TopologicalSpace.Opens X}
          (Φ : TotalSpace ℂ (fun x ↦ f.isImmersion.NormalSpace x hn)
            ≃ₘ^∞⟮𝓘(ℝ, Fin c → ℂ).prod 𝓘(ℝ, ℂ), 𝓘(ℝ, Fin (c + 1) → ℂ)⟯ W)
          (hΦ : f.IsNormalizedTube hn hdim Φ),
        TopPair.singularCohomologyMap ((f.tubePairIso hn hdim Φ hΦ.apply_zeroSection).hom ≫
            TopPair.excisionMap (X := TopCat.of X) (W : Set X) (range f)ᶜ) r Θ =
          (thomPair ℂ (fun x ↦ f.isImmersion.NormalSpace x hn)).singularCup ℂ
            (λ_ (𝟙_ (ModuleCat.{0} ℂ))).inv (ρ_ (𝟙_ (ModuleCat.{0} ℂ))).hom 0 (finrank ℝ ℂ) r h₀
            (TopCat.singularCohomologyMap (TopCat.ofHom
              ⟨TotalSpace.proj, FiberBundle.continuous_proj ℂ _⟩) 0
              (TopCat.singularCohomologyZeroOne (TopCat.of N)))
            (((singularRelativeCoefficientChange (Int.castRingHom ℂ)
              (thomPair ℂ (fun x ↦ f.isImmersion.NormalSpace x hn))).1.2 (finrank ℝ ℂ)).hom
              (TopPair.singularCohomologyLinearCongr
                (Subsingleton.elim _ _ : Linear.preadditiveIntLinear = ModuleCat.instLinear)
                _ _ _ _ ((f.normalOrientation hn hdim
                  ((complexManifoldOrientation (Fin (c + 1) → ℂ) X).reindex (finCongr hX))
                  ((complexManifoldOrientation (Fin c → ℂ) N).reindex
                    (finCongr hN))).canonicalThomClass rfl)))) ∧
      (TopPair.ofSubset (X := TopCat.of X) (range f)ᶜ).singularCohomologyπ
          (𝟙_ (ModuleCat.{0} ℂ)) ℂ (𝟙_ (ModuleCat.{0} ℂ)) r Θ =
        ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) r).mapIso
          (singularCochainULiftIso ℂ (TopCat.of X)).1).hom.hom
          (((singularCoefficientChange (Int.castRingHom ℂ) (TopCat.of X)).1.2 r).hom
            (TopCat.singularCohomologyLinearCongr
              (Subsingleton.elim _ _ : Linear.preadditiveIntLinear = ModuleCat.instLinear)
              _ _ _ r (eulerClass _ _ _ ℂ L r
                ((VectorBundleOrientation.reindex (finCongr hL)
                  (VectorBundleOrientation.complex ℂ L)).canonicalThomClass hr)))) := by
  subst hr
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  have : Module.Projective ℂ (𝟙_ (ModuleCat.{0} ℂ)) := inferInstanceAs (Module.Projective ℂ ℂ)
  have hω : ContMDiffVectorBundle ω ℂ L 𝓘(ℝ, Fin (c + 1) → ℂ) :=
    ContMDiffVectorBundle.restrictScalars_modelWithCornersSelf (𝕜 := ℝ)
      (inferInstance : ContMDiffVectorBundle ω ℂ L 𝓘(ℂ, Fin (c + 1) → ℂ))
  have hvb : ContMDiffVectorBundle ∞ ℂ L 𝓘(ℝ, Fin (c + 1) → ℂ) :=
    ContMDiffVectorBundle.of_le (le_top : (∞ : ℕ∞ω) ≤ ω) (h := hω)
  have hcoord (x : X) : ContMDiffAt 𝓘(ℂ, Fin (c + 1) → ℂ) 𝓘(ℂ) ω
      (fun y ↦ (trivializationAt ℂ L x ⟨y, s y⟩).2) x :=
    (Bundle.contMDiffAt_section_iff (s := fun z ↦ s z) x).mp (hs x)
  have hcoordD (x : X) := (hcoord x).mdifferentiableAt (by simp : (ω : ℕ∞ω) ≠ 0)
  have hsR : ContMDiff 𝓘(ℝ, Fin (c + 1) → ℂ) (𝓘(ℝ, Fin (c + 1) → ℂ).prod 𝓘(ℝ, ℂ)) ∞
      fun x ↦ TotalSpace.mk' ℂ x (s x) := fun x ↦
    (Bundle.contMDiffAt_section_iff (s := fun z ↦ s z) x).mpr
      (((hcoord x).restrictScalars' ℝ).of_le le_top)
  have hsurj (x : X) (h0 : s x = 0) : Function.Surjective
      (sectionLinearization (F := ℂ) 𝓘(ℝ, Fin (c + 1) → ℂ) (_root_.id : X → X) s x) :=
    sectionLinearization_surjective_of_mfderiv_ne_zero (hcoordD x) h0 (hreg x h0)
  have hE : finrank ℝ (Fin c → ℂ) + finrank ℝ ℂ = finrank ℝ (Fin (c + 1) → ℂ) := by
    simp only [finrank_real_of_complex, finrank_fin_fun, finrank_self]
    ring
  let := SymplecticGeometry.transverseZeroSetChartedSpace hn hsR hsurj hE
  have := SymplecticGeometry.isManifold_transverseZeroSet hn hsR hsurj hE
  let f' := SmoothEmbedding.ofTransverseSection hn hsR hsurj hE
  have hdim' := Nat.eq_sub_of_add_eq' hE
  let := f'.normalSpaceFiberBundle (P := ℂ) hn hdim'
  let := f'.normalSpaceVectorBundle (P := ℂ) hn hdim'
  have hf'c := SmoothEmbedding.isClosed_range_ofTransverseSection hn hsR hsurj hE
  have hrange : range f' = range f := by
    rw [SmoothEmbedding.range_ofTransverseSection]
    exact Set.ext fun x ↦ hzero x
  let a : N → ↥{x : X | s x = 0} := fun p ↦ ⟨f p, (hzero _).2 (mem_range_self p)⟩
  have hfa (p : N) : f p = f' (a p) :=
    (congrFun (SmoothEmbedding.coe_ofTransverseSection hn hsR hsurj hE) (a p)).symm
  let o := VectorBundleOrientation.reindex (finCongr hL) (VectorBundleOrientation.complex ℂ L)
  let oν := f.normalOrientation hn hdim
    ((complexManifoldOrientation (Fin (c + 1) → ℂ) X).reindex (finCongr hX))
    ((complexManifoldOrientation (Fin c → ℂ) N).reindex (finCongr hN))
  have hχ (p : N) : ∀ y, y = f p → ∃ χ : f.isImmersion.NormalSpace p hn ≃L[ℝ] L y,
      (∀ v : Fin (c + 1) → ℂ, χ (f.isImmersion.normalClassL p hn v) =
        (sectionLinearization (F := ℂ) 𝓘(ℝ, Fin (c + 1) → ℂ) (_root_.id : X → X) s y :
          (Fin (c + 1) → ℂ) →L[ℝ] L y) v) ∧
      Orientation.map (Fin (finrank ℝ ℂ)) χ.toLinearEquiv (oν p) = o y := by
    rintro y rfl
    have h0 (q : N) : s (f q) = 0 := (hzero _).2 (mem_range_self q)
    exact exists_normalSpace_equiv_fibre f hn hdim p (hf p) (hcoordD _) h0 (hreg _ (h0 p)) hX hN hL
  choose χ hχ hχo using fun p ↦ hχ p (f' (a p)) (hfa p).symm
  let φ := SymplecticGeometry.normalSpaceEquivOfTransverseSection hn hsR hsurj hE
  let ψ (p : N) : f.isImmersion.NormalSpace p hn ≃L[ℝ] f'.isImmersion.NormalSpace (a p) hn :=
    (χ p).trans (φ (a p)).symm
  have hψ (p : N) (v : Fin (c + 1) → ℂ) : f'.isImmersion.normalClassL (a p) hn
      ((mfderiv 𝓘(ℝ, Fin (c + 1) → ℂ) 𝓘(ℝ, Fin (c + 1) → ℂ) (_root_.id : X → X) (f p) :
        (Fin (c + 1) → ℂ) →L[ℝ] (Fin (c + 1) → ℂ)) v) =
      ψ p (f.isImmersion.normalClassL p hn v) := by
    have e1 : (mfderiv 𝓘(ℝ, Fin (c + 1) → ℂ) 𝓘(ℝ, Fin (c + 1) → ℂ) (_root_.id : X → X) (f p) :
        (Fin (c + 1) → ℂ) →L[ℝ] (Fin (c + 1) → ℂ)) v = v := by
      rw [mfderiv_id]; rfl
    refine (congrArg (fun w ↦ f'.isImmersion.normalClassL (a p) hn w) e1).trans ?_
    refine (f'.isImmersion.normalClassL_apply (a p) hn v).trans ?_
    refine (SymplecticGeometry.normalSpaceEquivOfTransverseSection_symm_apply hn hsR hsurj hE
      (a p) v).symm.trans ?_
    exact congrArg (φ (a p)).symm (hχ p v).symm
  let U : (thomPair ℂ L).singularCohomology (𝟙_ (ModuleCat.{0} ℂ)) ℂ (𝟙_ (ModuleCat.{0} ℂ))
      (finrank ℝ ℂ) := ((singularRelativeCoefficientChange (Int.castRingHom ℂ) (thomPair ℂ L)).1.2
    (finrank ℝ ℂ)).hom (TopPair.singularCohomologyLinearCongr
      (Subsingleton.elim _ _ : Linear.preadditiveIntLinear = ModuleCat.instLinear)
      _ _ _ _ (o.canonicalThomClass rfl))
  let u : (thomPair ℂ (fun x ↦ f.isImmersion.NormalSpace x hn)).singularCohomology
      (𝟙_ (ModuleCat.{0} ℂ)) ℂ (𝟙_ (ModuleCat.{0} ℂ)) (finrank ℝ ℂ) := ((singularRelativeCoefficientChange (Int.castRingHom ℂ)
    (thomPair ℂ (fun x ↦ f.isImmersion.NormalSpace x hn))).1.2 (finrank ℝ ℂ)).hom
    (TopPair.singularCohomologyLinearCongr
      (Subsingleton.elim _ _ : Linear.preadditiveIntLinear = ModuleCat.instLinear)
      _ _ _ _ (oν.canonicalThomClass rfl))
  have hφc := SymplecticGeometry.continuous_normalSpaceEquivOfTransverseSection hn hsR hsurj hE
  let u' := TopPair.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℂ)) (k := ℂ)
    (M := 𝟙_ (ModuleCat.{0} ℂ)) (thomPairMapOfFiberwise (g := f'.toContinuousMap) hφc)
    (finrank ℝ ℂ) U
  have hu (p : N) : TopPair.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℂ)) (k := ℂ)
      (M := 𝟙_ (ModuleCat.{0} ℂ)) ((ψ p).complZeroPairIso.hom ≫
        fiberThomPairMap ℂ (fun x ↦ f'.isImmersion.NormalSpace x hn) (a p)) (finrank ℝ ℂ) u' =
      TopPair.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℂ)) (k := ℂ)
        (M := 𝟙_ (ModuleCat.{0} ℂ))
        (fiberThomPairMap ℂ (fun x ↦ f.isImmersion.NormalSpace x hn) p) (finrank ℝ ℂ) u := by
    refine Eq.trans ?_ (singularCohomologyMap_fiber_complexThomClass oν o rfl (χ p) (hχo p))
    refine (TopPair.singularCohomologyMap_comp_apply _ _ _ _).symm.trans ?_
    refine congrArg (fun g ↦ (TopPair.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℂ)) (k := ℂ)
      (M := 𝟙_ (ModuleCat.{0} ℂ)) g (finrank ℝ ℂ)).hom U) ?_
    have e2 : χ p = (ψ p).trans (φ (a p)) := by
      ext w
      exact ((φ (a p)).apply_symm_apply _).symm
    have e3 : (χ p).complZeroPairIso.hom =
        (ψ p).complZeroPairIso.hom ≫ (φ (a p)).complZeroPairIso.hom := by
      rw [e2, ContinuousLinearEquiv.complZeroPairIso_trans, Iso.trans_hom]
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg ((ψ p).complZeroPairIso.hom ≫ ·)
      (fiberThomPairMap_comp_thomPairMapOfFiberwise hφc (a p))).trans ?_
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ fiberThomPairMap ℂ L (f' (a p))) e3.symm)
  have hmaps : MapsTo (_root_.id : X → X) (range f)ᶜ (range f')ᶜ := fun x hx h ↦ hx (hrange ▸ h)
  have h1 := singularCohomologyMap_relDualClassOf (R := 𝟙_ (ModuleCat.{0} ℂ)) (k := ℂ)
    (M := 𝟙_ (ModuleCat.{0} ℂ)) f f' hn hdim hdim' hfc hf'c contMDiff_id hmaps a hfa ψ hψ u u' hu
  have h2 := SmoothEmbedding.relDualClassOf_ofTransverseSection (R := 𝟙_ (ModuleCat.{0} ℂ))
    (k := ℂ) (M := 𝟙_ (ModuleCat.{0} ℂ)) hn hsR hsurj hE U
  have hS (x : X) (hx : x ∉ range f) : s x ≠ 0 := fun h ↦ hx ((hzero x).1 h)
  have h3 : TopPair.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℂ)) (k := ℂ)
      (M := 𝟙_ (ModuleCat.{0} ℂ)) (thomPairMapOfNeZero ⟨_, hs.continuous⟩ hS) (finrank ℝ ℂ) U =
      f.relDualClassOf hn hdim hfc u := by
    refine Eq.trans ?_ h1
    refine Eq.trans ?_ (congrArg _ h2)
    refine Eq.trans ?_ (TopPair.singularCohomologyMap_comp_apply _ _ _ _)
    refine congrArg (fun g ↦ (TopPair.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℂ)) (k := ℂ)
      (M := 𝟙_ (ModuleCat.{0} ℂ)) g (finrank ℝ ℂ)).hom U) ?_
    exact (ofSubsetMap_comp_thomPairMapOfNeZero_of_comp_eq _ _ _ hmaps
      (f' := ⟨fun x ↦ TotalSpace.mk' ℂ x (s x), hs.continuous⟩) rfl hS).symm
  refine ⟨f.relDualClassOf hn hdim hfc u, fun Φ hΦ ↦ ?_, ?_⟩
  · refine (singularCohomologyMap_normalizedTube_relDualClassOf f hn hdim Φ hΦ hfc u).trans ?_
    rw [singularCohomologyMap_singularCohomologyZeroOne]
    exact (relativeCup_one_left _ h₀ rfl u).symm
  · rw [← h3, eulerClass_eq_singularCohomologyMap_thomPairMapOfNeZero ℂ L hs.continuous hS]
    let t := thomPairMapOfNeZero (F := ℂ) (E := L) ⟨_, hs.continuous⟩ hS
    let P := TopPair.ofSubset (X := TopCat.of X) (range f)ᶜ
    have e : (Linear.preadditiveIntLinear : Linear ℤ (ModuleCat.{0} ℤ)) = ModuleCat.instLinear :=
      Subsingleton.elim _ _
    have e1 := singularRelativeCoefficientChange_singularCohomologyMap_apply (Int.castRingHom ℂ) t
      (finrank ℝ ℂ) (TopPair.singularCohomologyLinearCongr e _ _ _ _ (o.canonicalThomClass rfl))
    have e2 := fun z ↦ ConcreteCategory.congr_hom
      (singularRelativeCoefficientChange_singularCohomologyπ (Int.castRingHom ℂ) P (finrank ℝ ℂ)) z
    have e3 := TopPair.singularCohomologyLinearCongr_naturality e t _ _ _ (o.canonicalThomClass rfl)
    have e4 := fun z ↦ TopPair.singularCohomologyLinearCongr_singularCohomologyπ e P
      (ModuleCat.of ℤ (ULift.{0} ℤ)) (ModuleCat.of ℤ (ULift.{0} ℤ)) (finrank ℝ ℂ) z
    refine (congrArg (P.singularCohomologyπ (𝟙_ (ModuleCat.{0} ℂ)) ℂ (𝟙_ (ModuleCat.{0} ℂ))
      (finrank ℝ ℂ)) e1.symm).trans ?_
    refine (e2 _).symm.trans ?_
    refine congrArg (fun z ↦ ((HomologicalComplex.homologyFunctor (ModuleCat ℂ)
      (ComplexShape.up ℕ) (finrank ℝ ℂ)).mapIso
        (singularCochainULiftIso ℂ (TopCat.of X)).1).hom.hom
      (((singularCoefficientChange (Int.castRingHom ℂ) (TopCat.of X)).1.2 (finrank ℝ ℂ)).hom z)) ?_
    refine (congrArg _ e3.symm).trans ?_
    exact (e4 _).symm

end HodgeAtoms
