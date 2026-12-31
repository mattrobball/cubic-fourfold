module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_core_is_holomorphic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.first_chern_class_additive.child2.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.first_chern_class_additive.child2.child2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.analytic_pullback_chern_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.analytic_chern_helpers
import TauCeti.AlgebraicTopology.Cohomology.Additivity.Basic
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.integral_coefficient_map
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.integral_first_chern_class
import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf.smooth_finite_type_clopen_constant_relative_dimension
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.CategoryTheory.Groupoid.VertexGroup
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.NumberTheory.NumberField.Basic
public import TauCeti.Algebra.Category.ModuleCat.Algebra
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Basic
public import TauCeti.AlgebraicTopology.Singular.Reduced
public import TauCeti.AlgebraicTopology.TopologicalSimplex

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

-- `ModuleCat ℤ` with its `ℤ`-linear structure as a category of modules, as in
-- `integralCoefficientMap`.
attribute [local instance 2000] ModuleCat.Algebra.instLinear
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- The rationalized exponential-sequence classes on the members of every finite disjoint
clopen constant-relative-dimension decomposition of `Y` glue to a unique class on `Y(ℂ)`.
On each piece, the local class is obtained from the analytic line bundle attached to the restricted
invertible sheaf, its fixed-dimension holomorphic structure, and the existing integral exponential-
sequence first Chern class, followed by the integral-to-rational coefficient map. The restriction
maps are induced by the canonical open immersions.
This is the gluing property that defines the mixed-dimension global class. Existence and uniqueness
use `TauCeti.isLimitFanSingularCohomology` after identifying `Y(ℂ)` with the disjoint union of the
complex points of the clopen pieces. -/
@[blueprint "ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.first_chern_class_additive.child2"]
theorem rationalAlgebraicLineBundleFirstChernClass_gluing_existsUnique
    (Y : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.Smooth Y.hom]
    [AlgebraicGeometry.LocallyOfFiniteType Y.hom]
    [AlgebraicGeometry.QuasiCompact Y.hom]
    (hSeparated : Scheme.IsSeparated Y.left)
    (N : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left) :
    ∃! c : ((forget₂ (ModuleCat ℚ) AddCommGrpCat).obj
        ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ ℚ) ℚ
          (ModuleCat.of ℚ ℚ) 2).obj (Opposite.op (TopCat.of (ComplexPoint Y))))),
      ∀ (n : ℕ) (U : Fin n → Y.left.Opens) (d : Fin n → ℕ)
        (hclopen : ∀ i, IsClopen (U i).carrier)
        (hpair : Pairwise (fun i j => Disjoint (U i).carrier (U j).carrier)
        )
        (hcover : (⋃ i, (U i).carrier) = Set.univ)
        (hrel : ∀ i, AlgebraicGeometry.SmoothOfRelativeDimension (d i)
          ((U i).ι ≫ Y.hom)),
        ∀ i,
          ((forget₂ (ModuleCat ℚ) AddCommGrpCat).map
            (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
              (M := ModuleCat.of ℚ ℚ)
              (TopCat.ofHom (Point.continuousMap (ComplexPoint.openInclusion Y (U i)))) 2)).hom c =
          (integralCoefficientMap
              (TopCat.of (ComplexPoint (ComplexPoint.openScheme Y (U i)))) 2).hom
            ((cochainModelComparison ℤ
              (TopCat.of (ComplexPoint (ComplexPoint.openScheme Y (U i)))) 2).hom
            (show AlgebraicTopology.Singular.Cohomology ℤ
                (TopCat.of (ComplexPoint (ComplexPoint.openScheme Y (U i)))) 2 from by
              letI : AlgebraicGeometry.SmoothOfRelativeDimension (d i)
                  (ComplexPoint.openScheme Y (U i)).hom := by
                change AlgebraicGeometry.SmoothOfRelativeDimension (d i)
                  ((U i).ι ≫ Y.hom)
                exact hrel i
              letI : AlgebraicGeometry.LocallyOfFiniteType
                  (ComplexPoint.openScheme Y (U i)).hom := by
                change AlgebraicGeometry.LocallyOfFiniteType ((U i).ι ≫ Y.hom)
                infer_instance
              letI : AlgebraicGeometry.QuasiCompact
                  (ComplexPoint.openScheme Y (U i)).hom :=
                openScheme_quasiCompact_of_clopen Y (U i) (hclopen i)
              let Nᵢ := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
                (ComplexPoint.openInclusion Y (U i)).left).obj N
              let Z := generalAnalyticLineBundle
                (ComplexPoint.openScheme Y (U i)) Nᵢ
              letI : Z.IsContMDiff 𝓘(ℂ, Fin (d i) → ℂ) ω :=
                (algebraicLineBundleCore_isHolomorphic
                  (ComplexPoint.openScheme Y (U i)) Nᵢ).1 (d i)
              let hTopology := complexPoint_openScheme_t2_of_separated
                Y hSeparated (U i) (hclopen i)
              letI : T2Space
                  (ComplexPoint (ComplexPoint.openScheme Y (U i))) := hTopology
              letI : SecondCountableTopology
                  (ComplexPoint (ComplexPoint.openScheme Y (U i))) :=
                generalAnalyticLineBundle_finite_type_second_countable
                  (ComplexPoint.openScheme Y (U i))
              exact integralFirstChernClass (d i)
                (ComplexPoint (ComplexPoint.openScheme Y (U i))) Z.Fiber)) := by
  obtain ⟨n₀, U₀, d₀, hclopen₀, hpair₀, hcover₀, hrel₀⟩ :=
    generalAnalyticLineBundle_smoothFiniteTypeClopenConstantRelativeDimension Y.left Y.hom
  -- Integral global class via analytic pullback with the identity map.
  haveI : AlgebraicGeometry.IsSeparated Y.hom := by
    haveI : AlgebraicGeometry.Scheme.IsSeparated Y.left := hSeparated
    infer_instance
  obtain ⟨_, _, _, _, hGlob⟩ := analytic_pullback_chern_class Y Y (𝟙 Y) N
  obtain ⟨cX, cY, _, hV, _, _, _, _⟩ := hGlob
  -- Rational global class.
  let c : ((forget₂ (ModuleCat ℚ) AddCommGrpCat).obj
        ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ ℚ) ℚ
          (ModuleCat.of ℚ ℚ) 2).obj (Opposite.op (TopCat.of (ComplexPoint Y))))) :=
    (integralCoefficientMap (TopCat.of (ComplexPoint Y)) 2).hom
      ((cochainModelComparison ℤ (TopCat.of (ComplexPoint Y)) 2).hom cY)
  have hAll : ∀ (n : ℕ) (U : Fin n → Y.left.Opens) (d : Fin n → ℕ)
      (hclopen : ∀ i, IsClopen (U i).carrier)
      (hpair : Pairwise (fun i j => Disjoint (U i).carrier (U j).carrier))
      (hcover : (⋃ i, (U i).carrier) = Set.univ)
      (hrel : ∀ i, AlgebraicGeometry.SmoothOfRelativeDimension (d i) ((U i).ι ≫ Y.hom)),
      ∀ i,
        ((forget₂ (ModuleCat ℚ) AddCommGrpCat).map
          (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
            (M := ModuleCat.of ℚ ℚ)
            (TopCat.ofHom (Point.continuousMap (ComplexPoint.openInclusion Y (U i)))) 2)).hom c =
        (integralCoefficientMap
            (TopCat.of (ComplexPoint (ComplexPoint.openScheme Y (U i)))) 2).hom
          ((cochainModelComparison ℤ
            (TopCat.of (ComplexPoint (ComplexPoint.openScheme Y (U i)))) 2).hom
          (show AlgebraicTopology.Singular.Cohomology ℤ
              (TopCat.of (ComplexPoint (ComplexPoint.openScheme Y (U i)))) 2 from by
            letI : AlgebraicGeometry.SmoothOfRelativeDimension (d i)
                (ComplexPoint.openScheme Y (U i)).hom := by
              change AlgebraicGeometry.SmoothOfRelativeDimension (d i)
                ((U i).ι ≫ Y.hom)
              exact hrel i
            letI : AlgebraicGeometry.LocallyOfFiniteType
                (ComplexPoint.openScheme Y (U i)).hom := by
              change AlgebraicGeometry.LocallyOfFiniteType ((U i).ι ≫ Y.hom)
              infer_instance
            letI : AlgebraicGeometry.QuasiCompact
                (ComplexPoint.openScheme Y (U i)).hom :=
              openScheme_quasiCompact_of_clopen Y (U i) (hclopen i)
            let Nᵢ := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
              (ComplexPoint.openInclusion Y (U i)).left).obj N
            let Z := generalAnalyticLineBundle
              (ComplexPoint.openScheme Y (U i)) Nᵢ
            letI : Z.IsContMDiff 𝓘(ℂ, Fin (d i) → ℂ) ω :=
              (algebraicLineBundleCore_isHolomorphic
                (ComplexPoint.openScheme Y (U i)) Nᵢ).1 (d i)
            let hTopology := complexPoint_openScheme_t2_of_separated
              Y hSeparated (U i) (hclopen i)
            letI : T2Space
                (ComplexPoint (ComplexPoint.openScheme Y (U i))) := hTopology
            letI : SecondCountableTopology
                (ComplexPoint (ComplexPoint.openScheme Y (U i))) :=
              generalAnalyticLineBundle_finite_type_second_countable
                (ComplexPoint.openScheme Y (U i))
            exact integralFirstChernClass (d i)
              (ComplexPoint (ComplexPoint.openScheme Y (U i))) Z.Fiber)) := by
    intro n U d hclopen _ _ hrel i
    haveI : AlgebraicGeometry.SmoothOfRelativeDimension (d i) ((U i).ι ≫ Y.hom) := hrel i
    have hInt := hV (U i) (hclopen i) (d i)
    rw [← integralCoefficientMap_cochainModelComparison_natural 2
      (TopCat.ofHom (Point.continuousMap (ComplexPoint.openInclusion Y (U i)))) cY, hInt]
  refine ⟨c, hAll, ?_⟩
  intro y hy
  -- Rational injectivity of restriction over the fixed cover, adapted from the
  -- integral clopen-partition bijectivity proof with ℚ coefficients in
  -- `singularCohomology_clopen_partition_bijective` (same file as
  -- `analytic_pullback_chern_class`).
  let S : Fin n₀ → TopCat.{0} := fun i =>
    TopCat.of (ComplexPoint (ComplexPoint.openScheme Y (U₀ i)))
  let inc : ∀ i : Fin n₀, S i ⟶ TopCat.of (ComplexPoint Y) := fun i =>
    TopCat.ofHom (Point.continuousMap (ComplexPoint.openInclusion Y (U₀ i)))
  have hcoverPt : ∀ z : ComplexPoint Y, ∃ i : Fin n₀, z ∈ Point.overOpen (U₀ i) := by
    intro z
    have hz : z.underlying ∈ (⋃ i, (U₀ i).carrier) := hcover₀.symm ▸ Set.mem_univ _
    rcases Set.mem_iUnion.mp hz with ⟨i, hi⟩
    exact ⟨i, hi⟩
  let φ : (Σ i : Fin n₀, S i) → ComplexPoint Y := fun p =>
    Point.map (ComplexPoint.openInclusion Y (U₀ p.1)) p.2
  have hφ_cont : Continuous φ :=
    continuous_sigma fun i => Point.continuous_map (ComplexPoint.openInclusion Y (U₀ i))
  have hφ_inj : Function.Injective φ := by
    intro ⟨i, x⟩ ⟨j, y⟩ hxy
    have hxi : (φ ⟨i, x⟩).underlying ∈ (U₀ i).carrier := by
      change (Point.map (ComplexPoint.openInclusion Y (U₀ i)) x).underlying ∈ U₀ i
      rw [Point.underlying_map]
      exact x.underlying.property
    have hyj : (φ ⟨j, y⟩).underlying ∈ (U₀ j).carrier := by
      change (Point.map (ComplexPoint.openInclusion Y (U₀ j)) y).underlying ∈ U₀ j
      rw [Point.underlying_map]
      exact y.underlying.property
    have hij : i = j := by
      by_contra hne
      exact Set.disjoint_left.mp (hpair₀ hne) hxi (hxy ▸ hyj)
    subst hij
    have hx : x = y := (ComplexPoint.isOpenEmbedding_map_open Y (U₀ i)).injective hxy
    subst hx
    rfl
  have hφ_surj : Function.Surjective φ := by
    intro z
    obtain ⟨i, hi⟩ := hcoverPt z
    refine ⟨⟨i, ComplexPoint.asOpenPoint Y (U₀ i) z hi⟩, ?_⟩
    exact (ComplexPoint.openEquiv Y (U₀ i)).apply_symm_apply ⟨z, hi⟩ |> congrArg Subtype.val
  have hφ_open : IsOpenMap φ := by
    intro W hW
    rw [isOpen_sigma_iff] at hW
    have hEq : φ '' W = ⋃ i : Fin n₀,
        (Point.map (ComplexPoint.openInclusion Y (U₀ i))) ''
          ((fun x : S i => (⟨i, x⟩ : Σ j : Fin n₀, S j)) ⁻¹' W) := by
      ext z
      simp only [Set.mem_image, Set.mem_iUnion, Set.mem_preimage, Sigma.exists]
      rfl
    rw [hEq]
    exact isOpen_iUnion fun i => (ComplexPoint.isOpenEmbedding_map_open Y (U₀ i)).isOpenMap _ (hW i)
  let eEquiv : (Σ i : Fin n₀, S i) ≃ ComplexPoint Y := Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩
  let eHomeo : (Σ i : Fin n₀, S i) ≃ₜ ComplexPoint Y :=
    { toEquiv := eEquiv
      continuous_toFun := hφ_cont
      continuous_invFun := continuous_def.mpr fun W hW => by
        have hpre : eEquiv.symm ⁻¹' W = φ '' W := by
          ext z
          simp only [Set.mem_preimage, Set.mem_image]
          constructor
          · intro hz
            exact ⟨eEquiv.symm z, hz, eEquiv.apply_symm_apply z⟩
          · rintro ⟨p, hp, rfl⟩
            change eEquiv.symm (eEquiv p) ∈ W
            rwa [eEquiv.symm_apply_apply]
        change IsOpen (eEquiv.symm ⁻¹' W)
        rw [hpre]
        exact hφ_open W hW }
  let eTop : TopCat.of (Σ i : Fin n₀, S i) ≅ TopCat.of (ComplexPoint Y) :=
    TopCat.isoOfHomeo eHomeo
  have heComp : ∀ i : Fin n₀, TopCat.sigmaι S i ≫ eTop.hom = inc i := by
    intro i
    ext x
    rfl
  let isLimSigma := TauCeti.isLimitFanSingularCohomology S (ModuleCat.{0} ℚ)
    (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2
  let eCoh : (TopCat.of (ComplexPoint Y)).singularCohomology
        (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2 ≅
      (TopCat.of (Σ i : Fin n₀, S i)).singularCohomology
        (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2 :=
    (TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2).mapIso eTop.op
  have heProj : ∀ i : Fin n₀,
      eCoh.hom ≫ TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
          (M := ModuleCat.of ℚ ℚ) (TopCat.sigmaι S i) 2 =
        TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
          (M := ModuleCat.of ℚ ℚ) (inc i) 2 := by
    intro i
    change ((TauCeti.singularCohomologyFunctor _ _ _ 2).map eTop.hom.op ≫
      (TauCeti.singularCohomologyFunctor _ _ _ 2).map (TopCat.sigmaι S i).op) = _
    rw [← Functor.map_comp, ← op_comp, heComp i]
    rfl
  let F : Limits.Fan fun i : Fin n₀ =>
      (S i).singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2 :=
    Limits.Fan.mk
      ((TopCat.of (ComplexPoint Y)).singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2)
      (fun i => TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
        (M := ModuleCat.of ℚ ℚ) (inc i) 2)
  let coneIso :
      (Limits.Fan.mk
          ((TopCat.of (Σ i : Fin n₀, S i)).singularCohomology
            (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2)
          (fun i => TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
            (M := ModuleCat.of ℚ ℚ) (TopCat.sigmaι S i) 2) :
        Limits.Fan fun i : Fin n₀ =>
          (S i).singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2) ≅ F :=
    { hom :=
        { hom := eCoh.inv
          w := fun ⟨j⟩ => by
            change eCoh.inv ≫ TopCat.singularCohomologyMap (inc j) 2 =
              TopCat.singularCohomologyMap (TopCat.sigmaι S j) 2
            rw [Iso.inv_comp_eq]
            exact (heProj j).symm }
      inv :=
        { hom := eCoh.hom
          w := fun ⟨j⟩ => heProj j }
      hom_inv_id := Limits.ConeMorphism.ext _ _ eCoh.inv_hom_id
      inv_hom_id := Limits.ConeMorphism.ext _ _ eCoh.hom_inv_id }
  let isLimQ : Limits.IsLimit F := Limits.IsLimit.ofIsoLimit isLimSigma coneIso
  have hInj : ∀ x y : (TopCat.of (ComplexPoint Y)).singularCohomology
        (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2,
      (∀ i : Fin n₀,
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
          (M := ModuleCat.of ℚ ℚ) (inc i) 2).hom x =
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
          (M := ModuleCat.of ℚ ℚ) (inc i) 2).hom y) → x = y := by
    intro x y hxy
    have hm : (ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ F.pt x) :
        ModuleCat.of ℚ ℚ ⟶ F.pt) =
        (ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ F.pt y) :
        ModuleCat.of ℚ ℚ ⟶ F.pt) := by
      apply isLimQ.hom_ext
      intro ⟨i⟩
      have hxyi : (F.π.app ⟨i⟩).hom x = (F.π.app ⟨i⟩).hom y := by
        rw [show F.π.app ⟨i⟩ =
          TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
            (M := ModuleCat.of ℚ ℚ) (inc i) 2 from rfl]
        exact hxy i
      apply ModuleCat.hom_ext
      apply LinearMap.ext_ring
      have hx : ((ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ F.pt x) :
          ModuleCat.of ℚ ℚ ⟶ F.pt).hom (1 : ℚ)) = x := by
        show (LinearMap.toSpanSingleton ℚ F.pt x) 1 = x
        exact LinearMap.toSpanSingleton_apply_one ℚ _ x
      have hy : ((ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ F.pt y) :
          ModuleCat.of ℚ ℚ ⟶ F.pt).hom (1 : ℚ)) = y := by
        show (LinearMap.toSpanSingleton ℚ F.pt y) 1 = y
        exact LinearMap.toSpanSingleton_apply_one ℚ _ y
      calc (((ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ F.pt x) :
            ModuleCat.of ℚ ℚ ⟶ F.pt) ≫ F.π.app ⟨i⟩).hom (1 : ℚ))
          = (F.π.app ⟨i⟩).hom x := by
            calc (((ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ F.pt x) :
                  ModuleCat.of ℚ ℚ ⟶ F.pt) ≫ F.π.app ⟨i⟩).hom (1 : ℚ))
                = (F.π.app ⟨i⟩).hom ((ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ F.pt x) :
                  ModuleCat.of ℚ ℚ ⟶ F.pt).hom (1 : ℚ)) := rfl
              _ = (F.π.app ⟨i⟩).hom x := by rw [hx]
        _ = (F.π.app ⟨i⟩).hom y := hxyi
        _ = (((ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ F.pt y) :
            ModuleCat.of ℚ ℚ ⟶ F.pt) ≫ F.π.app ⟨i⟩).hom (1 : ℚ)) := by
            calc (F.π.app ⟨i⟩).hom y = (F.π.app ⟨i⟩).hom ((ModuleCat.ofHom
                (LinearMap.toSpanSingleton ℚ F.pt y) : ModuleCat.of ℚ ℚ ⟶ F.pt).hom (1 : ℚ)) := by rw [hy]
              _ = (((ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ F.pt y) :
                  ModuleCat.of ℚ ℚ ⟶ F.pt) ≫ F.π.app ⟨i⟩).hom (1 : ℚ)) := rfl
    have h1 : ((ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ F.pt x) :
        ModuleCat.of ℚ ℚ ⟶ F.pt).hom (1 : ℚ)) =
        ((ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ F.pt y) :
        ModuleCat.of ℚ ℚ ⟶ F.pt).hom (1 : ℚ)) :=
      congrArg (fun f => f.hom (1 : ℚ)) hm
    have hxout : ((ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ F.pt x) :
        ModuleCat.of ℚ ℚ ⟶ F.pt).hom (1 : ℚ)) = x := by
      show (LinearMap.toSpanSingleton ℚ F.pt x) 1 = x
      exact LinearMap.toSpanSingleton_apply_one ℚ _ x
    have hyout : ((ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ F.pt y) :
        ModuleCat.of ℚ ℚ ⟶ F.pt).hom (1 : ℚ)) = y := by
      show (LinearMap.toSpanSingleton ℚ F.pt y) 1 = y
      exact LinearMap.toSpanSingleton_apply_one ℚ _ y
    rw [hxout, hyout] at h1
    exact h1
  apply hInj y c
  intro i
  have h1y := hy n₀ U₀ d₀ hclopen₀ hpair₀ hcover₀ hrel₀ i
  have h1c := hAll n₀ U₀ d₀ hclopen₀ hpair₀ hcover₀ hrel₀ i
  exact h1y.trans h1c.symm

end HodgeAtoms
