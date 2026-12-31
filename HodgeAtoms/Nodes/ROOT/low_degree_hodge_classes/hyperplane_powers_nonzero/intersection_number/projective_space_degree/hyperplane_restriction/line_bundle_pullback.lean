module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.HolomorphicUnitSheafCohomologyPullbackChild1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.analytic_chern_helpers
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.line_bundle_pullback.chart_data_of_commuting_hyperplane
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.line_bundle_pullback.coordinate_cover_frames
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.line_bundle_pullback.standard_projective_bundle_data
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.line_bundle_pullback.holomorphic_pullback_from_compatible_frames
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.invertible_pullback_holomorphic_line_bundle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.pointwise_evaluation_sheaf_morphism
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.line_bundle_class
public import HodgeAtoms.Nodes.«def».cech_to_sheaf_cohomology_comparison
public import Oka.AlgebraicGeometry.ProjectiveSpace.Hyperplane
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite Bundle HomologicalComplex
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- For every integer `n = m + 1 ≥ 1`, let `ℙ^{n-1}(ℂ)` and `ℙ^n(ℂ)` be complex projective spaces
with their analytic topologies and standard homogeneous coordinates `x_0, …, x_{n-1}` and
`x_0, …, x_n`, and let `j_n : ℙ^{n-1}(ℂ) → ℙ^n(ℂ)`, `[x_0 : … : x_{n-1}] ↦ [x_0 : … : x_{n-1} : 0]`,
be the holomorphic linear embedding. Let `L_d` be the holomorphic line bundle on `ℙ^d(ℂ)`
associated to the Serre twisting sheaf `O_{ℙ^d}(1)` (its analytification), let `O_d^*` be the sheaf
of nowhere-vanishing holomorphic functions on `ℙ^d(ℂ)`, and let `[L_d] ∈ H^1(ℙ^d(ℂ), O_d^*)` be its
class (under the Čech convention `(e_b / e_a)_{a, b}`, which is `lineBundleClass d P_d L_d`).
Let `j_n^* : H^1(ℙ^n(ℂ), O_n^*) → H^1(ℙ^{n-1}(ℂ), O_{n-1}^*)` be the pullback on first cohomology
along `j_n` (`holomorphicUnitSheafCohomologyPullback`), and let `j_n^* L_n` be the pullback
holomorphic line bundle along `j_n`. With `U_i^{(d)} = {x_i ≠ 0}` in `ℙ^d(ℂ)`:
- `[L_n]` is the image in `H^1(ℙ^n(ℂ), O_n^*)` of the Čech 1-cocycle `(x_b / x_a)_{a, b}` on
  `U_a^{(n)} ∩ U_b^{(n)}`;
- `j_n⁻¹(U_a^{(n)}) = U_a^{(n-1)}` for `a = 0, …, n - 1` and `j_n⁻¹(U_n^{(n)}) = ∅`;
- for `a, b ≤ n - 1`, `(x_b / x_a) ∘ j_n = x_b / x_a` on `U_a^{(n-1)} ∩ U_b^{(n-1)}`;
- `j_n^* [L_n] = [L_{n-1}]` in `H^1(ℙ^{n-1}(ℂ), O_{n-1}^*)` (and equivalently
  `j_n^* (lineBundleClass n P_n L_n) = lineBundleClass (n - 1) P_{n-1} L_{n-1}`);
- `j_n^* L_n` is isomorphic to `L_{n-1}` as holomorphic line bundles on `ℙ^{n-1}(ℂ)`. -/
@[blueprint "ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.line_bundle_pullback"]
theorem line_bundle_pullback (m : ℕ) :
    let 𝒜 (d : ℕ) : ℕ → Submodule (ULift ℤ) (MvPolynomial (Fin (d + 1)) (ULift ℤ)) :=
      fun k => MvPolynomial.homogeneousSubmodule (Fin (d + 1)) (ULift ℤ) k
    letI (d : ℕ) : GradedRing (𝒜 d) := MvPolynomial.gradedAlgebra
    let Y (d : ℕ) : Over (Spec ↧ℂ) :=
      Over.mk (ProjectiveSpace.toBase (Fin (d + 1)) (Spec (CommRingCat.of ℂ)))
    letI (d : ℕ) : SmoothOfRelativeDimension d (Y d).hom :=
      projective_space_smooth_relative_dimension d
    let P (d : ℕ) : Type := ComplexPoint (Y d)
    let X (d : ℕ) : TopCat.{0} := TopCat.of (P d)
    let a (d : ℕ) : X d ⟶ (Y d).left.toTopCat :=
      TopCat.ofHom ⟨Point.underlying, ComplexPoint.continuous_underlying_to_zariski (Y d)⟩
    letI (d : ℕ) : (Opens.map (a d)).IsContinuous
        (Opens.grothendieckTopology (Y d).left)
        (Opens.grothendieckTopology (P d)) :=
      Functor.isContinuous_of_coverPreserving
        (compatiblePreserving_opens_map (a d)) (coverPreserving_opens_map (a d))
    let O (d : ℕ) := TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (P d)
    let Ostar (d : ℕ) := (CategoryTheory.Sheaf.additiveUnitsFunctor _).obj (O d)
    let φ_comm (d : ℕ) := Classical.choose (exists_pointwiseEvaluationSheafMorphism (Y d) d)
    let φ (d : ℕ) : (Y d).left.ringCatSheaf ⟶
        ((Opens.map (a d)).sheafPushforwardContinuous RingCat
          (Opens.grothendieckTopology (Y d).left)
          (Opens.grothendieckTopology (P d))).obj
          ((sheafCompose _ (forget₂ CommRingCat RingCat)).obj (O d)) :=
      (sheafCompose _ (forget₂ CommRingCat RingCat)).map (φ_comm d)
    letI (d : ℕ) : (PresheafOfModules.pushforward (φ d).hom).IsRightAdjoint :=
      PresheafOfModules.instIsRightAdjointPushforward _
    letI (d : ℕ) : (SheafOfModules.pushforward (φ d)).IsRightAdjoint :=
      SheafOfModules.instIsRightAdjointPushforward (φ d)
    let projMap (d : ℕ) : (Y d).left ⟶ Proj (𝒜 d) :=
      Limits.pullback.snd (Limits.terminal.from (Spec (CommRingCat.of ℂ)))
        (Limits.terminal.from (Proj (𝒜 d)))
    let U_proj (d : ℕ) (i : Fin (d + 1)) : (Proj (𝒜 d)).Opens :=
      Proj.basicOpen (𝒜 d) (MvPolynomial.X i)
    let U_alg (d : ℕ) (i : Fin (d + 1)) : (Y d).left.Opens :=
      projMap d ⁻¹ᵁ U_proj d i
    let U (d : ℕ) (i : Fin (d + 1)) : TopologicalSpace.Opens (X d) :=
      (Opens.map (a d)).obj (U_alg d i)
    let O1_alg (d : ℕ) : (Y d).left.Modules :=
      (Scheme.Modules.pullback (projMap d)).obj (Proj.twistingSheaf (𝒜 d) 1)
    let j_scheme : (Y m).left ⟶ (Y (m + 1)).left :=
      Limits.pullback.map
        (Limits.terminal.from (Spec (CommRingCat.of ℂ)))
        (Limits.terminal.from (Proj (𝒜 m)))
        (Limits.terminal.from (Spec (CommRingCat.of ℂ)))
        (Limits.terminal.from (Proj (𝒜 (m + 1))))
        (𝟙 _)
        (AlgebraicGeometry.ProjectiveSpace.hyperplane m (ULift ℤ))
        (𝟙 _)
        (by simp)
        (Limits.terminal.hom_ext _ _)
    let j_alg : Y m ⟶ Y (m + 1) :=
      Over.homMk j_scheme (Limits.pullback.lift_fst _ _ _)
    ∃ (hj_hol : ContMDiff 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, Fin (m + 1) → ℂ) ω (Point.map j_alg))
      (hU_cov : TopologicalSpace.IsOpenCover (U (m + 1)))
      (hproj : ∀ d, «def.projective_variety» (Y d).left (Y d).hom)
      (hInv : ∀ d, TauCeti.SheafOfModules.IsInvertible (R := (Y d).left.ringCatSheaf) (O1_alg d))
      (ha : ∀ d (z : P d), a d z = Point.underlying (Point.map (𝟙 (Y d)) z))
      (hφ : ∀ d (V : (Y d).left.Opens) (sec : Γ((Y d).left, V)) (z : P d) (hz : a d z ∈ V),
        TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) _ (op ((Opens.map (a d)).obj V))
          ((φ d).hom.app (op V) sec) ⟨z, hz⟩ = Point.evaluate V sec (Point.map (𝟙 (Y d)) z)),
      let j_hol : C^ω⟮𝓘(ℂ, Fin m → ℂ), P m; 𝓘(ℂ, Fin (m + 1) → ℂ), P (m + 1)⟯ :=
        ⟨Point.map j_alg, hj_hol⟩
      let N (d : ℕ) : TauCeti.AlgebraicGeometry.InvertibleSheaf (Y d).left := ⟨O1_alg d, hInv d⟩
      let hPull (d : ℕ) :=
        invertiblePullbackHolomorphicLineBundle (Y d) d (hproj d) (N d) (a d) (ha d) (φ d) (hφ d)
      letI (d : ℕ) : ContMDiffVectorBundle ω ℂ (generalAnalyticLineBundle (Y d) (N d)).Fiber
          𝓘(ℂ, Fin d → ℂ) := Classical.choose (Classical.choose_spec (hPull d).2)
      let L (d : ℕ) : P d → Type := (generalAnalyticLineBundle (Y d) (N d)).Fiber
      let class_L (d : ℕ) : CategoryTheory.Sheaf.H.{0, 0, 0, 0} (Ostar d) 1 :=
        lineBundleClass d (P d) (L d)
      let jTop : X m ⟶ X (m + 1) := TopCat.ofHom ⟨Point.map j_alg, Point.continuous_map j_alg⟩
      -- (1) [L_{m+1}] is the image of the Čech 1-cocycle (x_b / x_a) on U_a^{(m+1)} ∩ U_b^{(m+1)}
      (∃ (ratio_n : ∀ i k : Fin (m + 2), ((O (m + 1)).obj.obj (op (U (m + 1) i ⊓ U (m + 1) k)))ˣ)
         (ratio_prev : ∀ i k : Fin (m + 1), ((O m).obj.obj (op (U m i ⊓ U m k)))ˣ),
        (∀ (i k : Fin (m + 2)) (z : (U (m + 1) i ⊓ U (m + 1) k : TopologicalSpace.Opens (P (m + 1)))),
          TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin (m + 1) → ℂ) _
            (op ((U (m + 1) i ⊓ U (m + 1) k : TopologicalSpace.Opens (P (m + 1)))))
            (ratio_n i k).val z =
            Point.evaluate (U_alg (m + 1) i)
              ((projMap (m + 1)).app (U_proj (m + 1) i)
                (Proj.awayToSection (𝒜 (m + 1)) (MvPolynomial.X i)
                  (ComplexProjectiveSpace.chartCoordinate i k))) z.1) ∧
        (∀ (i k : Fin (m + 1)) (z : (U m i ⊓ U m k : TopologicalSpace.Opens (P m))),
          TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin m → ℂ) _
            (op ((U m i ⊓ U m k : TopologicalSpace.Opens (P m))))
            (ratio_prev i k).val z =
            Point.evaluate (U_alg m i)
              ((projMap m).app (U_proj m i)
                (Proj.awayToSection (𝒜 m) (MvPolynomial.X i)
                  (ComplexProjectiveSpace.chartCoordinate i k))) z.1) ∧
        (let C_n := (CategoryTheory.cechComplexFunctor
            (C := TopologicalSpace.Opens (X (m + 1))) (A := AddCommGrpCat.{0}) (U (m + 1))).obj
          ((CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology (X (m + 1)))
            AddCommGrpCat.{0}).obj (Ostar (m + 1)))
          ∃ z : C_n.cycles 1,
            (∀ p : Fin 2 → Fin (m + 2),
              AddCommGrpCat.Hom.hom (C_n.iCycles 1 ≫ Limits.Pi.π _ p) z =
              (Ostar (m + 1)).obj.map (homOfLE (le_inf
                (CategoryTheory.leOfHom (Limits.Pi.π (U (m + 1) ∘ p) (0 : Fin 2)))
                (CategoryTheory.leOfHom (Limits.Pi.π (U (m + 1) ∘ p) (1 : Fin 2))))).op
                (Additive.ofMul (ratio_n (p (0 : Fin 2)) (p (1 : Fin 2))))) ∧
            cechToSheafCohomologyComparison (X (m + 1)) (Fin (m + 2)) (U (m + 1)) hU_cov
              (Ostar (m + 1)) 1 ((C_n.homologyπ 1).hom z) = class_L (m + 1)) ∧
        -- (2) Preimage cover identities
        (∀ i : Fin (m + 1), (Opens.map jTop).obj (U (m + 1) i.castSucc) = U m i) ∧
        ((Opens.map jTop).obj (U (m + 1) (Fin.last (m + 1))) = ⊥) ∧
        -- (3) Pulled cocycle components agree with x_b / x_a on U_a^{(m)} ∩ U_b^{(m)}
        (∀ (i k : Fin (m + 1)) (z : (U m i ⊓ U m k : TopologicalSpace.Opens (P m)))
          (hz : Point.map j_alg z.1 ∈ (U (m + 1) i.castSucc ⊓ U (m + 1) k.castSucc :
            TopologicalSpace.Opens (P (m + 1)))),
          TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin (m + 1) → ℂ) _
            (op ((U (m + 1) i.castSucc ⊓ U (m + 1) k.castSucc :
              TopologicalSpace.Opens (P (m + 1)))))
            (ratio_n i.castSucc k.castSucc).val ⟨Point.map j_alg z.1, hz⟩ =
          TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin m → ℂ) _
            (op ((U m i ⊓ U m k : TopologicalSpace.Opens (P m))))
            (ratio_prev i k).val z)) ∧
      -- (4) Pullback on H^1(O^*) sends [L_{m+1}] to [L_m]
      holomorphicUnitSheafCohomologyPullback j_hol (class_L (m + 1)) = class_L m ∧
      holomorphicUnitSheafCohomologyPullback j_hol (lineBundleClass (m + 1) (P (m + 1)) (L (m + 1))) =
        lineBundleClass m (P m) (L m) ∧
      -- (5) Pullback holomorphic line bundle j_n^* L_n is isomorphic to L_{n-1}
      (∃ ψ : ∀ x : P m, Bundle.Pullback (j_hol : P m → P (m + 1)) (L (m + 1)) x ≃L[ℂ] L m x,
        ContMDiff (𝓘(ℂ, Fin m → ℂ).prod 𝓘(ℂ, ℂ)) (𝓘(ℂ, Fin m → ℂ).prod 𝓘(ℂ, ℂ)) ω
          (fun p : TotalSpace ℂ (Bundle.Pullback (j_hol : P m → P (m + 1)) (L (m + 1))) =>
            TotalSpace.mk' ℂ p.1 (ψ p.1 p.2)) ∧
        ContMDiff (𝓘(ℂ, Fin m → ℂ).prod 𝓘(ℂ, ℂ)) (𝓘(ℂ, Fin m → ℂ).prod 𝓘(ℂ, ℂ)) ω
          (fun p : TotalSpace ℂ (L m) =>
            TotalSpace.mk' ℂ p.1 ((ψ p.1).symm p.2))) := by
  intro 𝒜 Y P X a O Ostar φ_comm φ projMap U_proj U_alg U O1_alg j_scheme j_alg
  classical
  let (d : ℕ) : GradedRing (𝒜 d) := MvPolynomial.gradedAlgebra
  let (d : ℕ) : SmoothOfRelativeDimension d (Y d).hom := projective_space_smooth_relative_dimension d
  have hj_hol : ContMDiff 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, Fin (m + 1) → ℂ) ω (Point.map j_alg) :=
    complexPoint_map_contMDiff (Y m) (Y (m + 1)) j_alg m (m + 1)
  have hCover (d : ℕ) : TopologicalSpace.IsOpenCover (U d) := by
    have hProjCover : TopologicalSpace.IsOpenCover (U_proj d) :=
      ProjectiveSpace.iSup_U d (ULift ℤ)
    apply IsOpenCover.mk
    apply SetLike.ext
    intro z
    refine ⟨fun _ => trivial, fun _ => Opens.mem_iSup.mpr ?_⟩
    exact hProjCover.exists_mem (projMap d (a d z))
  have hU_cov := hCover (m + 1)
  let hdata (d : ℕ) := standard_projective_bundle_data d
  let hproj (d : ℕ) := (hdata d).1
  let hInv (d : ℕ) := (hdata d).2.1
  let ha (d : ℕ) := (hdata d).2.2.1
  let hφ (d : ℕ) := (hdata d).2.2.2
  refine ⟨hj_hol, hU_cov, hproj, hInv, ha, hφ, ?_⟩
  intro j_hol N hPull L class_L jTop
  let (d : ℕ) : ContMDiffVectorBundle ω ℂ (generalAnalyticLineBundle (Y d) (N d)).Fiber
      𝓘(ℂ, Fin d → ℂ) := Classical.choose (Classical.choose_spec (hPull d).2)
  obtain ⟨s_n, ratio_n, ev_n, tr_n, hCech⟩ := coordinate_cover_frames (m + 1)
  obtain ⟨s_m, ratio_m, ev_m, tr_m, _⟩ := coordinate_cover_frames m
  have hcomp : j_scheme ≫ projMap (m + 1) =
      projMap m ≫ ProjectiveSpace.hyperplane m (ULift ℤ) := by
    simp only [j_scheme, projMap, Limits.pullback.map, Category.comp_id]
    exact Limits.pullback.lift_snd
      (f := Limits.terminal.from (Spec (CommRingCat.of ℂ)))
      (g := Limits.terminal.from (Proj (𝒜 (m + 1))))
      (Limits.pullback.fst (Limits.terminal.from (Spec (CommRingCat.of ℂ)))
        (Limits.terminal.from (Proj (𝒜 m))))
      (projMap m ≫ ProjectiveSpace.hyperplane m (ULift ℤ))
      (Limits.terminal.hom_ext _ _)
  obtain ⟨hAlg, hLastAlg, hRegular⟩ := chart_data_of_commuting_hyperplane
    (R := ULift ℤ) (m := m) (projMap m) (projMap (m + 1)) j_scheme hcomp
  have hPreimage (i : Fin (m + 1)) :
      (Opens.map jTop).obj (U (m + 1) i.castSucc) = U m i := by
    apply SetLike.ext
    intro x
    change a m x ∈ (j_scheme ⁻¹ᵁ U_alg (m + 1) i.castSucc) ↔ a m x ∈ U_alg m i
    exact Iff.of_eq (congrArg (fun V : (Y m).left.Opens => a m x ∈ V) (hAlg i))
  have hLast : (Opens.map jTop).obj (U (m + 1) (Fin.last (m + 1))) = ⊥ := by
    apply SetLike.ext
    intro x
    change a m x ∈ (j_scheme ⁻¹ᵁ U_alg (m + 1) (Fin.last (m + 1))) ↔ False
    exact Iff.of_eq (congrArg (fun V : (Y m).left.Opens => a m x ∈ V) hLastAlg)
  have hRatio (i k : Fin (m + 1)) (x : (U m i ⊓ U m k : Opens (P m)))
      (hx : Point.map j_alg x.1 ∈ (U (m + 1) i.castSucc ⊓ U (m + 1) k.castSucc : Opens (P (m + 1)))) :
      TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin (m + 1) → ℂ) _
        (op (U (m + 1) i.castSucc ⊓ U (m + 1) k.castSucc))
        (ratio_n i.castSucc k.castSucc).val ⟨Point.map j_alg x.1, hx⟩ =
      TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin m → ℂ) _
        (op (U m i ⊓ U m k)) (ratio_m i k).val x := by
    rw [ev_n, ev_m, Point.evaluate_map j_alg]
    refine (Point.evaluate_res (hAlg i).ge _ x.1 x.2.1).trans ?_
    exact congrArg (fun sec => Point.evaluate (U_alg m i) sec x.1) (hRegular i k)
  have hSub (i : Fin (m + 1)) (x : U m i) :
      j_hol x.1 ∈ U (m + 1) i.castSucc := by
    change x.1 ∈ (Opens.map jTop).obj (U (m + 1) i.castSucc)
    rw [hPreimage i]
    exact x.2
  let c (i k : Fin (m + 1)) (x : (U m i ⊓ U m k : Opens (P m))) : ℂ :=
    TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin m → ℂ) _
      (op (U m i ⊓ U m k)) (ratio_m i k).val x
  have : SecondCountableTopology (P m) :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin m → ℂ) (P m)
  constructor
  · exact ⟨ratio_n, ratio_m, ev_n, ev_m, hCech, hPreimage, hLast, hRatio⟩
  · -- the first two conjuncts are now the same equation, the positive-sign part of the lemma
    have dup {p q r : Prop} (h : p ∧ q ∧ r) : q ∧ q ∧ r := ⟨h.2.1, h.2⟩
    refine dup (holomorphic_pullback_from_compatible_frames j_hol (L (m + 1)) (L m) (U m)
      (fun i => U (m + 1) i.castSucc) (hCover m) hSub (fun i => s_n i.castSucc) s_m c ?_)
    intro i k x
    have hx : Point.map j_alg x.1 ∈ (U (m + 1) i.castSucc ⊓ U (m + 1) k.castSucc : Opens (P (m + 1))) :=
      ⟨hSub i ⟨x.1, x.2.1⟩, hSub k ⟨x.1, x.2.2⟩⟩
    refine ⟨?_, tr_m i k x⟩
    exact (tr_n i.castSucc k.castSucc ⟨Point.map j_alg x.1, hx⟩).trans
      (congrArg (fun a : ℂ => a • (s_n i.castSucc).1 ⟨j_hol x.1, hx.1⟩) (hRatio i k x hx))

end HodgeAtoms
