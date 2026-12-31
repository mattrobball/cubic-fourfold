module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.euler_twist
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.euler_twist.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.trivial_line_twist.index_congr.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.trivial_line_twist.index_stabilize
public import HodgeAtoms.Nodes.«def».topological_vector_bundle_on_points
public import HodgeAtoms.Nodes.«def».topological_vector_bundle_on_points.api
public import HodgeAtoms.Nodes.«def».algebraic_bundle_singular_chern_character
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.twist_data_public.energy_congruence.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.bundle_chern_character_api.api
public import HodgeAtoms.Nodes.«def».qrr_twisted_correlator
public import HodgeAtoms.Nodes.«def».qrr_twisted_correlator.congr.api
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.congr.api
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.qrr_twisting_operation
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.qrr_twisting_operation.api
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.zariski_etale_module_finite_locally_free
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_universal_curve_nonempty
public import SymplecticGeometry.Topology.VectorBundle.Core.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.normalChartEtaleModule
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_vector_bundle_first_chern_class_eq_determinant
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_chern_euler_degree.chern_class_of_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.determinant_line_bundle.frame_transition_public.determinantLineBundleFrameMatrixExistenceUnique

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj TensorProduct
open HodgeAtoms.QRR
open HodgeAtoms.Stack
open HodgeAtoms.SchemeEtaleZariski
open TopologicalSpace.Opens

namespace HodgeAtoms

/-- The atlas of frames for `D₀` transported along a sheaf isomorphism `e : E₀.obj ≅ D₀.obj`:
same charts and same chart choices, with each frame composed with `e`. -/
private noncomputable abbrev transportAtlas {K : Type} [NontriviallyNormedField K] (Y : Over (Spec ↧K))
    (r : ℕ) {E₀ D₀ : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank Y.left r}
    (e : E₀.obj.obj ≅ D₀.obj.obj)
    (a : TopologicalVectorBundleOnPointsAtlas Y r E₀.obj.obj) :
    TopologicalVectorBundleOnPointsAtlas Y r D₀.obj.obj where
  I := a.I
  X := a.X
  indexAt := a.indexAt
  mem_indexAt := a.mem_indexAt
  iso := fun i => (a.iso i).trans
    ((SheafOfModules.overFunctor Y.left.ringCatSheaf (a.X i)).mapIso e)

/-- A morphism of sheaves of `O_X`-modules commutes with the action of a structure-presheaf
section on the values of the underlying presheaf of modules, read at the
`toPresheafOfModules` spelling. -/
private theorem frameValAppSMul {X : Scheme.{0}} {M N : X.Modules} (φ : M ⟶ N) (V : X.Opens)
    (r : X.presheaf.obj (.op V))
    (x : ((Scheme.Modules.toPresheafOfModules X).obj M).obj (.op V)) :
    φ.val.app (.op V) (r • x) = r • φ.val.app (.op V) x :=
  (φ.val.app (.op V)).hom.map_smul r x

/-- `bundleRank` is invariant under isomorphism of sheaves. -/
private theorem bundleRank_eq_of_iso (F : SmoothProjectiveComplexVariety)
    {E E' : FiniteLocallyFreeSheaf F.scheme} (e : Nonempty (E.obj ≅ E'.obj)) :
    QRR.bundleRank F E = QRR.bundleRank F E' := by
  rw [QRR.bundleRank_def, QRR.bundleRank_def]
  obtain ⟨e⟩ := e
  obtain ⟨x⟩ := (inferInstance : Nonempty F.scheme)
  have h1 : ∀ x, E.rank x = (QRR.exists_isConstantRank F E).choose :=
    (FiniteLocallyFreeSheaf.isConstantRank_iff E _).mp
      (QRR.exists_isConstantRank F E).choose_spec
  have h2 : ∀ x, E'.rank x = (QRR.exists_isConstantRank F E').choose :=
    (FiniteLocallyFreeSheaf.isConstantRank_iff E' _).mp
      (QRR.exists_isConstantRank F E').choose_spec
  have h3 : E.rank x = E'.rank x :=
    congrArg (fun q : LocallyConstant F.scheme ℕ => q x)
      (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank_eq_of_iso e)
  have h1x := h1 x
  have h2x := h2 x
  omega

/-- The frame vectors of chart `s` of an atlas `a` for a finite locally free sheaf `E` of
constant rank `r`, as sections of the underlying presheaf of modules, in the
`toPresheafOfModules` spelling. The charts are stated at intersections `a.X i ⊓ a.X j`. -/
private noncomputable def frameVec {K : Type} [NontriviallyNormedField K] (Y : Over (Spec ↧K))
    (r : ℕ) {E₀ : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank Y.left r}
    (a : TopologicalVectorBundleOnPointsAtlas Y r E₀.obj.obj)
    (i j : a.I) (s : a.I) (f : a.X i ⊓ a.X j ⟶ a.X s) (k : Fin r) :
    ((Scheme.Modules.toPresheafOfModules Y.left).obj E₀.obj.obj).obj
      (.op (a.X i ⊓ a.X j)) :=
  (a.iso s).hom.val.app (.op (Over.mk f))
    ((SheafOfModules.ιFree (R := Y.left.ringCatSheaf.over (a.X s)) (ULift.up k)).val.app
      (.op (Over.mk f))
      (1 : (Y.left.ringCatSheaf.over (a.X s)).obj.obj (.op (Over.mk f))))

/-- The frame relation for a sheaf isomorphism transports to the transported atlas, with the
same transition matrix. -/
private theorem frameRelation_transport
    {K : Type} [NontriviallyNormedField K] (Y : Over (Spec ↧K)) (r : ℕ)
    {E₀ D₀ : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank Y.left r}
    (e : E₀.obj.obj ≅ D₀.obj.obj)
    (a : TopologicalVectorBundleOnPointsAtlas Y r E₀.obj.obj)
    (i j : a.I)
    (G : Matrix (Fin r) (Fin r) (Y.left.presheaf.obj (.op (a.X i ⊓ a.X j))))
    (hGE : ∀ k : Fin r,
      frameVec Y r a i j i (infLELeft (a.X i) (a.X j)) k =
        ∑ l : Fin r, G l k • frameVec Y r a i j j (infLERight (a.X i) (a.X j)) l) :
    ∀ k : Fin r,
      frameVec Y r (transportAtlas Y r e a) i j i (infLELeft (a.X i) (a.X j)) k =
        ∑ l : Fin r, G l k • frameVec Y r (transportAtlas Y r e a) i j j (infLERight (a.X i) (a.X j)) l := by
  intro k
  have hside : ∀ (s : a.I) (f : a.X i ⊓ a.X j ⟶ a.X s) (kk : Fin r),
      frameVec Y r (transportAtlas Y r e a) i j s f kk =
        e.hom.val.app (.op (a.X i ⊓ a.X j)) (frameVec Y r a i j s f kk) :=
    fun _ _ _ => rfl
  rw [hside i (infLELeft (a.X i) (a.X j)) k]
  rw [show (∑ l : Fin r,
        G l k • frameVec Y r (transportAtlas Y r e a) i j j (infLERight (a.X i) (a.X j)) l) =
        ∑ l : Fin r,
          G l k • (e.hom.val.app (.op (a.X i ⊓ a.X j))
            (frameVec Y r a i j j (infLERight (a.X i) (a.X j)) l)) from
      Finset.sum_congr rfl fun l _ => congrArg (fun t => G l k • t) (hside j (infLERight (a.X i) (a.X j)) l)]
  rw [congrArg (e.hom.val.app (.op (a.X i ⊓ a.X j))) (hGE k)]
  exact (map_sum (e.hom.val.app (.op (a.X i ⊓ a.X j))).hom
      (fun l => G l k • frameVec Y r a i j j (infLERight (a.X i) (a.X j)) l) Finset.univ).trans
    (Finset.sum_congr rfl fun l _ => frameValAppSMul e.hom _ (G l k) _)

/-- The topological vector bundle of the transported atlas of `D₀` agrees with that of the
original atlas of `E₀`. -/
private theorem topologicalVectorBundleOnPoints_transport_eq
    {K : Type} [NontriviallyNormedField K] (Y : Over (Spec ↧K)) (r : ℕ)
    {E₀ D₀ : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank Y.left r}
    (e : E₀.obj.obj ≅ D₀.obj.obj)
    (a : TopologicalVectorBundleOnPointsAtlas Y r E₀.obj.obj) :
    topologicalVectorBundleOnPoints Y r E₀ a =
      topologicalVectorBundleOnPoints Y r D₀ (transportAtlas Y r e a) := by
  classical
  apply VectorBundleCore.ext
  · funext i
    rw [topologicalVectorBundleOnPoints_baseSet, topologicalVectorBundleOnPoints_baseSet]
  · funext z
    rw [topologicalVectorBundleOnPoints_indexAt, topologicalVectorBundleOnPoints_indexAt]
  · funext i j z
    obtain ⟨G, hGE, -⟩ := determinantLineBundleFrameMatrixExistenceUnique Y.left r E₀.obj.obj
      a.I a.X a.iso i j (a.X i ⊓ a.X j)
      (infLELeft (a.X i) (a.X j)) (infLERight (a.X i) (a.X j))
    have h1 := topologicalVectorBundleOnPoints_coordChange_eq Y r E₀ a i j z G hGE.1
    have h2 := topologicalVectorBundleOnPoints_coordChange_eq Y r D₀ (transportAtlas Y r e a)
      i j z G (frameRelation_transport Y r e a i j G hGE.1)
    rw [h1, h2]

/-- The singular Chern characters of a finite locally free sheaf depend on the sheaf only up to
isomorphism. -/
private theorem algebraicBundleSingularChernCharacter_congr_of_iso
    {Y : Over (Spec ↧ℂ)} {r : ℕ}
    {E₀ D₀ : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank Y.left r}
    (e : Nonempty (E₀.obj.obj ≅ D₀.obj.obj)) (k : Type) [CommRing k] [Algebra ℚ k] :
    algebraicBundleSingularChernCharacter Y r E₀ k =
      algebraicBundleSingularChernCharacter Y r D₀ k := by
  obtain ⟨e⟩ := e
  obtain ⟨a⟩ := exists_topologicalVectorBundleOnPointsAtlas Y r E₀
  rw [algebraicBundleSingularChernCharacter_eq Y r E₀ a k,
    algebraicBundleSingularChernCharacter_eq Y r D₀ (transportAtlas Y r e a) k,
    topologicalVectorBundleOnPoints_transport_eq Y r e a]

/-- The same statement for fixed-rank presentations of possibly different ranks, given that the
ranks agree. -/
private theorem algebraicBundleSingularChernCharacter_congr_of_rank_eq_iso
    {Y : Over (Spec ↧ℂ)} {r₁ : ℕ} {r₂ : ℕ} (hr : r₁ = r₂)
    {E₀ : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank Y.left r₁}
    {D₀ : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank Y.left r₂}
    (e : Nonempty (E₀.obj.obj ≅ D₀.obj.obj)) (k : Type) [CommRing k] [Algebra ℚ k] :
    algebraicBundleSingularChernCharacter Y r₁ E₀ k =
      algebraicBundleSingularChernCharacter Y r₂ D₀ k := by
  subst hr
  exact algebraicBundleSingularChernCharacter_congr_of_iso e k

/-- The Chern character classes `ch_l(V)` depend on the sheaf `V` only up to isomorphism. -/
theorem bundleChernCharacter_of_iso (F : SmoothProjectiveComplexVariety)
    {V V' : FiniteLocallyFreeSheaf F.scheme} (e : Nonempty (V.obj ≅ V'.obj)) (l : ℕ) :
    QRR.bundleChernCharacter F V l = QRR.bundleChernCharacter F V' l := by
  rw [QRR.bundleChernCharacter_def, QRR.bundleChernCharacter_def]
  dsimp only []
  have hr : (QRR.exists_isConstantRank F V).choose = (QRR.exists_isConstantRank F V').choose := by
    obtain ⟨e⟩ := e
    obtain ⟨x⟩ := (inferInstance : Nonempty F.scheme)
    have h1 : ∀ x, V.rank x = (QRR.exists_isConstantRank F V).choose :=
      (FiniteLocallyFreeSheaf.isConstantRank_iff V _).mp
        (QRR.exists_isConstantRank F V).choose_spec
    have h2 : ∀ x, V'.rank x = (QRR.exists_isConstantRank F V').choose :=
      (FiniteLocallyFreeSheaf.isConstantRank_iff V' _).mp
        (QRR.exists_isConstantRank F V').choose_spec
    have h3 : V.rank x = V'.rank x :=
      congrArg (fun q : LocallyConstant F.scheme ℕ => q x)
        (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank_eq_of_iso e)
    have h1x := h1 x
    have h2x := h2 x
    omega
  have hcc : algebraicBundleSingularChernCharacter F.over (QRR.exists_isConstantRank F V).choose
        ⟨V, (QRR.exists_isConstantRank F V).choose_spec⟩ ℂ =
      algebraicBundleSingularChernCharacter F.over (QRR.exists_isConstantRank F V').choose
        ⟨V', (QRR.exists_isConstantRank F V').choose_spec⟩ ℂ :=
    algebraicBundleSingularChernCharacter_congr_of_rank_eq_iso hr e ℂ
  rw [hcc]

/-- The first Chern class of a finite locally free sheaf depends on it only up to
isomorphism. -/
private theorem algebraicVectorBundleFirstChernClass_congr_of_iso
    (Y : Over (Spec ↧ℂ)) (d : ℕ) {r : ℕ} [SmoothOfRelativeDimension d Y.hom]
    [T2Space (ComplexPoint Y)] [SecondCountableTopology (ComplexPoint Y)]
    {E₀ D₀ : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank Y.left r}
    (e : Nonempty (E₀.obj.obj ≅ D₀.obj.obj)) :
    algebraicVectorBundleFirstChernClass Y d r E₀ =
      algebraicVectorBundleFirstChernClass Y d r D₀ := by
  obtain ⟨e⟩ := e
  have e1 := CategoryTheory.ObjectProperty.isoMk _ e
  have e2 := CategoryTheory.ObjectProperty.isoMk _ e1
  have e3 := (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.determinant Y.left r).mapIso e2
  have e4 := (SheafOfModules.isInvertible Y.left).ι.mapIso e3
  rw [algebraicVectorBundleFirstChernClass_eq_determinant Y d r E₀,
    algebraicVectorBundleFirstChernClass_eq_determinant Y d r D₀,
    algebraicLineBundleFirstChernClass_of_iso Y d ⟨e4⟩]

/-- The same statement for fixed-rank presentations of possibly different ranks, given that the
ranks agree. -/
private theorem algebraicVectorBundleFirstChernClass_congr_of_rank_eq_iso
    (Y : Over (Spec ↧ℂ)) (d : ℕ) {r₁ : ℕ} {r₂ : ℕ} (hr : r₁ = r₂)
    [SmoothOfRelativeDimension d Y.hom]
    [T2Space (ComplexPoint Y)] [SecondCountableTopology (ComplexPoint Y)]
    {E₀ : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank Y.left r₁}
    {D₀ : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank Y.left r₂}
    (e : Nonempty (E₀.obj.obj ≅ D₀.obj.obj)) :
    algebraicVectorBundleFirstChernClass Y d r₁ E₀ =
      algebraicVectorBundleFirstChernClass Y d r₂ D₀ := by
  subst hr
  exact algebraicVectorBundleFirstChernClass_congr_of_iso Y d e

/-- The virtual rank `rank(E) + c₁(E) · β` is invariant under isomorphism of sheaves. -/
private theorem stableMapIndexVirtualRank_congr_of_iso (F : SmoothProjectiveComplexVariety)
    (m : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint F.over))
    {E E' : FiniteLocallyFreeSheaf F.scheme} (e : Nonempty (E.obj ≅ E'.obj)) :
    stableMapIndexVirtualRank F m β E = stableMapIndexVirtualRank F m β E' := by
  rw [stableMapIndexVirtualRank_def, stableMapIndexVirtualRank_def]
  dsimp only []
  set hd' := Smooth.exists_smoothOfRelativeDimension F.structureMap with hhd'
  let : SmoothOfRelativeDimension hd'.choose F.over.hom := hd'.choose_spec
  let : SecondCountableTopology (ComplexPoint F.over) :=
    @ComplexPoint.secondCountableTopology F.over _ _
      (SmoothOfRelativeDimension.smooth hd'.choose F.over.hom)
  have hr : (QRR.exists_isConstantRank F E).choose = (QRR.exists_isConstantRank F E').choose := by
    obtain ⟨e⟩ := e
    obtain ⟨x⟩ := (inferInstance : Nonempty F.scheme)
    have h1 : ∀ x, E.rank x = (QRR.exists_isConstantRank F E).choose :=
      (FiniteLocallyFreeSheaf.isConstantRank_iff E _).mp
        (QRR.exists_isConstantRank F E).choose_spec
    have h2 : ∀ x, E'.rank x = (QRR.exists_isConstantRank F E').choose :=
      (FiniteLocallyFreeSheaf.isConstantRank_iff E' _).mp
        (QRR.exists_isConstantRank F E').choose_spec
    have h3 : E.rank x = E'.rank x :=
      congrArg (fun q : LocallyConstant F.scheme ℕ => q x)
        (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank_eq_of_iso e)
    have h1x := h1 x
    have h2x := h2 x
    omega
  have hfc : algebraicVectorBundleFirstChernClass F.over hd'.choose
        (QRR.exists_isConstantRank F E).choose ⟨E, (QRR.exists_isConstantRank F E).choose_spec⟩ =
      algebraicVectorBundleFirstChernClass F.over hd'.choose
        (QRR.exists_isConstantRank F E').choose ⟨E', (QRR.exists_isConstantRank F E').choose_spec⟩ :=
    algebraicVectorBundleFirstChernClass_congr_of_rank_eq_iso F.over hd'.choose hr e
  rw [hfc, hr]

variable (F : SmoothProjectiveComplexVariety) {W : Finset ℤ} (hW : 0 ∉ W)
  (V V' : W → FiniteLocallyFreeSheaf F.scheme) (h : ∀ α, Nonempty ((V α).obj ≅ (V' α).obj))

include h

/-- Isomorphic weight families have the same inverse-Euler twisted correlators. -/
theorem eulerNormalizationTwistedCorrelator_congr_iso :
    eulerNormalizationTwistedCorrelator F hW V = eulerNormalizationTwistedCorrelator F hW V' := by
  funext m d a k
  have hop : ∀ (n : ℕ)
      (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint F.over))
      (j : ℕ), qrrTwistingOperationTotal n β W hW V j = qrrTwistingOperationTotal n β W hW V' j := by
    intro n β j
    obtain ⟨U⟩ := stableMapUniversalCurve_nonempty F n β
    exact qrrTwistingOperationTotal_congr n β W hW V V'
      (fun i k _ =>
        stableMapIndexChernCharacterTotal_iso U
          (zariskiEtaleModule_isFiniteLocallyFree F.scheme (V' i))
          (zariskiEtaleModule_isFiniteLocallyFree F.scheme (V i))
          ((normalChartEtaleModule F.scheme).mapIso ((h i).some)) k) j
  have hop' : ∀ (n : ℕ)
      (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint F.over))
      (j : ℕ) (m : ℤ),
      qrrTwistingOperation n β W hW V j m = qrrTwistingOperation n β W hW V' j m := by
    intro n β j m
    rw [qrrTwistingOperation_def, qrrTwistingOperation_def, hop n β j]
  have hev : ∀ (n : ℕ)
      (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint F.over))
      (c : Fin n → ℕ) (j : ℕ),
      qrrTwistedEvaluationCycle F W hW V n β c j =
        qrrTwistedEvaluationCycle F W hW V' n β c j := by
    intro n β c j
    exact qrrTwistedEvaluationCycle_congr F W hW V V' hop' n β c j
  have hc : ∀ (n : ℕ) (b : Fin n → ℕ),
      qrrTwistedCorrelator F W hW V n b = qrrTwistedCorrelator F W hW V' n b := by
    intro n b
    exact qrrTwistedCorrelator_congr F W hW V V' hev n b
  rw [eulerNormalizationTwistedCorrelator_def, eulerNormalizationTwistedCorrelator_def]
  apply Finset.sum_congr rfl
  intro β _hβ
  rw [eulerTwistedCorrelatorFixedClass_def, eulerTwistedCorrelatorFixedClass_def]
  have hsr : ∀ α, stableMapIndexVirtualRank F m β (V α) =
      stableMapIndexVirtualRank F m β (V' α) :=
    fun α => stableMapIndexVirtualRank_congr_of_iso F m β (h α)
  have hprod : (∏ α : W, equivariantEulerFactor α (-(stableMapIndexVirtualRank F m β (V α)))) =
      (∏ α : W, equivariantEulerFactor α (-(stableMapIndexVirtualRank F m β (V' α)))) :=
    Finset.prod_congr rfl fun α _ =>
      congrArg (fun t => equivariantEulerFactor α (-t)) (hsr α)
  rw [hprod]
  congr 1
  exact congrArg polyInvLambdaToLaurent
    (congrArg (fun p => p.1 β a) (hc m k))

/-- Isomorphic weight families have the same equivariant Euler class. -/
theorem equivariantEulerClass_congr_iso :
    equivariantEulerClass F hW V = equivariantEulerClass F hW V' := by
  rw [equivariantEulerClass_def, equivariantEulerClass_def]
  have hr : ∀ α : W, QRR.bundleRank F (V α) = QRR.bundleRank F (V' α) :=
    fun α => bundleRank_eq_of_iso F (h α)
  have hprod : (∏ α : W, equivariantEulerFactor α (QRR.bundleRank F (V α) : ℤ)) =
      (∏ α : W, equivariantEulerFactor α (QRR.bundleRank F (V' α) : ℤ)) :=
    Finset.prod_congr rfl fun α _ =>
      congrArg (fun n : ℤ => equivariantEulerFactor α n)
        (congrArg (fun n : ℕ => (n : ℤ)) (hr α))
  rw [hprod]
  congr 1
  rw [invTwistCohomologyClass_def, invTwistCohomologyClass_def]
  apply Finset.sum_congr rfl
  intro j _
  rw [twistCohomologyClass_eq_of_chernCharacter_eq F W hW V V'
    (fun α l _ => bundleChernCharacter_of_iso F (h α) l) (-1)]

end HodgeAtoms
