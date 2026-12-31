module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.thom_class
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import Mathlib.Geometry.Manifold.Sheaf.Smooth
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import TauCeti.Topology.VectorBundle.EulerClass
import TauCeti.CategoryTheory.Linear.Int
import TauCeti.LinearAlgebra.Orientation.Basic
import TauCeti.Topology.VectorBundle.Thom.FiberwiseEquiv
import TauCeti.Topology.VectorBundle.MayerVietoris.DirectedUnion
import HodgeAtoms.Nodes.«def».thom_class.tau_ceti_bridge
import HodgeAtoms.Nodes.«def».thom_class.oriented_local_generator_map
import HodgeAtoms.Nodes.«def».thom_class.oriented_local_generator_public.orientedLocalGenerator.api
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.zero_locus_class.exponential_sequence_c1_singular_comparison.smooth_exponential_boundary_is_euler_class.comparison_reindex

public section

open Bundle CategoryTheory TauCeti Module AlgebraicTopology.Singular
open scoped Manifold ContDiff

attribute [local instance 10000] NormedSpace.complexToReal

namespace HodgeAtoms

/-- Uniqueness of oriented Thom classes along an orientation-preserving fibrewise equivalence:
if `φ b' : E' b' ≃ E (g b')` carries the orientation `o'` to `o`, then an oriented Thom class
`u'` of `o'` is the pull-back of an oriented Thom class `u` of `o` along the map of Thom
pairs of `φ`. -/
private theorem isOrientedThomClass_eq_thomPairMapOfFiberwise
    {B B' : Type} [TopologicalSpace B] [TopologicalSpace B']
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {E : B → Type} [TopologicalSpace (TotalSpace F E)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
    [∀ b, FiniteDimensional ℝ (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
    {E' : B' → Type} [TopologicalSpace (TotalSpace F E')]
    [∀ b, AddCommGroup (E' b)] [∀ b, Module ℝ (E' b)] [∀ b, TopologicalSpace (E' b)]
    [∀ b, FiniteDimensional ℝ (E' b)] [FiberBundle F E'] [VectorBundle ℝ F E']
    {n : ℕ} {g : C(B', B)} {φ : ∀ b', E' b' ≃L[ℝ] E (g b')}
    (hφ : Continuous fun v : TotalSpace F E' =>
      TotalSpace.mk' F (g v.proj) (φ v.proj v.snd))
    (o : OrientedRealVectorBundle B F E (Fin n)) (o' : OrientedRealVectorBundle B' F E' (Fin n))
    (horient : ∀ b', Orientation.map (Fin n) (φ b').toLinearEquiv
      (o'.toVectorBundleOrientation b') = o.toVectorBundleOrientation (g b'))
    (u : (thomPair F E).singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)
      (finrank ℝ F)) (hu : IsOrientedThomClass o u)
    (u' : (thomPair F E').singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)
      (finrank ℝ F)) (hu' : IsOrientedThomClass o' u') :
    u' = TopPair.singularCohomologyMap (thomPairMapOfFiberwise hφ) (finrank ℝ F) u := by
  let _ : ∀ b, T2Space (E b) := fun b => FiberBundle.t2Space F E b
  let _ : ∀ b, T2Space (E' b) := fun b => FiberBundle.t2Space F E' b
  have hchart : ∀ {V : Type} {_ : AddCommGroup V} {_ : Module ℝ V} {_ : TopologicalSpace V}
      {_ : T1Space V} (d : ℕ) (ov : Orientation ℝ V (Fin d))
      (L₁ L₂ : V ≃L[ℝ] EuclideanSpace ℝ (Fin d)),
      orientedLocalGenerator V d ov L₁ = orientedLocalGenerator V d ov L₂ := by
    intro V _ _ _ _ d ov L₁ L₂
    cases d with
    | zero =>
      congr 1
      apply ContinuousLinearEquiv.ext
      funext v
      exact Subsingleton.elim _ _
    | succ m => exact orientedLocalGenerator_chart_independent ov L₁ L₂
  have hfib := ((isOrientedThomClass_iff_fiberwise o u).1 hu).2
  have hfib' := ((isOrientedThomClass_iff_fiberwise o' u').1 hu').2
  refine singularCohomology_thomPair_ext (fun b' => ?_)
  have h1 := hfib' b'
  have h2 := hfib (g b')
  dsimp only at h1 h2
  rw [h1, ← TopPair.singularCohomologyMap_comp_apply,
    fiberThomPairMap_comp_thomPairMapOfFiberwise, TopPair.singularCohomologyMap_comp_apply, h2]
  refine (hchart _ _ _ ((φ b').trans (((trivializationAt F E (g b')).continuousLinearEquivAt ℝ
    (g b') (FiberBundle.mem_baseSet_trivializationAt' (g b'))).trans
    (ContinuousLinearEquiv.ofFinrankEq (finrank_euclideanSpace_fin).symm)))).trans ?_
  rw [orientedLocalGenerator_map, Orientation.map_reindex, horient]

/-- `HodgeAtoms.cochainModelComparison_inv_naturality_degree_reindex` for the default
`ℤ`-linear structure on `ModuleCat ℤ` (`Linear.preadditiveIntLinear`): that lemma is stated with
`ModuleCat.Algebra.instLinear`, and the two structures agree (`Linear.subsingletonInt`). -/
private theorem cochainModelComparison_inv_naturality_degree_reindex_default
    {X Y : TopCat.{0}} (g : X ⟶ Y) {d e : ℕ} (h : d = e)
    (a : Y.singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) d) :
    cohomologyMap ℤ e g
        (cast (congrArg (fun j => (Cohomology ℤ Y j : Type)) h)
          ((cochainModelComparison ℤ Y d).inv a)) =
      cast (congrArg (fun j => (Cohomology ℤ X j : Type)) h)
        ((cochainModelComparison ℤ X d).inv
          (TopCat.singularCohomologyMap g d a :)) := by
  -- Keep the comparison as a parameter while changing the linear structure,
  -- since the source of its inverse depends on that structure.
  let cmp (T : TopCat.{0}) := fun x => (cochainModelComparison ℤ T d).inv x
  have key : ∀ [L : Linear ℤ (ModuleCat.{0} ℤ)]
      (c : ∀ T : TopCat.{0},
        T.singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) d → Cohomology ℤ T d),
      HEq c cmp →
      ∀ b : Y.singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) d,
        cohomologyMap ℤ e g (cast (congrArg (fun j => (Cohomology ℤ Y j : Type)) h) (c Y b)) =
          cast (congrArg (fun j => (Cohomology ℤ X j : Type)) h)
            (c X (TopCat.singularCohomologyMap g d b)) := by
    intro L
    have hL : L = ModuleCat.Algebra.instLinear := Subsingleton.elim _ _
    subst L
    intro c hc
    obtain rfl := eq_of_heq hc
    exact cochainModelComparison_inv_naturality_degree_reindex g h
  exact @key Linear.preadditiveIntLinear cmp HEq.rfl a

/-- Under a smooth complex-linear bundle isomorphism, the canonical comparison of Euler classes
commutes with pullback for all complex-compatible orientations and oriented Thom classes. -/
@[blueprint "HodgeAtoms.classifyingTransfer_euler_comparison_naturality"]
theorem classifyingTransfer_euler_comparison_naturality
    (dMC dNC dMR dNR : ℕ) (M N : Type)
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (Fin dMR → ℝ) M] [IsManifold 𝓘(ℝ, Fin dMR → ℝ) ∞ M]
    [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
    [ChartedSpace (Fin dNR → ℝ) N] [IsManifold 𝓘(ℝ, Fin dNR → ℝ) ∞ N]
    (E : M → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace ℂ E)]
    [∀ x, FiniteDimensional ℝ (E x)] [FiberBundle ℂ E]
    [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E]
    [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ, Fin dMR → ℝ)]
    (hline : ∀ x, Module.finrank ℂ (E x) = 1)
    (K : N → Type) [∀ y, AddCommGroup (K y)] [∀ y, Module ℂ (K y)]
    [∀ y, TopologicalSpace (K y)] [TopologicalSpace (TotalSpace ℂ K)]
    [∀ y, FiniteDimensional ℝ (K y)] [FiberBundle ℂ K]
    [VectorBundle ℂ ℂ K] [VectorBundle ℝ ℂ K]
    [ContMDiffVectorBundle ∞ ℂ K 𝓘(ℝ, Fin dNR → ℝ)]
    (hlineK : ∀ y, Module.finrank ℂ (K y) = 1)
    (f : M → N) (hf : ContMDiff 𝓘(ℝ, Fin dMR → ℝ) 𝓘(ℝ, Fin dNR → ℝ) ∞ f)
    (φ : ∀ x, E x ≃ₗ[ℂ] K (f x))
    (hφ : ContMDiff (𝓘(ℝ, Fin dMR → ℝ).prod 𝓘(ℝ, ℂ))
      (𝓘(ℝ, Fin dNR → ℝ).prod 𝓘(ℝ, ℂ)) ∞
      (fun z : TotalSpace ℂ E => (⟨f z.1, φ z.1 z.2⟩ : TotalSpace ℂ K)))
    (oK : OrientedRealVectorBundle N ℂ K (Fin (finrank ℝ ℂ)))
    (hoK : ∀ (y : N) (e : K y ≃ₗ[ℂ] ℂ),
      Orientation.map (Fin (finrank ℝ ℂ)) (e.restrictScalars ℝ)
        (oK.toVectorBundleOrientation y) =
          Complex.basisOneI.orientation.reindex ℝ ℂ
            (finCongr Complex.finrank_real_complex.symm))
    (uK : (thomPair ℂ K).singularCohomology (ModuleCat.of ℤ ℤ) ℤ
      (ModuleCat.of ℤ ℤ) (finrank ℝ ℂ)) (huK : IsOrientedThomClass oK uK)
    (o : OrientedRealVectorBundle M ℂ E (Fin (finrank ℝ ℂ)))
    (ho : ∀ (x : M) (e : E x ≃ₗ[ℂ] ℂ),
      Orientation.map (Fin (finrank ℝ ℂ)) (e.restrictScalars ℝ)
        (o.toVectorBundleOrientation x) =
          Complex.basisOneI.orientation.reindex ℝ ℂ
            (finCongr Complex.finrank_real_complex.symm))
    (u : (thomPair ℂ E).singularCohomology (ModuleCat.of ℤ ℤ) ℤ
      (ModuleCat.of ℤ ℤ) (finrank ℝ ℂ)) (hu : IsOrientedThomClass o u) :
    cohomologyMap ℤ 2 (TopCat.ofHom (⟨f, hf.continuous⟩ : C(M, N)))
      (cast (by rw [Complex.finrank_real_complex])
        ((cochainModelComparison ℤ (TopCat.of N) (finrank ℝ ℂ)).inv
          ((TauCeti.eulerClass (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)
            ℂ K (finrank ℝ ℂ)).hom uK))) =
    cast (by rw [Complex.finrank_real_complex])
      ((cochainModelComparison ℤ (TopCat.of M) (finrank ℝ ℂ)).inv
        ((TauCeti.eulerClass (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)
          ℂ E (finrank ℝ ℂ)).hom u)) := by
  set φR : ∀ x, E x ≃L[ℝ] K (f x) := fun x =>
    let eE := (trivializationAt ℂ E x).continuousLinearEquivAt ℝ x
      (FiberBundle.mem_baseSet_trivializationAt' x)
    let eK := (trivializationAt ℂ K (f x)).continuousLinearEquivAt ℝ (f x)
      (FiberBundle.mem_baseSet_trivializationAt' (f x))
    ((eE.trans
      (LinearEquiv.trans (LinearEquiv.trans eE.toLinearEquiv.symm ((φ x).restrictScalars ℝ))
        eK.toLinearEquiv).toContinuousLinearEquiv).trans eK.symm) with hφRdef
  have hφRapply : ∀ (x : M) (v : E x), φR x v = φ x v := by
    intro x v
    simp only [hφRdef, ContinuousLinearEquiv.trans_apply,
      ContinuousLinearEquiv.coe_toLinearEquiv, ContinuousLinearEquiv.coe_symm_toLinearEquiv,
      LinearEquiv.coe_toContinuousLinearEquiv', LinearEquiv.trans_apply,
      LinearEquiv.restrictScalars_apply, ContinuousLinearEquiv.symm_apply_apply]
  have hφR : ∀ x, (φR x).toLinearEquiv = (φ x).restrictScalars ℝ := by
    intro x
    ext v
    exact hφRapply x v
  have hcont : Continuous fun v : TotalSpace ℂ E =>
      TotalSpace.mk' ℂ (f v.proj) (φR v.proj v.snd) := by
    have hfun : (fun v : TotalSpace ℂ E =>
          TotalSpace.mk' ℂ (f v.proj) (φR v.proj v.snd)) =
        (fun z : TotalSpace ℂ E => (⟨f z.proj, φ z.proj z.snd⟩ : TotalSpace ℂ K)) := by
      funext v
      rw [hφRapply]
    rw [hfun]
    exact hφ.continuous
  have horient : ∀ x, Orientation.map (Fin (finrank ℝ ℂ)) (φR x).toLinearEquiv
      (o.toVectorBundleOrientation x) = oK.toVectorBundleOrientation (f x) := by
    intro x
    have : FiniteDimensional ℂ (K (f x)) :=
      FiniteDimensional.of_finrank_eq_succ (by rw [hlineK (f x)])
    let eK : K (f x) ≃ₗ[ℂ] ℂ :=
      LinearEquiv.ofFinrankEq _ _ (by rw [hlineK (f x), Module.finrank_self])
    have hK := hoK (f x) eK
    have hE := ho x ((φ x).trans eK)
    have htrans : (((φ x).trans eK).restrictScalars ℝ) =
        ((φ x).restrictScalars ℝ).trans (eK.restrictScalars ℝ) := by
      ext v
      rfl
    rw [htrans, Orientation.map_trans] at hE
    apply (Orientation.map (Fin (finrank ℝ ℂ)) (eK.restrictScalars ℝ)).injective
    rw [hφR x, hE, hK]
  have huu := isOrientedThomClass_eq_thomPairMapOfFiberwise
    (g := (⟨f, hf.continuous⟩ : C(M, N))) (φ := φR) hcont oK o horient uK huK u hu
  -- Euler classes are natural along the Thom-pair map (all in the default linear structure).
  have heuler :
      TopCat.singularCohomologyMap (TopCat.ofHom (⟨f, hf.continuous⟩ : C(M, N))) (finrank ℝ ℂ)
        ((TauCeti.eulerClass (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)
          ℂ K (finrank ℝ ℂ)).hom uK) =
        (TauCeti.eulerClass (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)
          ℂ E (finrank ℝ ℂ)).hom u := by
    rw [huu]
    exact (ConcreteCategory.congr_hom
      (TauCeti.eulerClass_thomPairMapOfFiberwise
        (R := ModuleCat.of ℤ ℤ) (k := ℤ) (M := ModuleCat.of ℤ ℤ)
        (g := (⟨f, hf.continuous⟩ : C(M, N))) (φ := φR) hcont (finrank ℝ ℂ)) uK).symm
  rw [← heuler]
  exact cochainModelComparison_inv_naturality_degree_reindex_default
    (TopCat.ofHom (⟨f, hf.continuous⟩ : C(M, N))) Complex.finrank_real_complex _

end HodgeAtoms
