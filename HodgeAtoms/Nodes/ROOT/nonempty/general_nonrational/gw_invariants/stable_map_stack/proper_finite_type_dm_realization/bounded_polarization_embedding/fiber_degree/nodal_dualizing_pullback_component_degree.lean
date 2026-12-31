module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.normalization_h1_finite
public import Mathlib.AlgebraicGeometry.Normalization
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Genus
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.LineBundle.TensorProduct
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Rank
public import TauCeti.AlgebraicGeometry.WeilDivisor.Basic
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.LineBundle
import TauCeti.AlgebraicGeometry.Curves.Degree.Basic
import TauCeti.AlgebraicGeometry.Curves.Differentials
import TauCeti.AlgebraicGeometry.LineBundle.Class
import TauCeti.AlgebraicGeometry.RationalPoint.AlgClosed
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line_public.schemeNodalDualizingDescent
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.normalization_point_finite
import StacksFrontier.AlgebraicGeometry.LocalCohomology.CoherentPushforwardCriterion.NormalizationStalkDimension
import TauCeti.AlgebraicGeometry.Curves.Node.FiniteEtale
import TauCeti.AlgebraicGeometry.Geometrically.Connected
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.AlgebraicGeometry.Normalization.Normal
import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.proper_coherent_finite
import HodgeAtoms.Nodes.«def».stack_layer.users.stable_maps.«stability_iff_finite_automorphisms.glue_total_aut»
import Hironaka.Algebra.Util.JacobsonCover
import Hironaka.Resolution.Algebraic.Kol07.Thm36.ReducedComponents
import StacksFrontier.AlgebraicGeometry.Duality.ProperOverField.CohenMacaulay
import StacksFrontier.AlgebraicGeometry.Properties.Specialization
import StacksFrontier.AlgebraicGeometry.Quot.ModuliSmoothCurvesOpenDense
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic
import TauCeti.AlgebraicGeometry.Scheme.LocalDimension
import TauCeti.Topology.KrullDimension.Basic
import TauCeti.AlgebraicGeometry.Curves.Node.Reduced
import StacksFrontier.AlgebraicGeometry.ResolutionsAndBounds.PerfectFibreBands
import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.smooth_locus_open_immersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.dualizing_differential_system_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.iso_twist_of_system

public section

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- The Euler-characteristic degree of `𝒪_X(D)` for the reduced Weil divisor `D` of a finite
set of closed points on a smooth proper integral curve over an algebraically closed field is
the number of those points: each point has residue degree one. -/
theorem eulerDegree_sum_ofPoint_toInvertibleSheaf
    (K : Type u) [Field K] [IsAlgClosed K]
    (X : Scheme.{u}) [X.Over (Spec (.of K))]
    [IsIntegral X] [IsNoetherian X]
    [IsProper (X ↘ Spec (.of K))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
    [∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X))]
    (hX : ∀ y : X, Order.coheight y ≤ 1)
    (B : Finset (CodimensionOnePoint X))
    (hB : ∀ x ∈ B, IsClosed ({(x : X)} : Set X)) :
    (SchemeWeilDivisor.toInvertibleSheaf hX
      (∑ x ∈ B, WeilDivisor.ofPoint x)).eulerDegree K = (B.card : ℤ) := by
  rw [InvertibleSheaf.eulerDegree_eq_relativeDegree_of_smooth K
    (eqToIso (SchemeWeilDivisor.toInvertibleSheaf_obj hX _))]
  rw [map_sum]
  simp only [SchemeWeilDivisor.relativeDegree_ofPoint]
  have h1 : ∀ x ∈ B, ((X ↘ Spec (.of K)).residueDegree (x : X) : ℤ) = 1 :=
    fun x hx => by
      simp [Scheme.Hom.residueDegree_eq_one_of_isClosed (X ↘ Spec (.of K)) (hB x hx)]
  rw [Finset.sum_congr rfl (fun x hx => h1 x hx)]
  simp

/-- Transport step for the adjunction formula: if an invertible sheaf `L` on a smooth proper
connected curve over an algebraically closed field is isomorphic to the canonical bundle
tensored with `𝒪_X(D)` for the reduced Weil divisor of a finite set of closed points, then
its Euler-characteristic degree is `2g - 2 + #B`. -/
theorem eulerDegree_of_iso_tensor_canonical_weilSum
    (K : Type u) [Field K] [IsAlgClosed K]
    (X : Scheme.{u}) [X.Over (Spec (.of K))]
    [IsIntegral X] [IsNoetherian X]
    [IsProper (X ↘ Spec (.of K))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
    [GeometricallyConnected (X ↘ Spec (.of K))]
    [ConnectedSpace X]
    [∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X))]
    [FiniteDimensional K
      (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1)]
    (hX : ∀ y : X, Order.coheight y ≤ 1)
    (B : Finset (CodimensionOnePoint X))
    (hB : ∀ x ∈ B, IsClosed ({(x : X)} : Set X))
    (L : InvertibleSheaf X)
    (e : L.obj ≅ (InvertibleSheaf.tensorProduct (InvertibleSheaf.relativeDifferentials K X)
      (SchemeWeilDivisor.toInvertibleSheaf hX
        (∑ x ∈ B, WeilDivisor.ofPoint x))).obj) :
    L.eulerDegree K = 2 * (X.genus K : ℤ) - 2 + (B.card : ℤ) := by
  rw [InvertibleSheaf.eulerDegree_congr K e]
  have hmul := LineBundleClass.eulerDegree_mul_of_smooth K
    (LineBundleClass.mk (InvertibleSheaf.relativeDifferentials K X))
    (LineBundleClass.mk (SchemeWeilDivisor.toInvertibleSheaf hX
      (∑ x ∈ B, WeilDivisor.ofPoint x)))
  rw [← LineBundleClass.mk_tensorProduct] at hmul
  rw [LineBundleClass.eulerDegree_mk, LineBundleClass.eulerDegree_mk,
    LineBundleClass.eulerDegree_mk] at hmul
  rw [hmul, eulerDegree_relativeDifferentials_of_smooth,
    eulerDegree_sum_ofPoint_toInvertibleSheaf K X hX B hB]

section NodalNormSetup

variable (K : Type u) [Field K] [IsAlgClosed K] (D : Scheme.{u}) (ρ : D ⟶ Spec (.of K))
  [PrestableFamily ρ] (v : Set D) (hv : v ∈ irreducibleComponents D)

include K ρ in
private theorem nodalNorm_isFinite :
    IsFinite (D.fromSpecResidueField hv.1.genericPoint).fromNormalization :=
  isFinite_fromNormalization_fromSpecResidueField K ρ hv.1.genericPoint

private theorem nodalNorm_isIntegral :
    IsIntegral (D.fromSpecResidueField hv.1.genericPoint).normalization :=
  Stacks.AlgebraicGeometry.isIntegral_normalization_fromSpecResidueField
    hv.1.genericPoint

include K ρ in
private theorem nodalNorm_isNoetherian :
    IsNoetherian (D.fromSpecResidueField hv.1.genericPoint).normalization := by
  haveI : IsFinite (D.fromSpecResidueField hv.1.genericPoint).fromNormalization :=
    nodalNorm_isFinite K D ρ v hv
  exact {
  __ := LocallyOfFiniteType.isLocallyNoetherian
    ((D.fromSpecResidueField hv.1.genericPoint).fromNormalization ≫ ρ)
  __ := QuasiCompact.compactSpace_of_compactSpace
    ((D.fromSpecResidueField hv.1.genericPoint).fromNormalization ≫ ρ) }

include K ρ in
private theorem nodalNorm_topologicalKrullDim_le_one :
    topologicalKrullDim (D.fromSpecResidueField hv.1.genericPoint).normalization ≤ 1 := by
  haveI : IsFinite (D.fromSpecResidueField hv.1.genericPoint).fromNormalization :=
    nodalNorm_isFinite K D ρ v hv
  haveI : IsNoetherian (D.fromSpecResidueField hv.1.genericPoint).normalization :=
    nodalNorm_isNoetherian K D ρ v hv
  have hD : topologicalKrullDim D = 1 :=
    (Stack.topologicalKrullDim_eq_one_and_equidimensional_of_prestableFamily ρ).1
  have hle := TauCeti.AlgebraicGeometry.topologicalKrullDim_le_add_of_relativeDimensionLE
    (d := 0) (D.fromSpecResidueField hv.1.genericPoint).fromNormalization
  refine hle.trans ?_
  simp [hD]

include K ρ in
private theorem nodalNorm_genericPoint_smooth :
    hv.1.genericPoint ∈ ρ.smoothLocus := by
  haveI : IsNoetherian D := {
    __ := LocallyOfFiniteType.isLocallyNoetherian ρ
    __ := QuasiCompact.compactSpace_of_compactSpace ρ }
  haveI : IsReduced D :=
    (PrestableFamily.atWorstNodalOfRelativeDimensionOne (f := ρ)).isReduced
  letI : D.Over (Spec (.of K)) := ⟨ρ⟩
  haveI : LocallyOfFiniteType (D ↘ Spec (.of K)) :=
    inferInstanceAs (LocallyOfFiniteType ρ)
  haveI : PerfectField K := inferInstance
  obtain ⟨η', hη'gen, hη'smooth⟩ :
      ∃ η' : D, IsGenericPoint η' v ∧ η' ∈ ρ.smoothLocus :=
    Hironaka.Resolution.exists_isGenericPoint_mem_smoothLocus v hv
  have h_eq : η' = hv.1.genericPoint := hη'gen.eq (hv.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents v hv))
  rw [← h_eq]
  exact hη'smooth

include K ρ in
private theorem nodalNorm_topologicalKrullDim_eq_one :
    topologicalKrullDim (D.fromSpecResidueField hv.1.genericPoint).normalization = 1 := by
  set η : D := hv.1.genericPoint with hηdef
  set g := D.fromSpecResidueField η with hgdef
  set ν := g.fromNormalization with hνdef
  haveI : IsFinite ν := nodalNorm_isFinite K D ρ v hv
  haveI : IsIntegral g.normalization := nodalNorm_isIntegral D v hv
  haveI : IsNoetherian g.normalization := nodalNorm_isNoetherian K D ρ v hv
  haveI hdimle : topologicalKrullDim g.normalization ≤ 1 :=
    nodalNorm_topologicalKrullDim_le_one K D ρ v hv
  letI : g.normalization.Over (Spec (.of K)) := ⟨ν ≫ ρ⟩
  haveI : LocallyOfFiniteType (g.normalization ↘ Spec (.of K)) :=
    inferInstanceAs (LocallyOfFiniteType (ν ≫ ρ))
  have hνξ : ν (genericPoint g.normalization) = η := by
    have hgen : IsGenericPoint (g.toNormalization default) Set.univ := by
      have hd := g.toNormalization.denseRange
      rw [IsGenericPoint]
      have hrange : Set.range ⇑g.toNormalization.base =
          {g.toNormalization default} := by
        ext y
        constructor
        · rintro ⟨s, rfl⟩
          rw [Set.mem_singleton_iff]
          congr 1
          exact Subsingleton.elim s default
        · intro hy
          rw [Set.mem_singleton_iff] at hy
          exact ⟨default, hy.symm⟩
      rw [← hrange]
      exact hd.closure_range
    have h1 : g.toNormalization default = genericPoint g.normalization :=
      hgen.eq (genericPoint_spec _)
    rw [← h1, ← Scheme.Hom.comp_apply, Scheme.Hom.toNormalization_fromNormalization]
    exact Scheme.fromSpecResidueField_apply η default
  haveI : JacobsonSpace g.normalization :=
    AlgebraicGeometry.LocallyOfFiniteType.jacobsonSpace (ν ≫ ρ)
  obtain ⟨p, hpclosed, -, -⟩ := exists_isClosed_singleton_mem_specializes (S := Set.univ)
    isClosed_univ (x := genericPoint g.normalization) (Set.mem_univ _)
  have hpne : p ≠ genericPoint g.normalization := by
    intro hp
    have hclosedη : IsClosed ({η} : Set D) := by
      subst hp
      have h1 : IsClosed (ν '' ({genericPoint g.normalization} : Set g.normalization)) :=
        ν.isClosedMap _ hpclosed
      rwa [Set.image_singleton, hνξ] at h1
    have hdimv : topologicalKrullDim v = 1 := by
      have h1 := Stack.topologicalKrullDim_eq_one_and_equidimensional_of_prestableFamily ρ
      have h2 := h1.2.topologicalKrullDim_eq_of_mem_irreducibleComponents hv
      rw [h2]
      exact h1.1
    have hveq : v = {η} := by
      rw [← hv.1.closure_genericPoint (isClosed_of_mem_irreducibleComponents v hv),
        hclosedη.closure_eq]
    rw [hveq, Stacks.AlgebraicGeometry.topologicalKrullDim_singleton] at hdimv
    exact absurd hdimv (by decide)
  have hcohp : Order.coheight p = 1 :=
    (TauCeti.AlgebraicGeometry.Scheme.coheight_eq_one_iff_ne_genericPoint
      hdimle).mpr hpne
  have hdim := TauCeti.AlgebraicGeometry.coheight_add_height_eq_topologicalKrullDim K p
  rw [hcohp] at hdim
  have hheight : (Order.height p : WithBot ℕ∞) = 0 := by
    rw [TauCeti.height_eq_topologicalKrullDim_closure_singleton, hpclosed.closure_eq,
      Stacks.AlgebraicGeometry.topologicalKrullDim_singleton]
  rw [hheight] at hdim
  simpa using hdim.symm

include K ρ in
private theorem nodalNorm_isRegular :
    TauCeti.AlgebraicGeometry.IsRegular
      (D.fromSpecResidueField hv.1.genericPoint).normalization := by
  haveI : IsNoetherian (D.fromSpecResidueField hv.1.genericPoint).normalization :=
    nodalNorm_isNoetherian K D ρ v hv
  haveI : IsAffineHom (D.fromSpecResidueField hv.1.genericPoint) := ⟨fun U _ => by
    by_cases h : hv.1.genericPoint ∈ U
    · convert isAffineOpen_top (Spec (D.residueField hv.1.genericPoint)) using 1
      ext s
      simp [Scheme.fromSpecResidueField_apply, h]
    · convert isAffineOpen_bot (Spec (D.residueField hv.1.genericPoint)) using 1
      ext s
      simp [Scheme.fromSpecResidueField_apply, h]⟩
  exact TauCeti.AlgebraicGeometry.IsRegular.of_isNormalScheme_of_topologicalKrullDim_le_one
    (nodalNorm_topologicalKrullDim_le_one K D ρ v hv)

private theorem nodalNorm_smooth :
    Smooth ((D.fromSpecResidueField hv.1.genericPoint).fromNormalization ≫ ρ) := by
  haveI : TauCeti.AlgebraicGeometry.IsRegular
      (D.fromSpecResidueField hv.1.genericPoint).normalization :=
    nodalNorm_isRegular K D ρ v hv
  letI : (D.fromSpecResidueField hv.1.genericPoint).normalization.Over
      (Spec (.of K)) :=
    ⟨(D.fromSpecResidueField hv.1.genericPoint).fromNormalization ≫ ρ⟩
  haveI : IsFinite (D.fromSpecResidueField hv.1.genericPoint).fromNormalization :=
    nodalNorm_isFinite K D ρ v hv
  haveI : LocallyOfFiniteType
      ((D.fromSpecResidueField hv.1.genericPoint).normalization ↘ Spec (.of K)) :=
    inferInstanceAs (LocallyOfFiniteType
      ((D.fromSpecResidueField hv.1.genericPoint).fromNormalization ≫ ρ))
  haveI : ∀ x : (D.fromSpecResidueField hv.1.genericPoint).normalization,
      IsRegularLocalRing
        ((D.fromSpecResidueField hv.1.genericPoint).normalization.presheaf.stalk x) :=
    fun x => TauCeti.AlgebraicGeometry.IsRegular.isRegularLocalRing_stalk x
  exact Scheme.Hom.smooth_of_isRegularLocalRing_stalk
    ((D.fromSpecResidueField hv.1.genericPoint).normalization ↘ Spec (.of K))

private theorem nodalNorm_smoothOfRelativeDimension_one :
    SmoothOfRelativeDimension 1
      ((D.fromSpecResidueField hv.1.genericPoint).fromNormalization ≫ ρ) := by
  haveI : Smooth ((D.fromSpecResidueField hv.1.genericPoint).fromNormalization ≫ ρ) :=
    nodalNorm_smooth K D ρ v hv
  haveI : IsIntegral (D.fromSpecResidueField hv.1.genericPoint).normalization :=
    nodalNorm_isIntegral D v hv
  exact TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_of_topologicalKrullDim_eq
    ((D.fromSpecResidueField hv.1.genericPoint).fromNormalization ≫ ρ)
    (nodalNorm_topologicalKrullDim_eq_one K D ρ v hv)

private theorem nodalNorm_geometricallyConnected :
    GeometricallyConnected
      ((D.fromSpecResidueField hv.1.genericPoint).fromNormalization ≫ ρ) := by
  haveI : IsFinite (D.fromSpecResidueField hv.1.genericPoint).fromNormalization :=
    nodalNorm_isFinite K D ρ v hv
  haveI : IsIntegral (D.fromSpecResidueField hv.1.genericPoint).normalization :=
    nodalNorm_isIntegral D v hv
  haveI : IsNoetherian (D.fromSpecResidueField hv.1.genericPoint).normalization :=
    nodalNorm_isNoetherian K D ρ v hv
  letI : (D.fromSpecResidueField hv.1.genericPoint).normalization.Over (Spec (.of K)) :=
    ⟨(D.fromSpecResidueField hv.1.genericPoint).fromNormalization ≫ ρ⟩
  letI : Algebra K Γ((D.fromSpecResidueField hv.1.genericPoint).normalization, ⊤) :=
    (Scheme.Modules.baseRingToGlobalSections K
      (D.fromSpecResidueField hv.1.genericPoint).normalization).toAlgebra
  haveI : IsProper
      ((D.fromSpecResidueField hv.1.genericPoint).normalization ↘ Spec (.of K)) :=
    inferInstanceAs (IsProper
      ((D.fromSpecResidueField hv.1.genericPoint).fromNormalization ≫ ρ))
  have hΓfin : Module.Finite K
      Γ((D.fromSpecResidueField hv.1.genericPoint).normalization, ⊤) := by
    letI : Module K (Scheme.Modules.Cohomology
        (SheafOfModules.unit
          (D.fromSpecResidueField hv.1.genericPoint).normalization.ringCatSheaf) 0) :=
      Scheme.Modules.cohomologyBaseModule K _
        (SheafOfModules.unit
          (D.fromSpecResidueField hv.1.genericPoint).normalization.ringCatSheaf) 0
    haveI h0 := finiteDimensional_cohomology_of_isProper K _
      (SheafOfModules.unit
        (D.fromSpecResidueField hv.1.genericPoint).normalization.ringCatSheaf) 0
    exact Module.Finite.equiv
      (Scheme.Modules.cohomologyZeroBaseLinearEquiv K
        (D.fromSpecResidueField hv.1.genericPoint).normalization
        (SheafOfModules.unit
          (D.fromSpecResidueField hv.1.genericPoint).normalization.ringCatSheaf))
  haveI : Module.Finite K
      Γ((D.fromSpecResidueField hv.1.genericPoint).normalization, ⊤) := hΓfin
  have hinj : Function.Injective
      ((D.fromSpecResidueField hv.1.genericPoint).normalization.presheaf.germ ⊤
        (genericPoint (D.fromSpecResidueField hv.1.genericPoint).normalization)
        (Set.mem_univ _)) :=
    AlgebraicGeometry.germ_injective_of_isIntegral _ _ (Set.mem_univ _)
  haveI : NoZeroDivisors
      Γ((D.fromSpecResidueField hv.1.genericPoint).normalization, ⊤) := ⟨by
    intro a b hab
    have hmul : ((D.fromSpecResidueField hv.1.genericPoint).normalization.presheaf.germ
        ⊤ (genericPoint (D.fromSpecResidueField hv.1.genericPoint).normalization)
        (Set.mem_univ _) a) *
        ((D.fromSpecResidueField hv.1.genericPoint).normalization.presheaf.germ
          ⊤ (genericPoint (D.fromSpecResidueField hv.1.genericPoint).normalization)
          (Set.mem_univ _) b) = 0 := by
      rw [← map_mul, hab, map_zero]
    rcases mul_eq_zero.mp hmul with h | h
    · exact Or.inl (hinj (by rw [h, map_zero]))
    · exact Or.inr (hinj (by rw [h, map_zero]))⟩
  haveI : IsDomain
      Γ((D.fromSpecResidueField hv.1.genericPoint).normalization, ⊤) :=
    NoZeroDivisors.to_isDomain _
  haveI : Algebra.IsIntegral K
      Γ((D.fromSpecResidueField hv.1.genericPoint).normalization, ⊤) :=
    Algebra.IsIntegral.of_finite K
      Γ((D.fromSpecResidueField hv.1.genericPoint).normalization, ⊤)
  have hbij : Function.Bijective (algebraMap K
      Γ((D.fromSpecResidueField hv.1.genericPoint).normalization, ⊤)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  haveI : IsIso ((Scheme.ΓSpecIso (.of K)).inv ≫
      ((D.fromSpecResidueField hv.1.genericPoint).normalization ↘
        Spec (.of K)).appTop) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    have hfun : ⇑(ConcreteCategory.hom ((Scheme.ΓSpecIso (.of K)).inv ≫
        ((D.fromSpecResidueField hv.1.genericPoint).normalization ↘
          Spec (.of K)).appTop)) =
        ⇑(algebraMap K
          Γ((D.fromSpecResidueField hv.1.genericPoint).normalization, ⊤)) := by
      funext c
      simp only [ConcreteCategory.comp_apply, Scheme.Modules.baseRingToGlobalSections_apply,
        RingHom.algebraMap_toAlgebra]
    rw [hfun]
    exact hbij
  haveI : IsIso
      (((D.fromSpecResidueField hv.1.genericPoint).normalization ↘
        Spec (.of K)).appTop) := by
    have h : ((D.fromSpecResidueField hv.1.genericPoint).normalization ↘
        Spec (.of K)).appTop =
        (Scheme.ΓSpecIso (.of K)).hom ≫ ((Scheme.ΓSpecIso (.of K)).inv ≫
          ((D.fromSpecResidueField hv.1.genericPoint).normalization ↘
            Spec (.of K)).appTop) := by
      rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
    rw [h]
    infer_instance
  exact Stacks.AlgebraicGeometry.geometricallyConnected_of_isIso_appTop
    ((D.fromSpecResidueField hv.1.genericPoint).normalization ↘ Spec (.of K))

include K ρ in
private theorem nodalNorm_coheight_le_one :
    ∀ y : (D.fromSpecResidueField hv.1.genericPoint).normalization,
      Order.coheight y ≤ 1 := by
  intro y
  have h := TauCeti.coheight_le_topologicalKrullDim y
  have hle := nodalNorm_topologicalKrullDim_le_one K D ρ v hv
  exact_mod_cast h.trans hle

include K ρ in
private theorem nodalNorm_dvr :
    ∀ y : CodimensionOnePoint (D.fromSpecResidueField hv.1.genericPoint).normalization,
      IsDiscreteValuationRing
        ((D.fromSpecResidueField hv.1.genericPoint).normalization.presheaf.stalk (y :
          (D.fromSpecResidueField hv.1.genericPoint).normalization)) := by
  intro y
  haveI : Smooth ((D.fromSpecResidueField hv.1.genericPoint).fromNormalization ≫ ρ) :=
    nodalNorm_smooth K D ρ v hv
  letI : (D.fromSpecResidueField hv.1.genericPoint).normalization.Over
      (Spec (.of K)) :=
    ⟨(D.fromSpecResidueField hv.1.genericPoint).fromNormalization ≫ ρ⟩
  haveI : IsFinite (D.fromSpecResidueField hv.1.genericPoint).fromNormalization :=
    nodalNorm_isFinite K D ρ v hv
  haveI : LocallyOfFiniteType
      ((D.fromSpecResidueField hv.1.genericPoint).normalization ↘ Spec (.of K)) :=
    inferInstanceAs (LocallyOfFiniteType
      ((D.fromSpecResidueField hv.1.genericPoint).fromNormalization ≫ ρ))
  haveI : Smooth
      ((D.fromSpecResidueField hv.1.genericPoint).normalization ↘ Spec (.of K)) :=
    inferInstanceAs (Smooth
      ((D.fromSpecResidueField hv.1.genericPoint).fromNormalization ≫ ρ))
  haveI : IsRegularLocalRing
      ((D.fromSpecResidueField hv.1.genericPoint).normalization.presheaf.stalk (y :
        (D.fromSpecResidueField hv.1.genericPoint).normalization)) :=
    TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth
      ((D.fromSpecResidueField hv.1.genericPoint).normalization ↘ Spec (.of K)) (y :
        (D.fromSpecResidueField hv.1.genericPoint).normalization)
  rw [TauCeti.IsRegularLocalRing.isDiscreteValuationRing_iff_ringKrullDim_eq_one,
    AlgebraicGeometry.ringKrullDim_stalk_eq_coheight]
  exact_mod_cast y.2

private theorem nodalNorm_fromNormalization_genericPoint :
    letI := nodalNorm_isIntegral D v hv
    (D.fromSpecResidueField hv.1.genericPoint).fromNormalization
      (genericPoint (D.fromSpecResidueField hv.1.genericPoint).normalization) =
        hv.1.genericPoint := by
  set η : D := hv.1.genericPoint with hηdef
  set g := D.fromSpecResidueField η with hgdef
  haveI : IsIntegral g.normalization := nodalNorm_isIntegral D v hv
  have hgen : IsGenericPoint (g.toNormalization default) Set.univ := by
    have hd := g.toNormalization.denseRange
    rw [IsGenericPoint]
    have hrange : Set.range ⇑g.toNormalization.base = {g.toNormalization default} := by
      ext y
      constructor
      · rintro ⟨s, rfl⟩
        rw [Set.mem_singleton_iff]
        congr 1
        exact Subsingleton.elim s default
      · intro hy
        rw [Set.mem_singleton_iff] at hy
        exact ⟨default, hy.symm⟩
    rw [← hrange]
    exact hd.closure_range
  have h1 : g.toNormalization default = genericPoint g.normalization :=
    hgen.eq (genericPoint_spec _)
  rw [← h1, ← Scheme.Hom.comp_apply, Scheme.Hom.toNormalization_fromNormalization]
  exact Scheme.fromSpecResidueField_apply η default

private theorem nodalNorm_branchFinset_exists :
    ∃ B : Finset (CodimensionOnePoint
        (D.fromSpecResidueField hv.1.genericPoint).normalization),
      (∀ y ∈ B, IsClosed
        ({(y : (D.fromSpecResidueField hv.1.genericPoint).normalization)} :
          Set (D.fromSpecResidueField hv.1.genericPoint).normalization)) ∧
      (∀ y : CodimensionOnePoint (D.fromSpecResidueField hv.1.genericPoint).normalization,
        y ∈ B ↔ (D.fromSpecResidueField hv.1.genericPoint).fromNormalization (y :
          (D.fromSpecResidueField hv.1.genericPoint).normalization) ∉ ρ.smoothLocus) ∧
      (B.card : ℤ) =
        ({x : (D.fromSpecResidueField hv.1.genericPoint).normalization |
          (D.fromSpecResidueField hv.1.genericPoint).fromNormalization x ∉
            ρ.smoothLocus}.ncard : ℤ) := by
  classical
  set η : D := hv.1.genericPoint with hηdef
  set g := D.fromSpecResidueField η with hgdef
  set ν := g.fromNormalization with hνdef
  haveI : IsFinite ν := nodalNorm_isFinite K D ρ v hv
  haveI : IsIntegral g.normalization := nodalNorm_isIntegral D v hv
  haveI : IsNoetherian g.normalization := nodalNorm_isNoetherian K D ρ v hv
  have hνξ : ν (genericPoint g.normalization) = η := by
    have hgen : IsGenericPoint (g.toNormalization default) Set.univ := by
      have hd := g.toNormalization.denseRange
      rw [IsGenericPoint]
      have hrange : Set.range ⇑g.toNormalization.base =
          {g.toNormalization default} := by
        ext y
        constructor
        · rintro ⟨s, rfl⟩
          rw [Set.mem_singleton_iff]
          congr 1
          exact Subsingleton.elim s default
        · intro hy
          rw [Set.mem_singleton_iff] at hy
          exact ⟨default, hy.symm⟩
      rw [← hrange]
      exact hd.closure_range
    have h1 : g.toNormalization default = genericPoint g.normalization :=
      hgen.eq (genericPoint_spec _)
    rw [← h1, ← Scheme.Hom.comp_apply, Scheme.Hom.toNormalization_fromNormalization]
    exact Scheme.fromSpecResidueField_apply η default
  have hηsmooth : η ∈ ρ.smoothLocus := nodalNorm_genericPoint_smooth K D ρ v hv
  have hfin : {x : g.normalization | ν x ∉ ρ.smoothLocus}.Finite := by
    letI : D.Over (Spec (.of K)) := ⟨ρ⟩
    haveI : IsProper (D ↘ Spec (.of K)) := inferInstanceAs (IsProper ρ)
    have hcompl : (((ρ.smoothLocus : Set D))ᶜ).Finite :=
      Scheme.finite_compl_smoothLocus D
        (PrestableFamily.atWorstNodalOfRelativeDimensionOne (f := ρ))
    have heq : {x : g.normalization | ν x ∉ ρ.smoothLocus} =
        ν ⁻¹' ((ρ.smoothLocus : Set D)ᶜ) := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_preimage, SetLike.mem_coe, Set.mem_compl_iff]
    rw [heq]
    exact ν.finite_preimage hcompl
  have hne : ∀ x : g.normalization, ν x ∉ ρ.smoothLocus →
      x ≠ genericPoint g.normalization := by
    intro x hx hxe
    apply hx
    rw [hxe, hνξ]
    exact hηsmooth
  have hcoh : ∀ x : g.normalization, ν x ∉ ρ.smoothLocus → Order.coheight x = 1 :=
    fun x hx => (TauCeti.AlgebraicGeometry.Scheme.coheight_eq_one_iff_ne_genericPoint
      (nodalNorm_topologicalKrullDim_le_one K D ρ v hv)).mpr (hne x hx)
  refine ⟨hfin.toFinset.subtype (fun x => Order.coheight x = 1), ?_, ?_, ?_⟩
  · intro y _
    rw [← closure_eq_iff_isClosed]
    apply Set.Subset.antisymm _ subset_closure
    intro z hz
    rw [Set.mem_singleton_iff]
    by_contra hne'
    have hsp : (y : g.normalization) ⤳ z := specializes_iff_mem_closure.mpr hz
    have hlt := Stacks.AlgebraicGeometry.coheight_lt_coheight_of_specializes
      g.normalization hsp (Ne.symm hne')
    have h1 : Order.coheight (y : g.normalization) = 1 := y.2
    have hle := nodalNorm_coheight_le_one K D ρ v hv z
    rw [h1] at hlt
    exact (not_lt_of_ge hle) hlt
  · intro y
    constructor
    · intro hy
      exact (hfin.mem_toFinset).mp (Finset.mem_subtype.mp hy)
    · intro hy
      exact Finset.mem_subtype.mpr ((hfin.mem_toFinset).mpr hy)
  · have hall : ∀ x ∈ hfin.toFinset, Order.coheight x = 1 := by
      intro x hx
      exact hcoh x ((hfin.mem_toFinset).mp hx)
    calc ((hfin.toFinset.subtype (fun x => Order.coheight x = 1)).card : ℤ)
        = (hfin.toFinset.card : ℤ) := by
          congr 1
          rw [Finset.card_subtype, Finset.filter_eq_self.mpr hall]
      _ = ({x : g.normalization | ν x ∉ ρ.smoothLocus}.ncard : ℤ) := by
          congr 1
          exact (Set.ncard_eq_toFinset_card _ hfin).symm

end NodalNormSetup

/-- Adjunction formula for the relative dualizing line of a prestable curve over an
algebraically closed field: its pullback to the normalization of an irreducible component
`v` has Euler-characteristic degree `2 g(C_v) - 2 + #(node branches on C_v)`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree"]
theorem nodal_dualizing_pullback_component_degree
    (K : Type u) [Field K] [IsAlgClosed K]
    (D : Scheme.{u}) (ρ : D ⟶ Spec (.of K)) [PrestableFamily ρ]
    (v : Set D) (hv : v ∈ irreducibleComponents D) :
    let g := D.fromSpecResidueField hv.1.genericPoint
    let ν := g.fromNormalization
    letI : g.normalization.Over (Spec (.of K)) := ⟨ν ≫ ρ⟩
    letI : FiniteDimensional K
        (Scheme.Modules.Cohomology (InvertibleSheaf.trivial g.normalization).obj 1) :=
      finiteDimensional_cohomology_one_normalization_fromSpecResidueField K ρ hv.1.genericPoint
    let ω := (schemeNodalDualizingDescent (𝟙 (Spec (.of K))) ρ ρ (Category.comp_id ρ)).1
    InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback ν).obj ω) =
      2 * (g.normalization.genus K : ℤ) - 2 +
        ({x : g.normalization | ν x ∉ ρ.smoothLocus}.ncard : ℤ) := by
  classical
  set η : D := hv.1.genericPoint with hηdef
  set g := D.fromSpecResidueField η with hgdef
  set ν := g.fromNormalization with hνdef
  set ω := (schemeNodalDualizingDescent (𝟙 (Spec (.of K))) ρ ρ
    (Category.comp_id ρ)).1 with hωdef
  haveI : IsFinite ν := nodalNorm_isFinite K D ρ v hv
  haveI : IsIntegral g.normalization := nodalNorm_isIntegral D v hv
  haveI : IsNoetherian g.normalization := nodalNorm_isNoetherian K D ρ v hv
  letI : g.normalization.Over (Spec (.of K)) := ⟨ν ≫ ρ⟩
  haveI : IsProper (g.normalization ↘ Spec (.of K)) :=
    inferInstanceAs (IsProper (ν ≫ ρ))
  haveI : SmoothOfRelativeDimension 1 (ν ≫ ρ) :=
    nodalNorm_smoothOfRelativeDimension_one K D ρ v hv
  haveI : SmoothOfRelativeDimension 1 (g.normalization ↘ Spec (.of K)) :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (ν ≫ ρ))
  haveI : GeometricallyConnected (ν ≫ ρ) :=
    nodalNorm_geometricallyConnected K D ρ v hv
  haveI : GeometricallyConnected (g.normalization ↘ Spec (.of K)) :=
    inferInstanceAs (GeometricallyConnected (ν ≫ ρ))
  haveI : ∀ y : CodimensionOnePoint g.normalization,
      IsDiscreteValuationRing (g.normalization.presheaf.stalk
        (y : g.normalization)) :=
    nodalNorm_dvr K D ρ v hv
  haveI : FiniteDimensional K
      (Scheme.Modules.Cohomology (InvertibleSheaf.trivial g.normalization).obj 1) :=
    finiteDimensional_cohomology_one_normalization_fromSpecResidueField
      K ρ hv.1.genericPoint
  obtain ⟨B, hBclosed, hBmem, hBcard⟩ :=
    nodalNorm_branchFinset_exists K D ρ v hv
  have hcoh : ∀ y : g.normalization, Order.coheight y ≤ 1 :=
    nodalNorm_coheight_le_one K D ρ v hv
  have hIso : ((InvertibleSheaf.pullback ν).obj ω).obj ≅
      (InvertibleSheaf.tensorProduct
        (InvertibleSheaf.relativeDifferentials K g.normalization)
        (SchemeWeilDivisor.toInvertibleSheaf hcoh
          (∑ x ∈ B, WeilDivisor.ofPoint x))).obj := by
    haveI : IsOpenImmersion ((ν ⁻¹ᵁ ρ.smoothLocus).ι ≫ ν) := by
      haveI : IsOpenImmersion (ν ∣_ ρ.smoothLocus) :=
        componentNormalization_isOpenImmersion_smoothLocus K D ρ v hv
      rw [← morphismRestrict_ι]
      infer_instance
    haveI : Nonempty (ν ⁻¹ᵁ ρ.smoothLocus : g.normalization.Opens) :=
      ⟨⟨genericPoint g.normalization, by
        change ν (genericPoint g.normalization) ∈ ρ.smoothLocus
        have hνξ : ν (genericPoint g.normalization) = η :=
          nodalNorm_fromNormalization_genericPoint D v hv
        rw [hνξ]
        exact nodalNorm_genericPoint_smooth K D ρ v hv⟩⟩
    exact (nonempty_pullback_iso_twist_of_system ρ ω
      (nonempty_dualizingDifferentialSystem ρ).some ν rfl hcoh B hBmem).some
  have hEq := eulerDegree_of_iso_tensor_canonical_weilSum K g.normalization
    hcoh B hBclosed ((InvertibleSheaf.pullback ν).obj ω) hIso
  rw [hBcard] at hEq
  exact hEq
end HodgeAtoms
