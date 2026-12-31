module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.EquivariantFirstChernClassChild3
public import HodgeAtoms.Nodes.«def».«def».«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.holomorphic_exterior_bundle.smooth_section_identification.concept_underlying_real_smooth_vector_bundle
public import TauCeti.Topology.VectorBundle.Core.Basic
public import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.singular_cohomology_ulift_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.singular_cohomology_ulift_equiv.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.kunneth_map_bijective.finite_projective_cohomology_kunneth.topological_power_gysin_complex_thom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.kunneth_map_bijective.finite_projective_cohomology_kunneth.topological_power_gysin_thom_transfer
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.kunneth_map_bijective.finite_projective_cohomology_kunneth.topological_power_gysin_euler_thom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fixed_point_restrictions.exceptional_fixed_point_restriction.complex_fibre_cohomology_coefficient
import SymplecticGeometry.AlgebraicTopology.Cohomology.PairChangeOfCoefficients
import TauCeti.Topology.VectorBundle.Orientation.ThomClass
import TauCeti.Topology.VectorBundle.EulerClass
import TauCeti.Topology.VectorBundle.Orientation.FiberwiseEquiv
import TauCeti.Topology.VectorBundle.Orientation.Complex.Basic

public noncomputable section

open CategoryTheory Bundle
open scoped Bundle

namespace HodgeAtoms

/-- The Euler class of the constant complex orientation on the underlying real
point-indexed core of a complex line bundle `P` is the integral line first Chern
class of `P`: the core bundle and `P` are isomorphic oriented real bundles via
the point-indexed fiber equivalences. -/
theorem pointIndexedCoreOrientation_eulerClass_eq_lineFirstChernClass {B : Type}
    [TopologicalSpace B] (P : B → Type)
    [∀ b, AddCommGroup (P b)] [∀ b, Module ℂ (P b)] [∀ b, TopologicalSpace (P b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ P)] [FiberBundle ℂ P] [VectorBundle ℂ ℂ P]
    (o : TauCeti.VectorBundleOrientation ℂ
      (HodgeAtoms.underlyingRealVectorBundleCore (E := ℂ) (F := ℂ)
        (TauCeti.pointIndexedCore ℂ ℂ P)).Fiber (Fin 2))
    (ho : ∀ b, o b = Complex.basisOneI.orientation)
    (hd : Module.finrank ℝ ℂ = 1 + 1) :
    o.eulerClass hd = TauCeti.lineFirstChernClass ℂ P (Module.finrank_self ℂ) := by
  classical
  letI : VectorBundle ℝ ℂ P := VectorBundle.restrictScalars ℝ ℂ ℂ P
  let Zc := TauCeti.pointIndexedCore ℂ ℂ P
  let Zr := HodgeAtoms.underlyingRealVectorBundleCore (E := ℂ) (F := ℂ) Zc
  have hA : ∀ hF : 2 * Module.finrank ℂ ℂ = 2,
      Orientation.reindex ℝ ℂ (finCongr hF) (TauCeti.complexOrientation ℂ) =
        Complex.basisOneI.orientation := by
    intro hF
    rw [Module.Basis.complexOrientation_eq (Module.finBasis ℂ ℂ)]
    rw [← Orientation.reindex_trans, ← Module.Basis.orientation_reindex]
    have hfin : Module.finrank ℂ ℂ = 1 := Module.finrank_self ℂ
    set c : ℂ := Module.finBasis ℂ ℂ ⟨0, by rw [hfin]; norm_num⟩ with hc_def
    have hc : c ≠ 0 := (Module.finBasis ℂ ℂ).ne_zero _
    set f : ℂ ≃ₗ[ℝ] ℂ := (LinearEquiv.smulOfNeZero ℂ ℂ c hc).restrictScalars ℝ with hf_def
    have hval : ∀ (i : Fin (Module.finrank ℂ ℂ)) (k : Fin 2),
        (Module.finBasis ℂ ℂ).complexToReal (i, k) =
          Complex.basisOneI k • (Module.finBasis ℂ ℂ) i := by
      intro i k
      have h := congrFun
        (Module.Basis.coe_complexToReal_reindex_complexRealIndexEquiv (Module.finBasis ℂ ℂ))
        (TauCeti.complexRealIndexEquiv _ (i, k))
      simpa [Module.Basis.reindex_apply,
        TauCeti.complexToRealFamily_complexRealIndexEquiv] using h
    have hbasis : (Module.finBasis ℂ ℂ).complexToReal.reindex
          ((TauCeti.complexRealIndexEquiv _).trans (finCongr hF)) =
        Complex.basisOneI.map f := by
      apply Module.Basis.eq_of_apply_eq
      intro j
      have hesymm : ((TauCeti.complexRealIndexEquiv (Module.finrank ℂ ℂ)).trans
          (finCongr hF)).symm j =
          (⟨0, by rw [hfin]; norm_num⟩, j) := by
        rw [Equiv.symm_apply_eq]
        apply Fin.ext
        simp [TauCeti.complexRealIndexEquiv_apply_val]
      rw [Module.Basis.reindex_apply, hesymm, hval, Module.Basis.map_apply]
      simp only [hf_def, LinearEquiv.restrictScalars_apply, LinearEquiv.smulOfNeZero_apply,
        smul_eq_mul, ← hc_def]
      exact mul_comm _ _
    rw [hbasis, Module.Basis.orientation_map]
    refine (Orientation.map_eq_iff_det_pos _ f ?_).2 ?_
    · simp [Complex.finrank_real_complex]
    · have hf : (f : ℂ →ₗ[ℝ] ℂ) = Algebra.lmul ℝ ℂ c := by
        ext v
        simp [hf_def, smul_eq_mul]
      rw [hf, ← Algebra.norm_apply, Algebra.norm_complex_apply]
      exact Complex.normSq_pos.2 hc
  set φ : ∀ b, Zr.Fiber b ≃L[ℝ] P b := fun b =>
    { toLinearEquiv :=
        (TauCeti.pointIndexedCoreFiberEquiv ℂ ℂ P b).toLinearEquiv.restrictScalars ℝ
      continuous_toFun := (TauCeti.pointIndexedCoreFiberEquiv ℂ ℂ P b).continuous
      continuous_invFun := (TauCeti.pointIndexedCoreFiberEquiv ℂ ℂ P b).symm.continuous }
    with hφdef
  have hφcont : Continuous (fun v : Bundle.TotalSpace ℂ Zr.Fiber =>
      (⟨v.proj, φ v.proj v.snd⟩ : Bundle.TotalSpace ℂ P)) := by
    have heq : (fun v : Bundle.TotalSpace ℂ Zr.Fiber =>
        (⟨v.proj, φ v.proj v.snd⟩ : Bundle.TotalSpace ℂ P)) =
        TauCeti.pointIndexedCoreHomeomorph ℂ ℂ P := by
      funext v
      exact (TauCeti.pointIndexedCoreHomeomorph_apply ℂ ℂ P v).symm
    rw [heq]
    exact (TauCeti.pointIndexedCoreHomeomorph ℂ ℂ P).continuous
  have hmap : ∀ b, Orientation.map (Fin 2) (φ b).toLinearEquiv (o b) =
      (TauCeti.VectorBundleOrientation.reindex
        (finCongr (show 2 * Module.finrank ℂ ℂ = 2 * 0 + 2 by
          simp [Module.finrank_self]))
        (TauCeti.VectorBundleOrientation.complex ℂ P)) b := by
    intro b
    haveI : (trivializationAt ℂ P b).IsLinear ℝ :=
      Bundle.Trivialization.isLinear_restrictScalars ℝ ℂ _
    haveI : FiniteDimensional ℂ (P b) := VectorBundle.finiteDimensional ℂ ℂ P b
    have hb : b ∈ (trivializationAt ℂ P b).baseSet :=
      FiberBundle.mem_baseSet_trivializationAt' b
    have hE : 2 * Module.finrank ℂ (P b) = 2 := by
      rw [VectorBundle.finrank_eq ℂ ℂ P b, Module.finrank_self]
    have hF : 2 * Module.finrank ℂ ℂ = 2 := by rw [Module.finrank_self]
    have h1 := Trivialization.mapOrientation_complexOrientation
      (trivializationAt ℂ P b) hb hE hF
    rw [Trivialization.mapOrientation_apply, hA hF] at h1
    have hφb : (φ b).toLinearEquiv =
        ((trivializationAt ℂ P b).linearEquivAt ℝ b hb).symm := by
      ext v
      calc (φ b).toLinearEquiv v
          = (TauCeti.pointIndexedCoreFiberEquiv ℂ ℂ P b) v := rfl
        _ = (trivializationAt ℂ P b).symm b v :=
            TauCeti.pointIndexedCoreFiberEquiv_apply ℂ ℂ P b v
        _ = ((trivializationAt ℂ P b).linearEquivAt ℝ b hb).symm v :=
            (Bundle.Trivialization.linearEquivAt_symm_apply _ b hb v).symm
    calc Orientation.map (Fin 2) (φ b).toLinearEquiv (o b)
        = Orientation.map (Fin 2) ((trivializationAt ℂ P b).linearEquivAt ℝ b hb).symm
            Complex.basisOneI.orientation := by
          rw [ho b, hφb] <;> rfl
      _ = Orientation.map (Fin 2) ((trivializationAt ℂ P b).linearEquivAt ℝ b hb).symm
            (Orientation.map (Fin 2) ((trivializationAt ℂ P b).linearEquivAt ℝ b hb)
              (Orientation.reindex ℝ (P b) (finCongr hE)
                (TauCeti.complexOrientation (P b)))) := by rw [h1]
      _ = Orientation.reindex ℝ (P b) (finCongr hE)
            (TauCeti.complexOrientation (P b)) :=
          Orientation.map_map_symm _ _
      _ = (TauCeti.VectorBundleOrientation.reindex
            (finCongr (show 2 * Module.finrank ℂ ℂ = 2 * 0 + 2 by
              simp [Module.finrank_self]))
            (TauCeti.VectorBundleOrientation.complex ℂ P)) b := by
          rw [TauCeti.VectorBundleOrientation.reindex_apply,
            TauCeti.VectorBundleOrientation.complex_apply, ← Orientation.reindex_trans]
          congr 1 <;> (apply Equiv.ext; intro j; apply Fin.ext; rfl)
  rw [TauCeti.lineFirstChernClass_def, TauCeti.complexEulerClass_def]
  exact TauCeti.VectorBundleOrientation.eulerClass_eq_of_fiberwise
    (TauCeti.VectorBundleOrientation.reindex
      (finCongr (show 2 * Module.finrank ℂ ℂ = 2 * 0 + 2 by
        simp [Module.finrank_self]))
      (TauCeti.VectorBundleOrientation.complex ℂ P)) hd o hd hφcont hmap

/-- The two integral linear structures induce the same relative cohomology classes. -/
private theorem integralLinearCongr_eq_of_heq
    (e₀ : (Linear.preadditiveIntLinear : Linear ℤ (ModuleCat.{0} ℤ)) = ModuleCat.instLinear)
    (n : ℕ) : ∀ (T : TopPair.{0})
      (a : @TopPair.singularCohomology (ModuleCat.{0} ℤ) _ _ _ T
        (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ Int.instCommRing.toRing Linear.preadditiveIntLinear
        (ModuleCat.of ℤ (ULift.{0} ℤ)) n)
      (c : @TopPair.singularCohomology (ModuleCat.{0} ℤ) _ _ _ T
        (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ Int.instCommRing.toRing ModuleCat.instLinear
        (ModuleCat.of ℤ (ULift.{0} ℤ)) n),
      HEq a c → TopPair.singularCohomologyLinearCongr e₀ _ _ _ _ a = c := by
    intro T a c h
    have gen : ∀ (L : Linear ℤ (ModuleCat.{0} ℤ)) (e : L = ModuleCat.instLinear)
        (a : @TopPair.singularCohomology (ModuleCat.{0} ℤ) _ _ _ T
          (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ Int.instCommRing.toRing L
          (ModuleCat.of ℤ (ULift.{0} ℤ)) n)
        (c : @TopPair.singularCohomology (ModuleCat.{0} ℤ) _ _ _ T
          (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ Int.instCommRing.toRing ModuleCat.instLinear
          (ModuleCat.of ℤ (ULift.{0} ℤ)) n),
        HEq a c → TopPair.singularCohomologyLinearCongr e _ _ _ _ a = c := by
      intro L e a c h
      subst e
      obtain rfl := eq_of_heq h
      simp only [TopPair.singularCohomologyLinearCongr_refl, LinearEquiv.refl_apply]
    exact gen _ _ _ _ h

/-- Equality of two relative pullbacks is preserved by coefficient change. -/
private theorem coefficientChange_preserves_pullback_eq
    {k k' : Type} [CommRing k] [CommRing k'] (φ : k →+* k')
    {P Q T : TopPair.{0}} (f : P ⟶ Q) (g : P ⟶ T) (d : ℕ)
    (a : Q.singularCohomology (ModuleCat.of k (ULift.{0} k)) k
      (ModuleCat.of k (ULift.{0} k)) d)
    (c : T.singularCohomology (ModuleCat.of k (ULift.{0} k)) k
      (ModuleCat.of k (ULift.{0} k)) d)
    (h : TopPair.singularCohomologyMap f d a = TopPair.singularCohomologyMap g d c) :
    TopPair.singularCohomologyMap (R := ModuleCat.of k' k') (k := k')
        (M := ModuleCat.of k' k') f d (((singularRelativeCoefficientChange φ Q).1.2 d).hom a) =
      TopPair.singularCohomologyMap (R := ModuleCat.of k' k') (k := k')
        (M := ModuleCat.of k' k') g d (((singularRelativeCoefficientChange φ T).1.2 d).hom c) := by
  exact (singularRelativeCoefficientChange_singularCohomologyMap_apply φ f d a).symm.trans
    ((congrArg (fun x => ((singularRelativeCoefficientChange φ P).1.2 d).hom x) h).trans
      (singularRelativeCoefficientChange_singularCohomologyMap_apply φ g d c))

/-- Restriction of an integral Thom class in the actual fibre dimension. -/
private theorem orientedThomClass_fiber_finrank
    {B F : Type} [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : B → Type} [TopologicalSpace (Bundle.TotalSpace F E)]
    [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
    [FiberBundle F E] [VectorBundle ℝ F E] {n : ℕ}
    (o : TauCeti.VectorBundleOrientation F E (Fin (n + 1)))
    (hd : Module.finrank ℝ F = n + 1)
    (e : Trivialization F (π F E)) [e.IsLinear ℝ] {b : B} (hb : b ∈ e.baseSet) :
    TopPair.singularCohomologyMap (TauCeti.fiberThomPairMap F E b) (Module.finrank ℝ F)
        (hd ▸ o.thomClass hd) =
      TopPair.singularCohomologyMap (e.continuousLinearEquivAt ℝ b hb).complZeroPairIso.hom
        (Module.finrank ℝ F) (hd ▸ (e.mapOrientation (Fin (n + 1)) hb (o b)).localCohomologyClass hd) := by
  have h := o.singularCohomologyMap_fiberThomPairMap_thomClass hd e hb
  have htransport : ∀ {d : ℕ} (h : Module.finrank ℝ F = d)
      (a : (TauCeti.thomPair F E).singularCohomology
        (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) d)
      (c : (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of F))).singularCohomology
        (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) d),
      TopPair.singularCohomologyMap (TauCeti.fiberThomPairMap F E b) d a =
        TopPair.singularCohomologyMap (e.continuousLinearEquivAt ℝ b hb).complZeroPairIso.hom d c →
      TopPair.singularCohomologyMap (TauCeti.fiberThomPairMap F E b) _ (h ▸ a) =
        TopPair.singularCohomologyMap (e.continuousLinearEquivAt ℝ b hb).complZeroPairIso.hom _ (h ▸ c) := by
    intro d h a c hEq
    subst d
    exact hEq
  exact htransport hd _ _ h

/-- Equal pullbacks with `ULift ℤ` as both coefficient objects remain equal under
the change of integral linear structure. -/
private theorem integralLinearCongr_preserves_pullback_eq
    (L : Linear ℤ (ModuleCat.{0} ℤ)) (e₀ : L = ModuleCat.instLinear)
    {P Q T : TopPair.{0}} (f : P ⟶ Q) (g : P ⟶ T) (n : ℕ)
    (a : @TopPair.singularCohomology (ModuleCat.{0} ℤ) _ _ _ Q
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ Int.instCommRing.toRing L
      (ModuleCat.of ℤ (ULift.{0} ℤ)) n)
    (c : @TopPair.singularCohomology (ModuleCat.{0} ℤ) _ _ _ T
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ Int.instCommRing.toRing L
      (ModuleCat.of ℤ (ULift.{0} ℤ)) n)
    (a' : @TopPair.singularCohomology (ModuleCat.{0} ℤ) _ _ _ Q
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ Int.instCommRing.toRing ModuleCat.instLinear
      (ModuleCat.of ℤ (ULift.{0} ℤ)) n)
    (c' : @TopPair.singularCohomology (ModuleCat.{0} ℤ) _ _ _ T
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ Int.instCommRing.toRing ModuleCat.instLinear
      (ModuleCat.of ℤ (ULift.{0} ℤ)) n)
    (ha : HEq a a') (hc : HEq c c')
    (h : (@TopPair.singularCohomologyMap (ModuleCat.{0} ℤ) _ _ _
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ Int.instCommRing.toRing L
      (ModuleCat.of ℤ (ULift.{0} ℤ)) _ _ f n) a =
      (@TopPair.singularCohomologyMap (ModuleCat.{0} ℤ) _ _ _
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ Int.instCommRing.toRing L
      (ModuleCat.of ℤ (ULift.{0} ℤ)) _ _ g n) c) :
    (@TopPair.singularCohomologyMap (ModuleCat.{0} ℤ) _ _ _
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ Int.instCommRing.toRing ModuleCat.instLinear
      (ModuleCat.of ℤ (ULift.{0} ℤ)) _ _ f n) a' =
    (@TopPair.singularCohomologyMap (ModuleCat.{0} ℤ) _ _ _
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ Int.instCommRing.toRing ModuleCat.instLinear
      (ModuleCat.of ℤ (ULift.{0} ℤ)) _ _ g n) c' := by
  subst L
  have ha' := eq_of_heq ha
  have hc' := eq_of_heq hc
  subst a'
  subst c'
  exact h

/-- The underlying integral cohomology class is unchanged by the linear instance. -/
private theorem integralCohomology_heq (P : TopPair.{0}) (n : ℕ)
    (a : @TopPair.singularCohomology (ModuleCat.{0} ℤ) _ _ _ P
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ Int.instCommRing.toRing Linear.preadditiveIntLinear
      (ModuleCat.of ℤ (ULift.{0} ℤ)) n) :
    HEq a (show @TopPair.singularCohomology (ModuleCat.{0} ℤ) _ _ _ P
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ Int.instCommRing.toRing ModuleCat.instLinear
      (ModuleCat.of ℤ (ULift.{0} ℤ)) n from a) := HEq.rfl

/-- The integral fibre restriction in the module category linear structure. -/
private theorem orientedThomClass_fiber_instLinear
    {B F : Type} [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : B → Type} [TopologicalSpace (Bundle.TotalSpace F E)]
    [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
    [FiberBundle F E] [VectorBundle ℝ F E] {n : ℕ}
    (o : TauCeti.VectorBundleOrientation F E (Fin (n + 1)))
    (hd : Module.finrank ℝ F = n + 1)
    (e : Trivialization F (π F E)) [e.IsLinear ℝ] {b : B} (hb : b ∈ e.baseSet)
    (ω : Orientation ℝ F (Fin (n + 1))) (hω : e.mapOrientation (Fin (n + 1)) hb (o b) = ω)
    (α : @TopPair.singularCohomology (ModuleCat.{0} ℤ) _ _ _ (TauCeti.thomPair F E)
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ Int.instCommRing.toRing ModuleCat.instLinear
      (ModuleCat.of ℤ (ULift.{0} ℤ)) (Module.finrank ℝ F))
    (β : @TopPair.singularCohomology (ModuleCat.{0} ℤ) _ _ _
      (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of F)))
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ Int.instCommRing.toRing ModuleCat.instLinear
      (ModuleCat.of ℤ (ULift.{0} ℤ)) (Module.finrank ℝ F))
    (hα : HEq (hd ▸ o.thomClass hd) α) (hβ : HEq (hd ▸ ω.localCohomologyClass hd) β) :
    letI : Linear ℤ (ModuleCat.{0} ℤ) := ModuleCat.instLinear
    TopPair.singularCohomologyMap (R := ModuleCat.of ℤ (ULift.{0} ℤ))
      (k := ℤ) (M := ModuleCat.of ℤ (ULift.{0} ℤ)) (TauCeti.fiberThomPairMap F E b) _ α =
    TopPair.singularCohomologyMap (R := ModuleCat.of ℤ (ULift.{0} ℤ))
      (k := ℤ) (M := ModuleCat.of ℤ (ULift.{0} ℤ))
      (e.continuousLinearEquivAt ℝ b hb).complZeroPairIso.hom _ β := by
  let Q := TopPair.ofSubset ({0}ᶜ : Set (TopCat.of F))
  let g := (e.continuousLinearEquivAt ℝ b hb).complZeroPairIso.hom
  let γ : Q.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) (Module.finrank ℝ F) := hd ▸ ω.localCohomologyClass hd
  let e₀ : (Linear.preadditiveIntLinear : Linear ℤ (ModuleCat.{0} ℤ)) = ModuleCat.instLinear := Subsingleton.elim _ _
  have hfib : TopPair.singularCohomologyMap (TauCeti.fiberThomPairMap F E b) _
      (hd ▸ o.thomClass hd) = TopPair.singularCohomologyMap g _ γ := by
    have h := orientedThomClass_fiber_finrank o hd e hb
    rw [hω] at h
    exact h
  exact integralLinearCongr_preserves_pullback_eq _ e₀
    (TauCeti.fiberThomPairMap F E b) g (Module.finrank ℝ F)
    (hd ▸ o.thomClass hd) γ α β hα hβ hfib

/-- The coefficient-changed Thom class restricts to the changed local orientation class. -/
private theorem coefficientChangedThomClass_fiber
    {B F : Type} [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : B → Type} [TopologicalSpace (Bundle.TotalSpace F E)]
    [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
    [FiberBundle F E] [VectorBundle ℝ F E] {n : ℕ}
    (o : TauCeti.VectorBundleOrientation F E (Fin (n + 1)))
    (hd : Module.finrank ℝ F = n + 1)
    (e : Trivialization F (π F E)) [e.IsLinear ℝ] {b : B} (hb : b ∈ e.baseSet)
    (ω : Orientation ℝ F (Fin (n + 1))) (hω : e.mapOrientation (Fin (n + 1)) hb (o b) = ω)
    (α : @TopPair.singularCohomology (ModuleCat.{0} ℤ) _ _ _ (TauCeti.thomPair F E)
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ Int.instCommRing.toRing ModuleCat.instLinear
      (ModuleCat.of ℤ (ULift.{0} ℤ)) (Module.finrank ℝ F))
    (β : @TopPair.singularCohomology (ModuleCat.{0} ℤ) _ _ _
      (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of F)))
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ Int.instCommRing.toRing ModuleCat.instLinear
      (ModuleCat.of ℤ (ULift.{0} ℤ)) (Module.finrank ℝ F))
    (hα : HEq (hd ▸ o.thomClass hd) α) (hβ : HEq (hd ▸ ω.localCohomologyClass hd) β)
    (G : (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of F))).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (Module.finrank ℝ F))
    (hG : ((singularRelativeCoefficientChange (Int.castRingHom ℂ)
      (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of F)))).1.2 (Module.finrank ℝ F)).hom β = G) :
    TopPair.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
      (TauCeti.fiberThomPairMap F E b) (Module.finrank ℝ F)
      (((singularRelativeCoefficientChange (Int.castRingHom ℂ) (TauCeti.thomPair F E)).1.2
        (Module.finrank ℝ F)).hom α) =
    TopPair.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
      (e.continuousLinearEquivAt ℝ b hb).complZeroPairIso.hom (Module.finrank ℝ F) G := by
  let g := (e.continuousLinearEquivAt ℝ b hb).complZeroPairIso.hom
  letI : Linear ℤ (ModuleCat.{0} ℤ) := ModuleCat.instLinear
  have hfib := orientedThomClass_fiber_instLinear o hd e hb ω hω α β hα hβ
  refine (coefficientChange_preserves_pullback_eq (Int.castRingHom ℂ)
    (TauCeti.fiberThomPairMap F E b) g (Module.finrank ℝ F) α β hfib).trans ?_
  exact congrArg (fun x => TopPair.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
    (M := ModuleCat.of ℂ ℂ) g (Module.finrank ℝ F) x) hG

/-- On `(ℂ, ℂ ∖ {0})` in degree two, coefficient change sends the integral
orientation class to the determinant-signed finrank-equivalence generator. -/
private theorem changedComplexLocal_eq
    (e₀ : (Linear.preadditiveIntLinear : Linear ℤ (ModuleCat.{0} ℤ)) = ModuleCat.instLinear)
    (β : @TopPair.singularCohomology (ModuleCat.{0} ℤ) _ _ _
      (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of ℂ)))
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ Int.instCommRing.toRing ModuleCat.instLinear
      (ModuleCat.of ℤ (ULift.{0} ℤ)) (Module.finrank ℝ ℂ))
    (hβ : HEq (((show Module.finrank ℝ ℂ = 1 + 1 from Complex.finrank_real_complex) ▸
      Complex.orientation.localCohomologyClass Complex.finrank_real_complex) :
      (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of ℂ))).singularCohomology
        (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ))
        (Module.finrank ℝ ℂ)) β) :
    ((singularRelativeCoefficientChange (Int.castRingHom ℂ)
      (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of ℂ)))).1.2 (Module.finrank ℝ ℂ)).hom β =
      (let L : ℂ ≃L[ℝ] EuclideanSpace ℝ (ULift.{0} (Fin 2)) :=
          ContinuousLinearEquiv.ofFinrankEq
            (Complex.finrank_real_complex.trans
              (TauCeti.finrank_euclideanSpace_ulift_fin 2).symm)
        let bE : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (ULift.{0} (Fin 2))) :=
          (PiLp.basisFun 2 ℝ (ULift.{0} (Fin 2))).reindex Equiv.ulift
        let d : ℝ :=
          Matrix.det (LinearMap.toMatrix Complex.basisOneI bE L.toLinearEquiv.toLinearMap)
        let s : ℂ := if 0 < d then 1 else -1
        s •
          (TauCeti.singularCohomologyComplSingletonFinrankEquivSelf (ModuleCat.of ℂ ℂ)
            (OpenPartialHomeomorph.refl ℂ) (Set.mem_univ (0 : ℂ))).symm (1 : ℂ)) := by
  let T := TopPair.ofSubset ({0}ᶜ : Set (TopCat.of ℂ))
  let γ : @TopPair.singularCohomology (ModuleCat.{0} ℤ) _ _ _ T
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ Int.instCommRing.toRing Linear.preadditiveIntLinear
      (ModuleCat.of ℤ (ULift.{0} ℤ)) (Module.finrank ℝ ℂ) :=
    Complex.finrank_real_complex ▸ Complex.orientation.localCohomologyClass Complex.finrank_real_complex
  have hclass := integralLinearCongr_eq_of_heq e₀ _ T γ γ HEq.rfl
  have hγ : γ = β := hclass.symm.trans (integralLinearCongr_eq_of_heq e₀ _ T γ β hβ)
  have h := complexFibreCohomologyCoefficient
  change ((singularRelativeCoefficientChange (Int.castRingHom ℂ) T).1.2
    (Module.finrank ℝ ℂ)).hom γ = _ at h
  rw [hγ] at h
  exact h

/-- The chosen complex Thom class has the prescribed model generator on fibres. -/
private theorem chosenComplexThomClass_fiber
    {B ι : Type} [TopologicalSpace B] (Zc : VectorBundleCore ℂ B ℂ ι)
    (G : (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of ℂ))).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (Module.finrank ℝ ℂ))
    (hG : G =
      (let L : ℂ ≃L[ℝ] EuclideanSpace ℝ (ULift.{0} (Fin 2)) :=
          ContinuousLinearEquiv.ofFinrankEq
            (Complex.finrank_real_complex.trans
              (TauCeti.finrank_euclideanSpace_ulift_fin 2).symm)
        let bE : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (ULift.{0} (Fin 2))) :=
          (PiLp.basisFun 2 ℝ (ULift.{0} (Fin 2))).reindex Equiv.ulift
        let d : ℝ :=
          Matrix.det (LinearMap.toMatrix Complex.basisOneI bE L.toLinearEquiv.toLinearMap)
        let s : ℂ := if 0 < d then 1 else -1
        s •
          (TauCeti.singularCohomologyComplSingletonFinrankEquivSelf (ModuleCat.of ℂ ℂ)
            (OpenPartialHomeomorph.refl ℂ) (Set.mem_univ (0 : ℂ))).symm (1 : ℂ))) :
    ∀ (i : ι) (b : B) (hb : b ∈ Zc.baseSet i),
      TopPair.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (TauCeti.fiberThomPairMap ℂ
          (HodgeAtoms.underlyingRealVectorBundleCore (E := ℂ) (F := ℂ) Zc).Fiber b)
        (Module.finrank ℝ ℂ) (Classical.choose (complexCoeffOrientationThomClass_exists_unique Zc).exists) =
      TopPair.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (((HodgeAtoms.underlyingRealVectorBundleCore (E := ℂ) (F := ℂ) Zc).localTriv i
          ).continuousLinearEquivAt ℝ b hb).complZeroPairIso.hom (Module.finrank ℝ ℂ) G := by
  intro i b hb
  rw [hG, ContinuousLinearEquiv.complZeroPairIso_hom]
  exact (Classical.choose_spec (complexCoeffOrientationThomClass_exists_unique Zc).exists).2 i b hb

/-- The coefficient change of the integral Thom class has the prescribed complex orientation. -/
private theorem coeffChangedThomClass_eq_complexOrientation
    {B ι : Type} [TopologicalSpace B] (Zc : VectorBundleCore ℂ B ℂ ι)
    (o : TauCeti.VectorBundleOrientation ℂ
      (HodgeAtoms.underlyingRealVectorBundleCore (E := ℂ) (F := ℂ) Zc).Fiber (Fin 2))
    (hd : Module.finrank ℝ ℂ = 1 + 1)
    (hread : ∀ (i : ι) (b : B)
      (hb : b ∈ (HodgeAtoms.underlyingRealVectorBundleCore (E := ℂ) (F := ℂ) Zc).baseSet i),
      ((HodgeAtoms.underlyingRealVectorBundleCore (E := ℂ) (F := ℂ) Zc).localTriv i).mapOrientation
        (Fin 2) hb (o b) = Complex.basisOneI.orientation)
    (α : @TopPair.singularCohomology (ModuleCat.{0} ℤ) _ _ _
      (TauCeti.thomPair ℂ (HodgeAtoms.underlyingRealVectorBundleCore (E := ℂ) (F := ℂ) Zc).Fiber)
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ Int.instCommRing.toRing ModuleCat.instLinear
      (ModuleCat.of ℤ (ULift.{0} ℤ)) (Module.finrank ℝ ℂ))
    (β : @TopPair.singularCohomology (ModuleCat.{0} ℤ) _ _ _
      (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of ℂ)))
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ Int.instCommRing.toRing ModuleCat.instLinear
      (ModuleCat.of ℤ (ULift.{0} ℤ)) (Module.finrank ℝ ℂ))
    (hα : HEq (hd ▸ o.thomClass hd) α)
    (hβ : HEq (hd ▸ Complex.basisOneI.orientation.localCohomologyClass hd) β)
    (G : (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of ℂ))).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (Module.finrank ℝ ℂ))
    (hG : ((singularRelativeCoefficientChange (Int.castRingHom ℂ)
      (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of ℂ)))).1.2 (Module.finrank ℝ ℂ)).hom β = G)
    (u : (TauCeti.thomPair ℂ
      (HodgeAtoms.underlyingRealVectorBundleCore (E := ℂ) (F := ℂ) Zc).Fiber).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (Module.finrank ℝ ℂ))
    (hchosen : ∀ (i : ι) (b : B) (hb : b ∈ Zc.baseSet i),
      TopPair.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (TauCeti.fiberThomPairMap ℂ
          (HodgeAtoms.underlyingRealVectorBundleCore (E := ℂ) (F := ℂ) Zc).Fiber b)
        (Module.finrank ℝ ℂ) u =
      TopPair.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (((HodgeAtoms.underlyingRealVectorBundleCore (E := ℂ) (F := ℂ) Zc).localTriv i
          ).continuousLinearEquivAt ℝ b hb).complZeroPairIso.hom (Module.finrank ℝ ℂ) G) :
    (((singularRelativeCoefficientChange (Int.castRingHom ℂ)
      (TauCeti.thomPair ℂ (HodgeAtoms.underlyingRealVectorBundleCore (E := ℂ) (F := ℂ) Zc).Fiber)).1.2
      (Module.finrank ℝ ℂ)).hom α) = u := by
  let Zr := HodgeAtoms.underlyingRealVectorBundleCore (E := ℂ) (F := ℂ) Zc
  refine TauCeti.singularCohomology_thomPair_ext (F := ℂ) (E := Zr.Fiber) (k := ℂ)
    (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ)
    (x := (((singularRelativeCoefficientChange (Int.castRingHom ℂ)
      (TauCeti.thomPair ℂ Zr.Fiber)).1.2 (Module.finrank ℝ ℂ)).hom α)) (y := u) ?_
  intro b
  let i := Zc.indexAt b
  have hb : b ∈ Zc.baseSet i := Zc.mem_baseSet_at b
  refine (coefficientChangedThomClass_fiber o hd (Zr.localTriv i) hb
    Complex.basisOneI.orientation (hread i b hb) α β hα hβ G hG).trans ?_
  exact (hchosen i b hb).symm

/-- For model fibre `ℂ`, the integral oriented Thom class changes to the unique
fibrewise complex-orientation Thom class. -/
private theorem coefficientChangedThomClass_matches_choice
    {B ι : Type} [TopologicalSpace B] (Zc : VectorBundleCore ℂ B ℂ ι)
    (o : TauCeti.VectorBundleOrientation ℂ
      (HodgeAtoms.underlyingRealVectorBundleCore (E := ℂ) (F := ℂ) Zc).Fiber (Fin 2))
    (hd : Module.finrank ℝ ℂ = 1 + 1)
    (hread : ∀ (i : ι) (b : B)
      (hb : b ∈ (HodgeAtoms.underlyingRealVectorBundleCore (E := ℂ) (F := ℂ) Zc).baseSet i),
      ((HodgeAtoms.underlyingRealVectorBundleCore (E := ℂ) (F := ℂ) Zc).localTriv i).mapOrientation
        (Fin 2) hb (o b) = Complex.basisOneI.orientation) :
    (((singularRelativeCoefficientChange (Int.castRingHom ℂ)
      (TauCeti.thomPair ℂ (HodgeAtoms.underlyingRealVectorBundleCore (E := ℂ) (F := ℂ) Zc).Fiber)).1.2
      (Module.finrank ℝ ℂ)).hom (hd ▸ o.thomClass hd)) =
        Classical.choose (complexCoeffOrientationThomClass_exists_unique Zc).exists := by
  let Zr := HodgeAtoms.underlyingRealVectorBundleCore (E := ℂ) (F := ℂ) Zc
  let ω : Orientation ℝ ℂ (Fin 2) := Complex.basisOneI.orientation
  let e₀ : (Linear.preadditiveIntLinear : Linear ℤ (ModuleCat.{0} ℤ)) = ModuleCat.instLinear := Subsingleton.elim _ _
  let Q := TopPair.ofSubset ({0}ᶜ : Set (TopCat.of ℂ))
  let γ : Q.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) (Module.finrank ℝ ℂ) := hd ▸ ω.localCohomologyClass hd
  let G := ((singularRelativeCoefficientChange (Int.castRingHom ℂ) Q).1.2
    (Module.finrank ℝ ℂ)).hom γ
  have hcanon := changedComplexLocal_eq e₀ γ (integralCohomology_heq Q _ γ)
  have hchosen := chosenComplexThomClass_fiber Zc G hcanon
  exact
    coeffChangedThomClass_eq_complexOrientation Zc o hd hread
      (hd ▸ o.thomClass hd) γ
      (integralCohomology_heq (TauCeti.thomPair ℂ Zr.Fiber) _ (hd ▸ o.thomClass hd))
      (integralCohomology_heq Q _ γ) G rfl
      (Classical.choose (complexCoeffOrientationThomClass_exists_unique Zc).exists) hchosen

/-- For a complex line bundle `P → B` with model fibre `ℂ`, the complex-coefficient
Euler class of the point-indexed core of `P` at the unique complex-orientation
Thom class equals the coefficient change `ℤ → ℂ` of the integral line first
Chern class of `P`. -/
theorem complexEulerClass_eq_singularCoefficientChange_lineFirstChernClass
    {B : Type} [TopologicalSpace B] (P : B → Type)
    [∀ b, AddCommGroup (P b)] [∀ b, Module ℂ (P b)] [∀ b, TopologicalSpace (P b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ P)] [FiberBundle ℂ P] [VectorBundle ℂ ℂ P] :
    (Complex.finrank_real_complex ▸
      (TauCeti.eulerClass (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) ℂ
        (HodgeAtoms.underlyingRealVectorBundleCore (E := ℂ) (F := ℂ)
          (TauCeti.pointIndexedCore ℂ ℂ P)).Fiber
        (Module.finrank ℝ ℂ)).hom
        (Classical.choose
          (complexCoeffOrientationThomClass_exists_unique
            (TauCeti.pointIndexedCore ℂ ℂ P)).exists) :
      (TopCat.of B).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) 2) =
    singularCohomologyULiftEquiv ℂ (TopCat.of B) 2
      ((singularCoefficientChange (Int.castRingHom ℂ) (TopCat.of B)).1.2 2
        (TauCeti.lineFirstChernClass ℂ P (Module.finrank_self ℂ))) := by
  classical
  let Zc := TauCeti.pointIndexedCore ℂ ℂ P
  let Zr := HodgeAtoms.underlyingRealVectorBundleCore (E := ℂ) (F := ℂ) Zc
  let ω : Orientation ℝ ℂ (Fin 2) := Complex.basisOneI.orientation
  have hι : Fintype.card (Fin 2) = Module.finrank ℝ ℂ := by
    simp [Complex.finrank_real_complex]
  have hread : ∀ (i : B) (b : B) (hb : b ∈ (Zr.localTriv i).baseSet),
      (Zr.localTriv i).mapOrientation (Fin 2) hb
        (show Orientation ℝ (Zr.Fiber b) (Fin 2) from ω) = ω := by
    intro i b hb
    rw [Bundle.Trivialization.mapOrientation_apply]
    let f : ℂ ≃ₗ[ℝ] ℂ := (Zr.localTriv i).linearEquivAt ℝ b hb
    have hf : ∀ v, f v = Zc.coordChange (Zc.indexAt b) i b v := fun v => rfl
    have hfc : (f : ℂ →ₗ[ℝ] ℂ) = Algebra.lmul ℝ ℂ (f 1) := by
      refine LinearMap.ext fun v => ?_
      change f v = f 1 * v
      rw [hf, hf]
      have h := (Zc.coordChange (Zc.indexAt b) i b).map_smul v (1 : ℂ)
      simpa [mul_comm] using h
    have hc : f 1 ≠ 0 := f.map_ne_zero_iff.2 one_ne_zero
    refine (Orientation.map_eq_iff_det_pos ω f hι).2 ?_
    rw [hfc, ← Algebra.norm_apply, Algebra.norm_complex_apply]
    exact Complex.normSq_pos.2 hc
  let o : TauCeti.VectorBundleOrientation ℂ Zr.Fiber (Fin 2) :=
    ⟨fun _ => ω, fun b => Filter.Eventually.of_forall fun x hx =>
      (hread _ x hx).trans (hread _ b (FiberBundle.mem_baseSet_trivializationAt' b)).symm⟩
  let hd : Module.finrank ℝ ℂ = 1 + 1 := Complex.finrank_real_complex
  let u' : (TauCeti.thomPair ℂ Zr.Fiber).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (Module.finrank ℝ ℂ) :=
    (((singularRelativeCoefficientChange (Int.castRingHom ℂ)
      (TauCeti.thomPair ℂ Zr.Fiber)).1.2 (Module.finrank ℝ ℂ)).hom (hd ▸ o.thomClass hd))
  have hu'eq : u' = Classical.choose
      (complexCoeffOrientationThomClass_exists_unique Zc).exists :=
    coefficientChangedThomClass_matches_choice Zc o hd (fun i b hb => hread i b hb)
  have heuler : (Complex.finrank_real_complex ▸ (TauCeti.eulerClass (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) ℂ
        Zr.Fiber (Module.finrank ℝ ℂ)).hom u' :
        (TopCat.of B).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
          (ModuleCat.of ℂ ℂ) 2) =
      singularCohomologyULiftEquiv ℂ (TopCat.of B) 2
        (((singularCoefficientChange (Int.castRingHom ℂ) (TopCat.of B)).1.2 2).hom
          (o.eulerClass hd)) := by
    have h1 := eulerClass_hom_singularRelativeCoefficientChange_thomClass o hd
      (Int.castRingHom ℂ)
    have h2 := eulerClass_hom_singularCoefficientChange_instLinear_eq_eulerClass o hd
      (Int.castRingHom ℂ)
    exact h1.trans h2
  have hbridge : o.eulerClass hd =
      TauCeti.lineFirstChernClass ℂ P (Module.finrank_self ℂ) :=
    pointIndexedCoreOrientation_eulerClass_eq_lineFirstChernClass P o (fun b => rfl) hd
  rw [hu'eq] at heuler
  rw [hbridge] at heuler
  exact heuler

end HodgeAtoms
