module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.StructureSheaf
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.AlgebraicGeometry.Curves.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
import TauCeti.AlgebraicGeometry.LineBundle.SectionDegree
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.CoordinateSection
import TauCeti.AlgebraicGeometry.Curves.Normalization
import TauCeti.AlgebraicGeometry.Modules.GlobalSections
import StacksFrontier.AlgebraicGeometry.Picard.CurveLineBundles.RiemannRoch
import StacksFrontier.AlgebraicGeometry.Morphisms.Affine.BaseChange
import StacksFrontier.AlgebraicGeometry.Quot.NumericalSubstackLocus

public section

open CategoryTheory Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

universe u

/-- For an algebraic curve `C` over an algebraically closed field `K` (integral, proper over `K`,
and of dimension one) mapping to
`Proj k[X_0, ..., X_N]` compatibly with `s : Spec K ⟶ Spec k`, the pullback of `𝒪(1)` has
nonnegative Euler-characteristic degree over `K`, and degree at least `1` whenever the
induced `K`-morphism `C ⟶ Proj k[X_0, ..., X_N] ×_{Spec k} Spec K` is non-constant. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.projective_curve_pullback_o1_degree"]
theorem projective_curve_pullback_o1_degree
    {k K : Type u} [Field k] [Field K] [IsAlgClosed K]
    (s : Spec (.of K) ⟶ Spec (.of k)) (N : ℕ)
    (C : Scheme.{u}) [C.Over (Spec (.of K))] [C.IsCurveOver K]
    (pN : Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k) ⟶ Spec (.of k))
    (φ : C ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k))
    (hcomm : φ ≫ pN = (C ↘ Spec (.of K)) ≫ s)
    (O1 : InvertibleSheaf (Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k)))
    (hO1 : O1.obj = Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k) 1) :
    0 ≤ ((InvertibleSheaf.pullback φ).obj O1).eulerDegree K ∧
      (¬ (Set.range (pullback.lift φ (C ↘ Spec (.of K)) hcomm)).Subsingleton →
        1 ≤ ((InvertibleSheaf.pullback φ).obj O1).eulerDegree K) := by
  classical
  haveI : TauCeti.AlgebraicGeometry.RelativeDimensionLE 1 (C ↘ Spec (.of K)) :=
    ⟨fun y ↦ by
      have h := (Scheme.Hom.fiberHomeo (C ↘ Spec (.of K)) y).isHomeomorph.topologicalKrullDim_eq
      rw [h]
      exact le_trans (Topology.IsInducing.topologicalKrullDim_le Topology.IsInducing.subtypeVal)
        (AlgebraicGeometry.Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := C) K).le⟩
  obtain ⟨x0⟩ : Nonempty C := inferInstance
  have htop : (⨆ i, Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k) (MvPolynomial.X i)) = ⊤ :=
    Proj.iSup_basicOpen_eq_top _ MvPolynomial.X
      (MvPolynomial.irrelevant_eq_span_X (Fin (N + 1)) k).le
  have hmem : φ x0 ∈ ⨆ i, Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k) (MvPolynomial.X i) := by
    rw [htop]
    exact TopologicalSpace.Opens.mem_top _
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hmem
  have hcover' : (⨆ j : ULift (Fin (N + 1)),
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k) (MvPolynomial.X j.down)) = ⊤ := by
    rw [iSup_ulift]
    exact htop
  haveI := Proj.isInvertible_twistingSheaf_of_iSup_eq_top
    (fun j : ULift (Fin (N + 1)) ↦ MvPolynomial.X j.down)
    (fun j ↦ MvPolynomial.X_mem_homogeneousSubmodule j.down) hcover' (1 : ℤ)
  let coord : Γ(Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k) 1, ⊤) :=
    Proj.toTwistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k) (n := (1 : ℤ)) (j := 1) rfl ⊤
      ⟨MvPolynomial.X i, MvPolynomial.X_mem_homogeneousSubmodule i⟩
  have hcoord_locus :
      (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k) 1).nonvanishingLocus coord =
        Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k) (MvPolynomial.X i) :=
    Proj.twistingSheaf.nonvanishingLocus_toTwistingSheaf
      (fun j : ULift (Fin (N + 1)) ↦ MvPolynomial.X j.down)
      (fun j ↦ MvPolynomial.X_mem_homogeneousSubmodule j.down) hcover' 1
      ⟨MvPolynomial.X i, MvPolynomial.X_mem_homogeneousSubmodule i⟩
  let s_pb := φ.pullbackSectionsLE (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k) 1) ⊤ ⊤
    φ.preimage_top.ge coord
  have hM : ((InvertibleSheaf.pullback φ).obj O1).obj =
      (Scheme.Modules.pullback φ).obj (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k) 1) := by
    rw [InvertibleSheaf.pullback_obj_obj, hO1]
  let t : Γ(((InvertibleSheaf.pullback φ).obj O1).obj, ⊤) :=
    (eqToIso hM).inv.app ⊤ s_pb
  have hlocus_pb :
      ((Scheme.Modules.pullback φ).obj (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k) 1)).nonvanishingLocus s_pb =
        φ ⁻¹ᵁ (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k) (MvPolynomial.X i)) := by
    show ((Scheme.Modules.pullback φ).obj
        (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k) 1)).nonvanishingLocus
        (φ.pullbackSectionsLE _ ⊤ ⊤ φ.preimage_top.ge coord) =
        φ ⁻¹ᵁ (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k) (MvPolynomial.X i))
    rw [Scheme.Hom.nonvanishingLocus_pullbackSectionsLE, hcoord_locus]
    simp only [top_inf_eq]
  have hlocus_t :
      ((InvertibleSheaf.pullback φ).obj O1).obj.nonvanishingLocus t =
        φ ⁻¹ᵁ (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k) (MvPolynomial.X i)) := by
    have h2 := Scheme.Modules.nonvanishingLocus_hom_app (eqToIso hM).symm s_pb
    rw [hlocus_pb] at h2
    exact h2
  have hx0 : x0 ∈ ((InvertibleSheaf.pullback φ).obj O1).obj.nonvanishingLocus t := by
    rw [hlocus_t, Scheme.Hom.mem_preimage]
    exact hi
  have ht : t ≠ 0 := by
    intro h
    rw [h] at hx0
    simp at hx0
  have hdeg : 0 ≤ ((InvertibleSheaf.pullback φ).obj O1).eulerDegree K :=
    ((InvertibleSheaf.pullback φ).obj O1).eulerDegree_nonneg_of_ne_zero K t ht
  refine ⟨hdeg, fun hnc ↦ ?_⟩
  by_contra hlt
  have hdeg0 : ((InvertibleSheaf.pullback φ).obj O1).eulerDegree K = 0 := by omega
  have hmk : LineBundleClass.mk ((InvertibleSheaf.pullback φ).obj O1) = 1 :=
    (((InvertibleSheaf.pullback φ).obj O1).eulerDegree_eq_zero_iff_of_ne_zero K t ht).mp hdeg0
  have hfield : IsField Γ(C, ⊤) :=
    AlgebraicGeometry.isField_of_universallyClosed K (C ↘ Spec (.of K))
  have hloc := InvertibleSheaf.nonvanishingLocus_eq_bot_or_eq_top_of_isField_of_mk_eq_one
    hfield hmk t
  have htop_t : ((InvertibleSheaf.pullback φ).obj O1).obj.nonvanishingLocus t = ⊤ := by
    rcases hloc with h | h
    · rw [h] at hx0
      simp at hx0
    · exact h
  have hφD : ∀ x : C, φ x ∈ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k) (MvPolynomial.X i) := by
    intro x
    have hx : x ∈ φ ⁻¹ᵁ (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k) (MvPolynomial.X i)) := by
      rw [← hlocus_t, htop_t]
      exact TopologicalSpace.Opens.mem_top _
    exact (φ.mem_preimage).mp hx
  let ψ := Limits.pullback.lift φ (C ↘ Spec (.of K)) hcomm
  let W := (Limits.pullback.fst pN s) ⁻¹ᵁ (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k) (MvPolynomial.X i))
  haveI : IsAffineHom (Limits.pullback.fst pN s) :=
    Stacks.AlgebraicGeometry.IsAffineHom.of_isPullback (IsPullback.of_hasPullback pN s).flip
  have hDaff : IsAffineOpen (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k) (MvPolynomial.X i)) :=
    Proj.isAffineOpen_basicOpen_X k i
  have hWaff : IsAffineOpen W := hDaff.preimage (Limits.pullback.fst pN s)
  have hψW : ∀ x : C, ψ x ∈ W := by
    intro x
    have hcomp : ψ ≫ Limits.pullback.fst pN s = φ :=
      Limits.pullback.lift_fst _ _ _
    have hfst : (Limits.pullback.fst pN s) (ψ x) = φ x := by
      have hx := congrFun (congrArg (fun f : C ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k) ↦ ⇑f) hcomp) x
      simpa [Scheme.Hom.comp_apply] using hx
    show ψ x ∈ (Limits.pullback.fst pN s) ⁻¹ᵁ
      (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k) (MvPolynomial.X i))
    rw [Scheme.Hom.mem_preimage, hfst]
    exact hφD x
  obtain ⟨ψW, hψW'⟩ := (Stacks.AlgebraicGeometry.Scheme.Opens.exists_comp_ι_eq_iff_range_subset W ψ).mpr (by
    rintro _ ⟨x, rfl⟩
    exact hψW x)
  haveI := hWaff
  haveI : IsAffine W.toScheme := hWaff
  have hΓ : Function.Bijective ⇑(Scheme.Modules.baseRingToGlobalSections K C) := by
    have hiso := (ConcreteCategory.isIso_iff_bijective
      ((Scheme.ΓSpecIso (.of K)).inv ≫ (C ↘ Spec (.of K)).appTop)).mp
      (Stacks.AlgebraicGeometry.isIso_globalSections_of_isAlgClosed K (C ↘ Spec (.of K)))
    have hfun : ⇑(Scheme.Modules.baseRingToGlobalSections K C) =
        ⇑(ConcreteCategory.hom
          ((Scheme.ΓSpecIso (.of K)).inv ≫ (C ↘ Spec (.of K)).appTop)) := by
      funext r
      simp [Scheme.Modules.baseRingToGlobalSections_apply]
    rw [hfun]
    exact hiso
  obtain ⟨α, hα⟩ := Scheme.exists_over_comp_specMap_eq (X := C) hΓ (ψW ≫ W.toScheme.toSpecΓ)
  let ptW : Spec (.of K) ⟶ W.toScheme :=
    Spec.map (CommRingCat.ofHom α) ≫ (asIso W.toScheme.toSpecΓ).inv
  have hemb : (C ↘ Spec (.of K)) ≫ ptW = ψW := by
    calc (C ↘ Spec (.of K)) ≫ ptW
        = ((C ↘ Spec (.of K)) ≫ Spec.map (CommRingCat.ofHom α)) ≫
            (asIso W.toScheme.toSpecΓ).inv :=
          (Category.assoc (C ↘ Spec (.of K)) (Spec.map (CommRingCat.ofHom α))
            (asIso W.toScheme.toSpecΓ).inv).symm
      _ = (ψW ≫ W.toScheme.toSpecΓ) ≫ (asIso W.toScheme.toSpecΓ).inv := by rw [hα]; rfl
      _ = ψW ≫ (W.toScheme.toSpecΓ ≫ (asIso W.toScheme.toSpecΓ).inv) :=
          Category.assoc _ _ _
      _ = ψW := by
          have hid := Iso.hom_inv_id (asIso W.toScheme.toSpecΓ)
          rw [asIso_hom] at hid
          rw [hid, Category.comp_id]
  have hψeq : ψ = (C ↘ Spec (.of K)) ≫ (ptW ≫ W.ι) := by
    calc ψ = ψW ≫ W.ι := hψW'.symm
      _ = ((C ↘ Spec (.of K)) ≫ ptW) ≫ W.ι := by rw [hemb]
      _ = (C ↘ Spec (.of K)) ≫ (ptW ≫ W.ι) := Category.assoc _ _ _
  apply hnc
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  have hxy : ψ x = ψ y := by
    rw [hψeq]
    simp only [Scheme.Hom.comp_apply]
    rw [Subsingleton.elim ((C ↘ Spec (.of K)) x) ((C ↘ Spec (.of K)) y)]
  exact hxy

end HodgeAtoms
