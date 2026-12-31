module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».integral_line_first_chern_class
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.«def».integral_line_first_chern_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.finite_triangulation
import Mathlib.Topology.CWComplex.Classical.Finite
import StacksFrontier.AlgebraicGeometry.ResolutionsAndBounds.SmoothBandSplitting
import SymplecticGeometry.AlgebraicTopology.Cohomology.Empty
import SymplecticGeometry.AlgebraicTopology.Cohomology.IntegralCohomologyULift
import SymplecticGeometry.AlgebraicTopology.Cohomology.MapComp
import SymplecticGeometry.AlgebraicTopology.Cohomology.ProjectiveSpaceClassifying
import SymplecticGeometry.Geometry.Manifold.Projectivization.TwistCore
import SymplecticGeometry.Topology.VectorBundle.Complex.RestrictScalars
import SymplecticGeometry.Topology.VectorBundle.Orientation.Complex.Tensor
import SymplecticGeometry.Topology.VectorBundle.Pullback
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced
import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Geometric
import TauCeti.Geometry.Manifold.Projectivization.LineBundle
import TauCeti.Geometry.Manifold.SmoothApprox.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Hermitian
import TauCeti.Topology.CWComplex.Classical.FiniteCWType
import TauCeti.Topology.FiberBundle.Pullback
import TauCeti.Topology.Triangulable.FiniteCWType
import TauCeti.Topology.VectorBundle.Orientation.Complex.EulerClass
import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass
import TauCeti.Topology.VectorBundle.Pullback

public section

open AlgebraicGeometry CategoryTheory Bundle

namespace HodgeAtoms

/-- Ordinary line-bundle realization on the base, including torsion classes. -/
@[blueprint "projective_integral_line_realization"]
theorem projectiveIntegralLineRealization
    (X : Over (Spec (CommRingCat.of ℂ))) [Smooth X.hom] [IsProjective X.hom]
    (x : (TopCat.of (ComplexPoint X)).singularCohomology
      (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 2) :
    ∃ (L : ComplexPoint X → Type)
      (_ : ∀ y, AddCommGroup (L y)) (_ : ∀ y, Module ℂ (L y))
      (_ : ∀ y, TopologicalSpace (L y)) (_ : TopologicalSpace (Bundle.TotalSpace ℂ L))
      (_ : FiberBundle ℂ L) (_ : VectorBundle ℂ ℂ L),
      x = integralLineFirstChernClass (ComplexPoint X) ℂ L (Module.finrank_self ℂ) := by
  classical
  rcases Classical.em (Nonempty ↥X.left) with hne | hne
  · -- The nonempty case: a finite CW model, a classifying map to projective space,
    -- and the pullback of `𝒪(1)`.
    haveI : AlgebraicGeometry.IsReduced X.left :=
      AlgebraicGeometry.Scheme.Hom.isReduced_of_smooth X.hom
    haveI : CompactSpace ↥X.left :=
      AlgebraicGeometry.QuasiCompact.compactSpace_of_compactSpace X.hom
    obtain ⟨d, hd⟩ :=
      Stacks.AlgebraicGeometry.exists_topologicalKrullDim_eq_natCast_of_locallyOfFiniteType
        ℂ X.hom hne
    obtain ⟨_Nr, K, hKfin, _hcard, ⟨eK⟩⟩ := HodgeAtoms.finiteTriangulation X d hd
    haveI : Finite K.faces := hKfin.to_subtype
    haveI : CompactSpace ↥K.space :=
      isCompact_iff_compactSpace.mp (K.isCompact_space_of_finite hKfin)
    haveI : CompactSpace (ComplexPoint X) := eK.compactSpace
    have htri : TauCeti.IsTriangulable (ComplexPoint X) :=
      (eK.isTriangulable_iff).mp
        (K.isTriangulable_space (fun _y => ⟨Set.univ, Filter.univ_mem, Set.toFinite _⟩))
    haveI : TauCeti.FiniteCWType (ComplexPoint X) := htri.finiteCWType
    obtain ⟨Y, instY, instT2, C, instCW, instFin, ⟨e⟩⟩ :=
      TauCeti.FiniteCWType.exists_homotopyEquiv (X := ComplexPoint X)
    letI := instY
    letI := instT2
    letI := instCW
    letI := instFin
    haveI : Topology.RelCWComplex.FiniteDimensional C :=
      Topology.RelCWComplex.Finite.toFiniteDimensional (C := C) (D := (∅ : Set Y))
    obtain ⟨Mb, hMb⟩ := Filter.eventually_atTop.mp
      (Topology.RelCWComplex.FiniteDimensional.eventually_isEmpty_cell
        (C := C) (D := (∅ : Set Y)))
    have hbound : ∀ m, 2 * Mb < m →
        IsEmpty (Topology.RelCWComplex.cell (C := C) (D := (∅ : Set Y)) m) :=
      fun m hm => hMb m (by omega)
    set xU := (singularCohomologyULiftEquiv ℤ (TopCat.of (ComplexPoint X)) 2).symm x with hxU
    set xM := ((TopCat.of (ComplexPoint X)).uliftIntegralCohomologyIso 2).hom xU with hxM
    set bc := (TopCat.singularCohomologyMap (TopCat.ofHom e.invFun) 2) xM with hbc
    obtain ⟨f, hf⟩ :=
      Projectivization.exists_continuousMap_projectivization_pullback_eq (N := Mb) hbound bc
    set φ : C(ComplexPoint X, Projectivization ℂ (Fin (Mb + 1) → ℂ)) :=
      f.comp e.toFun with hφ
    letI : ∀ y, IsScalarTower ℝ ℂ
        (((⇑φ) *ᵖ (Projectivization.twistCore (𝕜 := ℂ) (n := Mb) 1).Fiber) y) :=
      fun y => IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    have heuler : TauCeti.complexEulerClass (r := 0) ℂ
        ((⇑φ) *ᵖ (Projectivization.twistCore (𝕜 := ℂ) (n := Mb) 1).Fiber)
        (Module.finrank_self ℂ) = xU := by
      apply (ConcreteCategory.bijective_of_isIso
        (((TopCat.of (ComplexPoint X)).uliftIntegralCohomologyIso 2).hom)).1
      rw [← hxM, TauCeti.complexEulerClass_pullback,
        TopCat.uliftIntegralCohomologyIso_naturality_apply,
        Projectivization.complexEulerClass_twistCore_one]
      have hcomp : (ConcreteCategory.hom (TopCat.singularCohomologyMap (TopCat.ofHom φ) 2))
          (Projectivization.hyperplaneClass (Fin (Mb + 1) → ℂ))
          = (ConcreteCategory.hom (TopCat.singularCohomologyMap (TopCat.ofHom e.toFun) 2)) bc := by
        show (ConcreteCategory.hom (TopCat.singularCohomologyMap
            (TopCat.ofHom e.toFun ≫ TopCat.ofHom f) 2)) _ = _
        rw [TopCat.singularCohomologyMap_comp_apply, hf]
      rw [hcomp, hbc, ← TopCat.singularCohomologyMap_comp_apply]
      show (ConcreteCategory.hom (TopCat.singularCohomologyMap
          (TopCat.ofHom (e.invFun.comp e.toFun)) 2)) xM = xM
      have hH : TopCat.Homotopy (TopCat.ofHom (e.invFun.comp e.toFun))
          (TopCat.ofHom (ContinuousMap.id (ComplexPoint X))) := e.left_inv.some
      have hcong := TopCat.Homotopy.congr_singularCohomologyMap hH
        (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ ℤ) 2
      rw [hcong]
      show (ConcreteCategory.hom (TopCat.singularCohomologyMap
          (𝟙 (TopCat.of (ComplexPoint X))) 2)) xM = xM
      rw [TopCat.singularCohomologyMap_id]
      rfl
    refine ⟨(⇑φ) *ᵖ (Projectivization.twistCore (𝕜 := ℂ) (n := Mb) 1).Fiber,
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, ?_⟩
    rw [HodgeAtoms.integralLineFirstChernClass_eq, TauCeti.lineFirstChernClass_def, heuler, hxU]
    exact (LinearEquiv.apply_symm_apply _ x).symm
  · -- The empty case: the cohomology group is a subsingleton, so any line bundle works.
    haveI : IsEmpty ↥X.left := not_nonempty_iff.mp hne
    haveI : IsEmpty (ComplexPoint X) := ⟨fun z => IsEmpty.false z.underlying⟩
    haveI : Subsingleton
        ↥((TopCat.of (ComplexPoint X)).singularCohomology (ModuleCat.of ℤ ℤ) ℤ
          (ModuleCat.of ℤ ℤ) 2) :=
      TopCat.subsingleton_singularCohomology_of_isEmpty _ 2
    set φemp : C(ComplexPoint X, Projectivization ℂ (Fin (0 + 1) → ℂ)) :=
      ⟨fun y => (IsEmpty.false y).elim, continuous_of_discreteTopology⟩ with hφemp
    refine ⟨(⇑φemp) *ᵖ (Projectivization.twistCore (𝕜 := ℂ) (n := 0) 1).Fiber,
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, Subsingleton.elim _ _⟩

end HodgeAtoms
