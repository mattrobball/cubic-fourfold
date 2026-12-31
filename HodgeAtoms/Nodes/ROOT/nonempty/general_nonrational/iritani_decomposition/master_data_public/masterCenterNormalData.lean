module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.NormalCoordinates
public import Hironaka.Algebra.Util.JacobsonCover
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.projective_bundle_formula.surjective.exceptional_fiber_cohomology.fiber_identification.normal_rank
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_vector_bundle_first_chern_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.determinant_line_bundle.smooth_cotangent_locally_free.relative_dimension_d_pure_affine_charts.nonempty_affine_opens_pure_dimension_d_public.irreducible_pure_dimensional_of_topologicalKrullDim
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.laurent_coefficient_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.complex_integral_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.h_scalar
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
public import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.CategoryTheory.Groupoid.VertexGroup
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.RingTheory.Coalgebra.IsFrobenius
public import Mathlib.RingTheory.Henselian
public import Other.AlgebraicGeometry.ComplexPoint.ProjectiveSecondCountable
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import TauCeti.CategoryTheory.Sites.ComparableTopologies
public import Mathlib.CategoryTheory.Monoidal.Mod

@[expose] public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped DirectSum TensorProduct Classical MonObj AlgebraicGeometry

namespace HodgeAtoms

open BlowupCoefficientRings CurveEnergyAndConeFiltrations GradedCompletions
open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration
open Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
  (AmpleRealDivisorClass)

set_option quotPrecheck false

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "Zover[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q



/-- For a smooth connected projective complex variety `X` and smooth connected closed
subvariety `Z ⊂ X` of codimension `r ≥ 2`, bundles `Z` as a smooth projective complex variety,
its pure dimension `dZ` (with `X` pure of dimension `dZ + r`), the rank-`r` normal bundle
`N_{Z/X}` identified with the dual of the conormal sheaf, and its complex first Chern class
`ρ = c₁(N_{Z/X}) ∈ H²(Z(ℂ); ℂ)`. -/
noncomputable def masterCenterNormalData
    (X : SmoothProjectiveComplexVariety)
    (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z)) :
    Σ' (Z : SmoothProjectiveComplexVariety)
      (eZ : Z.over ≅ Zover[X.over,I])
      (dZ : ℕ)
      (_ : SmoothOfRelativeDimension dZ (Zover[X.over,I]).hom)
      (_ : TauCeti.IsPureDimensional (dZ + r) X.over.left)
      (_ : TauCeti.IsPureDimensional dZ I.subscheme)
      (N : FiniteLocallyFreeSheaf.FixedRank Z.scheme r)
      (_ : N.1.obj ≅ SheafOfModules.dual
        (Scheme.Hom.conormal (eZ.hom.left ≫ I.subschemeι)).obj)
      (_ : T2Space (ComplexPoint (Zover[X.over,I])))
      (_ : SecondCountableTopology (ComplexPoint (Zover[X.over,I])))
      (_ : AlgebraicGeometry.IsIntegral I.blowUp)
      (_ : IsProjective (I.blowUpπ ≫ X.over.hom)),
      Hℂ (TopCat.of (ComplexPoint (Zover[X.over,I]))) 2 := by
  haveI hZproj : IsProjective (Zover[X.over,I]).hom := by
    obtain ⟨P⟩ := X.projective.nonempty_presentation
    have : IsClosedImmersion P.immersion := P.isClosedImmersion
    exact ⟨⟨{
      ambientDimension := P.ambientDimension
      immersion := I.subschemeι ≫ P.immersion
      isClosedImmersion := inferInstance
      immersion_toBase := by
        change (I.subschemeι ≫ P.immersion) ≫ _ = I.subschemeι ≫ X.over.hom
        rw [Category.assoc, P.immersion_toBase]
        rfl
    }⟩⟩
  let Z : SmoothProjectiveComplexVariety :=
    { scheme := I.subscheme
      isIntegral := inferInstance
      structureMap := I.subschemeι ≫ X.over.hom
      smooth := inferInstance
      projective := hZproj }
  let eZ : Z.over ≅ Zover[X.over,I] := Iso.refl _
  let dX : ℕ := TopologicalSpace.dim X.over.left
  let dZ : ℕ := TopologicalSpace.dim I.subscheme
  letI : SmoothOfRelativeDimension dX X.over.hom :=
    SmoothOfRelativeDimension.of_isIntegral X.over.hom
  letI hdZ_smooth : SmoothOfRelativeDimension dZ (I.subschemeι ≫ X.over.hom) :=
    SmoothOfRelativeDimension.of_isIntegral (I.subschemeι ≫ X.over.hom)
  have hdX_eq : dX = dZ + r := by
    have : JacobsonSpace I.subscheme :=
      LocallyOfFiniteType.jacobsonSpace (I.subschemeι ≫ X.over.hom)
    obtain ⟨z0⟩ := (inferInstance : Nonempty I.subscheme)
    obtain ⟨z, hzClosed, -, -⟩ :=
      exists_isClosed_singleton_mem_specializes isClosed_univ (Set.mem_univ z0)
    have hzXClosed : IsClosed ({I.subschemeι z} : Set X.over.left) := by
      have hcm := I.subschemeι.isClosedMap _ hzClosed
      simpa [Set.image_singleton] using hcm
    have hcz : Order.coheight z = (dZ : ℕ∞) :=
      SmoothOfRelativeDimension.coheight_eq_dimension_of_isClosed
        (f := I.subschemeι ≫ X.over.hom) (d := dZ) z hzClosed
    have hcX : Order.coheight (I.subschemeι z) = (dX : ℕ∞) :=
      SmoothOfRelativeDimension.coheight_eq_dimension_of_isClosed
        (f := X.over.hom) (d := dX) (I.subschemeι z) hzXClosed
    obtain ⟨m, hm, hmr⟩ := hcodim z
    have hmdZ : m = dZ := by exact_mod_cast hm.trans hcz
    have hmdX : m + r = dX := by exact_mod_cast hmr.trans hcX
    omega
  have hXdim : TauCeti.IsPureDimensional (dZ + r) X.over.left := by
    apply irreducible_pure_dimensional_of_topologicalKrullDim X.over.left (dZ + r) inferInstance
    rw [Scheme.topologicalKrullDim_eq_orderKrullDim X.over.left,
      SmoothOfRelativeDimension.orderKrullDim_eq_complex (f := X.over.hom) (d := dX),
      hdX_eq]
  have hZdim : TauCeti.IsPureDimensional dZ I.subscheme := by
    apply irreducible_pure_dimensional_of_topologicalKrullDim I.subscheme dZ inferInstance
    rw [Scheme.topologicalKrullDim_eq_orderKrullDim I.subscheme,
      SmoothOfRelativeDimension.orderKrullDim_eq_complex
        (f := I.subschemeι ≫ X.over.hom) (d := dZ)]
  let N₀ := SheafOfModules.dual (Scheme.Hom.conormal I.subschemeι).obj
  have hN_ex : ∃ h : Scheme.Modules.isFiniteLocallyFree I.subscheme N₀,
      FiniteLocallyFreeSheaf.isConstantRank I.subscheme r ⟨N₀, h⟩ := by
    obtain ⟨_, _, _, _, h, q, hq, hqRank, _⟩ :=
      normal_rank X.over.left I.subscheme I.subschemeι dZ r X.over.hom
        (I.subschemeι ≫ X.over.hom) rfl hr hXdim hZdim
    refine ⟨h, (FiniteLocallyFreeSheaf.isConstantRank_iff _ _).2 ?_⟩
    intro z
    obtain ⟨k, hk⟩ := ((Opens.coversTop_iff _ _).1 q.coversTop).exists_mem z
    let := hq.isIso k
    rw [FiniteLocallyFreeSheaf.rank_apply_eq_natCard _ hk (q.generators k),
      Nat.card_congr (hqRank k).some]
    simp
  let N : FiniteLocallyFreeSheaf.FixedRank Z.scheme r :=
    ⟨⟨N₀, hN_ex.choose⟩, hN_ex.choose_spec⟩
  let hN_iso : N.1.obj ≅ SheafOfModules.dual
      (Scheme.Hom.conormal (eZ.hom.left ≫ I.subschemeι)).obj :=
    eqToIso (by
      change SheafOfModules.dual (Scheme.Hom.conormal I.subschemeι).obj =
        SheafOfModules.dual (Scheme.Hom.conormal (𝟙 I.subscheme ≫ I.subschemeι)).obj
      simp only [Category.id_comp])
  letI : AlgebraicGeometry.IsIntegral Z.over.left := Z.isIntegral
  letI : Smooth Z.over.hom := Z.smooth
  letI hSC : SecondCountableTopology (ComplexPoint (Zover[X.over,I])) :=
    AlgebraicGeometry.ComplexPoint.secondCountableTopology (X := Z.over)
  letI hT2 : T2Space (ComplexPoint (Zover[X.over,I])) :=
    AlgebraicGeometry.IsProjective.complexPoint_t2Space (X := Zover[X.over,I])
  let ρ : Hℂ (TopCat.of (ComplexPoint (Zover[X.over,I]))) 2 :=
    complexIntegralClass (TopCat.of (ComplexPoint (Zover[X.over,I]))) 2
      (algebraicVectorBundleFirstChernClass (Zover[X.over,I]) dZ r N)
  let Xtilde : SmoothProjectiveComplexVariety :=
    smoothCenterBlowupVariety X I r hr hcodim
  exact ⟨Z, eZ, dZ, hdZ_smooth, hXdim, hZdim, N, hN_iso, hT2, hSC,
    Xtilde.isIntegral, Xtilde.projective, ρ⟩

section








end

end HodgeAtoms
