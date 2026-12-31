module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_borel_support_charts
public import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterFixedInclusion_equivariant
public import HodgeAtoms.Nodes.«def».iritani.master_fixed_divisor_euler_classes.bridge
import HodgeAtoms.Nodes.«def».iritani.master_fixed_divisor_euler_classes.clause6_sigma
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.analytic_chern_helpers
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.transverse_zero_chern
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.infinity_normal_function
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.linearized_coherent_sheaf
public import HodgeAtoms.Nodes.def.analytic_line_linearization
public import HodgeAtoms.Nodes.def.topological_line_bundle_on_points
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import HodgeAtoms.Nodes.«def».iritani.closed_immersion_complex_points_smooth_embedding
import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor.master_normal_data
import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin.stage_isSmoothEmbedding
import HodgeAtoms.Nodes.«def».analytic_line_linearization.lift_nonempty
import Hironaka.Scheme.Smooth.ExceptionalBaseChange
import Hironaka.Scheme.BlowUp.Glue.BlowUp
import Hironaka.Scheme.BlowUp.Transform.Reduced
import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.GenericQuotientFlat
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Section
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Factorial
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.fano_regular.smooth_zero_locus_regular_section.regular_stalk
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.regular_is_normal.regular_local_ring_normal_domain.regular_local_ring_is_ufd
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.hironaka_resolution_residual_bridge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild4_public.projectiveSpace_fin_isIntegral
import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.action_squares
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.actual_slice_family.exceptional_stage_normal_class.invariant_divisor_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.dual_linearization_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.hyperplane_ideal_linearization_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.blowup_infinity_divisor_eq_comap_snd

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory Bundle Manifold
open scoped AlgebraicGeometry MonObj Manifold ContDiff

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Wbl[" X "," I "]" => Over.mk ((C[X,I]).blowUpπ ≫ (X ⊗ Pline).hom)
local notation "G[" X "," I "]" =>
  degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩

/-- The infinity divisor on the blowup model is effective Cartier: it is the
pullback of the endpoint divisor on the projective line along the dominant
composite of blowup projection and second projection. -/
theorem infinityDivisor_isEffectiveCartier
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : G[X,I]) (n : ℕ) [SmoothOfRelativeDimension n X.hom]
    [SmoothOfRelativeDimension (n + 1) Wbl[X,I].hom] :
    (((scalingActionEndpoint (B := S) (1 : Fin 2)).left.ker).comap
      (C[X,I].blowUpπ ≫ ((snd X Pline).left))).IsEffectiveCartier := by
  haveI : AlgebraicGeometry.IsIntegral Wbl[X,I].left := by
    have hP1Int : AlgebraicGeometry.IsIntegral (ProjectiveSpace (Fin 2) S) :=
      HodgeAtoms.TwistInvariance.projectiveSpace_fin_isIntegral ℂ 1
    let Xline : Over S := X ⊗ Pline
    have hXlineLeft : Xline.left = pullback X.hom (ProjectiveSpace.toBase (Fin 2) S) := by
      simp [Xline, Over.mk_hom, Over.tensorObj_left]
    have hXlineInt : AlgebraicGeometry.IsIntegral Xline.left := by
      rw [hXlineLeft]
      letI : AlgebraicGeometry.IsIntegral (ProjectiveSpace (Fin 2) S) := hP1Int
      exact Stacks.AlgebraicGeometry.GenericQuotientFlat.isIntegral_pullback_of_isAlgClosed
        X.hom (ProjectiveSpace.toBase (Fin 2) S)
    letI : AlgebraicGeometry.IsIntegral Xline.left := hXlineInt
    have hempty : IsEmpty C[X,I].blowUp ∨ IrreducibleSpace C[X,I].blowUp :=
      HodgeAtoms.hironakaIntegralSchemeBlowUpEmptyOrIrreducible Xline.left C[X,I]
    have hne : Nonempty C[X,I].blowUp := by
      obtain ⟨x⟩ := (inferInstance : Nonempty X.left)
      exact ⟨(eqToHom (masterBlowup_left X I)) (g.infinityComponent.left x)⟩
    haveI : IrreducibleSpace C[X,I].blowUp := by
      rcases hempty with h | h
      · exact False.elim (h.false hne.some)
      · exact h
    haveI : IsReduced C[X,I].blowUp :=
      AlgebraicGeometry.Scheme.IdealSheafData.blowUp.isReduced C[X,I]
    haveI : Nonempty C[X,I].blowUp := hne
    haveI : IrreducibleSpace Wbl[X,I].left :=
      inferInstanceAs (IrreducibleSpace C[X,I].blowUp)
    haveI : IsReduced Wbl[X,I].left := inferInstanceAs (IsReduced C[X,I].blowUp)
    exact AlgebraicGeometry.isIntegral_of_irreducibleSpace_of_isReduced Wbl[X,I].left
  have hkerform : ((scalingActionEndpoint (B := S) (1 : Fin 2)).left.ker).comap
        (C[X,I].blowUpπ ≫ ((snd X Pline).left)) =
      (g.infinityComponent.left ≫ eqToHom (masterBlowup_left X I)).ker :=
    (blowupInfinityDivisor_eq_comap_snd X I
      ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g).symm
  rw [hkerform]
  haveI : IsClosedImmersion (g.infinityComponent.left ≫ eqToHom (masterBlowup_left X I)) := by
    obtain ⟨⟨hcl, -⟩, -, -⟩ := seidelMasterFixedNormalData X I r hr hcodim g
    haveI := hcl
    infer_instance
  haveI : Smooth Wbl[X,I].hom := SmoothOfRelativeDimension.smooth (n + 1) Wbl[X,I].hom
  have hjleft : g.infinityComponent.left ≫ eqToHom (masterBlowup_left X I) =
      (g.infinityComponent ≫ (masterBlowupIso X I).hom).left := by
    rw [Over.comp_left, masterBlowupIso_hom_left]
  rw [hjleft]
  haveI : IsClosedImmersion (g.infinityComponent ≫ (masterBlowupIso X I).hom).left := by
    obtain ⟨⟨hcl, -⟩, -, -⟩ := seidelMasterFixedNormalData X I r hr hcodim g
    haveI := hcl
    rw [Over.comp_left]
    exact IsClosedImmersion.comp _ _
  letI : C[X,I].blowUp.Over S := ⟨C[X,I].blowUpπ ≫ (X ⊗ Pline).hom⟩
  haveI : AlgebraicGeometry.IsIntegral C[X,I].blowUp :=
    inferInstanceAs (AlgebraicGeometry.IsIntegral Wbl[X,I].left)
  haveI : LocallyOfFiniteType (C[X,I].blowUp ↘ S) := by
    change LocallyOfFiniteType (C[X,I].blowUpπ ≫ (X ⊗ Pline).hom)
    change LocallyOfFiniteType Wbl[X,I].hom
    infer_instance
  haveI : ∀ x : C[X,I].blowUp, UniqueFactorizationMonoid
      (C[X,I].blowUp.presheaf.stalk x) := by
    intro x
    haveI : SmoothOfRelativeDimension (n + 1) (C[X,I].blowUpπ ≫ (X ⊗ Pline).hom) :=
      inferInstanceAs (SmoothOfRelativeDimension (n + 1) Wbl[X,I].hom)
    haveI : IsRegularLocalRing (C[X,I].blowUp.presheaf.stalk x) :=
      HodgeAtoms.isRegularLocalRing_stalk_of_smooth_complex (n := n + 1)
        (C[X,I].blowUpπ ≫ (X ⊗ Pline).hom) x
    exact (HodgeAtoms.regularLocalRing_isUFD _).2
  refine Scheme.Hom.isEffectiveCartier_ker_of_topologicalKrullDim_eq (n := n) _ ℂ ?_ ?_
  · exact_mod_cast TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension
      (f := Wbl[X,I].hom) (n := n + 1)
  · exact_mod_cast TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension
      (f := X.hom) (n := n)

/-- Invariance of the infinity divisor ideal under the transported torus action
on the blowup model. -/
theorem infinityDivisor_comap_invariant
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : G[X,I]) :
    letI := g.action
    let α := masterBlowupIso X I
    letI actWbl : ModObj (Grp.X T) Wbl[X,I] :=
      letI : IsMonHom (Iso.refl (Grp.X T)).hom := show IsMonHom (𝟙 (Grp.X T)) from inferInstance
      ModObj.ofIso (Iso.refl (Grp.X T)) α
    letI : ModObj (Grp.X T) (Over.mk Wbl[X,I].hom) := actWbl
    let j : X ⟶ Wbl[X,I] := g.infinityComponent ≫ α.hom
    let Dinf : Wbl[X,I].left.IdealSheafData :=
      ((scalingActionEndpoint (B := S) (1 : Fin 2)).left.ker).comap
        (C[X,I].blowUpπ ≫ (snd X Pline).left)
    Dinf.comap (ModObj.smul (M := Grp.X T) (X := Over.mk Wbl[X,I].hom)).left =
      Dinf.comap (snd (Grp.X T) (Over.mk Wbl[X,I].hom)).left := by
  letI := g.action
  let α : W[X,I] ≅ Wbl[X,I] := masterBlowupIso X I
  let actWbl : ModObj (Grp.X T) Wbl[X,I] :=
    letI : IsMonHom (Iso.refl (Grp.X T)).hom := show IsMonHom (𝟙 (Grp.X T)) from inferInstance
    ModObj.ofIso (Iso.refl (Grp.X T)) α
  letI := actWbl
  letI : ModObj (Grp.X T) (Over.mk Wbl[X,I].hom) := actWbl
  let j : X ⟶ Wbl[X,I] := g.infinityComponent ≫ α.hom
  let Dinf : Wbl[X,I].left.IdealSheafData :=
    ((scalingActionEndpoint (B := S) (1 : Fin 2)).left.ker).comap
      (C[X,I].blowUpπ ≫ (snd X Pline).left)
  change Dinf.comap (ModObj.smul (M := Grp.X T) (X := Over.mk Wbl[X,I].hom)).left =
    Dinf.comap (snd (Grp.X T) (Over.mk Wbl[X,I].hom)).left
  have hDinf : Dinf = j.left.ker := by
    have h := blowupInfinityDivisor_eq_comap_snd X I
      ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g
    have hjleft : j.left = g.infinityComponent.left ≫ eqToHom (masterBlowup_left X I) := by
      show (g.infinityComponent ≫ (masterBlowupIso X I).hom).left = _
      rw [Over.comp_left, masterBlowupIso_hom_left]
    rw [hjleft]
    exact h.symm
  letI : ModObj (Grp.X T) X := ModObj.trivialAction (Grp.X T) X
  obtain ⟨⟨-, hmodinf, -⟩, -, -⟩ := seidelMasterFixedNormalData X I r hr hcodim g
  have hjmod : IsModHom (Grp.X T) j := by
    constructor
    show (ModObj.smul (M := Grp.X T) (X := X)) ≫ j =
      ((Grp.X T) ◁ j) ≫ (ModObj.smul (M := Grp.X T) (X := Wbl[X,I]))
    have hinfeq := hmodinf.smul_hom
    calc (ModObj.smul (M := Grp.X T) (X := X)) ≫ j
        = ((ModObj.smul (M := Grp.X T) (X := X)) ≫ g.infinityComponent) ≫ α.hom := by
          rw [Category.assoc]
      _ = ((Grp.X T) ◁ g.infinityComponent) ≫ g.action.smul ≫ α.hom := by
          rw [hinfeq, Category.assoc]
          rfl
      _ = ((Grp.X T) ◁ j) ≫ (ModObj.smul (M := Grp.X T) (X := Wbl[X,I])) := by
          simp only [j, actWbl, ModObj.ofIso_smul, Iso.refl_hom, whiskerLeft_id,
            Category.id_comp]
          simp [MonoidalLeftActionStruct.actionHom, whiskerLeft_comp, Iso.hom_inv_id]
  haveI := hjmod
  haveI : IsClosedImmersion j.left := by
    obtain ⟨⟨hcl, -⟩, -, -⟩ := seidelMasterFixedNormalData X I r hr hcodim g
    haveI := hcl
    show IsClosedImmersion (g.infinityComponent ≫ α.hom).left
    rw [Over.comp_left]
    infer_instance
  obtain ⟨hq, ha, -⟩ := equivariantActionSquares (G := Grp.X T) j
  rw [hDinf]
  exact (Scheme.IdealSheafData.ker_eq_comap_of_isPullback j.left ha).symm.trans
    (Scheme.IdealSheafData.ker_eq_comap_of_isPullback j.left hq)

/-- The closed subscheme of the infinity divisor is isomorphic to `X` via the
ker lift, and is smooth of relative dimension `d + r`. -/
theorem infinity_ker_iso_smooth
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : G[X,I]) (d : ℕ) [SmoothOfRelativeDimension (d + r) X.hom]
    (Dinf : Wbl[X,I].left.IdealSheafData)
    (hDinf0 : Dinf = ((scalingActionEndpoint (B := S) (1 : Fin 2)).left.ker).comap
        (C[X,I].blowUpπ ≫ (snd X Pline).left)) :
    letI := g.action
    let α := masterBlowupIso X I
    let j : X ⟶ Wbl[X,I] := g.infinityComponent ≫ α.hom
    ∃ e : Dinf.subscheme ≅ X.left, e.hom ≫ j.left = Dinf.subschemeι ∧
      SmoothOfRelativeDimension (d + r) (Dinf.subschemeι ≫ Wbl[X,I].hom) := by
  subst hDinf0
  dsimp only
  letI := g.action
  let α : W[X,I] ≅ Wbl[X,I] := masterBlowupIso X I
  let j : X ⟶ Wbl[X,I] := g.infinityComponent ≫ α.hom
  let Dinf : Wbl[X,I].left.IdealSheafData :=
    ((scalingActionEndpoint (B := S) (1 : Fin 2)).left.ker).comap
      (C[X,I].blowUpπ ≫ (snd X Pline).left)
  have hDinf : Dinf = j.left.ker := by
    have h := blowupInfinityDivisor_eq_comap_snd X I
      ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g
    have hjleft : j.left = g.infinityComponent.left ≫ eqToHom (masterBlowup_left X I) := by
      show (g.infinityComponent ≫ (masterBlowupIso X I).hom).left = _
      rw [Over.comp_left, masterBlowupIso_hom_left]
    rw [hjleft]
    exact h.symm
  have hjclosed : IsClosedImmersion j.left := by
    obtain ⟨⟨hcl, -⟩, -, -⟩ := seidelMasterFixedNormalData X I r hr hcodim g
    haveI := hcl
    have hjleft : j.left = g.infinityComponent.left ≫ eqToHom (masterBlowup_left X I) := by
      show (g.infinityComponent ≫ (masterBlowupIso X I).hom).left = _
      rw [Over.comp_left, masterBlowupIso_hom_left]
    rw [hjleft]
    infer_instance
  haveI := hjclosed
  have hker_eq : Dinf.subschemeι.ker = j.left.ker := by
    rw [Scheme.IdealSheafData.ker_subschemeι, hDinf]
  haveI : IsIso (IsClosedImmersion.lift Dinf.subschemeι j.left hker_eq.le) :=
    IsClosedImmersion.isIso_lift _ _ hker_eq
  let e : Dinf.subscheme ≅ X.left :=
    (asIso (IsClosedImmersion.lift Dinf.subschemeι j.left hker_eq.le)).symm
  have he_fac : e.hom ≫ j.left = Dinf.subschemeι := by
    have hfac := IsClosedImmersion.lift_fac Dinf.subschemeι j.left hker_eq.le
    calc e.hom ≫ j.left =
        e.hom ≫ (IsClosedImmersion.lift Dinf.subschemeι j.left hker_eq.le ≫
          Dinf.subschemeι) := by
          rw [hfac]
      _ = Dinf.subschemeι := by
          show (asIso (IsClosedImmersion.lift Dinf.subschemeι j.left hker_eq.le)).inv ≫
            (IsClosedImmersion.lift Dinf.subschemeι j.left hker_eq.le ≫ Dinf.subschemeι) =
            Dinf.subschemeι
          simp [← Category.assoc]
  refine ⟨e, he_fac, ?_⟩
  have hres : IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{0} (d + r)) :=
    @HasRingHomProperty.instIsZariskiLocalAtSource _ _ inferInstance
  letI : MorphismProperty.RespectsIso (@SmoothOfRelativeDimension (d + r)) :=
    hres.toRespects
  have hcomp : Dinf.subschemeι ≫ Wbl[X,I].hom = e.hom ≫ X.hom := by
    rw [← he_fac, Category.assoc, Over.w j]
  rw [hcomp]
  exact (MorphismProperty.cancel_left_of_respectsIso
    (@SmoothOfRelativeDimension (d + r)) e.hom X.hom).2 inferInstance

/-- The value of the restricted Chern class of the invariant divisor line along the infinity
inclusion, for any model `W'` carrying a weight `-1` normal function. -/
theorem infinity_chern_eq_neg_lambda_of_sigma {X W' : Over S}
    [MulAction ℂˣ (ComplexPoint X)] [ContinuousSMul ℂˣ (ComplexPoint X)]
    (act : ModObj (Grp.X T) W') :
    letI : ModObj (Grp.X T) W' := act
    letI : ModObj (Grp.X T) (Over.mk W'.hom) := act
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W') :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W') :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W') := complexPoint_continuousSMul W'
    ∀ (_ : ∀ (t : ℂˣ) (x : ComplexPoint X), t • x = x)
    (j : X ⟶ W')
    (hj : ∀ (t : ℂˣ) (y : ComplexPoint X),
      Point.continuousMap j (t • y) = t • Point.continuousMap j y)
    [IsClosedImmersion j.left]
    (Dinf : W'.left.IdealSheafData)
    (e : Dinf.subscheme ≅ X.left) (_ : e.hom ≫ j.left = Dinf.subschemeι)
    {d : ℕ} [SmoothOfRelativeDimension d X.hom]
    [SmoothOfRelativeDimension (d + 1) (Over.mk W'.hom).hom]
    [SmoothOfRelativeDimension (d + 1) W'.hom]
    (hI : Dinf.IsEffectiveCartier)
    (linD : @CoherentLinearizationGeneral S (Grp.X T) inferInstance W'.left W'.hom
        act hI.toInvertibleSheaf.dual.obj)
      (A : AnalyticLineLinearization W'.hom act hI.toInvertibleSheaf.dual linD)
      (σ : ∀ y, (topologicalLineBundleOnPoints (Over.mk W'.hom) hI.toInvertibleSheaf.dual.obj
        (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible
          hI.toInvertibleSheaf.dual.obj)).Fiber y)
      (hinvσ : ∀ (t : ℂˣ) (y : ComplexPoint W'),
        A.lift t y (σ y) = σ (t • y))
      (hzeroσ : ∀ y, σ y = 0 ↔ y ∈ Set.range (Point.map
        (Over.homMk Dinf.subschemeι rfl : Over.mk (Dinf.subschemeι ≫ W'.hom) ⟶ W')))
      (hcoordσ : ∀ y₀, ContMDiffOn 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ) ω
          (fun z ↦ (trivializationAt ℂ
            (topologicalLineBundleOnPoints (Over.mk W'.hom) hI.toInvertibleSheaf.dual.obj
              (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible
                hI.toInvertibleSheaf.dual.obj)).Fiber y₀ ⟨z, σ z⟩).2)
          (trivializationAt ℂ
            (topologicalLineBundleOnPoints (Over.mk W'.hom) hI.toInvertibleSheaf.dual.obj
              (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible
                hI.toInvertibleSheaf.dual.obj)).Fiber y₀).baseSet ∧
        ∀ z ∈ (trivializationAt ℂ
            (topologicalLineBundleOnPoints (Over.mk W'.hom) hI.toInvertibleSheaf.dual.obj
              (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible
                hI.toInvertibleSheaf.dual.obj)).Fiber y₀).baseSet, σ z = 0 →
          mfderiv 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ)
            (fun z ↦ (trivializationAt ℂ
              (topologicalLineBundleOnPoints (Over.mk W'.hom) hI.toInvertibleSheaf.dual.obj
                (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible
                  hI.toInvertibleSheaf.dual.obj)).Fiber y₀ ⟨z, σ z⟩).2) z ≠ 0)
      (_ : ∃ (w : ComplexPoint W' → ℂ) (U : Set (ComplexPoint W')), IsOpen U ∧
        (∀ x : ComplexPoint X, Point.map j x ∈ U) ∧
        ContMDiffOn 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ) ω w U ∧
        (∀ x : ComplexPoint X, w (Point.map j x) = 0) ∧
        (∀ x : ComplexPoint X,
          mfderiv 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ) w (Point.map j x) ≠ 0) ∧
        (∀ (t : ℂˣ) (y : ComplexPoint W'), y ∈ U → w (t • y) = ((t : ℂ)⁻¹) * w y) ∧
        ∀ (t : ℂˣ) (y : ComplexPoint W'),
          MDifferentiableAt 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) (fun y => t • y) y),
    DirectSum.of (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint X) k : Type)) 2
        ((borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap j) hj 2).hom
          (equivariantFirstChernClass (ComplexPoint W')
            (topologicalLineBundleOnPoints (Over.mk W'.hom) hI.toInvertibleSheaf.dual.obj
              (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible
                hI.toInvertibleSheaf.dual.obj)).Fiber
            A.lift A.lift_one A.lift_mul A.lift_continuous)) =
      -borelLambda (ComplexPoint X) ℂ := by
  exact fun htriv j hj _ Dinf e he_fac d _ _ _ hI linD A σ hinvσ hzeroσ hcoordσ hw => by
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W') :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W') :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W') := complexPoint_continuousSMul W'
    have hjemb : Manifold.IsSmoothEmbedding 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) ω
        (Point.map j : ComplexPoint X → ComplexPoint W') :=
      closedImmersion_complexPoint_isSmoothEmbedding j (d + 1) d
    exact borelRestriction_chern_eq_neg_lambda_of_transverse_zero (n := d)
      htriv (Point.continuousMap j) hj
      (fun _ => (complexPoint_map_contMDiff X W' j d (d + 1)).mdifferentiableAt (by simp))
      (fun x => hjemb.isImmersion.mfderiv_injective (by simp) x) _ A.lift A.lift_one A.lift_mul
      A.lift_continuous σ hcoordσ
      (fun x => ((hzeroσ _).trans (infinity_zero_set_iff Dinf j e he_fac _)).2 ⟨x, rfl⟩) hinvσ hw

/-- **Value at one for the infinity component.** For the degeneration data of the
support charts, the Borel pullback along the infinity inclusion of the finite
Borel complex Gysin pushforward of `1` along that inclusion is `-λ`: the
equivariant Euler class of the trivial normal line bundle of the infinity
divisor with weight `-1`. -/
theorem finiteBorelComplexGysin_infinity_pullback_one_eq_neg_lambda
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : G[X,I]) :
    let W := W[X,I]
    letI := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul W
    letI : MulAction ℂˣ (ComplexPoint X) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
    letI := trivialTorusAction_continuousSMul (ComplexPoint X)
    let H := masterBorelSupportCharts X I r hr hcodim g
    let d := H.choose
    let smooth := H.choose_spec.choose_spec.choose_spec.2.2
    letI := smooth.choose
    letI := smooth.choose_spec.choose
    letI := smooth.choose_spec.choose_spec.choose
    letI := smooth.choose_spec.choose_spec.choose_spec.choose
    let hX := smooth.choose_spec.choose_spec.choose_spec.choose_spec.1
    let hW := smooth.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2
    borelCohomologyRingPullback (R := ℂ) (Point.continuousMap g.infinityComponent)
        (masterFixedInclusion_equivariant g (coprod.inl ≫ coprod.inl)
          (iF := g.infinityComponent) (by simp))
        (finiteBorelComplexGysin (d + r) (d + r + 1) (by omega)
          (Point.continuousMap g.infinityComponent)
          (masterFixedInclusion_equivariant g (coprod.inl ≫ coprod.inl)
            (iF := g.infinityComponent) (by simp)) hX hW 1) =
      -borelLambda (ComplexPoint X) ℂ := by
  dsimp only
  let W := W[X,I]
  letI := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul W
  letI : MulAction ℂˣ (ComplexPoint X) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
  letI := trivialTorusAction_continuousSMul (ComplexPoint X)
  let H := masterBorelSupportCharts X I r hr hcodim g
  let d := H.choose
  have hData := H.choose_spec.choose_spec.choose_spec
  let smooth := hData.2.2
  letI := smooth.choose
  letI := smooth.choose_spec.choose
  letI := smooth.choose_spec.choose_spec.choose
  letI := smooth.choose_spec.choose_spec.choose_spec.choose
  have hCharts := smooth.choose_spec.choose_spec.choose_spec.choose_spec
  have hX := hCharts.1
  have hW := hCharts.2.2.2
  have hsmoothW : SmoothOfRelativeDimension (d + r + 1) W[X,I].hom :=
    smooth.choose_spec.choose_spec.choose_spec.choose
  let α : W[X,I] ≅ Wbl[X,I] := masterBlowupIso X I
  let actWbl : ModObj (Grp.X T) Wbl[X,I] :=
    letI : IsMonHom (Iso.refl (Grp.X T)).hom := show IsMonHom (𝟙 (Grp.X T)) from inferInstance
    ModObj.ofIso (Iso.refl (Grp.X T)) α
  letI := actWbl
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint Wbl[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint Wbl[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul Wbl[X,I]
  have hwbl : SmoothOfRelativeDimension (d + r + 1) Wbl[X,I].hom := by
    have hloc : IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{0} (d + r + 1)) :=
      @HasRingHomProperty.instIsZariskiLocalAtSource _ _ inferInstance
    letI : MorphismProperty.RespectsIso (@SmoothOfRelativeDimension (d + r + 1)) :=
      hloc.toRespects
    have h1 : α.inv.left ≫ W[X,I].hom = Wbl[X,I].hom := Over.w α.inv
    rw [← h1]
    exact (MorphismProperty.cancel_left_of_respectsIso
      (@SmoothOfRelativeDimension (d + r + 1)) α.inv.left W[X,I].hom).2 hsmoothW
  letI := hwbl
  let j : X ⟶ Wbl[X,I] := g.infinityComponent ≫ α.hom
  have hjα : g.infinityComponent ≫ α.hom = j := rfl
  have hiota : ∀ (t : ℂˣ) (y : ComplexPoint X),
      Point.continuousMap g.infinityComponent (t • y) =
        t • Point.continuousMap g.infinityComponent y :=
    masterFixedInclusion_equivariant g (coprod.inl ≫ coprod.inl)
      (iF := g.infinityComponent) (by simp)
  have hα : ∀ (t : ℂˣ) (y : ComplexPoint W[X,I]),
      Point.continuousMap α.hom (t • y) = t • Point.continuousMap α.hom y := by
    intro t y
    show (t • y) ≫ α.hom = lift (ClosedPointAction.pointsEquiv.symm t) (y ≫ α.hom) ≫
      ((𝟙 (Grp.X T) ⊗ₘ α.inv) ≫ g.action.smul ≫ α.hom)
    have h' : (t • y) = lift (ClosedPointAction.pointsEquiv.symm t) y ≫ g.action.smul := rfl
    rw [h', lift_map_assoc, Category.comp_id, Category.assoc, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  have hcomp : ∀ y : ComplexPoint X, Point.continuousMap j y =
      Point.continuousMap α.hom (Point.continuousMap g.infinityComponent y) := by
    intro y
    show Point.map j y = Point.map α.hom (Point.map g.infinityComponent y)
    rw [← hjα, Point.map_comp_apply]
  have hj : ∀ (t : ℂˣ) (y : ComplexPoint X),
      Point.continuousMap j (t • y) = t • Point.continuousMap j y := by
    intro t y
    rw [hcomp, hcomp, hiota, hα]
  obtain ⟨Dinf, hDinf0⟩ : ∃ D, D = ((scalingActionEndpoint (B := S) (1 : Fin 2)).left.ker).comap
      (C[X,I].blowUpπ ≫ (snd X Pline).left) := ⟨_, rfl⟩
  have hDinf : Dinf = j.left.ker := by
    rw [hDinf0]
    have h := blowupInfinityDivisor_eq_comap_snd X I
      ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g
    have hjleft : j.left = g.infinityComponent.left ≫ eqToHom (masterBlowup_left X I) := by
      show (g.infinityComponent ≫ (masterBlowupIso X I).hom).left = _
      rw [Over.comp_left, masterBlowupIso_hom_left]
    rw [hjleft]
    exact h.symm
  obtain ⟨e, he_fac, hsub⟩ := infinity_ker_iso_smooth X I r hr hcodim g d Dinf hDinf0
  have hI : Dinf.IsEffectiveCartier := by
    rw [hDinf0]
    exact infinityDivisor_isEffectiveCartier X I r hr hcodim g (d + r)
  letI := hsub
  haveI : Flat (Grp.X T).hom := AlgebraicGeometry.flat_of_field _
  letI : ModObj (Grp.X T) (Over.mk Wbl[X,I].hom) := actWbl
  haveI : Smooth Wbl[X,I].hom := SmoothOfRelativeDimension.smooth (d + r + 1) Wbl[X,I].hom
  haveI : IsLocallyNoetherian Wbl[X,I].left :=
    LocallyOfFiniteType.isLocallyNoetherian Wbl[X,I].hom
  have hinv : Dinf.comap (ModObj.smul (M := Grp.X T) (X := Over.mk Wbl[X,I].hom)).left =
      Dinf.comap (snd (Grp.X T) (Over.mk Wbl[X,I].hom)).left := by
    rw [hDinf0]
    exact infinityDivisor_comap_invariant X I r hr hcodim g
  letI : SmoothOfRelativeDimension (d + r + 1) (Over.mk Wbl[X,I].hom).hom := hwbl
  letI : SmoothOfRelativeDimension (d + r)
      (Dinf.subschemeι ≫ (Over.mk Wbl[X,I].hom).hom) := hsub
  have hfemb : Manifold.IsSmoothEmbedding 𝓘(ℂ, Fin (d + r) → ℂ) 𝓘(ℂ, Fin (d + r + 1) → ℂ) ω
      (Point.continuousMap g.infinityComponent) := by
    obtain ⟨⟨hcl, -⟩, -, -⟩ := seidelMasterFixedNormalData X I r hr hcodim g
    haveI := hcl
    exact closedImmersion_complexPoint_isSmoothEmbedding g.infinityComponent (d + r + 1) (d + r)
  obtain ⟨linD', A, σ, hinvσ, hzeroσ, hcoordσ⟩ :=
    exists_invariant_section_of_invariant_cartier Wbl[X,I].hom (d + r) actWbl Dinf hI hinv
  have hbridge := infinity_bridge_of_sigma actWbl g.infinityComponent hiota α hα j hj hjα
    Dinf e he_fac hX hW hfemb hI hinv linD' A σ hinvσ hzeroσ hcoordσ
  refine hbridge.trans ?_
  haveI : IsClosedImmersion j.left := by
    obtain ⟨⟨hcl, -⟩, -, -⟩ := seidelMasterFixedNormalData X I r hr hcodim g
    haveI := hcl
    show IsClosedImmersion (g.infinityComponent ≫ α.hom).left
    rw [Over.comp_left]
    infer_instance
  exact infinity_chern_eq_neg_lambda_of_sigma actWbl (fun _ _ => rfl) j hj Dinf e he_fac
    (d := d + r) hI linD' A σ hinvσ hzeroσ hcoordσ
    (exists_masterInfinity_normal_function X I g (d + r + 1))

end HodgeAtoms
