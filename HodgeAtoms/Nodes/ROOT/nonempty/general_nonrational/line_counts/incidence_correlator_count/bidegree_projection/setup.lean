module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.bidegree_top_intersection
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Restriction
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.LineBundle.Power
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.standard_projective_comparison
public import Oka.AlgebraicGeometry.ProjectiveSpace.Hyperplane
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Order
public import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
public import TauCeti.AlgebraicGeometry.Scheme.LocalDimension
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.PointwiseDimension
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.Dimension
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import TauCeti.AlgebraicGeometry.Geometrically.Irreducible
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral.isReduced_of_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.projective_space_variety.integral_connected
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.bidegree_projection.setup_public.H1k
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.bidegree_projection.setup_public.H2k
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.bidegree_projection.setup_public.L
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.bidegree_projection.setup_public.R
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.bidegree_projection.setup_public.instWOver
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.bidegree_projection.setup_public.instWProper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.sheaf_unit_section_public.unitToMod

@[expose] public section


open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace Order
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow

namespace HodgeAtoms

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

namespace BidegProj

open HodgeAtoms.LineIncidence

open Classical

lemma pushforward_comp_apply {A B C : Scheme.{0}}
    [IsLocallyNoetherian A] [IsLocallyNoetherian B] [IsLocallyNoetherian C]
    (f : A ⟶ B) (g : B ⟶ C) [IsClosedImmersion f] [IsClosedImmersion g]
    {k : ℤ} (x : ChowGroup A k) :
    ChowGroup.pushforward g (ChowGroup.pushforward f x) =
      ChowGroup.pushforward (f ≫ g) x := by
  rw [← AddMonoidHom.comp_apply, ← ChowGroup.pushforward_comp]

lemma pushforward_congr {A B : Scheme.{0}}
    [IsLocallyNoetherian A] [IsLocallyNoetherian B]
    {f g : A ⟶ B} [IsClosedImmersion f] [IsClosedImmersion g] (h : f = g) {k : ℤ} :
    ChowGroup.pushforward f (k := k) = ChowGroup.pushforward g (k := k) := by
  subst h; rfl

lemma hDegPush {Z X : Scheme.{0}} [Z.Over (Spec (CommRingCat.of ℂ))]
    [X.Over (Spec (CommRingCat.of ℂ))] [IsProper (Z ↘ Spec (CommRingCat.of ℂ))]
    [IsProper (X ↘ Spec (CommRingCat.of ℂ))]
    (i : Z ⟶ X) [IsClosedImmersion i] [i.IsOver (Spec (CommRingCat.of ℂ))] :
    haveI := LocallyOfFiniteType.isLocallyNoetherian (Z ↘ Spec (CommRingCat.of ℂ))
    haveI := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (CommRingCat.of ℂ))
    ∀ (β : ChowGroup Z 0),
    (HodgeAtoms.Chow.properDegreeOfZeroCycles ℂ X).1 (ChowGroup.pushforward i β) =
      (HodgeAtoms.Chow.properDegreeOfZeroCycles ℂ Z).1 β := by
  classical
  intro β
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian (Z ↘ Spec (CommRingCat.of ℂ))
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (CommRingCat.of ℂ))
  have : CompactSpace Z := (quasiCompact_iff_compactSpace (Z ↘ Spec (CommRingCat.of ℂ))).mp inferInstance
  have : CompactSpace X := (quasiCompact_iff_compactSpace (X ↘ Spec (CommRingCat.of ℂ))).mp inferInstance
  obtain ⟨β', rfl⟩ := cycleClass_surjective β
  rw [ChowGroup.pushforward_cycleClass]
  dsimp only [HodgeAtoms.Chow.properDegreeOfZeroCycles, HodgeAtoms.Chow.ChowGroup.degree]
  erw [ChowGroup.lift_cycleClass, ChowGroup.lift_cycleClass]
  rw [cyclesDegree_apply, cyclesDegree_apply, ← AlgebraicCycle.degree_apply,
    ← AlgebraicCycle.degree_apply, coe_cyclesPushforward]
  exact AlgebraicCycle.degree_map_height ℂ i β'.val





scoped instance instWCompact (m n : ℕ) : CompactSpace (W m n) :=
  (quasiCompact_iff_compactSpace (W m n ↘ Spec (CommRingCat.of ℂ))).mp inferInstance



scoped instance hHypClosed (k : ℕ) : IsClosedImmersion (hyp k) :=
  inferInstanceAs (IsClosedImmersion (ProjectiveSpace.hyperplane k ℂ))

@[no_expose] def hHypPullO1 (k : ℕ) :
    (Scheme.Modules.pullback (hyp k)).obj (O1k (k + 1)).obj ≅ (O1k k).obj :=
  Proj.pullbackTwistingSheafIso (ProjectiveSpace.hyperplaneGradedHom k ℂ)
    (ProjectiveSpace.irrelevant_le_map_hyperplaneGradedHom k ℂ)
    (fun j : Fin (k + 2) => MvPolynomial.X j)
    (fun j => MvPolynomial.isHomogeneous_X ℂ j)
    (ProjectiveSpace.iSup_U (k + 1) ℂ) 1









abbrev Bk (m n i j : ℕ) : InvertibleSheaf (W m n) :=
  bidegreeLineBundle (Spec (CommRingCat.of ℂ)) (P m) (P n) (O1k m) (O1k n) i j

@[no_expose] def hιL_H1 (m n : ℕ) :
    (InvertibleSheaf.pullback (ιL m n)).obj (H1k (m + 1) n) ≅ H1k m n :=
  (InvertibleSheaf.pullbackComp (ιL m n) (pullback.fst _ _)).app _ ≪≫
    eqToIso (congrArg (fun φ => (InvertibleSheaf.pullback φ).obj (O1k (m + 1)))
      (by dsimp only [ιL]; exact pullback.lift_fst _ _ _)) ≪≫
    (InvertibleSheaf.pullbackComp (pullback.fst _ _) (hyp m)).symm.app _ ≪≫
    (InvertibleSheaf.pullback (pullback.fst _ _)).mapIso (ObjectProperty.isoMk _ (hHypPullO1 m))

@[no_expose] def hιL_H2 (m n : ℕ) :
    (InvertibleSheaf.pullback (ιL m n)).obj (H2k (m + 1) n) ≅ H2k m n :=
  (InvertibleSheaf.pullbackComp (ιL m n) (pullback.snd _ _)).app _ ≪≫
    eqToIso (congrArg (fun φ => (InvertibleSheaf.pullback φ).obj (O1k n))
      (by dsimp only [ιL]; exact pullback.lift_snd _ _ _))

@[no_expose] def hιR_H1 (m n : ℕ) :
    (InvertibleSheaf.pullback (ιR m n)).obj (H1k m (n + 1)) ≅ H1k m n :=
  (InvertibleSheaf.pullbackComp (ιR m n) (pullback.fst _ _)).app _ ≪≫
    eqToIso (congrArg (fun φ => (InvertibleSheaf.pullback φ).obj (O1k m))
      (by dsimp only [ιR]; exact pullback.lift_fst _ _ _))

@[no_expose] def hιR_H2 (m n : ℕ) :
    (InvertibleSheaf.pullback (ιR m n)).obj (H2k m (n + 1)) ≅ H2k m n :=
  (InvertibleSheaf.pullbackComp (ιR m n) (pullback.snd _ _)).app _ ≪≫
    eqToIso (congrArg (fun φ => (InvertibleSheaf.pullback φ).obj (O1k (n + 1)))
      (by dsimp only [ιR]; exact pullback.lift_snd _ _ _)) ≪≫
    (InvertibleSheaf.pullbackComp (pullback.snd _ _) (hyp n)).symm.app _ ≪≫
    (InvertibleSheaf.pullback (pullback.snd _ _)).mapIso (ObjectProperty.isoMk _ (hHypPullO1 n))

@[no_expose] def hPullBideg {X Y : Scheme.{0}} (f : X ⟶ Y) (L₁ L₂ : InvertibleSheaf Y)
    (L₁' L₂' : InvertibleSheaf X)
    (e₁ : (InvertibleSheaf.pullback f).obj L₁ ≅ L₁')
    (e₂ : (InvertibleSheaf.pullback f).obj L₂ ≅ L₂') (i j : ℕ) :
    (InvertibleSheaf.pullback f).obj
        (InvertibleSheaf.tensorProduct (TauCeti.tensorPow L₁ i) (TauCeti.tensorPow L₂ j)) ≅
      InvertibleSheaf.tensorProduct (TauCeti.tensorPow L₁' i) (TauCeti.tensorPow L₂' j) :=
  InvertibleSheaf.pullbackTensorProductIso f (TauCeti.tensorPow L₁ i) (TauCeti.tensorPow L₂ j) ≪≫
    InvertibleSheaf.tensorProductCongrLeft
      ((InvertibleSheaf.pullback f).mapTensorPowIso L₁ i ≪≫ TauCeti.tensorPowMapIso e₁ i) ≪≫
    InvertibleSheaf.tensorProductCongrRight
      ((InvertibleSheaf.pullback f).mapTensorPowIso L₂ j ≪≫ TauCeti.tensorPowMapIso e₂ j)

scoped instance hP_smooth (k : ℕ) : SmoothOfRelativeDimension k (P k).hom := by
  haveI : SmoothOfRelativeDimension k (ProjectiveSpace.toBase (Fin (k + 1)) (Spec (CommRingCat.of ℂ))) :=
    projective_space_smooth_relative_dimension k
  have hcmp : (standardProjectiveComparison k).hom ≫
      ProjectiveSpace.toBase (Fin (k + 1)) (Spec (CommRingCat.of ℂ)) = (P k).hom := by
    have h1 : (standardProjectiveComparison k).hom ≫
        ProjectiveSpace.toBase (Fin (k + 1)) (Spec (CommRingCat.of ℂ)) =
        Proj.projToSpec (Fin (k + 1)) ℂ := IsPullback.isoPullback_hom_fst _
    have hProj : (P k).hom = Proj.projToSpec (Fin (k + 1)) ℂ := by
      change Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (k + 1)) ℂ) = _
      rw [Proj.toSpecCoeff_def]
      rfl
    exact h1.trans hProj.symm
  rw [← hcmp]
  simpa only [Nat.zero_add] using
    smoothOfRelativeDimension_comp (n := 0) (m := k) (standardProjectiveComparison k).hom
      (ProjectiveSpace.toBase (Fin (k + 1)) (Spec (CommRingCat.of ℂ)))

scoped instance hP_int (k : ℕ) : IsIntegral (P k).left := by
  have : Smooth (P k).hom := SmoothOfRelativeDimension.smooth k (P k).hom
  have : IsReduced (P k).left := isReduced_of_smooth (P k).hom
  have : IrreducibleSpace (P k).left := by
    haveI := (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.projective_space_variety.integral_connected ℂ k).1
    exact (inferInstance : IrreducibleSpace (Proj (MvPolynomial.homogeneousSubmodule (Fin (k + 1)) ℂ)))
  exact isIntegral_of_irreducibleSpace_of_isReduced (P k).left

scoped instance hW_smooth (m n : ℕ) : SmoothOfRelativeDimension (m + n) (W m n ↘ Spec (CommRingCat.of ℂ)) := by
  have : SmoothOfRelativeDimension n (pullback.fst (P m).hom (P n).hom) := inferInstance
  change SmoothOfRelativeDimension (m + n) (pullback.fst (P m).hom (P n).hom ≫ (P m).hom)
  rw [Nat.add_comm]
  exact smoothOfRelativeDimension_comp (n := n) (m := m)
    (pullback.fst (P m).hom (P n).hom) (P m).hom


end BidegProj
end
end HodgeAtoms
end
