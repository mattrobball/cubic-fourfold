module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import HodgeAtoms.Nodes.«def».concept.stable_map_polarization.data_leaf1
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Pullback
public import StacksFrontier.AlgebraicGeometry.Smooth.InfinitesimalLifting
import HodgeAtoms.Nodes.«def».qrr_flow.grr.projective_ambient_smooth.sheaf_lift
import HodgeAtoms.Nodes.«def».qrr_flow.grr.projective_ambient_smooth.sheaf_lift_degree
import HodgeAtoms.Nodes.«def».qrr_flow.grr.projective_ambient_smooth.section_lift
import HodgeAtoms.Nodes.«def».qrr_flow.grr.projective_ambient_smooth.map_from_sections
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.CoordinateSection
import StacksFrontier.Deformation.Artin.Obstruction.NaiveVersalityOpenRestriction

/-! # Lifting maps from genus-zero curves to projective space -/

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- The line bundle `O(1)` on standard projective space is globally generated. -/
theorem isGloballyGenerated_standardProjectiveO1 (r : ℕ) :
    (standardProjectiveO1 r).2.IsGloballyGenerated := by
  refine InvertibleSheaf.isGloballyGenerated_iff.mpr fun x => ?_
  have hx : x ∈ (⨆ i, (standardProjectiveO1 r).2.obj.nonvanishingLocus
      (Proj.polynomialCoordinateSection (R := ℂ) (I := Fin (r + 1)) ⊤ i) :
        (standardProjectiveO1 r).1.left.Opens) := by
    have h : (⨆ i, (standardProjectiveO1 r).2.obj.nonvanishingLocus
      (Proj.polynomialCoordinateSection (R := ℂ) (I := Fin (r + 1)) ⊤ i) :
        (standardProjectiveO1 r).1.left.Opens) = ⊤ := by
      refine Eq.trans (iSup_congr fun i =>
        (Proj.nonvanishingLocus_polynomialCoordinateSection (R := ℂ) ⊤ i).trans
          (top_inf_eq _)) ?_
      exact Proj.iSup_basicOpen_X_eq_top ℂ (Fin (r + 1))
    rw [h]; trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  exact ⟨_, hi⟩

/-- A map from a genus-zero prestable curve to projective space lifts to every flat lift of the
curve along a small extension. -/
theorem exists_standardProjective_lift_of_smallExtension (r : ℕ)
    {B' B : CommRingCat.{0}} (φ : B' ⟶ B) (hφ : Stacks.InfinitesimalLifting.IsSmallExtension φ)
    {X X' : Scheme.{0}} {f : X ⟶ Spec B} {f' : X' ⟶ Spec B'} {p : X ⟶ X'} [PrestableFamily f']
    (hgen : GenusZero f') (hsq : IsPullback p f f' (Spec.map φ))
    (b : Spec B' ⟶ Spec (CommRingCat.of ℂ)) (μ : X ⟶ (standardProjectiveO1 r).1.left)
    (hμ : μ ≫ (standardProjectiveO1 r).1.hom = f ≫ Spec.map φ ≫ b) :
    ∃ μ' : X' ⟶ (standardProjectiveO1 r).1.left,
      p ≫ μ' = μ ∧ μ' ≫ (standardProjectiveO1 r).1.hom = f' ≫ b := by
  have hs : Function.Surjective φ := hφ.2.2.2.2.1
  obtain ⟨L', ⟨e⟩⟩ := exists_invertibleSheaf_lift_of_smallExtension φ hφ hsq
    ((InvertibleSheaf.pullback μ).obj (standardProjectiveO1 r).2)
  have hL : ((InvertibleSheaf.pullback p).obj L').IsGloballyGenerated :=
    (InvertibleSheaf.isGloballyGenerated_iff_of_iso
      (eqToIso (InvertibleSheaf.pullback_obj_obj p L') ≪≫ e)).mpr
      ((isGloballyGenerated_standardProjectiveO1 r).pullback μ)
  have hp : Function.Surjective p := by
    have : Surjective (Spec.map φ) := by
      have h1 : IsLocalRing B' := hφ.1
      have h2 : IsLocalRing B := hφ.2.1
      have h3 : IsArtinianRing B' := hφ.2.2.1
      exact ⟨fun y => ⟨IsLocalRing.closedPoint B,
        Stacks.Deformation.Artin.subsingleton_spec_of_isArtinianRing B' _ _⟩⟩
    have : Surjective p := MorphismProperty.of_isPullback hsq.flip this
    exact p.surjective
  exact exists_standardProjective_lift_of_surjective_sections r p hp (f' ≫ b) μ
    (by rw [hμ, reassoc_of% hsq.w]) L'
    (e ≪≫ eqToIso (InvertibleSheaf.pullback_obj_obj μ _))
    (surjective_pullbackSectionsLE_of_genusZero φ hs hgen hsq L'
      fun K _ _ s v hv => eulerDegree_component_nonneg_of_smallExtension φ hφ hsq L' hL K s v hv)

end HodgeAtoms.Stack
