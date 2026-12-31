module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.smooth_center_normal_cone.regular_immersion_conormal_algebra.regular_closed_immersion
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
import TauCeti.RingTheory.Regular.RegularSequence
import StacksFrontier.AlgebraicGeometry.Divisors.Relative.SmoothSection
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.RegularImmersion.Composition
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.RegularImmersion.KoszulRegularSmoothCover
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.RegularIdealSheaf.FlatBaseChange
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.RegularIdealSheaf.ClosedBridge
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.RegularImmersion.AffineRegular
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.RegularImmersion.NoetherianRegularKoszul
import StacksFrontier.AlgebraicGeometry.RegularImmersion.OpenIndependence
import StacksFrontier.AlgebraicGeometry.Intersection.ReductionToTheDiagonal.DiagonalRegularSequence

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

namespace HodgeAtoms

/-- A closed lift of a regular closed immersion along a smooth separated map
is regular, allowing an isomorphic source. -/
@[blueprint "regular_closed_immersion_smooth_lift"]
theorem regularImmersionOfSmoothLift {A Z Y X : Scheme}
    (i : Z ⟶ X) (hi : IsRegularClosedImmersion i)
    (p : Y ⟶ X) [Smooth p] [IsSeparated p]
    (j : A ⟶ Y) [IsClosedImmersion j] (e : Z ≅ A)
    (h : e.hom ≫ j ≫ p = i) : IsRegularClosedImmersion j := by
  have bridge {W V : Scheme} (j : W ⟶ V) [IsClosedImmersion j] :
      IsRegularClosedImmersion j ↔
        Stacks.AlgebraicGeometry.RegularIdealSheaf.IsRegularImmersion j := by
    constructor
    · intro hj
      apply Stacks.AlgebraicGeometry.isRegularImmersion_of_isRegularIdealSheaf j
      rw [Stacks.AlgebraicGeometry.RegularIdealSheaf.isRegularIdealSheaf_iff_exists_affine_generators]
      intro x hx
      rw [Stacks.AlgebraicGeometry.definingIdealQuotient_support_eq_range j] at hx
      obtain ⟨z, rfl⟩ := hx
      obtain ⟨U, hzU, rs, hrs, hideal⟩ := hj.2 z
      refine ⟨U, hzU, rs.length, rs.get, ?_, ?_⟩
      · rw [Stacks.AlgebraicGeometry.RegularIdealSheaf.isGeneratedByOn_definingIdealOfHom_iff,
          ← hideal]
        conv_lhs => rw [← List.ofFn_get rs]
        rw [Ideal.ofList_ofFn]
      · rw [List.ofFn_get]
        exact hrs.toIsWeaklyRegular
    · intro hj
      have hreg := Stacks.Intersection.Diagonal.isRegularIdealSheaf_of_isRegularImmersion j hj
      refine ⟨inferInstance, fun z => ?_⟩
      have hx : j z ∈ Stacks.AlgebraicGeometry.RegularIdealSheaf.idealQuotientSupport
          V.toRingedSpace
          (Stacks.AlgebraicGeometry.RegularIdealSheaf.definingIdealOfHom j) := by
        rw [Stacks.AlgebraicGeometry.definingIdealQuotient_support_eq_range j]
        exact ⟨z, rfl⟩
      obtain ⟨U, hzU, r, f, hgen, hweak⟩ :=
        (Stacks.AlgebraicGeometry.RegularIdealSheaf.isRegularIdealSheaf_iff_exists_affine_generators
          V _).mp hreg (j z) hx
      have hkereq : (Scheme.Hom.ker j).ideal U = Ideal.span (Set.range f) :=
        (Stacks.AlgebraicGeometry.RegularIdealSheaf.isGeneratedByOn_definingIdealOfHom_iff
          j U f).mp hgen
      have hxsupp : j z ∈ ((Scheme.Hom.ker j).support : Set V) := by
        rw [Scheme.Hom.support_ker]
        exact subset_closure ⟨z, rfl⟩
      have hleprime : (Scheme.Hom.ker j).ideal U ≤
          (U.property.primeIdealOf ⟨j z, hzU⟩).asIdeal :=
        (Scheme.IdealSheafData.mem_support_iff_ideal_le_primeIdealOf _ U hzU).mp hxsupp
      have hprimene : (U.property.primeIdealOf ⟨j z, hzU⟩).asIdeal ≠ ⊤ :=
        Ideal.IsPrime.ne_top inferInstance
      refine ⟨U, hzU, List.ofFn f, ?_, ?_⟩
      · refine ⟨hweak, ?_⟩
        intro htopEq
        have hsmul : Ideal.ofList (List.ofFn f) •
            (⊤ : Submodule Γ(V, U.val) Γ(V, U.val)) =
            Ideal.ofList (List.ofFn f) := by
          rw [Ideal.smul_eq_mul, Ideal.mul_top]
        have hidtop : (Scheme.Hom.ker j).ideal U = ⊤ := by
          rw [hkereq, ← Ideal.ofList_ofFn, ← hsmul]
          exact htopEq.symm
        rw [hidtop] at hleprime
        exact hprimene (top_le_iff.mp hleprime)
      · rw [Ideal.ofList_ofFn]
        exact hkereq.symm
  have : IsClosedImmersion i := hi.1
  let s : Z ⟶ pullback p i := pullback.lift (e.hom ≫ j) (𝟙 Z) (by
    rw [Category.assoc, h, Category.id_comp])
  have hs : s ≫ pullback.snd p i = 𝟙 Z := pullback.lift_snd _ _ _
  have : IsClosedImmersion s := Scheme.Hom.isClosedImmersion_of_comp_eq_id s hs
  have hreg := Stacks.AlgebraicGeometry.isRegularImmersion_of_smooth_section
    (pullback.snd p i) s hs
  have hbase := Stacks.AlgebraicGeometry.isRegularImmersion_of_isPullback_of_flat
    (IsPullback.of_hasPullback p i) ((bridge i).mp hi)
  have hcomp := Stacks.AlgebraicGeometry.isRegularImmersion_comp s (pullback.fst p i)
    hreg hbase
  have ht := Stacks.AlgebraicGeometry.isRegularImmersion_comp_iso e.symm _ hcomp
  have hs' : s ≫ pullback.fst p i = e.hom ≫ j := pullback.lift_fst _ _ _
  have he : e.symm.hom ≫ s ≫ pullback.fst p i = j := by rw [hs']; simp
  apply (bridge j).mpr
  simpa only [he] using ht

end HodgeAtoms
