module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.AlgebraicGeometry.ResidueField

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Two field extensions of a field `K` (given as morphisms of spectra) have a common
algebraically closed extension: there are an algebraically closed field `L` and morphisms
`Spec L ⟶ Spec L1`, `Spec L ⟶ Spec L2` whose composites to `Spec K` agree. Route: the
morphism `Spec L2 ⟶ Spec K` is surjective (both spectra have a subsingleton of points), so
the geometric-point lift along it applied to `Spec L1 ⟶ Spec K` gives the common extension
directly. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_relation_chart_jointly_mono_local_lift_common_extension"]
theorem glue_wellNighAffine_coarseSpaces_relationChartJointlyMono_localLift_commonExtension
    (K L1 L2 : Type u) [Field K] [Field L1] [Field L2]
    (ι1 : Spec (CommRingCat.of L1) ⟶ Spec (CommRingCat.of K))
    (ι2 : Spec (CommRingCat.of L2) ⟶ Spec (CommRingCat.of K)) :
    ∃ (L : Type u) (instFL : Field L) (instAlgL : @IsAlgClosed L instFL),
      letI := instFL
      letI := instAlgL
      ∃ (a : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of L1))
        (b : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of L2)), a ≫ ι1 = b ≫ ι2 := by
  have hsurj : Surjective ι2 :=
    ⟨fun _ ↦ ⟨Classical.arbitrary _, Subsingleton.elim _ _⟩⟩
  obtain ⟨L, instFL, instAlgL, instAlgL1L, y, hy⟩ :=
    ι2.exists_comp_eq_specMap_comp_of_surjective ι1
  letI := instFL
  letI := instAlgL
  letI := instAlgL1L
  exact ⟨L, instFL, instAlgL,
    Spec.map (CommRingCat.ofHom (algebraMap L1 L)), y, hy.symm⟩

end HodgeAtoms.Stack
