module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import HodgeAtoms.Nodes.def.stack_layer.marked_map_groupoids
import HodgeAtoms.Nodes.«def».stack_layer.genus_zero.pullback
import HodgeAtoms.Nodes.«def».stack_layer.users.degree_substack.exists_fg_subalgebra_spec_range_subset_open
import HodgeAtoms.Nodes.«def».stack_layer.users.degree_substack.fibre_betti_unit_eq_zero_iff_subsingleton_cohomology_one
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import StacksFrontier.AlgebraicGeometry.Curves.SingularGenusZero
import StacksFrontier.AlgebraicGeometry.Flatness.ExtendingFromOpen.OpenImmersion
import StacksFrontier.Examples.Flatness.ProperFlatConnectedNotFinitePresentation

public section

open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry.Scheme.Modules

namespace HodgeAtoms.Stack

universe u

/-- After a prestable map's source curve becomes genus zero over an extension, enlarge the
finitely generated subalgebra so its base-changed source curve has genus zero. -/
@[blueprint "genus_zero_curve_property_refinement"]
theorem genus_zero_curve_property_refinement
    (R : Type u) [CommRing R]
    (Y : Scheme.{u}) (sY : Y ⟶ Spec (.of R))
    [AlgebraicGeometry.IsIntegral Y] [ConnectedSpace Y] [Smooth sY] [IsGrothendieckProjective sY]
    (n : ℕ) (A : Type u) [CommRing A] [Algebra R A]
    (B : Subalgebra R A) (hB : B.FG)
    (F : TauCeti.AlgebraicGeometry.PrestableMap
      (pullback.snd sY (Spec.map (CommRingCat.ofHom (algebraMap R B)))) n)
    (hflatF : Flat F.curve.toBase)
    (hlfpF : LocallyOfFinitePresentation F.curve.toBase)
    (φB : Spec (.of A) ⟶ Spec (.of B))
    (hφB : φB = Spec.map (CommRingCat.ofHom B.val.toRingHom))
    (ηA : MarkedMapObject sY (Spec.map (CommRingCat.ofHom (algebraMap R A))) n)
    (eA : pullback F.curve.toBase φB ≅ ηA.of.obj.curve.total)
    (heA : eA.hom ≫ ηA.of.obj.curve.toBase = pullback.snd F.curve.toBase φB) :
    ∃ B' : Subalgebra R A,
      ∃ hB' : B'.FG,
        ∃ hBB' : B ≤ B',
          let ν : Spec (.of B') ⟶ Spec (.of B) :=
            Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hBB'))
          GenusZero (pullback.snd F.curve.toBase ν) := by
  haveI : IsProper F.curve.toBase := inferInstance
  haveI : Flat F.curve.toBase := hflatF
  have hfp : Stacks.AlgebraicGeometry.FinitePresentation F.curve.toBase :=
    (Stacks.Examples.finitePresentation_iff_locallyOfFinitePresentation_of_isProper
      F.curve.toBase).mpr hlfpF
  obtain ⟨-, husc, -⟩ :=
    Stacks.AlgebraicGeometry.FibreBetti.fibreBetti_baseChange_upperSemicontinuous_isLocallyConstructible
      F.curve.toBase hfp (SheafOfModules.unit F.curve.total.ringCatSheaf)
      (Stacks.AlgebraicGeometry.isFlatOver_unit_of_flat _) 1
  let U : (Spec (.of B)).Opens :=
    ⟨Stacks.AlgebraicGeometry.FibreBetti.fibreBetti F.curve.toBase (SheafOfModules.unit F.curve.total.ringCatSheaf) 1 ⁻¹'
      Set.Iio 1, husc.isOpen_preimage 1⟩
  -- The pullback to `Spec A` has genus zero, transported from `ηA` along `eA`.
  have hgenusA : GenusZero (pullback.snd F.curve.toBase φB) := by
    have hsq : IsPullback eA.hom (pullback.snd F.curve.toBase φB)
        ηA.of.obj.curve.toBase (𝟙 (Spec (.of A))) :=
      IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id]; exact heA⟩
    exact GenusZero.of_isPullback hsq ηA.of.property
  -- The image of `Spec A` in `Spec B` lies in the open `β₁ < 1`.
  have hrange : Set.range (Spec.map (CommRingCat.ofHom B.val.toRingHom)) ⊆ U := by
    rintro t ⟨a, rfl⟩
    let K : Type u := AlgebraicClosure ((Spec (.of A)).residueField a)
    let sA : Spec (.of K) ⟶ Spec (.of A) :=
      Spec.map (CommRingCat.ofHom (algebraMap ((Spec (.of A)).residueField a) K)) ≫
        (Spec (.of A)).fromSpecResidueField a
    have ha : sA.base (IsLocalRing.closedPoint K) = a :=
      Stacks.AlgebraicGeometry.specMap_comp_fromSpecResidueField_apply a
        (algebraMap ((Spec (.of A)).residueField a) K) (IsLocalRing.closedPoint K)
    have hpaste : IsPullback
        (pullback.fst (pullback.snd F.curve.toBase φB) sA ≫
          pullback.fst F.curve.toBase φB)
        (pullback.snd (pullback.snd F.curve.toBase φB) sA)
        F.curve.toBase (sA ≫ φB) :=
      (IsPullback.of_hasPullback _ _).paste_horiz (IsPullback.of_hasPullback _ _)
    have hβ0 : Stacks.AlgebraicGeometry.FibreBetti.fibreBetti F.curve.toBase
        (SheafOfModules.unit F.curve.total.ringCatSheaf) 1
        ((sA ≫ φB).base (IsLocalRing.closedPoint K)) = 0 :=
      (fibreBetti_unit_eq_zero_iff_subsingleton_cohomology_one hfp hflatF K
        hpaste).mpr (hgenusA K sA)
    have hpt : (sA ≫ φB).base (IsLocalRing.closedPoint K) =
        (Spec.map (CommRingCat.ofHom B.val.toRingHom)).base a := by
      rw [← hφB]
      show φB.base (sA.base (IsLocalRing.closedPoint K)) = φB.base a
      rw [ha]
    show Stacks.AlgebraicGeometry.FibreBetti.fibreBetti F.curve.toBase
        (SheafOfModules.unit F.curve.total.ringCatSheaf) 1
        ((Spec.map (CommRingCat.ofHom B.val.toRingHom)).base a) < 1
    rw [← hpt, hβ0]
    exact zero_lt_one
  obtain ⟨B', hB', hBB', hsub⟩ :=
    exists_fg_subalgebra_spec_range_subset_open R A B hB U hrange
  refine ⟨B', hB', hBB', ?_⟩
  let ν : Spec (.of B') ⟶ Spec (.of B) :=
    Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hBB'))
  have hgen : GenusZero (pullback.snd F.curve.toBase ν) := by
    intro K _ _ s
    have hmem : (s ≫ ν).base (IsLocalRing.closedPoint K) ∈ U :=
      hsub ⟨s.base (IsLocalRing.closedPoint K), rfl⟩
    have hβlt : Stacks.AlgebraicGeometry.FibreBetti.fibreBetti F.curve.toBase
        (SheafOfModules.unit F.curve.total.ringCatSheaf) 1
        ((s ≫ ν).base (IsLocalRing.closedPoint K)) < 1 := hmem
    have hβ0 : Stacks.AlgebraicGeometry.FibreBetti.fibreBetti F.curve.toBase
        (SheafOfModules.unit F.curve.total.ringCatSheaf) 1
        ((s ≫ ν).base (IsLocalRing.closedPoint K)) = 0 :=
      Nat.lt_one_iff.mp hβlt
    have hpaste : IsPullback
        (pullback.fst (pullback.snd F.curve.toBase ν) s ≫ pullback.fst F.curve.toBase ν)
        (pullback.snd (pullback.snd F.curve.toBase ν) s) F.curve.toBase (s ≫ ν) :=
      (IsPullback.of_hasPullback _ _).paste_horiz (IsPullback.of_hasPullback _ _)
    exact (fibreBetti_unit_eq_zero_iff_subsingleton_cohomology_one hfp hflatF K
      hpaste).mp hβ0
  exact hgen

end HodgeAtoms.Stack
