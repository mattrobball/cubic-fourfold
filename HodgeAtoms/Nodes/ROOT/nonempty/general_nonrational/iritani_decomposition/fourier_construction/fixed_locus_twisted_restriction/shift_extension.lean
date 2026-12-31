module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.perfect_sum

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.chern.finite_frames
import Mathlib.Algebra.Homology.DerivedCategory.TStructure

public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory

variable {Q : StackInGroupoids.{0}}
local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Vec[" X "]" => SheafOfModules.isFiniteLocallyFree
  (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)))
open DerivedCategory.HomologySequence
local notation "RingQ" => ringCatSheaf (structureSheafCommRing Q.toSchPseudofunctor)

/-- A triangle whose two outer terms are bundles in degree minus one
is induced by an extension of such bundles. -/
theorem bigJFixed_shift_extension {A B C : D[Q]}
    {i : A ⟶ B} {j : B ⟶ C} {k : C ⟶ A⟦(1 : ℤ)⟧} (t : Triangle.mk i j k ∈ distTriang _)
    {X Z : DifferentialStackModules Q} (hx : Vec[Q] X) (hz : Vec[Q] Z)
    (e : (singleFunctor _ (-1)).obj X ≅ A) (f : (singleFunctor _ (-1)).obj Z ≅ C) :
    ∃ Y : DifferentialStackModules Q, Vec[Q] Y ∧ Nonempty ((singleFunctor _ (-1)).obj Y ≅ B) := by
  let H := homologyFunctor (DifferentialStackModules Q) (-1)
  have vanish (n : ℤ) (hn : n ≠ -1) {L : D[Q]} {M : DifferentialStackModules Q}
      (a : (singleFunctor _ (-1)).obj M ≅ L) : IsZero ((homologyFunctor _ n).obj L) := by
    refine IsZero.of_iso ?_ ((homologyFunctor _ n).mapIso a.symm)
    rcases lt_or_gt_of_ne hn with h | h
    · exact DerivedCategory.isZero_of_isGE _ (-1) n h
    · exact DerivedCategory.isZero_of_isLE _ (-1) n h
  have van (n : ℤ) (hn : n ≠ -1) : IsZero ((homologyFunctor _ n).obj B) :=
    (exact₂ _ t n).isZero_X₂ ((vanish n hn e).eq_of_src _ _) ((vanish n hn f).eq_of_tgt _ _)
  have hge : B.IsGE (-1) := (DerivedCategory.isGE_iff ..).mpr fun n hn => van n (by omega)
  have hle : B.IsLE (-1) := (DerivedCategory.isLE_iff ..).mpr fun n hn => van n (by omega)
  obtain ⟨Y,⟨g⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE B (-1)
  have mono : Mono (H.map i) := (mono_homologyMap_mor₁_iff _ t (-2) (-1)).mpr
    ((vanish (-2) (by decide) f).eq_of_src _ _)
  have epi : Epi (H.map j) := (epi_homologyMap_mor₂_iff _ t (-1) 0).mpr
    ((vanish 0 (by decide) e).eq_of_tgt _ _)
  let U := ShortComplex.mk (H.map i) (H.map j) (by
    rw [← CategoryTheory.Functor.map_comp,show i ≫ j = 0 from comp_distTriang_mor_zero₁₂ _ t,H.map_zero])
  have hu : U.ShortExact := {exact := exact₂ _ t (-1), mono_f := mono, epi_g := epi}
  have tr {R S : DifferentialStackModules Q} (a : R ≅ S) (h : Vec[Q] R) : Vec[Q] S :=
    ⟨(SheafOfModules.isLocallyFree RingQ).prop_of_iso a h.1,
      (SheafOfModules.isFinitePresentation RingQ).prop_of_iso a h.2⟩
  let m := singleFunctorCompHomologyFunctorIso (DifferentialStackModules Q) (-1)
  have hy : Vec[Q] (H.obj B) := isFiniteLocallyFree_of_shortExact_site.{1,1,1} U hu
    (tr ((m.app X).symm ≪≫ H.mapIso e) hx) (tr ((m.app Z).symm ≪≫ H.mapIso f) hz)
  exact ⟨Y,tr (H.mapIso g ≪≫ m.app Y) hy,⟨g.symm⟩⟩

end HodgeAtoms.Stack
