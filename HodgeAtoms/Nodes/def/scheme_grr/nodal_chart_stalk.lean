module
public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Curves.NodalChartIsNodal
public import StacksFrontier.AlgebraicGeometry.Divisors.FittingIdeals.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.RingTheory.Regular.RegularSequence
import StacksFrontier.AlgebraicGeometry.ResolutionsAndBounds.IdealSheafStalk
import HodgeAtoms.Nodes.«def».scheme_grr.nodal_flat

public section
open AlgebraicGeometry
open Stacks.AlgebraicGeometry (relativeSingularIdeal)
namespace HodgeAtoms.SchemeGRR
universe u

theorem nodal_chart_stalk_regular {R : Type u} [CommRing R] (h : R)
    {U : Scheme.{u}} (g : U ⟶ Spec (CommRingCat.of (Stacks.nodalChartRing R h))) [Flat g]
    (x : U) [IsDomain (U.presheaf.stalk x)] :
    let C := Spec (CommRingCat.of (Stacks.nodalChartRing R h))
    let p : C ⟶ Spec (CommRingCat.of R) :=
      Spec.map (CommRingCat.ofHom (algebraMap R (Stacks.nodalChartRing R h)))
    let J := Stacks.AlgebraicGeometry.IdealSheafData.stalk ((relativeSingularIdeal p).comap g) x
    J ≠ ⊤ → ∃ b : List (U.presheaf.stalk x), b.length = 2 ∧ J = Ideal.ofList b ∧
      RingTheory.Sequence.IsRegular (U.presheaf.stalk x) b := by
  intro C p J hJ
  let := Stacks.Smooth.algebraAppLE
    (Spec.map (CommRingCat.ofHom (algebraMap R (Stacks.nodalChartRing R h))))
    (V := ⊤) (W := ⊤) le_top
  let e := (Stacks.nodalSectionsAlgEquiv h).toRingEquiv
  let γ := (C.presheaf.germ ⊤ (g x) trivial).hom
  have hγ : γ.Flat := by
    let := C.presheaf.algebra_section_stalk (U := ⊤) ⟨g x, trivial⟩
    have ha := isAffineOpen_top C
    have := ha.isLocalization_stalk ⟨g x, trivial⟩
    exact (show Module.Flat Γ(C, ⊤) (C.presheaf.stalk (g x)) from
      IsLocalization.flat _ (ha.primeIdealOf ⟨g x, trivial⟩).asIdeal.primeCompl)
  let F := ((g.stalkMap x).hom.comp γ).comp e.toRingHom
  have hF : F.Flat := (RingHom.Flat.of_bijective e.bijective).comp
    (hγ.comp (Flat.stalkMap g x))
  let r := (Stacks.specSectionsRingEquiv R).symm h
  let a := fun i => F (Stacks.nodalGen _ r i)
  have he : J = Ideal.span {a 0, a 1} := by
    dsimp only [J, p]
    rw [Stacks.AlgebraicGeometry.IdealSheafData.stalk_comap,
      Stacks.AlgebraicGeometry.IdealSheafData.stalk_eq_map_germ _ _ ⟨⊤, isAffineOpen_top _⟩ trivial,
      Stacks.ideal_relativeSingularIdeal_specMap_nodalChartRing h,
      Ideal.map_map, Ideal.map_span, Set.image_pair]
    rfl
  refine ⟨[a 0, a 1], rfl, ?_, nodal_regular_of_flat r F hF (he ▸ hJ)⟩
  rw [he]
  unfold Ideal.ofList
  congr 1
  ext; simp

end HodgeAtoms.SchemeGRR
