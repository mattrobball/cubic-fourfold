module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Properties
import TauCeti.AlgebraicGeometry.Morphisms.StalkMap
import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.smooth_fiber_locus.flat.relative_nonzerodivisor_flat.v1.fiber_regular_stalk.fiber_stalk_quotient

public section

open CategoryTheory AlgebraicGeometry IsLocalRing

universe u

namespace HodgeAtoms

/-- If the fiber of a morphism locally of finite type over `f x` is formally unramified over the
residue field of `f x`, then the maximal ideal of the local ring of `Y` at `f x` generates the
maximal ideal of the local ring of `X` at `x`. -/
@[blueprint "unramified_fiber_stalk_maximal_ideal"]
theorem stalkMap_map_maximalIdeal_of_formallyUnramified_fiber {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyOfFiniteType f] (x : X)
    (h : FormallyUnramified (f.fiberToSpecResidueField (f x))) :
    (maximalIdeal (Y.presheaf.stalk (f x))).map (f.stalkMap x).hom =
      maximalIdeal (X.presheaf.stalk x) := by
  have H := fiber_stalk_quotient f x
  dsimp only at H
  obtain ⟨hker, -⟩ := H
  set q := f.fiberToSpecResidueField (f x)
  set xF := f.asFiber x
  have : LocallyOfFiniteType q :=
    inferInstanceAs (LocallyOfFiniteType (Limits.pullback.snd f (Y.fromSpecResidueField (f x))))
  have hq := Scheme.Hom.map_maximalIdeal_stalkMap_of_formallyUnramified q xF
  have hfield : maximalIdeal ((Spec (Y.residueField (f x))).presheaf.stalk (q xF)) = ⊥ := by
    rw [← isField_iff_maximalIdeal_eq]
    apply isField_stalk_of_closure_mem_irreducibleComponents
    have : closure {q xF} = (Set.univ : Set (Spec (Y.residueField (f x)))) := by
      rw [Set.eq_univ_iff_forall]
      intro z
      rw [Subsingleton.elim z (q xF)]
      exact subset_closure rfl
    rw [this]
    exact (irreducibleComponents_eq_singleton (X := Spec (Y.residueField (f x)))).symm ▸ rfl
  rw [hfield, Ideal.map_bot] at hq
  apply le_antisymm
  · exact Ideal.map_le_iff_le_comap.2 fun a ha ↦ map_nonunit (f.stalkMap x).hom a ha
  · intro b hb
    rw [← hker, RingHom.mem_ker]
    have := map_nonunit
      ((X.presheaf.stalkCongr (.of_eq (f.fiberι_asFiber x))).inv ≫
        (f.fiberι (f x)).stalkMap (f.asFiber x)).hom b hb
    rw [← hq] at this
    exact this

end HodgeAtoms
