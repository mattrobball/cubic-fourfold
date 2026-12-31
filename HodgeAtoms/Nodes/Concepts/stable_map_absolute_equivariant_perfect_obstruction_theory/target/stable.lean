module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.target.test
public import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.postcomp_iff

public section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
namespace HodgeAtoms
universe u

/-- Evaluate into the associated bundle on a principal test. The pointed
curve stays unchanged and the evaluation factors through the orbit map
with the given section as its first coordinate. -/
theorem associatedBundleStableTest {S : Scheme.{u}} {G U X B : Over S}
    {actU : G ⊗ U ⟶ U} {actX : G ⊗ X ⟶ X} {π : U ⟶ B} {Y : Over B.left}
    {cover : U ⊗ X ⟶ (Over.map B.hom).obj Y}
    (ha : IsAlgebraicAssociatedBundle actU actX π Y cover)
    {V : Scheme.{u}} (v : V ⟶ S) (u : V ⟶ U.left) (hu : u ≫ U.hom = v)
    {n : ℕ} (ξ : PrestableMap (pullback.snd X.hom v) n) (hξ : ξ.IsStableMap) :
    ∃ (f : ξ.curve.total ⟶ pullback Y.hom (u ≫ π.left))
      (hf : f ≫ pullback.snd _ _ = ξ.curve.toBase),
      (⟨ξ.curve, f, hf⟩ : PrestableMap (pullback.snd Y.hom (u ≫ π.left)) n).IsStableMap ∧
      ∃ j : ξ.curve.total ⟶ (U ⊗ X).left,
        j ≫ (fst U X).left = ξ.curve.toBase ≫ u ∧
        j ≫ (snd U X).left = ξ.map ≫ pullback.fst X.hom v ∧
        f ≫ pullback.fst _ _ = j ≫ cover.left := by
  obtain ⟨e, l, he, hcover, hU, hX⟩ := associatedBundleTestIso ha v u hu
  refine ⟨ξ.map ≫ e.hom, (ξ.postcomp e.hom he).w,
    (isStableMap_postcomp_iff ξ e.hom he).mpr hξ, ξ.map ≫ l, ?_, ?_, ?_⟩
  · rw [Category.assoc, hU, ← Category.assoc, ξ.w]
  · rw [Category.assoc, hX]
  · rw [Category.assoc, hcover, Category.assoc]

end HodgeAtoms
