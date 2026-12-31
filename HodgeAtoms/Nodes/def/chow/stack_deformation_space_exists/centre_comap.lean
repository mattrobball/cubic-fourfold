module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import HodgeAtoms.Nodes.«def».chow.stack_deformation_base_change.centre_ideal
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import StacksFrontier.AlgebraicGeometry.Groupoids.IdealSheafComap

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- If the images under `t` of two morphisms `s` and `s'` to a chart are isomorphic, then so are the
images of their composites with a third morphism. -/
theorem nonempty_chart_iso_precomp {T : Scheme.{u}} {Z : StackInGroupoids.{u}}
    (t : StackInGroupoids.Hom (schemeStack T) Z) {V L : Scheme.{u}} (a : L ⟶ V) {s s' : V ⟶ T}
    (h : Nonempty ((t.app ⟨op V⟩).toFunctor.obj ⟨⟨s⟩⟩ ≅ (t.app ⟨op V⟩).toFunctor.obj ⟨⟨s'⟩⟩)) :
    Nonempty ((t.app ⟨op L⟩).toFunctor.obj ⟨⟨a ≫ s⟩⟩ ≅
      (t.app ⟨op L⟩).toFunctor.obj ⟨⟨a ≫ s'⟩⟩) := by
  obtain ⟨e⟩ := h
  let n := Cat.Hom.toNatIso (t.naturality a.op.toLoc)
  exact ⟨n.app ⟨⟨s⟩⟩ ≪≫ (Z.toSchPseudofunctor.map a.op.toLoc).toFunctor.mapIso e ≪≫
    (n.app ⟨⟨s'⟩⟩).symm⟩

open CategoryTheory.Limits in
/-- Two morphisms to a chart `t` whose images in the stack are isomorphic have the same inverse
image of the ideal of the centre. -/
theorem centre_comap_eq_of_iso {W Z : StackInGroupoids.{u}} {w : StackInGroupoids.Hom W Z}
    {U T : Scheme.{u}} {i : U ⟶ T} [AlgebraicGeometry.IsClosedImmersion i]
    {j : StackInGroupoids.Hom (schemeStack U) W} {t : StackInGroupoids.Hom (schemeStack T) Z}
    (h : IsTwoCartesian j (schemeStackMap i) w t) {V : Scheme.{u}} {s s' : V ⟶ T}
    (e : Nonempty ((t.app ⟨op V⟩).toFunctor.obj ⟨⟨s⟩⟩ ≅
      (t.app ⟨op V⟩).toFunctor.obj ⟨⟨s'⟩⟩)) :
    i.ker.comap s = i.ker.comap s' := by
  have fac : ∀ {L : Scheme.{u}} (a : L ⟶ V) {r r' : V ⟶ T},
      Nonempty ((t.app ⟨op V⟩).toFunctor.obj ⟨⟨r⟩⟩ ≅ (t.app ⟨op V⟩).toFunctor.obj ⟨⟨r'⟩⟩) →
      (∃ g : L ⟶ U, g ≫ i = a ≫ r) → ∃ g : L ⟶ U, g ≫ i = a ≫ r' := by
    intro L a r r' k hg
    rw [chartFactors h (a ≫ r)] at hg
    rw [chartFactors h (a ≫ r')]
    obtain ⟨x, ⟨kx⟩⟩ := hg
    obtain ⟨m⟩ := nonempty_chart_iso_precomp t a k
    exact ⟨x, ⟨kx ≪≫ m⟩⟩
  have le : ∀ {r r' : V ⟶ T},
      Nonempty ((t.app ⟨op V⟩).toFunctor.obj ⟨⟨r⟩⟩ ≅ (t.app ⟨op V⟩).toFunctor.obj ⟨⟨r'⟩⟩) →
      i.ker.comap r' ≤ i.ker.comap r := by
    intro r r' k
    rw [← Scheme.IdealSheafData.ker_eq_comap_of_isPullback i (IsPullback.of_hasPullback r i),
      ← Scheme.IdealSheafData.ker_eq_comap_of_isPullback i (IsPullback.of_hasPullback r' i)]
    obtain ⟨g, hg⟩ := fac (pullback.fst r i) k ⟨pullback.snd r i, pullback.condition.symm⟩
    simpa only [pullback.lift_fst] using
      Scheme.Hom.le_ker_comp (pullback.lift (pullback.fst r i) g hg.symm) (pullback.fst r' i)
  exact le_antisymm (le (e.map Iso.symm)) (le e)

end HodgeAtoms.Stack
