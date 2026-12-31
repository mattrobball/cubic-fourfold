module

public import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.closed_substack_inverse_image
public import HodgeAtoms.Nodes.def.chow.virtual_localization.stack_conormal_surjection.scheme_point_object
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_nodes.chart_points

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (map)
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- A tensor chart cutting out a closed substack tests its inverse image
along any compatible chart arrow. -/
theorem regularSpecialization_tensorCut {N Z : StackInGroupoids.{0}} {Y H V S T : Scheme.{0}}
    (CE : ClosedSubstack Z) (π : StackInGroupoids.Hom N Z)
    (v : StackInGroupoids.Hom (schemeStack Y) Z) (n : StackInGroupoids.Hom (schemeStack H) N)
    (β : (map π).obj (schemePointObject n) ⟶ schemePointObject v)
    (q : V ⟶ H) (b : V ⟶ S) (u : S ⟶ Y) (hq : q ≫ β.base = b ≫ u) (ι : T ⟶ V)
    (cut : ∀ (A : Scheme.{0}) (s : A ⟶ V), CE.objects.prop ⟨op A⟩
      ((((schemeStackMap b).vcomp ((schemeStackMap u).vcomp v)).app ⟨op A⟩).toFunctor.obj ⟨⟨s⟩⟩) ↔
      ∃ l, l ≫ ι = s) :
    ∀ (y : N.toSchPseudofunctor.CoGrothendieck) (f : y ⟶ schemePointObject n)
      (j : y.base ⟶ V), f.base = j ≫ q →
      ((CE.inverseImage π).objects.prop ⟨op y.base⟩ y.fiber ↔ ∃ l, l ≫ ι = j) := by
  intro y f j hf
  have := CE.isClosedUnderIsomorphisms
  rw [ClosedSubstack.mem_inverseImage_iff, ← cut]
  obtain ⟨e⟩ := nonempty_iso_of_arrow_schemePointObject v ((map π).obj y).fiber ((map π).map f ≫ β)
  have he : ((map π).map f ≫ β).base = (j ≫ b) ≫ u := by
    change f.base ≫ β.base = _
    rw [hf, Category.assoc, hq, Category.assoc]
  rw [he] at e
  exact (CE.objects.prop ⟨op y.base⟩).prop_iff_of_iso e

end HodgeAtoms.Stack
