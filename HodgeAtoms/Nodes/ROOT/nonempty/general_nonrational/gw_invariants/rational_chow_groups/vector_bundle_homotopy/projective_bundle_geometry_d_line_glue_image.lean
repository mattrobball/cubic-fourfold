module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_map_core
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_map_taut_compat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_line.line_at_point
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stack_tautological_line_subbundle
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_pullbackMap

public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_line_glue

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Equal points of a fibre have equal pullbacks. -/
theorem pullback_fiber_congr {Y : StackInGroupoids.{u}} (F : StackFiniteLocallyFreeModule Y)
    {T : Scheme.{u}} {a b : Y.toSchPseudofunctor.obj ⟨op T⟩} (h : a = b) :
    F.pullback ⟨T, a⟩ = F.pullback ⟨T, b⟩ := by
  subst h
  rfl

/-- Composing with the identity transport changes nothing. -/
theorem flf_comp_eqToHom_self {T : Scheme.{u}} {A B : FiniteLocallyFreeSheaf T} (f : A ⟶ B)
    (h : B = B) : f ≫ eqToHom h = f := by
  rw [eqToHom_refl, Category.comp_id]

/-- `exists_line_of_pointwise` with the image of each point given up to equality. -/
theorem exists_line_of_pointwise_image {W Z Y Q : StackInGroupoids.{u}} (g : W ⟶ Z) (p : Z ⟶ Y)
    (q : W ⟶ Q) (v : Q ⟶ Y) (h : g ≫ p = q ≫ v) (F : StackFiniteLocallyFreeModule Y)
    (M : StackFiniteLocallyFreeModule Z)
    (inc : M.carrier ⟶ (stackFiniteLocallyFree_pullback p F).carrier)
    (N : StackFiniteLocallyFreeModule W)
    (tgt : N.carrier ⟶ (stackFiniteLocallyFree_pullback q
      (stackFiniteLocallyFree_pullback v F)).carrier)
    (hj : ∀ y, Mono (stackFiniteLocallyFree_pullbackHom tgt y))
    (H : ∀ (T : Scheme.{u}) (w : W.toSchPseudofunctor.obj ⟨op T⟩),
      ∃ (z : Z.toSchPseudofunctor.obj ⟨op T⟩) (_ : (g.app ⟨op T⟩).toFunctor.obj w = z)
        (hx : (p.app ⟨op T⟩).toFunctor.obj z = (v.app ⟨op T⟩).toFunctor.obj ((q.app ⟨op T⟩).toFunctor.obj w))
        (e : M.pullback ⟨T, z⟩ ≅ N.pullback ⟨T, w⟩),
        e.hom ≫ (stackFiniteLocallyFree_pullbackHom tgt ⟨T, w⟩ :
          N.pullback ⟨T, w⟩ ⟶ F.pullback ⟨T, (v.app ⟨op T⟩).toFunctor.obj ((q.app ⟨op T⟩).toFunctor.obj w)⟩) =
        (stackFiniteLocallyFree_pullbackHom inc ⟨T, z⟩ :
          M.pullback ⟨T, z⟩ ⟶ F.pullback ⟨T, (p.app ⟨op T⟩).toFunctor.obj z⟩) ≫
          eqToHom (pullback_fiber_congr F hx)) :
    ∃ e : (stackFiniteLocallyFree_pullback g M).carrier ≅ N.carrier,
      e.inv ≫ stackFiniteLocallyFree_pullbackMap g inc ≫
        (stackFiniteLocallyFree_pullbackCompIso g p F).hom ≫
        eqToHom (congrArg (fun m => (stackFiniteLocallyFree_pullback m F).carrier) h) ≫
        (stackFiniteLocallyFree_pullbackCompIso q v F).inv = tgt := by
  refine exists_line_of_pointwise g p q v h F M inc N tgt hj (fun y => ?_)
  obtain ⟨T, w⟩ := y
  obtain ⟨z, hz, hx, e, he⟩ := H T w
  subst hz
  exact ⟨e, he⟩

/-- `exists_line_of_pointwise_same` with the image of each point given up to equality. -/
theorem exists_line_of_pointwise_image_same {W Z Y : StackInGroupoids.{u}} (g : W ⟶ Z) (p : Z ⟶ Y)
    (q : W ⟶ Y) (h : g ≫ p = q) (F : StackFiniteLocallyFreeModule Y)
    (M : StackFiniteLocallyFreeModule Z)
    (inc : M.carrier ⟶ (stackFiniteLocallyFree_pullback p F).carrier)
    (N : StackFiniteLocallyFreeModule W)
    (tgt : N.carrier ⟶ (stackFiniteLocallyFree_pullback q F).carrier)
    (hj : ∀ y, Mono (stackFiniteLocallyFree_pullbackHom tgt y))
    (H : ∀ (T : Scheme.{u}) (w : W.toSchPseudofunctor.obj ⟨op T⟩),
      ∃ (z : Z.toSchPseudofunctor.obj ⟨op T⟩) (_ : (g.app ⟨op T⟩).toFunctor.obj w = z)
        (hx : (p.app ⟨op T⟩).toFunctor.obj z = (q.app ⟨op T⟩).toFunctor.obj w)
        (e : M.pullback ⟨T, z⟩ ≅ N.pullback ⟨T, w⟩),
        e.hom ≫ (stackFiniteLocallyFree_pullbackHom tgt ⟨T, w⟩ :
          N.pullback ⟨T, w⟩ ⟶ F.pullback ⟨T, (q.app ⟨op T⟩).toFunctor.obj w⟩) =
        (stackFiniteLocallyFree_pullbackHom inc ⟨T, z⟩ :
          M.pullback ⟨T, z⟩ ⟶ F.pullback ⟨T, (p.app ⟨op T⟩).toFunctor.obj z⟩) ≫
          eqToHom (pullback_fiber_congr F hx)) :
    ∃ e : (stackFiniteLocallyFree_pullback g M).carrier ≅ N.carrier,
      e.inv ≫ stackFiniteLocallyFree_pullbackMap g inc ≫
        (stackFiniteLocallyFree_pullbackCompIso g p F).hom ≫
        eqToHom (congrArg (fun m => (stackFiniteLocallyFree_pullback m F).carrier) h) = tgt := by
  refine exists_line_of_pointwise_same g p q h F M inc N tgt hj (fun y => ?_)
  obtain ⟨T, w⟩ := y
  obtain ⟨z, hz, hx, e, he⟩ := H T w
  subst hz
  exact ⟨e, he⟩

end HodgeAtoms.Stack
