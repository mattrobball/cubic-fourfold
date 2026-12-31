module

public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c_pullback_map_helpers.stack_finite_locally_free_carrier_iso_of_pullback_iso
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.api.stackFiniteLocallyFree_trans_comp
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.finiteLocallyFree_trivialPullbackIso.api
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.finiteLocallyFree_trivialPullbackIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_trans_pullback
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_trans_of_trans

/-!
# A line on a stack is trivial if its test points map compatibly to one trivial test point
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u v w

/-- The calculation behind the compatibility of trivializations: a square of isomorphisms built
from two composable pullback functors commutes if the transition isomorphisms on both sides obey
the composition law. -/
theorem transition_square_of_comp {A B C : Type*} [Category* A] [Category* B] [Category* C]
    (G : A ⥤ B) (F : B ⥤ C) (H : A ⥤ C) (c : G ⋙ F ≅ H) {O L : A} (θ : O ≅ L)
    {O₁ L₁ : B} {O₂ L₂ : C} (t : G.obj O ≅ O₁) (l : G.obj L ≅ L₁)
    (t' : F.obj O₁ ≅ O₂) (l' : F.obj L₁ ≅ L₂) (t₂ : H.obj O ≅ O₂) (l₂ : H.obj L ≅ L₂)
    (ht : t₂ = (c.symm.app O ≪≫ F.mapIso t) ≪≫ t')
    (hl : l₂ = (c.symm.app L ≪≫ F.mapIso l) ≪≫ l') :
    F.mapIso (t.symm ≪≫ G.mapIso θ ≪≫ l) ≪≫ l' =
      t' ≪≫ (t₂.symm ≪≫ H.mapIso θ ≪≫ l₂) := by
  subst ht hl
  ext
  simp

/-- Let `b : Z ⟶ Y` be a morphism of stacks, `L` a finite locally free module on `Y`, and `o` a
test point of `Y` at which `L` is the trivial line. If the images under `b` of all test points of
`Z` have arrows to `o`, compatible with the arrows between test points of `Z`, then the pullback
of `L` along `b` is the trivial line. -/
theorem stackFiniteLocallyFree_pullback_iso_unit_of_cocone {Z Y : StackInGroupoids.{u}}
    (b : StackInGroupoids.Hom Z Y) (L : StackFiniteLocallyFreeModule Y)
    (o : Y.toSchPseudofunctor.CoGrothendieck)
    (θ : (InvertibleSheaf.toFiniteLocallyFree o.base).obj (InvertibleSheaf.trivial o.base) ≅
      L.pullback o)
    (a : ∀ x : Z.toSchPseudofunctor.CoGrothendieck,
      (Pseudofunctor.CoGrothendieck.map b).obj x ⟶ o)
    (ha : ∀ {x' x : Z.toSchPseudofunctor.CoGrothendieck} (f : x' ⟶ x),
      (Pseudofunctor.CoGrothendieck.map b).map f ≫ a x = a x') :
    Nonempty ((stackFiniteLocallyFree_pullback b L).carrier ≅
      (stackFiniteLocallyFree_unit Z).carrier) := by
  let φ (y : Z.toSchPseudofunctor.CoGrothendieck) :
      (stackFiniteLocallyFree_unit Z).pullback y ≅
        (stackFiniteLocallyFree_pullback b L).pullback y :=
    (finiteLocallyFree_trivialPullbackIso (a y).base).symm ≪≫
      (FiniteLocallyFreeSheaf.pullback (a y).base).mapIso θ ≪≫ stackFiniteLocallyFree_trans L (a y)
  obtain ⟨e, -⟩ := stackFiniteLocallyFree_carrierIso_of_pullbackIso φ (fun {y' y} f => by
    have hu : stackFiniteLocallyFree_trans (stackFiniteLocallyFree_unit Z) f =
        finiteLocallyFree_trivialPullbackIso f.base := by
      unfold stackFiniteLocallyFree_unit
      exact stackFiniteLocallyFree_trans_ofTrans _ _
        (fun y => finiteLocallyFree_trivialPullbackIso_id y.base)
        (fun f g => finiteLocallyFree_trivialPullbackIso_comp f.base g.base) f
    rw [hu, stackFiniteLocallyFree_trans_pullback]
    have h1 := finiteLocallyFree_trivialPullbackIso_comp f.base (a y).base
    have h2 := stackFiniteLocallyFree_trans_comp L ((Pseudofunctor.CoGrothendieck.map b).map f) (a y)
    have hc : ∀ g : (Pseudofunctor.CoGrothendieck.map b).obj y' ⟶ o,
        (Pseudofunctor.CoGrothendieck.map b).map f ≫ a y = g →
        (FiniteLocallyFreeSheaf.pullback f.base).mapIso (φ y) ≪≫
            stackFiniteLocallyFree_trans L ((Pseudofunctor.CoGrothendieck.map b).map f) =
          finiteLocallyFree_trivialPullbackIso f.base ≪≫
            ((finiteLocallyFree_trivialPullbackIso g.base).symm ≪≫
              (FiniteLocallyFreeSheaf.pullback g.base).mapIso θ ≪≫
              stackFiniteLocallyFree_trans L g) := by
      rintro _ rfl
      exact transition_square_of_comp _ _ _
        (FiniteLocallyFreeSheaf.pullbackComp f.base (a y).base) θ _ _ _ _ _ _ h1 h2
    exact hc _ (ha f))
  exact ⟨e.symm⟩

end HodgeAtoms.Stack
