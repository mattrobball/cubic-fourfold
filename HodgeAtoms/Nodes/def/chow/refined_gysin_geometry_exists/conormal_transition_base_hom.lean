module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_dual
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_trans_of_trans

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open Pseudofunctor.CoGrothendieck
open HodgeAtoms.Stack
open scoped Bicategory MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory
set_option backward.isDefEq.respectTransparency false

/-- A change in the written base maps of a Cartesian square transports the
dual transition comparison to the actual arrow between test points, for morphisms. -/
theorem conormal_transition_of_base_eq_hom
    {F : StackInGroupoids.{u}} (N : StackFiniteLocallyFreeModule F)
    {x' x : F.toSchPseudofunctor.CoGrothendieck} {T' T : Scheme.{u}}
    {j' : x'.base ⟶ T'} {j : x.base ⟶ T}
    [AlgebraicGeometry.IsClosedImmersion j'] [AlgebraicGeometry.IsClosedImmersion j]
    (q' : (N.pullback x').dual.obj ⟶ j'.conormal.obj)
    (q : (N.pullback x).dual.obj ⟶ j.conormal.obj)
    {a f : x' ⟶ x} {g : x'.base ⟶ x.base} {b r : T' ⟶ T}
    (hf : f = a) (hg : g = a.base) (hr : r = b)
    (sq : IsPullback j' a.base b j)
    (sq' : IsPullback j' g r j) (he : f.base = g)
    (h : (Scheme.Modules.pullback g).map q ≫ conormalCartesianMap sq' =
        (Scheme.Modules.pullbackCongr he.symm).hom.app (N.pullback x).dual.obj ≫
          eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (N.pullback x).dual).symm ≫
          (stackFiniteLocallyFree_trans (stackFiniteLocallyFree_dual N) f).hom.hom ≫ q') :
    (Scheme.Modules.pullback a.base).map q ≫ conormalCartesianMap sq =
      (dualPullbackIsoOfIso a.base (N.pullback x) (N.pullback x')
        (stackFiniteLocallyFree_trans N a)).hom ≫ q' := by
  subst f g r
  have ht : stackFiniteLocallyFree_trans (stackFiniteLocallyFree_dual N) a =
      FiniteLocallyFreeSheaf.pullbackDualIso a.base (N.pullback x) ≪≫
        (FiniteLocallyFreeSheaf.dualFunctor.mapIso (stackFiniteLocallyFree_trans N a).op).symm :=
    stackFiniteLocallyFree_trans_ofTrans _ _ _ _ a
  rw [ht] at h
  change _ = 𝟙 _ ≫ _ ≫ _ ≫ _ at h
  rw [Category.id_comp, ← Category.assoc] at h
  exact h

end HodgeAtoms.Stack
