module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.VectorBundle.Free.Basic
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_action.iso_conj

public section

universe u

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open MonoidalCategory TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- The map of free sheaves given by a scalar matrix is multiplication by the scalar. -/
theorem freeMatrixHom_scalar {X : Scheme.{u}} {I : Type u} [Fintype I] (A : Matrix I I Γ(X, ⊤))
    (x : Γ(X, ⊤)) (h : ∀ i, A i i = x) (h' : ∀ i j, i ≠ j → A i j = 0) :
    (FiniteLocallyFreeSheaf.freeMatrixHom A).hom =
      globalSectionsSmul (FiniteLocallyFreeSheaf.free X I).obj x := by
  refine FiniteLocallyFreeSheaf.free_obj_hom_ext fun i => ?_
  refine (FiniteLocallyFreeSheaf.ιFree_freeMatrixHom A i).trans ?_
  refine Eq.trans ?_ (globalSectionsSmul_naturality
    ((FiniteLocallyFreeSheaf.freeBicone X I).ι i) x)
  rw [FiniteLocallyFreeSheaf.unitHomFreeEquiv_symm_apply, Finset.sum_eq_single i
    (fun j _ hj => by rw [h' j i hj, globalSectionsSmul_zero, zero_comp])
    (fun hi => absurd (Finset.mem_univ i) hi), h i]

/-- An automorphism that is conjugate to multiplication by a global function is multiplication by
that function. -/
theorem hom_eq_globalSectionsSmul_of_conj {X : Scheme.{u}} {M E : X.Modules} (φ : M ≅ E)
    (t : E ≅ E) (x : Γ(X, ⊤)) (h : (φ ≪≫ t ≪≫ φ.symm).hom = globalSectionsSmul M x) :
    t.hom = globalSectionsSmul E x := by
  have h2 : φ.hom ≫ t.hom = globalSectionsSmul M x ≫ φ.hom := by
    rw [← h]
    simp
  exact (cancel_epi φ.hom).1 (h2.trans (globalSectionsSmul_naturality φ.hom x))

/-- The direct image comparison of a map over the base, with a further map of the target sheaf
inserted, is the original comparison followed by the direct image of that map. -/
theorem pushforward_transport_post {X S : Scheme.{u}} (π : X ⟶ S) (c : X ⟶ X) (h : c ≫ π = π)
    {A A' A'' : X.Modules} (β : (Scheme.Modules.pullback c).obj A ⟶ A') (f : A' ⟶ A'') :
    (pushforward π).map ((pullbackPushforwardAdjunction c).unit.app A ≫
        (pushforward c).map (β ≫ f)) ≫
      (pushforwardComp c π).hom.app A'' ≫ (pushforwardCongr h).hom.app A'' =
    ((pushforward π).map ((pullbackPushforwardAdjunction c).unit.app A ≫
        (pushforward c).map β) ≫
      (pushforwardComp c π).hom.app A' ≫ (pushforwardCongr h).hom.app A') ≫
        (pushforward π).map f := by
  have e : (pushforward π).map ((pullbackPushforwardAdjunction c).unit.app A ≫
        (pushforward c).map (β ≫ f)) =
      (pushforward π).map ((pullbackPushforwardAdjunction c).unit.app A ≫
        (pushforward c).map β) ≫ (pushforward π).map ((pushforward c).map f) := by
    rw [(pushforward c).map_comp β f, ← Category.assoc, (pushforward π).map_comp]
  exact comp_square_paste e ((pushforwardComp c π).hom.naturality f)
    ((pushforwardCongr h).hom.naturality f)

end HodgeAtoms.Stack
