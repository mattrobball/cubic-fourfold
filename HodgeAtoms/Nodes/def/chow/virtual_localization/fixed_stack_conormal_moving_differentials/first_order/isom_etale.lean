module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_descent_cover_isom_pointwise
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.finite_scheme_cover.isom_pointwise_space_rep
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.section_pair_smooth_forward_etale_local_split_aux

/-!
# Étaleness of a scheme of isomorphisms
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.StacksBridge
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Let `f : h_N ⟶ G` be representable and étale, let `t : h_T ⟶ G`, and let `P` be a scheme over `N`
and `T` through which every pair of points with isomorphic images factors uniquely. A scheme over `P`
that represents the isomorphisms between the two pullbacks is étale over `T`. -/
theorem etale_of_isomPointwise {G : SchPseudofunctor.{u}} {N T P I : Scheme.{u}}
    (gN : P ⟶ N) (gT : P ⟶ T)
    (f : (schemeStack N).toSchPseudofunctor ⟶ G) (t : (schemeStack T).toSchPseudofunctor ⟶ G)
    (hf : IsRepresentableWith (HoldsViaSome @Etale) f)
    (hmono : ∀ {Q : Scheme.{u}} (r r' : Q ⟶ P), r ≫ gN = r' ≫ gN → r ≫ gT = r' ≫ gT → r = r')
    (hlift : ∀ {Q : Scheme.{u}} (n : Q ⟶ N) (q : Q ⟶ T),
      Nonempty ((f.app ⟨op Q⟩).toFunctor.obj (mapObj n) ≅
        (t.app ⟨op Q⟩).toFunctor.obj (mapObj q)) → ∃ r : Q ⟶ P, r ≫ gN = n ∧ r ≫ gT = q)
    (e : yoneda.obj I ≅ isomPointwise (ofPresheafHom (yoneda.map gN) ≫ f)
      (ofPresheafHom (yoneda.map gT) ≫ t))
    (q : I ⟶ P) (he : e.hom ≫ isomPointwiseToBase _ _ = yoneda.map q) :
    Etale (q ≫ gT) := by
  obtain ⟨R, e', hR⟩ := spaceRep_of_isomPointwise gN gT f t hmono hlift
    (Spaces.IsAlgebraicSpace.of_iso e (Spaces.IsAlgebraicSpace.yoneda_obj I))
  obtain ⟨R₀, hR₀⟩ := ((isRepresentableWith_iff f).1 hf).2.2 T t
  have h₁ : HoldsViaSome @Etale R.toBase := holdsViaSome_toBase_of_spaceRep_iso hR₀
  have h₂ : yoneda.map (q ≫ gT) = (e ≪≫ e'.symm).hom ≫ R.toBase := by
    rw [hR, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc,
      ← Category.assoc, he, ← yoneda.map_comp]
  refine (holdsViaSome_etale_iff_schemePullback.1 (q ≫ gT)).1 ?_
  rw [h₂]
  exact (holdsViaSome_comp_iso_iff_aux _ _).2 h₁

end HodgeAtoms.Stack
