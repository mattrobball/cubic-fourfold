module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Sites.Whiskering
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.Algebra.Category.Ring.Colimits
public import Mathlib.Algebra.Category.Ring.FilteredColimits
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_canonical.set_comparison.transformation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_canonical.set_comparison.variable_image

public section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite

universe w

variable {D : Type w} [SmallCategory.{w} D] (K : GrothendieckTopology D)

/-- **A natural automorphism of sections of sheaves of rings comes from one of sheaves of sets.**
The form of `exists_setTransformation` for ring isomorphisms. -/
theorem exists_setTransformation_equiv {A : Type*} [Category* A] (q : A ⥤ D)
    (θ : ∀ (T : Sheaf K CommRingCat.{w}) (a : A),
      T.obj.obj (op (q.obj a)) ≃+* T.obj.obj (op (q.obj a)))
    (hθ : ∀ {T T' : Sheaf K CommRingCat.{w}} (φ : T ⟶ T') (a : A) (x : T.obj.obj (op (q.obj a))),
      θ T' a ((φ.hom.app (op (q.obj a))).hom x) = (φ.hom.app (op (q.obj a))).hom (θ T a x))
    (hθ' : ∀ (T : Sheaf K CommRingCat.{w}) {a b : A} (f : a ⟶ b) (x : T.obj.obj (op (q.obj b))),
      θ T a ((T.obj.map (q.map f).op).hom x) = (T.obj.map (q.map f).op).hom (θ T b x)) :
    ∃ τ : ∀ (G : Sheaf K (Type w)) (a : A), G.obj.obj (op (q.obj a)) ≃ G.obj.obj (op (q.obj a)),
      (∀ {G G' : Sheaf K (Type w)} (φ : G ⟶ G') (a : A) (g : G.obj.obj (op (q.obj a))),
        τ G' a (φ.hom.app (op (q.obj a)) g) = φ.hom.app (op (q.obj a)) (τ G a g)) ∧
      (∀ (G : Sheaf K (Type w)) {a b : A} (f : a ⟶ b) (g : G.obj.obj (op (q.obj b))),
        τ G a (G.obj.map (q.map f).op g) = G.obj.map (q.map f).op (τ G b g)) ∧
      ∀ (T : Sheaf K CommRingCat.{w}) (a : A) (t : T.obj.obj (op (q.obj a))),
        τ ((sheafCompose K (forget CommRingCat.{w})).obj T) a t = θ T a t := by
  obtain ⟨τ, h1, h2, h3, h4⟩ := exists_setTransformation K q
    (fun T a => (θ T a).toRingHom) (fun φ a x => hθ φ a x) (fun T _ _ f x => hθ' T f x)
  obtain ⟨σ, -, -, h3', -⟩ := exists_setTransformation K q
    (fun T a => (θ T a).symm.toRingHom)
    (fun {T T'} φ a x => (θ T' a).symm_apply_eq.2
      ((congrArg _ ((θ T a).apply_symm_apply x)).symm.trans (hθ φ a _).symm))
    (fun T a b f x => (θ T a).symm_apply_eq.2
      ((congrArg _ ((θ T b).apply_symm_apply x)).symm.trans (hθ' T f _).symm))
  have hs : ∀ G : Sheaf K (Type w), Presieve.IsSheaf K G.obj := fun G =>
    (isSheaf_iff_isSheaf_of_type K _).1 G.property
  refine ⟨fun G a => ⟨τ G a, σ G a, fun g => ?_, fun g => ?_⟩, h1, h2, h4⟩
  · refine eq_of_toSheafify_free_X_eq K G.obj (hs G) ?_
    refine (h3' G a _).trans ((congrArg _ (h3 G a g)).trans ?_)
    exact (θ _ a).symm_apply_apply _
  · refine eq_of_toSheafify_free_X_eq K G.obj (hs G) ?_
    refine (h3 G a _).trans ((congrArg _ (h3' G a g)).trans ?_)
    exact (θ _ a).apply_symm_apply _

end HodgeAtoms.Stack
