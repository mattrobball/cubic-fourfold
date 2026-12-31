module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.Ring.Adjunctions
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.Algebra.Category.Ring.Colimits
public import Mathlib.Algebra.Category.Ring.FilteredColimits
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_canonical.set_comparison.variable_image
import Mathlib.Tactic

public section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite MvPolynomial

universe w

variable {D : Type w} [SmallCategory.{w} D] (K : GrothendieckTopology D)

/-- The map of presheaves of rings from the free ring on the sections of `T` to `T`, sending the
variable of a section to that section. -/
theorem exists_free_evaluation (T : Dᵒᵖ ⥤ CommRingCat.{w}) :
    ∃ e : (T ⋙ forget CommRingCat.{w}) ⋙ CommRingCat.free ⟶ T,
      ∀ (B : Dᵒᵖ) (t : T.obj B),
        (e.app B).hom (MvPolynomial.X t : MvPolynomial (T.obj B) ℤ) = t := by
  refine ⟨{ app := fun B => CommRingCat.ofHom (R := MvPolynomial (T.obj B) ℤ) (S := T.obj B)
              (aeval (fun t : T.obj B => t) : MvPolynomial (T.obj B) ℤ →ₐ[ℤ] T.obj B).toRingHom
            naturality := ?_ }, ?_⟩
  · intro B B' f
    refine CommRingCat.hom_ext (MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun t => ?_)
    change aeval (fun t : T.obj B' => t) (rename (T.map f).hom (X t)) =
      (T.map f).hom (aeval (fun t : T.obj B => t) (X t))
    rw [rename_X, aeval_X, aeval_X]
  · intro B t
    exact aeval_X _ t

/-- Let a ring endomorphism of the sections over `V` of all sheaves of rings be natural in the
sheaf, and let `t` be a section of a sheaf of rings `T`. If the variable of `t` in the free ring
sheaf on the underlying sheaf of sets of `T` is sent to the variable of `h`, then `t` is sent
to `h`. -/
theorem endomorphism_apply_of_variable (V : D)
    (θ : ∀ T : Sheaf K CommRingCat.{w}, T.obj.obj (op V) →+* T.obj.obj (op V))
    (hθ : ∀ {T T' : Sheaf K CommRingCat.{w}} (φ : T ⟶ T') (x : T.obj.obj (op V)),
      θ T' ((φ.hom.app (op V)).hom x) = (φ.hom.app (op V)).hom (θ T x))
    (T : Sheaf K CommRingCat.{w}) (t h : T.obj.obj (op V))
    (e : ((toSheafify K ((T.obj ⋙ forget CommRingCat.{w}) ⋙ CommRingCat.free)).app (op V)).hom
        (MvPolynomial.X h : MvPolynomial (T.obj.obj (op V)) ℤ) =
      θ ((presheafToSheaf K CommRingCat.{w}).obj
          ((T.obj ⋙ forget CommRingCat.{w}) ⋙ CommRingCat.free))
        (((toSheafify K ((T.obj ⋙ forget CommRingCat.{w}) ⋙ CommRingCat.free)).app (op V)).hom
          (MvPolynomial.X t : MvPolynomial (T.obj.obj (op V)) ℤ))) :
    θ T t = h := by
  obtain ⟨ev, hev⟩ := exists_free_evaluation T.obj
  let Q := (T.obj ⋙ forget CommRingCat.{w}) ⋙ CommRingCat.free
  let ε : (presheafToSheaf K CommRingCat.{w}).obj Q ⟶ T := ⟨sheafifyLift K ev T.property⟩
  have hε : ∀ x : MvPolynomial (T.obj.obj (op V)) ℤ,
      (ε.hom.app (op V)).hom (((toSheafify K Q).app (op V)).hom x) = (ev.app (op V)).hom x :=
    fun x => congrArg (fun k => (k.app (op V)).hom x) (toSheafify_sheafifyLift K ev T.property)
  have h1 := congrArg (ε.hom.app (op V)).hom e
  rw [← hθ ε] at h1
  have h2 := (hε (MvPolynomial.X h)).trans (hev (op V) h)
  have h3 := (hε (MvPolynomial.X t)).trans (hev (op V) t)
  exact ((congrArg (θ T) h3).symm.trans h1.symm).trans h2

/-- **A natural endomorphism of sections of sheaves of rings comes from one of sheaves of sets.**
Let `V` run through a family of objects, functorially, and let `θ` be an endomorphism, natural in
the object and in the sheaf, of the rings of sections of all sheaves of rings. There is a natural
endomorphism `τ` of the sections of all sheaves of sets which on the underlying sheaf of sets of a
sheaf of rings is `θ`; in the free ring sheaf on a sheaf of sets, `θ` sends the variable of `g` to
the variable of `τ g`. -/
theorem exists_setTransformation {A : Type*} [Category* A] (q : A ⥤ D)
    (θ : ∀ (T : Sheaf K CommRingCat.{w}) (a : A),
      T.obj.obj (op (q.obj a)) →+* T.obj.obj (op (q.obj a)))
    (hθ : ∀ {T T' : Sheaf K CommRingCat.{w}} (φ : T ⟶ T') (a : A) (x : T.obj.obj (op (q.obj a))),
      θ T' a ((φ.hom.app (op (q.obj a))).hom x) = (φ.hom.app (op (q.obj a))).hom (θ T a x))
    (hθ' : ∀ (T : Sheaf K CommRingCat.{w}) {a b : A} (f : a ⟶ b) (x : T.obj.obj (op (q.obj b))),
      θ T a ((T.obj.map (q.map f).op).hom x) = (T.obj.map (q.map f).op).hom (θ T b x)) :
    ∃ τ : ∀ (G : Sheaf K (Type w)) (a : A), G.obj.obj (op (q.obj a)) → G.obj.obj (op (q.obj a)),
      (∀ {G G' : Sheaf K (Type w)} (φ : G ⟶ G') (a : A) (g : G.obj.obj (op (q.obj a))),
        τ G' a (φ.hom.app (op (q.obj a)) g) = φ.hom.app (op (q.obj a)) (τ G a g)) ∧
      (∀ (G : Sheaf K (Type w)) {a b : A} (f : a ⟶ b) (g : G.obj.obj (op (q.obj b))),
        τ G a (G.obj.map (q.map f).op g) = G.obj.map (q.map f).op (τ G b g)) ∧
      (∀ (G : Sheaf K (Type w)) (a : A) (g : G.obj.obj (op (q.obj a))),
        ((toSheafify K (G.obj ⋙ CommRingCat.free)).app (op (q.obj a))).hom
            (MvPolynomial.X (τ G a g)) =
          θ ((presheafToSheaf K CommRingCat.{w}).obj (G.obj ⋙ CommRingCat.free)) a
            (((toSheafify K (G.obj ⋙ CommRingCat.free)).app (op (q.obj a))).hom
              (MvPolynomial.X g))) ∧
      ∀ (T : Sheaf K CommRingCat.{w}) (a : A) (t : T.obj.obj (op (q.obj a))),
        τ ((sheafCompose K (forget CommRingCat.{w})).obj T) a t = θ T a t := by
  have hs : ∀ G : Sheaf K (Type w), Presieve.IsSheaf K G.obj := fun G =>
    (isSheaf_iff_isSheaf_of_type K _).1 G.property
  have ex : ∀ (G : Sheaf K (Type w)) (a : A) (g : G.obj.obj (op (q.obj a))), _ := fun G a g =>
    exists_variable_image K G.obj (hs G) (q.obj a) (fun T => θ T a) (fun φ x => hθ φ a x) g
  choose τ hτ using ex
  refine ⟨τ, ?_, ?_, hτ, ?_⟩
  · intro G G' φ a g
    let b : G.obj ⋙ CommRingCat.free ⟶ G'.obj ⋙ CommRingCat.free :=
      Functor.whiskerRight φ.hom CommRingCat.free
    have hb : ∀ x : G.obj.obj (op (q.obj a)),
        (((presheafToSheaf K CommRingCat.{w}).map b).hom.app (op (q.obj a))).hom
          (((toSheafify K (G.obj ⋙ CommRingCat.free)).app (op (q.obj a))).hom
            (MvPolynomial.X x)) =
        ((toSheafify K (G'.obj ⋙ CommRingCat.free)).app (op (q.obj a))).hom
          (MvPolynomial.X (φ.hom.app (op (q.obj a)) x)) := fun x =>
      (presheafToSheaf_map_toSheafify K b (op (q.obj a)) (MvPolynomial.X x)).trans
        (congrArg _ (rename_X _ x))
    refine eq_of_toSheafify_free_X_eq K G'.obj (hs G') ?_
    refine (hτ G' a _).trans (Eq.trans ?_ (hb _))
    refine (congrArg _ (hb g).symm).trans ((hθ _ a _).trans ?_)
    exact congrArg _ (hτ G a g).symm
  · intro G a b f g
    refine eq_of_toSheafify_free_X_eq K G.obj (hs G) ?_
    have hr : ∀ x : G.obj.obj (op (q.obj b)),
        ((sheafify K (G.obj ⋙ CommRingCat.free)).map (q.map f).op).hom
          (((toSheafify K (G.obj ⋙ CommRingCat.free)).app (op (q.obj b))).hom
            (MvPolynomial.X x)) =
        ((toSheafify K (G.obj ⋙ CommRingCat.free)).app (op (q.obj a))).hom
          (MvPolynomial.X (G.obj.map (q.map f).op x)) := fun x =>
      (toSheafify_free_map K G.obj (q.map f).op (MvPolynomial.X x)).trans
        (congrArg _ (rename_X _ x))
    refine (hτ G a _).trans (Eq.trans ?_ (hr _))
    refine (congrArg _ (hr g).symm).trans ((hθ' _ f _).trans ?_)
    exact congrArg _ (hτ G b g).symm
  · intro T a t
    exact (endomorphism_apply_of_variable K (q.obj a) (fun T => θ T a) (fun φ x => hθ φ a x) T t _
      (hτ ((sheafCompose K (forget CommRingCat.{w})).obj T) a t)).symm

end HodgeAtoms.Stack
