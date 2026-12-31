module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
import TauCeti.CategoryTheory.Sites.Descent.Discrete

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Bicategory
open TauCeti TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A space representation of `F ×_G h_T` by a presheaf `X` from a classification of the
objects of each fibre by points of `X`: `Φ` chooses an object for each point, every object is
isomorphic to a chosen one, a morphism between chosen objects forces equal points, chosen objects
have no non-identity endomorphisms, chosen objects are compatible with restriction up to
isomorphism, and the second component of the object chosen for `x` is the point `p x` of `T`. -/
@[blueprint "HodgeAtoms.Stack.spaceRep_of_pointClassification"]
theorem spaceRep_of_pointClassification
    {F G : SchPseudofunctor.{u}} (f : F.StrongTrans G) {T : Scheme.{u}}
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans G)
    (X : SchemePresheaf.{u}) (hX : Spaces.IsAlgebraicSpace X) (p : X ⟶ yoneda.obj T)
    (Φ : ∀ b : Scheme.{u}ᵒᵖ, X.obj b →
      CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor)
    (hsurj : ∀ (b : Scheme.{u}ᵒᵖ)
      (P : CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor),
      ∃ x, Nonempty (Φ b x ≅ P))
    (hinj : ∀ (b : Scheme.{u}ᵒᵖ) (x y : X.obj b), Nonempty (Φ b x ⟶ Φ b y) → x = y)
    (hthin : ∀ (b : Scheme.{u}ᵒᵖ) (x : X.obj b), Subsingleton (Φ b x ⟶ Φ b x))
    (hres : ∀ {b b' : Scheme.{u}ᵒᵖ} (v : b ⟶ b') (x : X.obj b),
      Nonempty (Φ b' (X.map v x) ≅
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t v).obj (Φ b x)))
    (hbase : ∀ (b : Scheme.{u}ᵒᵖ) (x : X.obj b),
      Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b (Φ b x).snd = p.app b x) :
    ∃ Rrep : SpaceRep f t, ∃ e : Rrep.space ≅ X, Rrep.toBase = e.hom ≫ p := by
  let Rrep : SpaceRep f t :=
    { space := X
      isAlgebraicSpace := hX
      equiv := fun b =>
        { obj := fun x => Φ b (Pseudofunctor.ofPresheaf.objEquiv b x)
          map := fun g => eqToHom (congrArg (Φ b) (Pseudofunctor.ofPresheaf.eq_of_hom g))
          map_id := fun _ => eqToHom_refl _ _
          map_comp := fun _ _ => (eqToHom_trans _ _).symm }
      isEquivalence := fun b =>
        { faithful := ⟨fun {x y} _ _ _ =>
            ((Pseudofunctor.isDiscrete_ofPresheaf_obj.{u + 1} X ⟨b⟩).subsingleton x y).elim _ _⟩
          full := ⟨fun {x y} φ => by
            have h : Pseudofunctor.ofPresheaf.objEquiv b x =
                Pseudofunctor.ofPresheaf.objEquiv b y := hinj b _ _ ⟨φ⟩
            exact ⟨Pseudofunctor.ofPresheaf.homMk h, by
              obtain ⟨⟨x⟩⟩ := x
              obtain ⟨⟨y⟩⟩ := y
              change x = y at h
              subst h
              exact (hthin b x).elim _ _⟩⟩
          essSurj := ⟨fun P => by
            obtain ⟨x, ⟨e⟩⟩ := hsurj b P
            exact ⟨(Pseudofunctor.ofPresheaf.objEquiv b).symm x, ⟨e⟩⟩⟩ }
      naturality := fun {b b'} v =>
        NatIso.ofComponents
          (fun x => (hres v (Pseudofunctor.ofPresheaf.objEquiv b x)).some) (by
          intro x y g
          have h := Pseudofunctor.ofPresheaf.eq_of_hom g
          obtain ⟨⟨x⟩⟩ := x
          obtain ⟨⟨y⟩⟩ := y
          change x = y at h
          subst h
          obtain rfl : g = 𝟙 _ :=
            ((Pseudofunctor.isDiscrete_ofPresheaf_obj.{u + 1} X ⟨b⟩).subsingleton _ _).elim _ _
          refine (congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans ?_
          refine (Category.id_comp _).trans ?_
          exact ((congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans
            (Category.comp_id _)).symm) }
  refine ⟨Rrep, Iso.refl _, ?_⟩
  ext b x
  exact hbase b x

end HodgeAtoms.Stack
