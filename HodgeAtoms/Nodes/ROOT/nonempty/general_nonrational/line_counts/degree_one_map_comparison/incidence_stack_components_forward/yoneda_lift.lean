module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.common_open_bundle.scheme_fibre
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
import TauCeti.AlgebraicGeometry.Stack.Yoneda

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack

universe u

theorem exists_stackOver_lift_of_object {B P I T : Scheme.{u}} {X : StackOver B}
    (s : P ⟶ B) (q : T ⟶ B) (t : T ⟶ I) (g : I ⟶ P)
    (f : StackOver.Hom X ⟨schemeStack P, schemeStackMap s⟩)
    (x : X.X.toSchPseudofunctor.obj ⟨op I⟩)
    (hx : pt (yoneda.obj P) ((f.left.app ⟨op I⟩).toFunctor.obj x) = g)
    (h : ∀ (S : Scheme.{u}) (a : (schemeStack T).toSchPseudofunctor.obj ⟨op S⟩),
      (pt (yoneda.obj T) a ≫ t ≫ g) ≫ s = pt (yoneda.obj T) a ≫ q) :
    let A : StackOver B := ⟨schemeStack T, schemeStackMap q⟩
    let D : StackOver B := ⟨schemeStack P, schemeStackMap s⟩
    ∃ Φ : StackOver.Hom A X,
      ((Φ : A.toOver ⟶ X.toOver) ≫ (f : X.toOver ⟶ D.toOver) : A.toOver ⟶ D.toOver) =
        StackOver.Hom.mk' (𝒳 := A) (𝒴 := D) (schemeStackMap (t ≫ g)) h := by
  intro A D
  let F : StackInGroupoids.Hom (schemeStack T) X.X :=
    (schemeStackMap t).vcomp ((StackInGroupoids.yonedaEquiv I X.X).inverse.obj x)
  have eval (S : Scheme.{u}) (a : (schemeStack T).toSchPseudofunctor.obj ⟨op S⟩) :
      pt (yoneda.obj P) ((f.left.app ⟨op S⟩).toFunctor.obj
        ((F.app ⟨op S⟩).toFunctor.obj a)) = pt (yoneda.obj T) a ≫ t ≫ g := by
    let p : S ⟶ T := pt (yoneda.obj T) a
    have e : (F.app ⟨op S⟩).toFunctor.obj a =
        (X.X.toSchPseudofunctor.map (p ≫ t).op.toLoc).toFunctor.obj x := by
      dsimp only [F]
      rw [StackInGroupoids.yonedaEquiv_inverse]
      rfl
    rw [e]
    exact (schemeStackHom_pt_map (P := X.X.toSchPseudofunctor) (W := P)
      f.left (p ≫ t).op.toLoc x).trans
      ((congrArg ((p ≫ t) ≫ ·) hx).trans (Category.assoc p t g))
  have over (S : Scheme.{u}) (a : A.X.toSchPseudofunctor.obj ⟨op S⟩) :
      X.str ((F.app ⟨op S⟩).toFunctor.obj a) = A.str a :=
    (StackOver.Hom.str_app (𝒳 := X) (𝒴 := D) f S
      ((F.app ⟨op S⟩).toFunctor.obj a)).symm.trans
        ((congrArg (· ≫ s) (eval S a)).trans (h S a))
  refine ⟨StackOver.Hom.mk' F over, ?_⟩
  apply Over.OverMorphism.ext
  apply strongTrans_eq_of_pt
  exact eval

end HodgeAtoms
