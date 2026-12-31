module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.add_action_groupoid_presentation
import all HodgeAtoms.Nodes.«def».stack_layer.users.concepts.add_action_groupoid_presentation
public import TauCeti.CategoryTheory.Sites.Descent.StrongTrans
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod

public section

open CategoryTheory AlgebraicGeometry Opposite
open CategoryTheory.CartesianMonoidalCategory
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open scoped MonoidalCategory AddMonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A strong transformation preserves equality of morphisms between pullbacks. -/
private theorem mapPullHom_heq {X Y : TauCeti.AlgebraicGeometry.SchPseudofunctor.{u}} (Φ : X ⟶ Y)
    {V T : Scheme.{u}} (ξ : X.obj (.mk (op V))) (f f' g g' : T ⟶ V) (hf : f = f') (hg : g = g')
    (φ : (X.map f.op.toLoc).toFunctor.obj ξ ⟶ (X.map g.op.toLoc).toFunctor.obj ξ)
    (ψ : (X.map f'.op.toLoc).toFunctor.obj ξ ⟶ (X.map g'.op.toLoc).toFunctor.obj ξ)
    (h : HEq φ ψ) : HEq (Φ.mapPullHom φ) (Φ.mapPullHom ψ) := by
  subst hf hg
  rw [eq_of_heq h]

/-- An action groupoid presentation is preserved by a strong transformation which is fully
faithful on every fibre. -/
@[blueprint "add_action_groupoid_presentation_of_fully_faithful"]
theorem isAddActionGroupoidPresentation_of_fullyFaithful {U : Scheme.{u}} {G C : Over U}
    [AddGrpObj G] [AddModObj G C] {X Y : TauCeti.AlgebraicGeometry.SchPseudofunctor.{u}}
    (Φ : X ⟶ Y)
    (hΦ : ∀ T : Scheme.{u},
      (Φ.app (.mk (op T))).toFunctor.Full ∧ (Φ.app (.mk (op T))).toFunctor.Faithful)
    (ξ : X.obj (.mk (op C.left))) (h : IsAddActionGroupoidPresentation G C X ξ) :
    IsAddActionGroupoidPresentation G C Y ((Φ.app (.mk (op C.left))).toFunctor.obj ξ) := by
  unfold IsAddActionGroupoidPresentation at h ⊢
  obtain ⟨α, hbij, hid, hcomp⟩ := h
  refine ⟨Φ.mapPullHom α, fun T x y => ?_, fun T x => ?_, fun T x g k => ?_⟩
  · have := (hΦ T).1
    have := (hΦ T).2
    have e : (Φ.app (.mk (op T))).toFunctor.FullyFaithful := Functor.FullyFaithful.ofFullyFaithful _
    refine Eq.subst (motive := Function.Bijective) (funext fun g => ?_)
      ((Φ.mapPullHomEquiv ξ ξ x y e).bijective.comp (hbij T x y))
    exact (Φ.mapPullHomEquiv_apply _ _ _ _ _ _).trans (Φ.mapPullHom_pullHom _ _ _ _ _ _)
  · let := Hom.addAction (M := G) (X := C) T
    dsimp only
    have h0 : lift (0 : T ⟶ G) x ≫ AddModObj.vadd (M := G) (X := C) = x := zero_vadd (T ⟶ G) x
    rw [← Φ.mapPullHom_pullHom]
    refine (mapPullHom_heq Φ ξ _ x.left _ x.left rfl (congrArg (fun f : T ⟶ C => f.left) h0) _
      (𝟙 _) (hid T x)).trans (heq_of_eq ?_)
    exact Φ.mapPullHom_id _
  · let := Hom.addAction (M := G) (X := C) T
    dsimp only
    have h2 : lift (k + g) x ≫ AddModObj.vadd (M := G) (X := C) =
        lift k (lift g x ≫ AddModObj.vadd (M := G) (X := C)) ≫ AddModObj.vadd (M := G) (X := C) :=
      add_vadd k g x
    rw [← Φ.mapPullHom_pullHom, ← Φ.mapPullHom_pullHom, ← Φ.mapPullHom_pullHom]
    refine (mapPullHom_heq Φ ξ _ _ _ _ rfl (congrArg (fun f : T ⟶ C => f.left) h2) _ _
      (hcomp T x g k)).trans (heq_of_eq ?_)
    exact Φ.mapPullHom_comp _ _

/-- The universal arrow of an additive action groupoid presentation gives the bijection
on arrows with prescribed endpoints, unpacked from the definition. -/
theorem IsAddActionGroupoidPresentation.exists_pullHom_bijective {U : Scheme.{u}} (G C : Over U)
    [AddGrpObj G] [AddModObj G C] {X : TauCeti.AlgebraicGeometry.SchPseudofunctor.{u}}
    {ξ : X.obj (.mk (op C.left))} (h : IsAddActionGroupoidPresentation G C X ξ) :
    ∃ α : (X.map (snd G C).left.op.toLoc).toFunctor.obj ξ ⟶
        (X.map (AddModObj.vadd (M := G) (X := C)).left.op.toLoc).toFunctor.obj ξ,
      ∀ (T : Scheme.{u}) (x y : T ⟶ C.left),
        Function.Bijective (fun g : {g : T ⟶ (G ⊗ C).left //
            g ≫ (snd G C).left = x ∧ g ≫ (AddModObj.vadd (M := G) (X := C)).left = y} =>
          pullHom α g.1 x y g.2.1 g.2.2) := by
  unfold IsAddActionGroupoidPresentation at h
  obtain ⟨α, hα, -, -⟩ := h
  exact ⟨α, hα⟩

end HodgeAtoms.Stack
