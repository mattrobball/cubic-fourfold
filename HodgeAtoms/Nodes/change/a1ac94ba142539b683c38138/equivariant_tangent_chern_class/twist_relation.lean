module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Descent.DescentDataPrime

import StacksFrontier.AlgebraicGeometry.Spaces.Topologies.SmallEtalePresentationDescent

public noncomputable section
open CategoryTheory Limits Opposite Pseudofunctor.LocallyDiscreteOpToCat
open CategoryTheory.Pseudofunctor.DescentData'
namespace HodgeAtoms

/-- A relation presenting a kernel pair and its composable pairs lets us give
descent data by checking the cocycle for an isomorphism on these presentations. -/
theorem exists_descentData_of_relation {C : Type*} [Category* C]
    (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat) {X R P V : C}
    (f : X ⟶ V) (a q : R ⟶ X) (m b r : P ⟶ R)
    (h : IsPullback a q f f) (h' : IsPullback b r q a)
    (hma : m ≫ a = b ≫ a) (hmq : m ≫ q = r ≫ q)
    (E : F.obj (.mk (op X)))
    (φ : (F.map a.op.toLoc).toFunctor.obj E ⟶ (F.map q.op.toLoc).toFunctor.obj E)
    [IsIso φ]
    (hc : pullHom φ b (m ≫ a) (r ≫ a) hma.symm h'.w ≫
      pullHom φ r (r ≫ a) (r ≫ q) rfl rfl = pullHom φ m (m ≫ a) (r ≫ q) rfl hmq) :
    ∃ D : F.DescentData (fun _ : Unit => f), D.obj () = E := by
  let sq : ChosenPullback f f := ⟨R, a, q, h.w, h.isLimit, a ≫ f, rfl⟩
  let sq' : ChosenPullback q a := ⟨P, b, r, h'.w, h'.isLimit, r ≫ a, h'.w⟩
  let tri : ChosenPullback₃ sq sq sq :=
    { chosenPullback := sq'
      p := m ≫ a ≫ f
      p₁ := m ≫ a
      p₃ := r ≫ q
      l := ⟨m, rfl, hmq, rfl⟩
      hp₁ := hma.symm
      hp₃ := rfl }
  let D : F.DescentData' (f := fun _ : Unit => f) (fun _ _ => sq) (fun _ _ _ => tri) :=
    Stacks.CategoryTheory.Pseudofunctor.DescentData'.mk'
      (F := F) (f := fun _ : Unit => f) (sq := fun _ _ => sq)
      (sq₃ := fun _ _ _ => tri) (obj := fun _ => E) (fun _ _ => φ)
      (fun _ _ => ‹IsIso φ›) (by
        intro i j k
        have h0 := pullHom'₁₂_eq_pullHom_of_chosenPullback₃ (F := F) (f := fun _ : Unit => f)
          (sq := fun _ _ => sq) (fun _ _ _ => tri) (obj := fun _ => E)
          (obj' := fun _ => E) (fun _ _ => φ) i j k
        have h1 := pullHom'₂₃_eq_pullHom_of_chosenPullback₃ (F := F) (f := fun _ : Unit => f)
          (sq := fun _ _ => sq) (fun _ _ _ => tri) (obj := fun _ => E)
          (obj' := fun _ => E) (fun _ _ => φ) i j k
        have h2 := pullHom'₁₃_eq_pullHom_of_chosenPullback₃ (F := F) (f := fun _ : Unit => f)
          (sq := fun _ _ => sq) (fun _ _ _ => tri) (obj := fun _ => E)
          (obj' := fun _ => E) (fun _ _ => φ) i j k
        exact (congrArg₂ (fun x y => x ≫ y) h0 h1).trans (hc.trans h2.symm))
  exact ⟨D.descentData, rfl⟩

end HodgeAtoms
