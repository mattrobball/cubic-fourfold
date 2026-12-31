module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.global_functions

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace HodgeAtoms.Stack

/-- For a scheme `U`, evaluation at the identity point `𝟙 U ∈ h_U(U)` is a ring isomorphism from
the global functions of the represented presheaf `h_U` onto `Γ(U, O_U)`; its inverse sends `t` to
the family `(T, x : T ⟶ U) ↦ x^* t`. -/
@[blueprint "def.stack_layer.represented_global_sections_evaluation"]
def representedGlobalSectionsEvaluation (U : Scheme.{u}) :
    globalFunctions (yoneda.obj U) ≃+* Γ(U, ⊤) where
  toFun s := s.1 (Functor.elementsMk (yoneda.obj U) (op U) (𝟙 U))
  invFun t := ⟨fun j => Scheme.Γ.map j.val.op t, fun {j j'} f => by
    have h : j.val.op ≫ f.hom = j'.val.op := by
      rw [← f.map_val]; rfl
    change (Scheme.Γ.map j.val.op ≫ Scheme.Γ.map f.hom) t = _
    rw [← Functor.map_comp, h]⟩
  left_inv s := by
    apply Subtype.ext; funext j
    exact s.2 (j := Functor.elementsMk (yoneda.obj U) (op U) (𝟙 U)) (j' := j)
      { hom := j.val.op, map_val := by simp }
  right_inv t := by
    change Scheme.Γ.map (𝟙 U).op t = t
    simp; rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

end HodgeAtoms.Stack
