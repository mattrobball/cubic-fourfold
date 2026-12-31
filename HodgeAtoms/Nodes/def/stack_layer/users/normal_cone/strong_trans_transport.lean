module

public meta import HodgeAtoms.Blueprint.Attr

public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete

public noncomputable section

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- Transport a strong transformation along isomorphisms of its components: given `T` and
isomorphisms `i a : T.app a ≅ S a`, there is a strong transformation with components `S a` and a
modification from `T` to it with components `i a` followed by transport along `σ.app a = S a`. -/
theorem strongTrans_transport_exists {D : Type*} [Category D]
    {F G : Pseudofunctor (LocallyDiscrete Dᵒᵖ) Cat}
    (T : Pseudofunctor.StrongTrans F G) (S : ∀ a, F.obj a ⟶ G.obj a)
    (i : ∀ a, T.app a ≅ S a) :
    ∃ σ : Pseudofunctor.StrongTrans F G, ∃ hσ : ∀ a, σ.app a = S a,
      ∃ Γ : Pseudofunctor.StrongTrans.Modification T σ,
        ∀ a, Γ.app a = (i a).hom ≫ eqToHom (hσ a).symm := by
  let σ : Pseudofunctor.StrongTrans F G :=
    { app := S
      naturality := fun f => Bicategory.whiskerLeftIso _ (i _).symm ≪≫ T.naturality f ≪≫
        Bicategory.whiskerRightIso (i _) _
      naturality_naturality := by
        intro a b f g θ
        obtain rfl := LocallyDiscrete.eq_of_hom θ
        obtain rfl := Subsingleton.elim θ (𝟙 f)
        cat_disch
      naturality_id := by
        intro a
        ext X
        simp [Pseudofunctor.StrongTrans.naturality_id_hom_app]
      naturality_comp := by
        intro a b c f g
        ext X
        simp [Pseudofunctor.StrongTrans.naturality_comp_hom_app] }
  refine ⟨σ, fun a => rfl, (Pseudofunctor.StrongTrans.isoMk i).hom.as, fun a => ?_⟩
  simp [Pseudofunctor.StrongTrans.isoMk_hom_as_app]

end HodgeAtoms.Stack
