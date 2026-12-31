module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.cartesian_transport
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Two lifts preserving both projections can be aligned by a change of source
preserving the projections if the first lift is a fibrewise equivalence. -/
theorem mixedProjectionTwist_comp_inverse {S B : Scheme.{u}} {X Y : StackOver S}
    (q : StackOver.Hom X Y) (b : StackInGroupoids.Hom X.X (schemeStack B))
    (L₁ L₂ : StackOver.Hom X X)
    (hb₁ : L₁.left.vcomp b = b) (hb₂ : L₂.left.vcomp b = b)
    (hq₁ : Nonempty ((show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
      L₁.left.vcomp q.left) ≅ q.left))
    (hq₂ : Nonempty ((show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
      L₂.left.vcomp q.left) ≅ q.left))
    (he : L₁.left.IsFiberwiseEquiv) :
    ∃ τ : StackOver.Hom X X, τ.left.vcomp b = b ∧
      Nonempty ((show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
        τ.left.vcomp q.left) ≅ q.left) ∧
      Nonempty ((show X.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
        τ.left.vcomp L₁.left) ≅ L₂.left) := by
  obtain ⟨I, -, ⟨c⟩, -⟩ := StackOver.exists_inverse_of_isFiberwiseEquiv L₁ he
  let τ : X.toOver ⟶ X.toOver := L₂ ≫ I
  let l : X.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor := L₁.left
  let r : X.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor := L₂.left
  let j : X.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor := I.left
  let t : X.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor := τ.left
  let e : t ≫ l ≅ r := Bicategory.associator r j l ≪≫
    Bicategory.whiskerLeftIso r c ≪≫ Bicategory.rightUnitor r
  have align {F : SchPseudofunctor.{u}} (p : X.X.toSchPseudofunctor ⟶ F)
      (a : l ≫ p ≅ p) (a' : r ≫ p ≅ p) : Nonempty (t ≫ p ≅ p) :=
    ⟨Bicategory.whiskerLeftIso t a.symm ≪≫ (Bicategory.associator t l p).symm ≪≫
      Bicategory.whiskerRightIso e p ≪≫ a'⟩
  obtain ⟨a⟩ := hq₁
  obtain ⟨a'⟩ := hq₂
  refine ⟨τ, ?_, align q.left a a', ⟨e⟩⟩
  obtain ⟨ib⟩ := align b (eqToIso hb₁) (eqToIso hb₂)
  apply strongTrans_eq_of_pt
  intro V x
  exact hom_eq (yoneda.obj B) ((ib.hom.as.app ⟨op V⟩).toNatTrans.app x)

end HodgeAtoms.Stack
