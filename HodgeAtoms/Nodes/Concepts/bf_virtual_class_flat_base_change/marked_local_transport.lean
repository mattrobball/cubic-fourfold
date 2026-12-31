module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.local_sieve

public section

open CategoryTheory Opposite
open Pseudofunctor.CoGrothendieck

namespace HodgeAtoms.Stack

/-- In a commutative square of presheaves on a total category whose vertical maps are isomorphisms, suppose that a section of
the first presheaf lies locally in `R` exactly when its image lies locally in `S`. Then a section of the second presheaf lies
locally in the image of `R` exactly when its image lies locally in the image of `S`. -/
theorem markedLocalImage_transport {C : Type*} [Category* C]
    (J : GrothendieckTopology C) (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat)
    {M M' N N' : F.CoGrothendieckᵒᵖ ⥤ AddCommGrpCat.{1}} (α : M ≅ N) (β : M' ≅ N') (f : M ⟶ M') (g : N ⟶ N')
    (sq : α.hom ≫ g = f ≫ β.hom) (R : ∀ x, M.obj (op x) → Prop) (S : ∀ x, N.obj (op x) → Prop) :
    let loc := fun (A : F.CoGrothendieckᵒᵖ ⥤ AddCommGrpCat.{1})
      (R : ∀ x, A.obj (op x) → Prop) (x : F.CoGrothendieck) (m : A.obj (op x)) =>
        ∃ U : Sieve x.base, U ∈ J x.base ∧
          ∀ (y : F.CoGrothendieck) (f : y ⟶ x), U f.base →
            ∃ (z : F.CoGrothendieck) (g : y ⟶ z) (n : A.obj (op z)),
              R z n ∧ A.map g.op n = A.map f.op m
    (∀ x m, loc M R x m ↔ loc N S x (α.hom.app (op x) m)) →
    ∀ x m, loc M' (fun y n => ∃ l, R y l ∧ f.app (op y) l = n) x m ↔
      loc N' (fun y n => ∃ l, S y l ∧ g.app (op y) l = n) x (β.hom.app (op x) m) := by
  intro loc h x m
  have pure (A : F.CoGrothendieckᵒᵖ ⥤ AddCommGrpCat.{1})
      (R : ∀ x, A.obj (op x) → Prop) (z : F.CoGrothendieck)
      (n : A.obj (op z)) (hn : R z n) : loc A R z n :=
    ⟨⊤, J.top_mem _, fun _ g _ => ⟨z, g, n, hn, rfl⟩⟩
  have hsq : ∀ z (l : M.obj (op z)), g.app (op z) (α.hom.app (op z) l) = β.hom.app (op z) (f.app (op z) l) := fun z l =>
    ConcreteCategory.congr_hom (congrArg (fun k => k.app (op z)) sq) l
  have hα : ∀ z (l : N.obj (op z)), α.hom.app (op z) (α.inv.app (op z) l) = l := fun z l =>
    ConcreteCategory.congr_hom (α.inv_hom_id_app (op z)) l
  have hβ : ∀ z (l : M'.obj (op z)), β.inv.app (op z) (β.hom.app (op z) l) = l := fun z l =>
    ConcreteCategory.congr_hom (β.hom_inv_id_app (op z)) l
  constructor
  · refine markedLocalImageSieve J F β.hom _ _ ?_ x m
    rintro z _ ⟨l, hl, rfl⟩
    have k := markedLocalImageSieve J F g S (fun y n => ∃ l, S y l ∧ g.app (op y) l = n)
      (fun y l' hl' => pure N' _ y _ ⟨l', hl', rfl⟩) z _ ((h z l).mp (pure M R z l hl))
    rwa [hsq] at k
  · intro hm
    have k := markedLocalImageSieve J F β.inv (fun y n => ∃ l, S y l ∧ g.app (op y) l = n)
      (fun y n => ∃ l, R y l ∧ f.app (op y) l = n) ?_ x _ hm
    · rwa [hβ] at k
    rintro z _ ⟨l, hl, rfl⟩
    have k₀ : loc M R z (α.inv.app (op z) l) := (h z _).mpr (by rw [hα]; exact pure N S z l hl)
    have k := markedLocalImageSieve J F f R (fun y n => ∃ l, R y l ∧ f.app (op y) l = n)
      (fun y l' hl' => pure M' _ y _ ⟨l', hl', rfl⟩) z _ k₀
    have e : f.app (op z) (α.inv.app (op z) l) = β.inv.app (op z) (g.app (op z) l) := by
      rw [← hβ z (f.app (op z) (α.inv.app (op z) l)), ← hsq, hα]
    rwa [e] at k

end HodgeAtoms.Stack
