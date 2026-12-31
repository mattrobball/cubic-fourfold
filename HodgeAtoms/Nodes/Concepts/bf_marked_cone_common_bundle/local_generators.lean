module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.local_sieve
public import Mathlib.CategoryTheory.Sites.Grothendieck
public import Mathlib.Algebra.Category.Grp.Basic

public section

open CategoryTheory Opposite
open Pseudofunctor.CoGrothendieck

namespace HodgeAtoms.Stack

/-- Compare local images via matching families of generators. -/
theorem markedLocalOnGenerators {C : Type*} [Category* C]
    (J : GrothendieckTopology C) (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat)
    {M N : F.CoGrothendieckᵒᵖ ⥤ AddCommGrpCat.{1}} (t : M ≅ N)
    (P G : ∀ x, M.obj (op x) → Prop) (Q H : ∀ x, N.obj (op x) → Prop) :
    let loc := fun (A : F.CoGrothendieckᵒᵖ ⥤ AddCommGrpCat.{1})
      (R : ∀ x, A.obj (op x) → Prop) (x : F.CoGrothendieck) (m : A.obj (op x)) =>
        ∃ U : Sieve x.base, U ∈ J x.base ∧
          ∀ (y : F.CoGrothendieck) (f : y ⟶ x), U f.base →
            ∃ (z : F.CoGrothendieck) (g : y ⟶ z) (n : A.obj (op z)),
              R z n ∧ A.map g.op n = A.map f.op m
    (∀ x m, P x m → loc M G x m) →
    (∀ x m, Q x m → loc N H x m) →
    (∀ x m, G x m → Q x (t.hom.app (op x) m)) →
    (∀ x m, H x m → P x (t.inv.app (op x) m)) →
    ∀ x m, loc M P x m ↔ loc N Q x (t.hom.app (op x) m) := by
  intro loc hp hq hG hH x m
  have pure (A : F.CoGrothendieckᵒᵖ ⥤ AddCommGrpCat.{1})
      (R : ∀ x, A.obj (op x) → Prop) (z : F.CoGrothendieck)
      (n : A.obj (op z)) (hn : R z n) : loc A R z n :=
    ⟨⊤, J.top_mem _, fun _ g _ => ⟨z, g, n, hn, rfl⟩⟩
  constructor
  · intro h
    exact markedLocalImageSieve J F t.hom G Q
      (fun z n hn => pure N Q _ _ (hG z n hn)) x m
      (markedLocalImageSieve J F (𝟙 M) P G hp x m h)
  · intro h
    have e : t.inv.app (op x) (t.hom.app (op x) m) = m :=
      ConcreteCategory.congr_hom (t.hom_inv_id_app (op x)) m
    have k : loc M P x (t.inv.app (op x) (t.hom.app (op x) m)) :=
      markedLocalImageSieve J F t.inv H P
        (fun z n hn => pure M P _ _ (hH z n hn)) x _
        (markedLocalImageSieve J F (𝟙 N) Q H hq x _ h)
    rwa [e] at k

end HodgeAtoms.Stack
