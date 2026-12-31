module
public import Mathlib.CategoryTheory.NatIso
public import Mathlib.CategoryTheory.Functor.Category

public section
open CategoryTheory
namespace HodgeAtoms

/-- On the diagonal the two differentials have a common retraction.
A factorization through the first differential therefore identifies the
two maps on the base term. -/
theorem bigJFixed_graph_diagonal {X W : Type*} [Category* X] [Category* W]
    {P Q : X ⥤ W} (S : W ⥤ X) (E : X ⥤ X)
    (σ : P ⋙ S ≅ E) (ρ : Q ⋙ S ≅ E)
    {K A : X} {L : W} (f : A ⟶ K) (dp : P.obj K ⟶ L) (dq : Q.obj K ⟶ L)
    (a : Q.obj A ⟶ P.obj K) (ha : Q.map f ≫ dq = a ≫ dp)
    (ds : S.obj L ⟶ K) (idK : E.obj K ⟶ K) (hi : IsIso idK)
    (hp : σ.inv.app K ≫ S.map dp ≫ ds = idK)
    (hq : ρ.inv.app K ≫ S.map dq ≫ ds = idK) :
    E.map f ≫ σ.inv.app K ≫ S.map dp = E.map f ≫ ρ.inv.app K ≫ S.map dq := by
  have hn : E.map f ≫ ρ.inv.app K = ρ.inv.app A ≫ S.map (Q.map f) := ρ.inv.naturality f
  have he : E.map f ≫ ρ.inv.app K ≫ S.map dq =
      (ρ.inv.app A ≫ S.map a ≫ σ.hom.app K) ≫ σ.inv.app K ≫ S.map dp := by
    rw [← Category.assoc, hn, Category.assoc, ← S.map_comp, ha, S.map_comp,
      Category.assoc, Category.assoc, Iso.hom_inv_id_app_assoc]
  rw [he]
  refine congrArg (· ≫ σ.inv.app K ≫ S.map dp) ((cancel_mono idK).mp ?_)
  have hh := congrArg (· ≫ ds) he
  simpa only [Category.assoc, hp, hq] using hh

end HodgeAtoms
