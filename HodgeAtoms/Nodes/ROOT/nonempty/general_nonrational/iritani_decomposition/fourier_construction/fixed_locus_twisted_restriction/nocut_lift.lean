module
public import HodgeAtoms.Nodes.«def».stack_layer.product_over_scheme.maps
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo

public section
open CategoryTheory Limits Bicategory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
local notation "fib[" f "," T "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f T)
set_option quotPrecheck false
local notation "ev[" f "," T "," x "]" => ((f).hom.as.app T).toNatTrans.app x

/-- Lift the comparison on marked curves to the chosen prestable base, retaining the
factorization of each fibre morphism via its change of numbering. -/
theorem bigJFixed_nocut_lift {W M B D P Q : SchPseudofunctor.{0}} {S : Scheme.{0}}
    (b : B ⟶ P) (s : B ⟶ (schemeStack S).toSchPseudofunctor)
    (h : ∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ, (fib[b,T].prod' fib[s,T]).IsEquivalence)
    (τ : W ⟶ M) (g : M ⟶ B) (p : W ⟶ D) (a : D ⟶ B) (d : D ⟶ Q) (R : Q ⟶ P)
    (ab : a ≫ b ≅ d ≫ R) (e : τ ≫ (g ≫ b) ≅ (p ≫ d) ≫ R)
    (hs : Nonempty ((τ ≫ g) ≫ s ≅ (p ≫ a) ≫ s)) :
    ∃ c : τ ≫ g ≅ p ≫ a, ∀ (T : LocallyDiscrete Scheme.{0}ᵒᵖ) (x : W.obj T),
      fib[b,T].map ev[c,T,x] ≫ ev[ab,T,fib[p,T].obj x] = ev[e,T,x] := by
  let v := α_ τ g b ≪≫ e ≪≫ α_ p d R ≪≫ whiskerLeftIso p ab.symm ≪≫ (α_ p a b).symm
  obtain ⟨c,hc⟩ := exists_iso_of_product_over_scheme b s h (τ ≫ g) (p ≫ a) v hs
  refine ⟨c, fun T x => ?_⟩
  rw [hc]
  let y := fib[p,T].obj x
  have hcancel : (ab.inv.as.app T).toNatTrans.app y ≫ ev[ab,T,y] = 𝟙 _ :=
    congrArg (fun k => (k.as.app T).toNatTrans.app y) ab.inv_hom_id
  change (𝟙 _ ≫ ev[e,T,x] ≫ 𝟙 _ ≫ (ab.inv.as.app T).toNatTrans.app y ≫ 𝟙 _) ≫ ev[ab,T,y] = _
  simp only [Category.id_comp, Category.assoc]
  erw [Category.comp_id, hcancel, Category.comp_id]

end HodgeAtoms.Stack
