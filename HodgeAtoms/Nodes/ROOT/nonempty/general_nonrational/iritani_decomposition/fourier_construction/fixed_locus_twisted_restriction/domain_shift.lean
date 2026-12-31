module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.domain_identity
public import Mathlib.CategoryTheory.Triangulated.Functor

public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory
namespace HodgeAtoms.Stack

/-- Invariance of the first cotangent arrow after pullback forces every
completion of the pulled source triangle to have fixed boundary. -/
theorem bigJFixed_domain_shift {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [HasDerivedCategory C] [Abelian D] [HasDerivedCategory D]
    (H : DerivedCategory C ⥤ DerivedCategory D) [H.CommShift ℤ] [H.IsTriangulated]
    {U V S K : DerivedCategory C} {a : U ⟶ V} {b : V ⟶ S⟦(1 : ℤ)⟧}
    {j : S⟦(1 : ℤ)⟧ ⟶ U⟦(1 : ℤ)⟧}
    (full : Triangle.mk a b j ∈ distTriang _) (r : U ⟶ K) (f : S ⟶ K)
    (hj : j ≫ r⟦(1 : ℤ)⟧' = -f⟦(1 : ℤ)⟧')
    (hs : (H.obj (S⟦(1 : ℤ)⟧)).IsGE (-1))
    (hr : ∀ i : ℤ, 0 ≤ i → IsIso ((homologyFunctor D i).map (H.map r)))
    {E G : DerivedCategory D} (P : Retract E (H.obj U)) (L : Retract G (H.obj V))
    (ha : H.map a ≫ L.r ≫ L.i = P.r ≫ P.i ≫ H.map a)
    (d : H.obj U ⟶ H.obj U) (hi : P.i ≫ d = 0) (hd : IsIso (d + P.r ≫ P.i))
    (k : H.obj K ⟶ H.obj K) (he : d ≫ H.map r = H.map r ≫ k) (hk : H.map f ≫ k = 0)
    (δ : H.obj (S⟦(1 : ℤ)⟧) ⟶ (H.obj U)⟦(1 : ℤ)⟧)
    (hδ : Triangle.mk (H.map a) (H.map b) δ ∈ distTriang _)
    (hb : L.r ≫ L.i ≫ H.map b = H.map b) : δ ≫ (P.r ≫ P.i)⟦(1 : ℤ)⟧' = δ := by
  let c := (H.commShiftIso (1 : ℤ)).hom
  have ht : Triangle.mk (H.map a) (H.map b) (H.map j ≫ c.app U) ∈ distTriang _ :=
    H.map_distinguished _ full
  obtain ⟨t, ht'⟩ := Triangle.coyoneda_exact₁ _ ht δ (comp_distTriang_mor_zero₃₁ _ hδ)
  change δ = t ≫ H.map j ≫ c.app U at ht'
  rw [ht', Category.assoc]
  apply congrArg (t ≫ ·)
  refine bigJFixed_domain_identity ht P L ha hb (H.map r) d hi hd ?_ hs hr
  have nat {X Y : DerivedCategory C} (q : X ⟶ Y) :
      H.map (q⟦(1 : ℤ)⟧') ≫ c.app Y = c.app X ≫ (H.map q)⟦(1 : ℤ)⟧' := c.naturality q
  rw [← Functor.map_comp, he, Functor.map_comp, Category.assoc,
    ← Category.assoc (c.app U), ← nat, ← Category.assoc, ← Category.assoc,
    ← H.map_comp, hj, H.map_neg, Preadditive.neg_comp, nat, Preadditive.neg_comp,
    Category.assoc, ← Functor.map_comp, hk, Functor.map_zero, comp_zero, neg_zero]

end HodgeAtoms.Stack
