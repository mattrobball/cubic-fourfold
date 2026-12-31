module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Oka.Topology.Sheaves.Cohomology.BaseChange
public import Oka.Topology.Sheaves.Cohomology.ClosedEmbedding

public section

open CategoryTheory TopologicalSpace Opposite

namespace HodgeAtoms

/-- The additive equivalence built from pushforward along a closed embedding followed by an
isomorphism of abelian sheaves intertwines a morphism on the source sheaf with a morphism on
the target sheaf whenever the isomorphism intertwines their pushforward morphism. -/
@[blueprint "closed_embedding_scalar"]
theorem closedEmbeddingAddEquiv_intertwine
    {X Y : TopCat} {u : Y ⟶ X}
    (hf : Topology.IsClosedEmbedding ⇑(ConcreteCategory.hom u))
    {P : Y.AbSheaf} {F : X.AbSheaf}
    (j : (TopCat.Sheaf.pushforwardAb u).obj P ≅ F)
    {a : P ⟶ P} {b : F ⟶ F}
    (hj : (TopCat.Sheaf.pushforwardAb u).map a ≫ j.hom = j.hom ≫ b) (q : ℕ)
    (x : TopCat.Sheaf.H P q) :
    ((TopCat.Sheaf.H.pushforwardClosedEmbeddingAddEquiv hf P q).trans
        (TopCat.Sheaf.H.addEquivOfIso j q))
      (TopCat.Sheaf.H.map a q x) =
      ((Sheaf.functorH (Opens.grothendieckTopology X) q).map b).hom
        (((TopCat.Sheaf.H.pushforwardClosedEmbeddingAddEquiv hf P q).trans
          (TopCat.Sheaf.H.addEquivOfIso j q)) x) := by
  have h1 : ∀ y : TopCat.Sheaf.H ((TopCat.Sheaf.pushforwardAb u).obj P) q,
      (TopCat.Sheaf.H.addEquivOfIso j q) y = TopCat.Sheaf.H.map j.hom q y := fun _ => rfl
  have h2 : ∀ y : TopCat.Sheaf.H F q,
      ((Sheaf.functorH (Opens.grothendieckTopology X) q).map b).hom y =
        TopCat.Sheaf.H.map b q y := fun _ => rfl
  simp only [AddEquiv.trans_apply, h1, h2]
  rw [TopCat.Sheaf.H.pushforwardClosedEmbeddingAddEquiv_map hf a x,
    ← TopCat.Sheaf.H.map_comp_apply, hj, TopCat.Sheaf.H.map_comp_apply]

end HodgeAtoms
