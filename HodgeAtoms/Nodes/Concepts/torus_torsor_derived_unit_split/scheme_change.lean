module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_functor
import HodgeAtoms.Nodes.Concepts.torus_torsor_derived_unit_split.section_pair_change

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Represent the induced change of Cartesian section pairs by a square
of schemes, keeping the inverse comparisons at the represented points. -/
theorem exists_chart_change_of_representation {X Y : StackInGroupoids.{u}}
    (g : Y.Hom X) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    {V V' : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    {W W' : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor}
    (s : (sectionPairPresheaf g V hX hY).obj (op W))
    (s' : (sectionPairPresheaf g V' hX hY).obj (op W'))
    (hs' : Function.Bijective (fun f : W ⟶ W' =>
      (sectionPairPresheaf g V' hX hY).map f.op s'))
    {A A' B B' : Scheme.{u}} (π : A ⟶ B) (π' : A' ⟶ B')
    (i : yoneda.obj B ≅ V.V.obj) (i' : yoneda.obj B' ≅ V'.V.obj)
    (j : yoneda.obj A ≅ W.V.obj) (j' : yoneda.obj A' ≅ W'.V.obj)
    (hj : j.hom ≫ s.1.hom = yoneda.map π ≫ i.hom)
    (hj' : j'.hom ≫ s'.1.hom = yoneda.map π' ≫ i'.hom)
    (a : V ⟶ V') :
    ∃ (f : W ⟶ W') (u : A ⟶ A') (v : B ⟶ B'),
      (sectionPairPresheaf g V' hX hY).map f.op s' =
        ((sectionPairFunctor g hX hY).map a).hom.app (op W) s ∧
      u ≫ π' = π ≫ v ∧
      yoneda.map u ≫ j'.hom = j.hom ≫ f.φ.hom ∧
      yoneda.map v ≫ i'.hom = i.hom ≫ a.φ.hom ∧
      ∀ (T : Scheme.{u}) (x : T ⟶ A),
        j'.hom.app (op T) (x ≫ u) = f.φ.hom.app (op T) (j.hom.app (op T) x) ∧
        i.hom.app (op T) (x ≫ π) = s.1.hom.app (op T) (j.hom.app (op T) x) ∧
        HEq ((g.app ⟨op T⟩).toFunctor.map (f.α (op T) (j.hom.app (op T) x)).hom ≫
          (s'.2.inv.as.app ⟨op T⟩).toNatTrans.app ⟨⟨f.φ.hom.app (op T) (j.hom.app (op T) x)⟩⟩)
          ((s.2.inv.as.app ⟨op T⟩).toNatTrans.app ⟨⟨j.hom.app (op T) x⟩⟩ ≫
            (a.α (op T) (s.1.hom.app (op T) (j.hom.app (op T) x))).hom) := by
  obtain ⟨f, ⟨hf, hsq, hp⟩, -⟩ := exists_chart_change_sectionPair g hX hY s s' hs' a
  let u := yoneda.preimage (j.hom ≫ f.φ.hom ≫ j'.inv)
  let v := yoneda.preimage (i.hom ≫ a.φ.hom ≫ i'.inv)
  have hu : yoneda.map u ≫ j'.hom = j.hom ≫ f.φ.hom := by
    simp only [u, Functor.map_preimage, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hv : yoneda.map v ≫ i'.hom = i.hom ≫ a.φ.hom := by
    simp only [v, Functor.map_preimage, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  refine ⟨f, u, v, hf, ?_, hu, hv, ?_⟩
  · apply yoneda.map_injective
    apply (cancel_mono i'.hom).1
    have he : f.φ.hom ≫ s'.1.hom = s.1.hom ≫ a.φ.hom :=
      congrArg (fun b : W.V ⟶ V'.V => b.hom) hsq
    rw [Functor.map_comp, Functor.map_comp, Category.assoc, ← hj', ← Category.assoc,
      hu, Category.assoc, he, ← Category.assoc, hj, Category.assoc, Category.assoc, hv]
  · intro T x
    have h₁ : j'.hom.app (op T) (x ≫ u) = f.φ.hom.app (op T) (j.hom.app (op T) x) :=
      congrArg (fun b : yoneda.obj A ⟶ W'.V.obj => b.app (op T) x) hu
    have h₂ : i.hom.app (op T) (x ≫ π) = s.1.hom.app (op T) (j.hom.app (op T) x) :=
      congrArg (fun b : yoneda.obj A ⟶ V.V.obj => b.app (op T) x) hj.symm
    exact ⟨h₁, h₂, hp ⟨op T⟩ ⟨⟨j.hom.app (op T) x⟩⟩⟩

end HodgeAtoms.Stack
