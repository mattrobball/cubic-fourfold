module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_point_sieve

public section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- In a category equivalent over schemes to the category of stack points, a sieve
covers on the base if and only if it contains the restrictions of the corresponding
point along a covering sieve of schemes. -/
theorem pushforward_cover_iff_restrictPoint {X : StackInGroupoids.{0}}
    {D : Type*} [Category* D] (G : X.toSchPseudofunctor.CoGrothendieck ⥤ D)
    [G.IsEquivalence] (p : D ⥤ Scheme.{0})
    (e : G ⋙ p ≅ Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor)
    {W : D} {x : X.toSchPseudofunctor.CoGrothendieck} (κ : W ≅ G.obj x)
    (R : Sieve W) :
    R.functorPushforward p ∈ Scheme.fppfTopology (p.obj W) ↔
      ∃ S ∈ Scheme.fppfTopology x.base, ∀ ⦃T : Scheme.{0}⦄ (f : T ⟶ x.base), S f →
        R (G.map (restrictPointMap x f) ≫ κ.inv) := by
  let E (z : X.toSchPseudofunctor.CoGrothendieck) : p.obj (G.obj z) ≅ z.base := e.app z
  let ω : p.obj W ≅ x.base := p.mapIso κ ≪≫ E x
  constructor
  · intro h
    refine ⟨_, Scheme.fppfTopology.pullback_stable ω.inv h, ?_⟩
    intro T f hf
    obtain ⟨Z, g, a, hg, ha⟩ := hf
    let y := G.objPreimage Z
    let i : G.obj y ≅ Z := G.objObjPreimageIso Z
    let b : y ⟶ x := G.preimage (i.hom ≫ g ≫ κ.hom)
    have hb : G.map b = i.hom ≫ g ≫ κ.hom := G.map_preimage _
    let c : T ⟶ y.base := a ≫ p.map i.inv ≫ (E y).hom
    have hn : p.map (G.map b) ≫ (E x).hom = (E y).hom ≫ b.base :=
      e.hom.naturality b
    have hc : c ≫ b.base = f := by
      calc
        _ = (a ≫ p.map g) ≫ ω.hom := by
          change (a ≫ p.map i.inv ≫ (E y).hom) ≫ b.base =
            (a ≫ p.map g) ≫ p.map κ.hom ≫ (E x).hom
          rw [Category.assoc, Category.assoc, ← hn, hb, p.map_comp, p.map_comp]
          simp only [Category.assoc, Iso.inv_hom_id_map_assoc]
        _ = f := by rw [← ha, Category.assoc, ω.inv_hom_id, Category.comp_id]
    obtain ⟨u, hu⟩ := exists_restrictPoint_lift (restrictPointMap x f) b.base c hc
    obtain ⟨v, hv⟩ := exists_restrictPoint_section b
    rw [← hu, ← hv, G.map_comp, G.map_comp, hb]
    simpa only [Category.assoc, κ.hom_inv_id, Category.comp_id] using
      R.downward_closed hg (G.map u ≫ G.map v ≫ i.hom)
  · rintro ⟨S, hS, he⟩
    refine Scheme.fppfTopology.superset_covering ?_ (Scheme.fppfTopology.pullback_stable ω.hom hS)
    intro T f hf
    let b := restrictPointMap x (f ≫ ω.hom)
    let j : T ⟶ p.obj (G.obj (restrictPoint x (f ≫ ω.hom))) :=
      e.inv.app (restrictPoint x (f ≫ ω.hom))
    refine ⟨_, G.map b ≫ κ.inv, j, he _ hf, ?_⟩
    have hn : (f ≫ ω.hom) ≫ (E x).inv = j ≫ p.map (G.map b) := e.inv.naturality b
    rw [p.map_comp, ← Category.assoc, ← hn]
    change f = ((f ≫ p.map κ.hom ≫ (E x).hom) ≫ (E x).inv) ≫ p.map κ.inv
    simp
end HodgeAtoms.Stack
