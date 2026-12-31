module

public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.schemeActionLabelsMap
public import HodgeAtoms.Nodes.Concepts.fppf_torsor_section_translator

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open scoped MonObj

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The two arrows out of a common torsor can be compared at a single
section. The first label is the unit, the second is the translating element. -/
theorem contact_cocone_gauge {S : Scheme.{u}} (G : Grp (Over S))
    {P Q : Mod (Over S) G.X} {V U : Over S}
    (π : P.X ⟶ V) [IsFppfGTorsor (G := G.X) π]
    (a b : P ⟶ Q) (u v : V ⟶ U) (r : U ⟶ Q.X) (s t : V ⟶ P.X)
    (hs : s ≫ π = 𝟙 V) (ht : t ≫ π = 𝟙 V)
    (ha : s ≫ a.hom = u ≫ r) (hb : t ≫ b.hom = v ≫ r) :
    let J := (yonedaGrp.obj G).singleObjSection.toFunctor
    let l : SchemeActionLabels G P := ⟨J.obj (op V), ⟨⟨s⟩⟩⟩
    let k : SchemeActionLabels G Q := ⟨J.obj (op U), ⟨⟨r⟩⟩⟩
    ∃ (g : V ⟶ G.X) (p : k ⟶ (schemeActionLabelsMap G a).obj l)
        (q : k ⟶ (schemeActionLabelsMap G b).obj l),
      g • t = s ∧ p.base = J.map u.op ∧ q.base = ⟨v.op, g⟩ := by
  intro J l k
  obtain ⟨g, hg, _⟩ := fppfTorsorSectionTranslator (G := G.X) π t s (ht.trans hs.symm)
  have := b.isModHom
  have h : g • (v ≫ r) = s ≫ b.hom := by
    rw [← hb, ← IsModHom.map_smul b.hom g t, hg]
  refine ⟨g, ⟨J.map u.op, Discrete.eqToHom ?_⟩,
    ⟨⟨v.op, g⟩, Discrete.eqToHom ?_⟩, hg, rfl, rfl⟩
  · change (1 : V ⟶ G.X) • (u ≫ r) = s ≫ a.hom
    rw [one_smul, ha]
  · exact h

end HodgeAtoms.Stack
