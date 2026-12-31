module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_family_category
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The unique comparison of expansions over a fixed contraction is still
unique after replacing the marked scheme families by their functors of points. -/
theorem forgettingMarkedUnique {S Z : Scheme.{u}} {n : ℕ}
    (F P : PointedPrestableFamily S n) (q : Z ⟶ S)
    (r : F.total ⟶ Z) (hr : r ≫ q = F.toBase)
    (c : P.total ⟶ Z) (hc : c ≫ q = P.toBase)
    (h : ∃! e : F.total ≅ P.total,
      e.hom ≫ c = r ∧ ∀ i, F.marking i ≫ e.hom = P.marking i) :
    ∃! a : MarkedCurveFamily.ofPointed F ≅ MarkedCurveFamily.ofPointed P,
      a.hom.1.left.hom ≫ yoneda.map c = yoneda.map r := by
  obtain ⟨e, ⟨he, hem⟩, hu⟩ := h
  have hb : e.hom ≫ P.toBase = F.toBase := by
    rw [← hc, ← Category.assoc, he, hr]
  let f : MarkedCurveFamily.ofPointed F ⟶ MarkedCurveFamily.ofPointed P :=
    MarkedCurveFamily.homMk (yoneda.map e.hom)
      (by change yoneda.map e.hom ≫ yoneda.map P.toBase = yoneda.map F.toBase
          rw [← yoneda.map_comp, hb])
      (fun i => by
        change yoneda.map (F.marking i) ≫ yoneda.map e.hom = yoneda.map (P.marking i)
        rw [← yoneda.map_comp, hem])
  let g : MarkedCurveFamily.ofPointed P ⟶ MarkedCurveFamily.ofPointed F :=
    MarkedCurveFamily.homMk (yoneda.map e.inv)
      (by change yoneda.map e.inv ≫ yoneda.map F.toBase = yoneda.map P.toBase
          rw [← yoneda.map_comp, ← hb, Iso.inv_hom_id_assoc])
      (fun i => by
        change yoneda.map (P.marking i) ≫ yoneda.map e.inv = yoneda.map (F.marking i)
        rw [← yoneda.map_comp, ← hem i, Category.assoc, Iso.hom_inv_id, Category.comp_id])
  have fg : f ≫ g = 𝟙 _ := by
    apply MarkedCurveFamily.hom_ext
    change yoneda.map e.hom ≫ yoneda.map e.inv = 𝟙 _
    rw [← yoneda.map_comp, Iso.hom_inv_id, yoneda.map_id]
  have gf : g ≫ f = 𝟙 _ := by
    apply MarkedCurveFamily.hom_ext
    change yoneda.map e.inv ≫ yoneda.map e.hom = 𝟙 _
    rw [← yoneda.map_comp, Iso.inv_hom_id, yoneda.map_id]
  refine ⟨⟨f, g, fg, gf⟩, ?_, ?_⟩
  · change yoneda.map e.hom ≫ yoneda.map c = yoneda.map r
    rw [← yoneda.map_comp, he]
  · intro a ha
    let z : yoneda.obj F.total ≅ yoneda.obj P.total :=
      { hom := a.hom.1.left.hom
        inv := a.inv.1.left.hom
        hom_inv_id := by
          have h := congrArg (fun f : MarkedCurveFamily.ofPointed F ⟶
              MarkedCurveFamily.ofPointed F => f.1.left.hom) a.hom_inv_id
          exact h
        inv_hom_id := by
          have h := congrArg (fun f : MarkedCurveFamily.ofPointed P ⟶
              MarkedCurveFamily.ofPointed P => f.1.left.hom) a.inv_hom_id
          exact h }
    let d := yoneda.preimageIso z
    have hz : yoneda.map d.hom = a.hom.1.left.hom := yoneda.map_preimage z.hom
    have hd : d = e := by
      apply hu
      constructor
      · apply yoneda.map_injective
        rw [yoneda.map_comp, hz]
        exact ha
      · intro i
        apply yoneda.map_injective
        rw [yoneda.map_comp, hz]
        have h := congrArg InducedCategory.Hom.hom (a.hom.2 i)
        exact h
    apply Iso.ext
    apply MarkedCurveFamily.hom_ext
    change a.hom.1.left.hom = yoneda.map e.hom
    rw [← hd, hz]

end HodgeAtoms.Stack
