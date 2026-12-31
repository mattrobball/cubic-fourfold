module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.expansion_global_contraction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.expansion_descent_glue_hom

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u v

/-- Over the base and on all marked sections, a contraction is determined
by its restrictions to the charts of an fppf cover. -/
@[blueprint "HodgeAtoms.Stack.expansion_contraction_equations"]
theorem expansion_contraction_equations {S : Scheme.{u}} {n : ℕ} {ι : Type v} {U : ι → Scheme.{u}}
    (f : ∀ i, U i ⟶ S) (hf : Sieve.ofArrows U f ∈ Scheme.fppfTopology S)
    {W : Scheme.{u}ᵒᵖ ⥤ Type u} (w : W ⟶ yoneda.obj S)
    (hw : Presieve.IsSheaf Scheme.fppfTopology W)
    (M : MarkedCurveFamily S n) (c : M.space.left.obj ⟶ W)
    (P : ∀ i, PointedPrestableFamily (U i) n)
    (a : ∀ i, M.pullback (f i) ≅ MarkedCurveFamily.ofPointed (P i))
    (r : ∀ i, yoneda.obj (P i).total ⟶ W)
    (ha : ∀ i, pullback.fst M.space.hom.hom (yoneda.map (f i)) ≫ c =
      (a i).hom.1.left.hom ≫ r i)
    (hr : ∀ i, r i ≫ w = yoneda.map (P i).toBase ≫ yoneda.map (f i)) :
    c ≫ w = M.space.hom.hom ∧
    ∀ (l : Fin n) (s : yoneda.obj S ⟶ W),
      (∀ i, yoneda.map ((P i).marking l) ≫ r i = yoneda.map (f i) ≫ s) →
      (M.marking l).hom ≫ c = s := by
  let π : M.space.left.obj ⟶ yoneda.obj S := M.space.hom.hom
  constructor
  · have ht : Presieve.IsSheaf Scheme.fppfTopology (yoneda.obj S) :=
      GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _
    have H := expansion_descent_glue_hom f hf π ht
      (fun i => pullback.fst π (yoneda.map (f i)) ≫ π)
      (by
        intro T i j g k eq x y hx hy hxy
        rw [← Category.assoc, hxy, Category.assoc])
    refine H.unique ?_ (fun _ => rfl)
    intro i
    have hb : (a i).hom.1.left.hom ≫ yoneda.map (P i).toBase =
        pullback.snd π (yoneda.map (f i)) :=
      congrArg InducedCategory.Hom.hom (a i).hom.1.w
    erw [← Category.assoc, ha, Category.assoc, hr, ← Category.assoc, hb, pullback.condition]
  · intro l s hs
    have h (i : ι) : yoneda.map (f i) ≫ (M.marking l).hom ≫ c = yoneda.map (f i) ≫ s := by
      let z := ((M.pullback (f i)).marking l).hom
      have hz : z ≫ pullback.fst π (yoneda.map (f i)) = yoneda.map (f i) ≫ (M.marking l).hom :=
        pullback.lift_fst _ _ _
      have hm : z ≫ (a i).hom.1.left.hom = yoneda.map ((P i).marking l) :=
        congrArg InducedCategory.Hom.hom ((a i).hom.2 l)
      erw [← Category.assoc, ← hz, Category.assoc, ha, ← Category.assoc, hm, hs]
    have separate (x y : yoneda.obj S ⟶ W)
        (eq : ∀ i, yoneda.map (f i) ≫ x = yoneda.map (f i) ≫ y) : x = y := by
      apply yonedaEquiv.injective
      apply (hw _ hf).isSeparatedFor.ext
      intro V k hk
      obtain ⟨i, g, rfl⟩ := Sieve.ofArrows.exists hk
      exact (yonedaEquiv_naturality x (g ≫ f i)).trans
        ((congrArg yonedaEquiv ((yoneda.map_comp_assoc g (f i) x).trans
          ((congrArg (fun t => yoneda.map g ≫ t) (eq i)).trans
            (yoneda.map_comp_assoc g (f i) y).symm))).trans
          (yonedaEquiv_naturality y (g ≫ f i)).symm)
    exact separate _ s h

end HodgeAtoms.Stack
