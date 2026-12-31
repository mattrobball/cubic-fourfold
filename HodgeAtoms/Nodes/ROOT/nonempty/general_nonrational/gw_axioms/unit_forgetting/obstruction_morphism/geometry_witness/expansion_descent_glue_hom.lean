module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Sites.SheafOfTypes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.expansion_glue_hom_of_tests
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.expansion_glue_test

public section

open CategoryTheory Limits AlgebraicGeometry Opposite

namespace HodgeAtoms.Stack

universe u

/-- Compatible maps to an fppf sheaf on the restrictions of a presheaf
over a covering family glue uniquely. -/
@[blueprint "HodgeAtoms.Stack.expansion_descent_glue_hom"]
theorem expansion_descent_glue_hom {S : Scheme.{u}} {ι : Type*} {U : ι → Scheme.{u}}
    (f : ∀ i, U i ⟶ S) (hf : Sieve.ofArrows U f ∈ Scheme.fppfTopology S)
    {X W : Scheme.{u}ᵒᵖ ⥤ Type u} (p : X ⟶ yoneda.obj S)
    (hw : Presieve.IsSheaf Scheme.fppfTopology W)
    (r : ∀ i, pullback p (yoneda.map (f i)) ⟶ W)
    (h : ∀ (T : Scheme.{u}) (i j : ι) (a : T ⟶ U i) (b : T ⟶ U j),
      a ≫ f i = b ≫ f j →
      ∀ (x : yoneda.obj T ⟶ pullback p (yoneda.map (f i)))
        (y : yoneda.obj T ⟶ pullback p (yoneda.map (f j))),
      x ≫ pullback.snd _ _ = yoneda.map a →
      y ≫ pullback.snd _ _ = yoneda.map b →
      x ≫ pullback.fst _ _ = y ≫ pullback.fst _ _ →
      x ≫ r i = y ≫ r j) :
    ∃! c : X ⟶ W, ∀ i, pullback.fst p (yoneda.map (f i)) ≫ c = r i := by
  apply expansion_glue_hom_of_tests f p r
  intro T x
  let t := yoneda.preimage (x ≫ p)
  have ht : yoneda.map t = x ≫ p := yoneda.map_preimage _
  let L (V : Scheme.{u}) (g : V ⟶ T) (i : ι) (k : V ⟶ U i) (e : g ≫ t = k ≫ f i) :=
    pullback.lift (yoneda.map g ≫ x) (yoneda.map k)
      (show (yoneda.map g ≫ x) ≫ p = yoneda.map k ≫ yoneda.map (f i) by
        rw [Category.assoc, ← ht, ← yoneda.map_comp, e, yoneda.map_comp])
  have H := expansion_glue_test hf hw t
    (fun V g i k e => yonedaEquiv (L V g i k e ≫ r i))
  have compat : ∀ V g i k e V' g' j k' e' (a : V' ⟶ V), a ≫ g = g' →
      W.map a.op (yonedaEquiv (L V g i k e ≫ r i)) =
        yonedaEquiv (L V' g' j k' e' ≫ r j) := by
    intro V g i k e V' g' j k' e' a ha
    rw [yonedaEquiv_naturality, ← Category.assoc]
    apply congrArg yonedaEquiv
    refine h V' i j (a ≫ k) k' ?_ _ _ ?_ ?_ ?_
    · rw [Category.assoc, ← e, ← Category.assoc, ha, e']
    · simp only [L, Category.assoc, pullback.lift_snd, yoneda.map_comp]
    · exact pullback.lift_snd _ _ _
    · simp only [L, Category.assoc, pullback.lift_fst, ← yoneda.map_comp_assoc, ha]
  obtain ⟨y, hy, hu⟩ := H compat
  refine ⟨yonedaEquiv.symm y, ?_, ?_⟩
  · intro V g i z hz
    let k := yoneda.preimage (z ≫ pullback.snd _ _)
    have hk : yoneda.map k = z ≫ pullback.snd _ _ := yoneda.map_preimage _
    have e : g ≫ t = k ≫ f i := by
      apply yoneda.map_injective
      rw [yoneda.map_comp, ht, ← Category.assoc, ← hz, yoneda.map_comp, hk,
        Category.assoc, Category.assoc, pullback.condition]
    have eq : L V g i k e = z := by
      apply pullback.hom_ext
      · exact (pullback.lift_fst _ _ _).trans hz.symm
      · exact (pullback.lift_snd _ _ _).trans hk
    rw [yonedaEquiv_symm_naturality_left, hy V g i k e, eq, Equiv.symm_apply_apply]
  · intro z hz
    apply yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    apply hu
    intro V g i k e
    rw [yonedaEquiv_naturality, hz V g i (L V g i k e) (pullback.lift_fst _ _ _)]

end HodgeAtoms.Stack
