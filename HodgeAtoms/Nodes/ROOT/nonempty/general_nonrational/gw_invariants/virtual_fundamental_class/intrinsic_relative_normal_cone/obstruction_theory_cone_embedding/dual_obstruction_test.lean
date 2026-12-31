module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_closed_immersion_criterion.hom_of_bounds

public section

open CategoryTheory Limits Opposite

namespace HodgeAtoms

/-- Test the bottom cohomology of a dual against the top cohomology of a
bounded-above object. The correspondence respects change of test object. -/
theorem dualHom_obstruction_test {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    (dual : (DerivedCategory C)ᵒᵖ ⥤ DerivedCategory C)
    (e : ∀ X Y : DerivedCategory C, (Y ⟶ dual.obj (op X)) ≃ (X ⟶ dual.obj (op Y)))
    (he : ∀ {X X' Y : DerivedCategory C} (g : X ⟶ X') (φ : Y ⟶ dual.obj (op X')),
      e X Y (φ ≫ dual.map g.op) = g ≫ e X' Y φ)
    (hbound : ∀ (n : ℤ) (Y : DerivedCategory C), Y.IsLE n → (dual.obj (op Y)).IsGE (-n))
    (K : DerivedCategory C) (n : ℤ) (hK : K.IsLE (-n)) :
    let H := DerivedCategory.homologyFunctor C n
    let G := DerivedCategory.homologyFunctor C (-n)
    ∃ E : ∀ Y : DerivedCategory C, Y.IsLE n →
        (G.obj K ⟶ G.obj (dual.obj (op Y))) ≃ (H.obj Y ⟶ H.obj (dual.obj (op K))),
      (∀ Y hY, E Y hY 0 = 0) ∧
      ∀ Y Y' hY hY' (g : Y ⟶ Y') (x : G.obj K ⟶ G.obj (dual.obj (op Y'))),
        E Y hY (x ≫ G.map (dual.map g.op)) = H.map g ≫ E Y' hY' x := by
  intro H G
  have hdK : (dual.obj (op K)).IsGE n := by simpa only [neg_neg] using hbound _ K hK
  let left (Y : DerivedCategory C) (hY : Y.IsLE n) :
      (K ⟶ dual.obj (op Y)) ≃ (G.obj K ⟶ G.obj (dual.obj (op Y))) := by
    have hdY := hbound n Y hY
    exact Equiv.ofBijective _ (hom_of_bounds_bijective (-n) (X := K) (Y := dual.obj (op Y)))
  let right (Y : DerivedCategory C) (hY : Y.IsLE n) :
      (Y ⟶ dual.obj (op K)) ≃ (H.obj Y ⟶ H.obj (dual.obj (op K))) :=
    Equiv.ofBijective _ (hom_of_bounds_bijective n (X := Y) (Y := dual.obj (op K)))
  let E (Y : DerivedCategory C) (hY : Y.IsLE n) :=
    (left Y hY).symm.trans ((e Y K).trans (right Y hY))
  have eval (Y : DerivedCategory C) (hY : Y.IsLE n) (φ : K ⟶ dual.obj (op Y)) :
      E Y hY (G.map φ) = H.map (e Y K φ) := by
    change right Y hY (e Y K ((left Y hY).symm (left Y hY φ))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  refine ⟨E, ?_, ?_⟩
  · intro Y hY
    have hz : e Y K 0 = 0 := by
      simpa only [zero_comp] using he (0 : Y ⟶ Y) (0 : K ⟶ dual.obj (op Y))
    simpa only [Functor.map_zero, hz] using eval Y hY 0
  · intro Y Y' hY hY' g x
    obtain ⟨φ, hφ⟩ := (left Y' hY').surjective x
    change G.map φ = x at hφ
    rw [← hφ, ← Functor.map_comp, eval Y hY, he, Functor.map_comp, eval Y' hY']

end HodgeAtoms
