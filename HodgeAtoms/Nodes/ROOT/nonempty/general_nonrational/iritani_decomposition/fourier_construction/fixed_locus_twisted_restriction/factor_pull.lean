module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.family_test
import HodgeAtoms.Nodes.def.stack_layer.cogrothendieck_map_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.marked_map_total

public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open AlgebraicTopology.Singular
open Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

/-- Factorization of all the stable-map families through a fixed target
persists under restriction and identification of the classifying map. -/
theorem bigJFixed_factor_pull {Y : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : IntegralSingularHomology 2 (ComplexPoint Y.over)}
    {F : Scheme.{0}} (i : F ⟶ Y.scheme)
    {U W : StackInGroupoids.{0}} (w : StackInGroupoids.Hom U W)
    (τ : StackInGroupoids.Hom W (stableMapDMRealization Y n β).X)
    (r : StackInGroupoids.Hom U (stableMapDMRealization Y n β).X)
    (c : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := U.toSchPseudofunctor) (G := (stableMapDMRealization Y n β).X.toSchPseudofunctor))
      r (w.vcomp τ))
    (hf : ∀ z, let f := ((stableMapFamily Y n β).obj ((CoGrothendieck.map τ).obj z)).fiber.of.obj
               ∃ x : f.curve.total ⟶ F, x ≫ i = f.map ≫ pullback.fst _ _) :
    ∀ z, let f := ((stableMapFamily Y n β).obj ((CoGrothendieck.map r).obj z)).fiber.of.obj
         ∃ x : f.curve.total ⟶ F, x ≫ i = f.map ≫ pullback.fst _ _ := by
  intro z f
  obtain ⟨x,hx⟩ := hf ((CoGrothendieck.map w).obj z)
  let h := (stableMapFamily Y n β).map ((coGrothendieckMapIso c).hom.app z)
  refine ⟨markedMapCurveMap h ≫ x, ?_⟩
  erw [Category.assoc, hx]
  exact (markedMapCurveMap_cartesian h).2.2
end HodgeAtoms.Stack
