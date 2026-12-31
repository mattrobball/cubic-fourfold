module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_for_composite
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_descent_low_degree
import HodgeAtoms.Nodes.Concepts.relative_dm_cotangent_change_base_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bfExtensionCriterionAffineLocalHomology.descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.low_triangle

public section
namespace HodgeAtoms
open CategoryTheory Limits Pretriangulated DerivedCategory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory
local notation "St" X:arg => StackInGroupoids.toSchPseudofunctor X

set_option backward.isDefEq.respectTransparency false in
/-- The second projection of a product covers the last term of transitivity
by Cartesian base change. Thus only the first projection needs a comparison. -/
theorem bigJFixed_low_tower
    {W Y C D B : StackInGroupoids.{0}}
    (hW : IsDeligneMumford W) (hY : IsDeligneMumford Y)
    (hC : IsAlgebraicStack C) (hD : IsAlgebraicStack D) (hB : IsAlgebraicStack B)
    (g : St W ⟶ St C) (h : St C ⟶ St D)
    (y : St W ⟶ St Y) (q : St Y ⟶ St B) (v : St D ⟶ St B)
    (e : y ≫ q ≅ (g ≫ h) ≫ v)
    (A : RelativeDmCotangentPresentation q) (P : RelativeDmCotangentPresentation g)
    (L : RelativeDmCotangentPresentation (g.vcomp h))
    (t : StackCotangentTransitivityForComposite g h hW hC hD P L)
    (hc : IsTwoCartesianWithCell q (h ≫ v) (𝟙 (St W) ≫ y) g
      ((Bicategory.associator (𝟙 (St W)) y q) ≪≫
        Bicategory.whiskerLeftIso (𝟙 (St W)) e ≪≫
        (Bicategory.associator (𝟙 (St W)) (g ≫ h) v).symm ≪≫
        Bicategory.whiskerRightIso (Bicategory.leftUnitor (g ≫ h)) v ≪≫
        Bicategory.associator g h v))
    {U : DerivedCategory (SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing W.toSchPseudofunctor)))}
    (a : U ⟶ L.cotangentObject hW hD) (i : U ⟶ t.pullback)
    (ha : i ≫ t.first = a)
    (hi : IsIso ((homologyFunctor _ 0).map i))
    (ei : Epi ((homologyFunctor _ (-1)).map i)) :
    let b := (RelativeDmCotangentDescent hY hW hB hD q (g ≫ h) y v e A L).val
    IsIso ((homologyFunctor _ 0).map (biprod.desc a b)) ∧
      Epi ((homologyFunctor _ (-1)).map (biprod.desc a b)) := by
  intro b
  let m := relativeDmCotangentChangeBaseMap h _ t.chartComparison hW hC hD
  have ht : Triangle.mk t.first m t.transitivity ∈ distTriang _ := by
    apply (rotate_distinguished_triangle _).mpr
    apply (rotate_distinguished_triangle _).mpr
    have ht := t.distinguished
    rw [t.middle_eq, t.boundary_eq] at ht
    exact ht
  obtain ⟨h₀, h₁⟩ := relativeDmCotangentDescent_lowDegree hY hW hB hC _ _ _ hc A P
  have hb : IsIso ((homologyFunctor _ 0).map (b ≫ m)) ∧
      Epi ((homologyFunctor _ (-1)).map (b ≫ m)) := by
    have hcomp := relativeDmCotangentDescent_comp_rightId hY hW hB hD hC
      (f := q) (f' := g ≫ h) (f'' := g) (g := y) (h := v) (h' := h)
      (A := A) (B := L) (C := P) (e := e) (e' := Bicategory.leftUnitor (g ≫ h))
    have eq := congrArg (b ≫ ·) (relativeDmCotangentChangeBaseMap_eq_descent h _
      t.chartComparison hW hC hD)
    have paste := eq.trans hcomp
    change b ≫ m = _ at paste
    rw [paste]
    simp only [Functor.map_comp]
    constructor <;> infer_instance
  rw [← ha]
  exact bigJFixed_low_triangle _ ht i b hi hb.1 ei hb.2

end HodgeAtoms
