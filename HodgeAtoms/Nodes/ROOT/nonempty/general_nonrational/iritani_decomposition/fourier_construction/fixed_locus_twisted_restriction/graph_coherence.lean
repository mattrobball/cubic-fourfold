module
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.graph_comparison

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_triangle_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.value_base_change

public section
open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
attribute [local instance] smallEtaleHasDerivedCategory
local notation "St" X:arg => StackInGroupoids.toSchPseudofunctor X

/-- The comparison on one projection of a graph can be computed by pulling
through its diagonal section whenever the two composite cells agree. -/
theorem bigJFixed_graph_coherence {X W Z Q : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hW : IsDeligneMumford W)
    (hZ : IsDeligneMumford Z) (hQ : IsDeligneMumford Q)
    (p : St W ⟶ St X) (pr : St Z ⟶ St X) (s : St X ⟶ St W) (w : St Z ⟶ St W)
    (τ : St Q ⟶ St Z) (i : St Q ⟶ St X) (σ : s ≫ p ≅ 𝟙 (St X))
    (u : w ≫ p ≅ pr) (ep : τ ≫ pr ≅ i) (t : τ ≫ w ≅ i ≫ s)
    (hp : (α_ τ w p).hom ≫ τ ◁ u.hom ≫ ep.hom =
      t.hom ▷ p ≫ (α_ i s p).hom ≫ i ◁ σ.hom ≫ (ρ_ i).hom)
    (K : DerivedCategory (DifferentialStackModules X)) :
    let P := dmStackDerivedPullback p hX hW
    let R := dmStackDerivedPullback τ hZ hQ
    let I := dmStackDerivedPullback i hX hQ
    let D := dmEtaleDerivedTriangleComparison (X := Z) (S := W) (T := Q) w τ (i.vcomp s) t hZ hW hQ ≪≫
      dmDerivedPullbackCompIso s i hW hX hQ
    (dmEtaleDerivedTriangleComparison (X := Z) (S := X) (T := Q) pr τ i ep hZ hX hQ).inv.app K ≫
      R.map ((dmEtaleDerivedTriangleComparison (X := W) (S := X) (T := Z) p w pr u hW hX hZ).inv.app K) =
    (dmEtaleDerivedTriangleComparison (X := X) (S := X) (T := Q) (𝟙 (St X)) i i (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) i) hX hX hQ).inv.app K ≫
      I.map ((dmEtaleDerivedTriangleComparison (X := W) (S := X) (T := X) p s (𝟙 (St X)) σ hW hX hX).inv.app K) ≫
        D.inv.app (P.obj K) := by
  intro P R I D
  let e := ep ≪≫ (ρ_ i).symm
  have he : t.hom ▷ p = ((α_ τ w p) ≪≫ whiskerLeftIso τ u ≪≫ e ≪≫
      ((α_ i s p) ≪≫ whiskerLeftIso i σ).symm).hom := by
    simp only [e, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, Iso.trans_inv,
      Category.assoc]
    rw [← Category.assoc _ ep.hom, ← Category.assoc, hp]
    simp
  have h := dmDerivedPullback_factorisation_coherence hX hW hZ hX hQ
    (𝟙 _) p pr s τ i w σ e u t he K
  have ee : e.symm = (ρ_ i) ≪≫ ep.symm := rfl
  rw [ee, dmEtaleDerivedTwoMorphism_trans_app, Category.assoc,
    dmEtaleDerivedTwoMorphism_symm_hom_app, dmEtaleDerivedTwoMorphism_symm_hom_app,
    dmEtaleDerivedTwoMorphism_symm_hom_app] at h
  have hh := congrArg ((dmEtaleDerivedTwoMorphism hX hQ (ρ_ i)).inv.app K ≫ ·) h.symm
  rw [Iso.inv_hom_id_app_assoc, ← Category.assoc] at hh
  simp only [D, bigJFixed_graph_comparison, Iso.trans_inv, NatTrans.comp_app,
    Category.assoc]
  simpa only [Category.assoc] using hh

end HodgeAtoms
