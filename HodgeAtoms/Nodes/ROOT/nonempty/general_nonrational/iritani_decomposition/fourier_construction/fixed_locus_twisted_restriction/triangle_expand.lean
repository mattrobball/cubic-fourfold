module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.translation_arrows
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_triangle_comparison.api

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- Pulling a triangle comparison to a further test stack amounts to pasting
the two triangles, with the composition isomorphism on the test side. -/
theorem bigJFixed_triangle_expand {X Y Z U : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (hZ : IsDeligneMumford Z) (hU : IsDeligneMumford U)
    (f : StackInGroupoids.Hom Y X) (g : StackInGroupoids.Hom Z Y)
    (s : StackInGroupoids.Hom U Z) (k : StackInGroupoids.Hom Z X) (m : StackInGroupoids.Hom U X)
    (a : Cell(Z,X;g.vcomp f,k)) (b : Cell(U,X;s.vcomp k,m)) (K : D[X]) :
    (dmEtaleDerivedTriangleComparison f (s.vcomp g) m
      (Bicategory.associator (B := SchPseudofunctor.{0}) s g f ≪≫
       Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s a ≪≫ b) hY hX hU).hom.app K =
    (dmDerivedPullbackCompIso g s hY hZ hU).hom.app ((dmStackDerivedPullback f hX hY).obj K) ≫
      (dmStackDerivedPullback s hZ hU).map ((dmEtaleDerivedTriangleComparison f g k a hY hX hZ).hom.app K) ≫
      (dmEtaleDerivedTriangleComparison k s m b hZ hX hU).hom.app K := by
  rw [dmEtaleDerivedTriangleComparison_eq, dmEtaleDerivedTriangleComparison_eq,
    dmEtaleDerivedTriangleComparison_eq]
  simp only [dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose_spec.2.2.2.2.2.2.2]
  have hd : (dmEtaleDerivedTwoMorphism hX hU (Bicategory.associator (B := SchPseudofunctor.{0}) s g f)).hom.app K ≫
      (dmDerivedPullbackCompIso (g.vcomp f) s hX hZ hU).hom.app K ≫
      (dmStackDerivedPullback s hZ hU).map ((dmDerivedPullbackCompIso f g hX hY hZ).hom.app K) =
      (dmDerivedPullbackCompIso f (s.vcomp g) hX hY hU).hom.app K ≫
      (dmDerivedPullbackCompIso g s hY hZ hU).hom.app ((dmStackDerivedPullback f hX hY).obj K) :=
    dmDerivedPullbackCompIso_assoc_app hX hY hZ hU f g s K
  have he := dmDerivedPullbackCompIso_whiskerLeft_app hX hZ hU s a K
  apply (cancel_epi ((dmDerivedPullbackCompIso f (s.vcomp g) hX hY hU).hom.app K)).mp
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, dmEtaleDerivedTwoMorphism_trans_app,
    Functor.map_comp, Category.assoc, Iso.hom_inv_id_app_assoc]
  rw [← Category.assoc _ ((dmDerivedPullbackCompIso g s hY hZ hU).hom.app _), ← hd]
  simp only [Category.assoc]
  rw [← Category.assoc ((dmStackDerivedPullback s hZ hU).map _), ← Functor.map_comp,
    Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, Category.id_comp,
    ← Category.assoc ((dmDerivedPullbackCompIso (g.vcomp f) s hX hZ hU).hom.app _), ← he,
    Category.assoc, Iso.hom_inv_id_app_assoc]
end HodgeAtoms.Stack
