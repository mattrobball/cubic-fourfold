module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.triangle_right
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.triangle_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_triangle_comparison.api
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

variable {S : Scheme.{0}}
local notation "Y" => (schemeStack S)

/-- Pasting an evaluation with a further pullback agrees with the
evaluation pulled directly to the test stack. -/
theorem bigJFixed_value_paste {T U M : StackInGroupoids.{0}}
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    (hU : IsDeligneMumford U) (hM : IsDeligneMumford M)
    (p : StackInGroupoids.Hom T Y) (w : StackInGroupoids.Hom U T)
    (s : StackInGroupoids.Hom M U) (x : StackInGroupoids.Hom M T)
    (F : StackInGroupoids.Hom U Y) (G : StackInGroupoids.Hom M Y)
    (h : Cell(M,T;s.vcomp w,x)) (α : Cell(U,Y;w.vcomp p,F))
    (η : Cell(M,Y;s.vcomp F,G)) (γ : Cell(M,Y;x.vcomp p,G))
    (K : D[Y]) {N : D[T]} (v : N ⟶ (dmStackDerivedPullback p hY hT).obj K) :
    let L := dmStackDerivedPullback s hU hM
    L.map ((dmStackDerivedPullback w hT hU).map v ≫
      ((dmDerivedPullbackCompIso p w hY hT hU).symm ≪≫ dmEtaleDerivedTwoMorphism hY hU α).hom.app K) ≫
      (dmEtaleDerivedTriangleComparison F s G η hU hY hM).hom.app K =
      (dmEtaleDerivedTriangleComparison w s x h hU hT hM).hom.app N ≫
        (dmStackDerivedPullback x hT hM).map v ≫
          ((dmDerivedPullbackCompIso p x hY hT hM).symm ≪≫ dmEtaleDerivedTwoMorphism hY hM γ).hom.app K := by
  intro L
  have eq := bigJFixed_triangle_change hY hM hT p (s.vcomp w) x G h
    (Bicategory.associator (B := SchPseudofunctor.{0}) s w p ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s α ≪≫ η) γ K
  rw [bigJFixed_triangle_expand hY hT hU hM] at eq
  have aux := congrArg (fun z => (dmDerivedPullbackCompIso w s hT hU hM).inv.app
      ((dmStackDerivedPullback p hY hT).obj K) ≫ z) eq
  simp only [Iso.inv_hom_id_app_assoc] at aux
  have n := (dmEtaleDerivedTriangleComparison w s x h hU hT hM).hom.naturality v
  rw [dmEtaleDerivedTriangleComparison_eq p w,dmEtaleDerivedTriangleComparison_eq p x] at aux
  rw [dmEtaleDerivedTriangleComparison_eq] at n
  rw [dmEtaleDerivedTriangleComparison_eq w s]
  simp only [dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose_spec.2.2.2.2.2.2.2,
    Iso.trans_hom,Iso.symm_hom,NatTrans.comp_app,Functor.comp_map,Category.assoc] at aux n ⊢
  rw [Functor.map_comp,Category.assoc,aux]
  simpa only [L, Iso.trans_hom,Iso.symm_hom,NatTrans.comp_app,Category.assoc] using congrArg (fun z => z ≫
    ((dmDerivedPullbackCompIso p x hY hT hM).symm ≪≫ dmEtaleDerivedTwoMorphism hY hM γ).hom.app K) n

end HodgeAtoms.Stack
