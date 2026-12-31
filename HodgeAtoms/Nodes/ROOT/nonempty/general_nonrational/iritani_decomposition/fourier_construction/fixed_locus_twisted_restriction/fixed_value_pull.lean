module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.value_paste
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

/-- Restricting a marked evaluation to the fixed source and target
commutes with change of the test stack. -/
theorem bigJFixed_fixed_value_pull {T U M : StackInGroupoids.{0}}
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    (hU : IsDeligneMumford U) (hM : IsDeligneMumford M)
    (p : StackInGroupoids.Hom T Y) (w : StackInGroupoids.Hom U T)
    (s : StackInGroupoids.Hom M U) (x : StackInGroupoids.Hom M T)
    (h : Cell(M,T;s.vcomp w,x))
    (η : Cell(M,Y;s.vcomp (w.vcomp p),x.vcomp p))
    (K : D[Y]) {N : D[T]} (r : (dmStackDerivedPullback p hY hT).obj K ⟶ N)
    {A B : D[U]} {C : D[M]} (P : Retract B A)
    (e : (dmStackDerivedPullback s hU hM).obj A ≅ C)
    (v : A ⟶ (dmStackDerivedPullback (w.vcomp p) hY hU).obj K)
    (u : C ⟶ (dmStackDerivedPullback (x.vcomp p) hY hM).obj K) :
    let L := dmStackDerivedPullback s hU hM
    L.map v ≫ (dmEtaleDerivedTriangleComparison (w.vcomp p) s (x.vcomp p) η hU hY hM).hom.app K =
      e.hom ≫ u →
    L.map (P.i ≫ v ≫ (dmDerivedPullbackCompIso p w hY hT hU).hom.app K ≫
        (dmStackDerivedPullback w hT hU).map r) ≫
      (dmEtaleDerivedTriangleComparison w s x h hU hT hM).hom.app N =
      ((P.map L).trans e.retract).i ≫ u ≫ (dmDerivedPullbackCompIso p x hY hT hM).hom.app K ≫
        (dmStackDerivedPullback x hT hM).map r := by
  intro L hv
  have eq := bigJFixed_value_paste hY hT hU hM p w s x _ _ h (Iso.refl _) η (Iso.refl _) K (𝟙 _)
  simp only [CategoryTheory.Functor.map_id,Category.id_comp,Iso.trans_hom,Iso.symm_hom,NatTrans.comp_app,
    dmEtaleDerivedTwoMorphism_refl_app,Category.comp_id] at eq
  have n := (dmEtaleDerivedTriangleComparison w s x h hU hT hM).hom.naturality r
  simp only [Functor.comp_map] at n
  change _ = (L.map P.i ≫ e.hom) ≫ _
  rw [Category.assoc,← Category.assoc e.hom,← hv]
  have a := congrArg (fun z => L.map ((dmDerivedPullbackCompIso p w hY hT hU).hom.app K) ≫ z ≫
    (dmDerivedPullbackCompIso p x hY hT hM).hom.app K) eq
  simp only [L,Category.assoc,Iso.inv_hom_id_app,Category.comp_id,← Functor.map_comp_assoc,
    Iso.hom_inv_id_app,CategoryTheory.Functor.map_id,Category.id_comp] at a
  simp only [L,Functor.map_comp,Category.assoc,n,reassoc_of% a]
end HodgeAtoms.Stack
