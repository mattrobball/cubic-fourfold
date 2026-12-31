module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.value_paste
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.triangle_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_triangle_comparison.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.pull_value_iso
public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

variable {S : Scheme.{0}}
local notation "Y" => (schemeStack S)

attribute [local instance] _root_.Child1

/-- The coordinate equations for a pulled power evaluation imply the
dual comparison used by the diagonal triangle. -/
theorem bigJFixed_power_value_pull {T U M : StackInGroupoids.{0}}
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    (hU : IsDeligneMumford U) (hM : IsDeligneMumford M)
    {n : ℕ} (p : Fin n → StackInGroupoids.Hom T Y) (w : StackInGroupoids.Hom U T)
    (s : StackInGroupoids.Hom M U) (x : StackInGroupoids.Hom M T)
    (h : Cell(M,T;s.vcomp w,x))
    (η : ∀ j, Cell(M,Y;s.vcomp (w.vcomp (p j)),x.vcomp (p j)))
    (K : D[Y]) {N : D[T]}
    (pT : ∀ j, N ⟶ (dmStackDerivedPullback (p j) hY hT).obj K)
    {A : D[U]} {C : D[M]} (e : (dmStackDerivedPullback s hU hM).obj A ≅ C)
    (he : IsIso (dualPullback hU hM s A))
    (v : A ⟶ (dmStackDerivedPullback w hT hU).obj N)
    (f : ∀ j, A ⟶ (dmStackDerivedPullback (w.vcomp (p j)) hY hU).obj K)
    (hv : ∀ j, v ≫ (dmStackDerivedPullback w hT hU).map (pT j) =
      f j ≫ (dmDerivedPullbackCompIso (p j) w hY hT hU).hom.app K)
    (τ : (dmStackDerivedPullback x hT hM).obj N ≅ ⨁ fun j =>
      (dmStackDerivedPullback x hT hM).obj ((dmStackDerivedPullback (p j) hY hT).obj K))
    (ht : ∀ j, τ.hom ≫ biproduct.π _ j = (dmStackDerivedPullback x hT hM).map (pT j))
    (u : C ⟶ (dmStackDerivedPullback x hT hM).obj N) :
    let L := dmStackDerivedPullback s hU hM
    (∀ j, L.map (f j) ≫ (dmEtaleDerivedTriangleComparison (w.vcomp (p j)) s (x.vcomp (p j)) (η j)
        hU hY hM).hom.app K ≫ (dmDerivedPullbackCompIso (p j) x hY hT hM).hom.app K =
        e.hom ≫ u ≫ τ.hom ≫ biproduct.π _ j) →
    let a := (dmDerivedPullbackCompIso w s hT hU hM).symm ≪≫ dmEtaleDerivedTwoMorphism hT hM h
    ∃ i : L.obj (complexDual A) ≅ complexDual C,
      L.map (complexDualMap v) ≫ i.hom =
        dualPullback hU hM s _ ≫ complexDualMap (a.inv.app N) ≫ complexDualMap u := by
  intro L hf a
  obtain ⟨i,_,hi⟩ := bigJFixed_pull_value_iso hU hM s e he
  refine ⟨i,hi v u (a.app N) ?_⟩
  apply (cancel_mono τ.hom).mp
  apply biproduct.hom_ext
  intro j
  have eq := bigJFixed_value_paste hY hT hU hM (p j) w s x _ _ h (Iso.refl _) (η j) (Iso.refl _) K (𝟙 _)
  simp only [CategoryTheory.Functor.map_id,Category.id_comp,Iso.trans_hom,Iso.symm_hom,NatTrans.comp_app,
    dmEtaleDerivedTwoMorphism_refl_app,Category.comp_id] at eq
  have z := congrArg (fun y => L.map ((dmDerivedPullbackCompIso (p j) w hY hT hU).hom.app K) ≫ y ≫
    (dmDerivedPullbackCompIso (p j) x hY hT hM).hom.app K) eq
  simp only [L,Category.assoc,Iso.inv_hom_id_app,← Functor.map_comp_assoc,
    Iso.hom_inv_id_app,CategoryTheory.Functor.map_id,Category.id_comp] at z
  let b := dmEtaleDerivedTriangleComparison w s x h hU hT hM
  have rel : a = b := by
    unfold a b
    rw [dmEtaleDerivedTriangleComparison_eq,dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose_spec.2.2.2.2.2.2.2]
  have nat := b.hom.naturality (pT j)
  simp only [Functor.comp_map] at nat
  rw [Category.assoc,Category.assoc,Category.assoc,Category.assoc,← hf j,ht j,rel]
  change L.map v ≫ b.hom.app N ≫ _ = _
  rw [← nat,← L.map_comp_assoc,hv,L.map_comp,Category.assoc]
  erw [Category.comp_id] at z
  exact congrArg (L.map (f j) ≫ ·) z.symm
end HodgeAtoms.Stack
