module
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.trivial_truncated.pulled_back_marking
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.relative_evaluation.marktest
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.schemeStackMapCompIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence.dmEtaleDerivedPullbackLeftUnit
public section
namespace HodgeAtoms
open HodgeAtoms.Stack CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "St" X:arg => StackInGroupoids.toSchPseudofunctor X
set_option cleanup.letToHave false in
theorem seidelMarkedPath {M U : StackInGroupoids.{0}} {X V Y : Scheme.{0}}
    (hM : IsDeligneMumford M) (hU : IsDeligneMumford U)
    (hX : IsDeligneMumford (schemeStack X)) (hV : IsDeligneMumford (schemeStack V))
    (hY : IsDeligneMumford (schemeStack Y))
    {g : St (schemeStack X) ⟶ St M} {σ : St M ⟶ St U}
    {F : St U ⟶ St (schemeStack Y)} {ev : St M ⟶ St (schemeStack Y)}
    {z : St (schemeStack X) ⟶ St (schemeStack V)} {f : St (schemeStack V) ⟶ St U}
    {c : St (schemeStack V) ⟶ St (schemeStack Y)}
    {j : St (schemeStack X) ⟶ St (schemeStack Y)}
    (θ : ev ≅ σ ≫ F) (α : g ≫ σ ≅ z ≫ f) (η : c ≅ f ≫ F)
    (δ : j ≅ g ≫ ev) (γ : j ≅ z ≫ c)
    (K : DerivedCategory (DifferentialStackModules (schemeStack Y))) :
    let u := (dmDerivedPullbackIdentityIso M hM).symm.app
        ((dmStackDerivedPullback ev hY hM).obj K) ≪≫
      ((dmDerivedPullbackCompIso ev (𝟙 (St M)) hY hM hM).app K).symm ≪≫
      (dmEtaleDerivedTwoMorphism hY hM (Bicategory.leftUnitor ev ≪≫ θ)).app K ≪≫
      (dmDerivedPullbackCompIso F σ hY hU hM).app K
    let a := (dmDerivedPullbackCompIso σ g hU hM hX).symm ≪≫
      dmEtaleDerivedTwoMorphism hU hX α ≪≫ dmDerivedPullbackCompIso f z hU hV hX
    let b := dmEtaleDerivedTwoMorphism hY hV η ≪≫ dmDerivedPullbackCompIso F f hY hU hV
    let D := dmEtaleDerivedTwoMorphism hY hX δ ≪≫ dmDerivedPullbackCompIso ev g hY hM hX
    let C := dmEtaleDerivedTwoMorphism hY hX γ ≪≫ dmDerivedPullbackCompIso c z hY hV hX
    D.hom.app K ≫ (dmStackDerivedPullback g hM hX).map u.hom ≫
        a.hom.app ((dmStackDerivedPullback F hY hU).obj K) =
      C.hom.app K ≫ (dmStackDerivedPullback z hV hX).map (b.hom.app K) := by
  intro u a b D C
  have hu : u.hom = (dmEtaleDerivedTwoMorphism hY hM θ).hom.app K ≫
      (dmDerivedPullbackCompIso F σ hY hU hM).hom.app K := by
    have h := congrArg (fun e => e.hom.app K) (dmEtaleDerivedPullbackLeftUnit hY hM ev)
    simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
      Functor.whiskerLeft_app, Functor.rightUnitor_hom_app] at h
    dsimp only [u, Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Iso.app_inv]
    rw [dmEtaleDerivedTwoMorphism_trans_app, h]
    simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
    exact Category.id_comp _
  have hs : Subsingleton (((z ≫ f) ≫ F) ⟶ ((g ≫ σ) ≫ F)) :=
    subsingleton_strongTrans_hom_schemeStack _ _
  have hp := dmDerivedPullback_factorisation_coherence hY hU hV hM hX ev F c σ z g f
    θ.symm (γ.symm ≪≫ δ) η.symm α.symm (Subsingleton.elim _ _) K
  have ht : (γ.symm ≪≫ δ).symm = δ.symm ≪≫ γ := by
    apply Iso.ext
    exact (subsingleton_strongTrans_hom_schemeStack _ _).elim _ _
  have ha : (dmEtaleDerivedTwoMorphism hU hX α.symm).inv.app
      ((dmStackDerivedPullback F hY hU).obj K) =
      (dmEtaleDerivedTwoMorphism hU hX α).hom.app _ := by
    exact dmEtaleDerivedTwoMorphism_inv_app hU hX α.symm _
  rw [ha, ht, dmEtaleDerivedTwoMorphism_trans_app] at hp
  rw [hu]
  dsimp only [D, a, C, b, Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom]
  simp only [Category.assoc] at hp ⊢
  refine (congrArg (fun m => (dmEtaleDerivedTwoMorphism hY hX δ).hom.app K ≫ m) hp).trans ?_
  rw [← Category.assoc, ← dmEtaleDerivedTwoMorphism_trans_app, Iso.self_symm_id,
    dmEtaleDerivedTwoMorphism_refl_app]
  exact Category.id_comp _
end HodgeAtoms
