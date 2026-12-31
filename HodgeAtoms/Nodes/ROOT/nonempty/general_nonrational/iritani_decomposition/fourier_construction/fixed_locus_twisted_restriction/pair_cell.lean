module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.etale_base_change.etale_chart_identity_pair
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.section_pair_functor.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composite_section_pair_naturality.api
public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u
attribute [local instance] CategoryTheory.uliftCategory
attribute [local instance] CategoryTheory.Pseudofunctor.StrongTrans.instBicategory
set_option backward.isDefEq.respectTransparency true

/-- The chart arrow defined by a cell computes the pasted section pair,
with the inverse cell on the pullback side. -/
theorem bigJFixed_pair_cell {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    (A B : AlgSpace.{0}) (k : B ⟶ A)
    (t : (ofAlgSpace A).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (ht : IsRepresentableWith (HoldsViaSome @Etale) t)
    (w : (ofAlgSpace B).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (hw : IsRepresentableWith (HoldsViaSome @Etale) w)
    (α : w ≅ ofPresheafHom k.hom ≫ t)
    (hA : IsRepresentableWith (HoldsViaSome @Etale) (𝟙 (ofAlgSpace A).toSchPseudofunctor))
    (hB : IsRepresentableWith (HoldsViaSome @Etale) (𝟙 (ofAlgSpace B).toSchPseudofunctor)) :
    let Y := ofAlgSpace A
    let Z := ofAlgSpace B
    let hY := algebraicSpace_isDeligneMumford A
    let hZ := algebraicSpace_isDeligneMumford B
    let U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor := ⟨A,𝟙 (ofAlgSpace A).toSchPseudofunctor,hA⟩
    let W : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor := ⟨B,𝟙 (ofAlgSpace B).toSchPseudofunctor,hB⟩
    let V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor := ⟨A,t,ht⟩
    let D : AlgebraicSpaceEtaleObject X.toSchPseudofunctor := ⟨B,w,hw⟩
    let a : D ⟶ V := ⟨k,α⟩
    let g : Z.toSchPseudofunctor ⟶ Y.toSchPseudofunctor := ofPresheafHom k.hom
    let p : (sectionPairPresheaf (X := X) (X' := Y) t V hX hY).obj (op U) :=
      ⟨𝟙 A, identityPairCell A t ≪≫ (λ_ t).symm⟩
    ∀ q : (sectionPairPresheaf (X := Y) (X' := Z) g U hY hZ).obj (op W), q.1 = k →
    let r : (sectionPairPresheaf (X := X) (X' := Z) w D hX hZ).obj (op W) :=
      ⟨𝟙 B, identityPairCell B w ≪≫ (λ_ w).symm⟩
    let z := etaleCompositeSectionPair (X := X) (Y := Y) (Z := Z) t g hX hY hZ V U W p q
    ((sectionPairFunctor w hX hZ).map a).hom.app (op W) r =
      ⟨z.1,z.2 ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) (𝟙 Z.toSchPseudofunctor) α.symm⟩ := by
  intro Y Z hY hZ U W V D a g p q hq
  obtain ⟨l,h⟩ := q
  change l = k at hq
  subst l
  intro r z
  refine sectionPair_ext_app w hX hZ V W ?_ ?_
  · rw [sectionPairFunctor_map_fst]
    change 𝟙 B ≫ k = (etaleCompositeSectionPair (X := X) (Y := Y) (Z := Z) t g hX hY hZ V U W p ⟨k,h⟩).1
    exact (Category.id_comp k).trans ((Category.comp_id k).symm.trans
      (etaleCompositeSectionPair_fst t g hX hY hZ V U W p ⟨k,h⟩).symm)
  intro Q x
  let y := ULift.up (Discrete.mk x)
  refine (heq_of_eq (sectionPairFunctor_map_snd_hom_app w hX hZ a W r Q y)).trans ?_
  have ha : (a.α Q.as x).inv = (α.inv.as.app Q).toNatTrans.app y := by
    change (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp α Q)).inv.app y = _
    rw [Cat.Hom.toNatIso_inv, Pseudofunctor.StrongTrans.isoApp_inv]
  have hr : (r.2.hom.as.app Q).toNatTrans.app y = 𝟙 ((w.app Q).toFunctor.obj y) := by
    change ((identityPairCell B w).hom.as.app Q).toNatTrans.app y ≫ 𝟙 _ = _
    exact (Category.comp_id _).trans (eq_of_heq (identityPairCell_app B w Q x))
  have hz : (z.2.hom.as.app Q).toNatTrans.app y = 𝟙 _ := by
    refine (etaleCompositeSectionPair_snd_app t g hX hY hZ V U W p ⟨k,h⟩ Q y).trans ?_
    have hh : (h.hom.as.app Q).toNatTrans.app y = 𝟙 _ := Subsingleton.elim _ _
    erw [hh, CategoryTheory.Functor.map_id, Category.comp_id]
    change ((identityPairCell A t).hom.as.app Q).toNatTrans.app _ ≫ 𝟙 _ = _
    exact (Category.comp_id _).trans (eq_of_heq (identityPairCell_app A t Q _))
  refine heq_of_eq ?_
  change (a.α Q.as x).inv ≫ (r.2.hom.as.app Q).toNatTrans.app y =
    (z.2.hom.as.app Q).toNatTrans.app y ≫ (α.inv.as.app Q).toNatTrans.app y
  erw [ha,hr,hz,Category.id_comp,Category.comp_id]
end HodgeAtoms.Stack
