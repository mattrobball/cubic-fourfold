module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.etale_base_change.etale_chart_identity_pair
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.behrend_fantechi_open_restriction_datum.etale_postcomp_pullback_iso
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.behrend_fantechi_open_restriction_datum.etale_postcomp_pullback_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_chart_equivalence
public section
open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
universe u
attribute [local instance] CategoryTheory.uliftCategory

set_option backward.isDefEq.respectTransparency false in
/-- The inverse of the identity-base chart arrow is the arrow of
the identity section pair followed by the given two-cell. -/
theorem markedChartPairInverse {X : StackInGroupoids.{u}} (V : AlgSpace.{u})
    (l k : (ofAlgSpace V).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (e : IsRepresentableWith (HoldsViaSome @Etale) l)
    (h : IsRepresentableWith (HoldsViaSome @Etale) k) (α : l ≅ k) :
    let A : AlgebraicSpaceEtaleObject X.toSchPseudofunctor := ⟨V,l,e⟩
    let B : AlgebraicSpaceEtaleObject X.toSchPseudofunctor := ⟨V,k,h⟩
    ∀ a : A ⟶ B, HEq a.φ (𝟙 V) →
      (∀ (T : Scheme.{u}ᵒᵖ) (x : V.obj.obj T), HEq (a.α T x).hom
        ((α.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x)))) →
      a ≫ (show B ⟶ A from (⟨𝟙 V, (identityPairCell V l ≪≫ α).symm⟩ : EtaleSiteHom B A)) =
        𝟙 A := by
  intro A B a ha hc
  let b : EtaleSiteHom B A := ⟨𝟙 V, (identityPairCell V l ≪≫ α).symm⟩
  have hφ : a.φ = 𝟙 V := eq_of_heq ha
  apply EtaleSiteHom.ext_α
  · change a.φ ≫ 𝟙 V = 𝟙 V
    rw [Category.comp_id, hφ]
  intro T x
  change HEq (((a ≫ b) : A ⟶ A).α T x).hom _
  rw [etaleSiteHom_α_comp, Iso.trans_hom]
  have haux : ∀ (p : EtaleSiteHom A B), p.φ = 𝟙 V →
      HEq (p.α T x).hom ((α.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x))) →
      HEq ((p.α T x).hom ≫ (b.α T (p.φ.hom.app T x)).hom) (𝟙 ((l.app ⟨T⟩).toFunctor.obj
        (ULift.up (Discrete.mk x)))) := by
    rintro ⟨p,ip⟩ hp hp'
    change p = 𝟙 V at hp
    subst p
    let y := ULift.up (Discrete.mk x)
    let i := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp α ⟨T⟩)).app y
    let j := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (identityPairCell V l) ⟨T⟩)).app y
    have hj : j.hom = 𝟙 _ := by
      simp only [j, Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
      exact eq_of_heq (identityPairCell_app V l ⟨T⟩ x)
    have hi : j.inv = 𝟙 _ := by
      have h := j.hom_inv_id
      rw [hj, Category.id_comp] at h
      exact h
    apply heq_of_eq
    have hb : (b.α T x).hom = i.inv ≫ j.inv := by
      change ((Pseudofunctor.StrongTrans.isoApp b.iso ⟨T⟩).hom.toNatTrans.app y) = _
      simp only [Iso.app_inv, i, j, b, Cat.Hom.toNatIso_inv, Pseudofunctor.StrongTrans.isoApp_hom,
        Pseudofunctor.StrongTrans.isoApp_inv, Iso.symm_hom, Iso.trans_inv]
      rfl
    change _ ≫ (b.α T x).hom = _
    rw [hb]
    rw [eq_of_heq hp', hi, Category.comp_id]
    have hi := i.hom_inv_id
    simp only [i, Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom] at hi
    exact hi
  refine (haux a hφ (hc T x)).trans (heq_of_eq ?_)
  change _ = ((Pseudofunctor.StrongTrans.isoApp (𝟙 A : EtaleSiteHom A A).iso ⟨T⟩).hom.toNatTrans.app (ULift.up (Discrete.mk x)))
  rw [Pseudofunctor.StrongTrans.isoApp_hom]
  rfl

end HodgeAtoms.Stack
