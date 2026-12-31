module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_identity_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence.etale_ringed_topos_composition_pentagon
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_identity_inverse_image_compatibility


noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

public def dmEtaleDiagPair
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
    (sectionPairPresheaf (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) V hX hX).obj (op V) :=
  ⟨𝟙 V.V,
    Bicategory.whiskerRightIso
        (show HodgeAtoms.Stack.ofPresheafHom (𝟙 V.V.obj) ≅
            𝟙 (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} V.V.obj) from
          CategoryTheory.Pseudofunctor.ofPresheafMapId.{u + 1} V.V.obj) V.v ≪≫
      Pseudofunctor.StrongTrans.leftUnitor V.v ≪≫
      (Pseudofunctor.StrongTrans.rightUnitor V.v).symm⟩

public theorem dmEtaleDiagPair_fst
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
    (dmEtaleDiagPair hX V).1 = 𝟙 V.V := by rfl

public theorem dmEtaleDiagPair_snd_app
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (Q : LocallyDiscrete AlgebraicGeometry.Scheme.{u}ᵒᵖ)
    (y : (ofAlgSpace V.V).toSchPseudofunctor.obj Q) :
    (((dmEtaleDiagPair hX V).2.hom.as.app Q).toNatTrans.app y) =
      eqToHom (congrArg (fun m : V.V ⟶ V.V =>
        ((Pseudofunctor.StrongTrans.vcomp (ofPresheafHom m.hom) V.v).app Q).toFunctor.obj y)
        (dmEtaleDiagPair_fst hX V)) := by
  have h1 : (((Bicategory.whiskerRightIso
      (show HodgeAtoms.Stack.ofPresheafHom (𝟙 V.V.obj) ≅
          𝟙 (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} V.V.obj) from
        CategoryTheory.Pseudofunctor.ofPresheafMapId.{u + 1} V.V.obj) V.v).hom.as.app
        Q).toNatTrans.app y) = 𝟙 _ := by
    change (V.v.app Q).toFunctor.map
      (((CategoryTheory.Pseudofunctor.ofPresheafMapId V.V.obj).hom.as.app
        Q).toNatTrans.app y) = 𝟙 _
    have hp : ((CategoryTheory.Pseudofunctor.ofPresheafMapId V.V.obj).hom.as.app
        Q).toNatTrans.app y = 𝟙 y := by
      rcases y with ⟨⟨y⟩⟩
      exact Subsingleton.elim (α := (Discrete.mk y ⟶ Discrete.mk y)) _ _
    rw [hp]
    exact CategoryTheory.Functor.map_id _ _
  change (((Bicategory.whiskerRightIso
      (show HodgeAtoms.Stack.ofPresheafHom (𝟙 V.V.obj) ≅
          𝟙 (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} V.V.obj) from
        CategoryTheory.Pseudofunctor.ofPresheafMapId.{u + 1} V.V.obj) V.v).hom.as.app
        Q).toNatTrans.app y) ≫ (𝟙 _ ≫ 𝟙 _) = eqToHom _
  rw [eqToHom_refl, h1, Category.id_comp, Category.id_comp]
  rfl

public theorem dmEtaleIdIso_beta_hom_eval
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (B : Sheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1)))
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (ψ : (sectionPairFunctor (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) hX hX).obj V ⟶ B) :
    ((etaleRingedToposIdentityIso X hX).toGeometricIso.beta.hom.app B).hom.app (op V) ψ =
      ψ.hom.app (op V) (dmEtaleDiagPair hX V) := by
  let M := inducedEtaleGeometricMorphism (𝟙 X.toSchPseudofunctor) hX hX
  let P := sectionPairFunctor (𝟙 X.toSchPseudofunctor) hX hX
  let A := presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))
  let I := sheafToPresheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))
  let α := etaleIdentityInverseImageIso hX
  let cIso := (etaleRingedToposIdentityIso X hX).toGeometricIso.beta
  let pDiag : (P.obj V).obj.obj (op V) :=
    uliftYonedaEquiv.{u + 1}
      (((sheafificationAdjunction (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).homEquiv
        (uliftYoneda.{u + 1}.obj V) (P.obj V))
        (etaleIdentityPairOnRepresentable hX V))
  have hpDiag_eq : pDiag = dmEtaleDiagPair hX V := by
    dsimp only [pDiag, etaleIdentityPairOnRepresentable, dmEtaleDiagPair]
    rw [Equiv.apply_symm_apply]
    exact uliftYonedaEquiv.{u + 1}.apply_symm_apply _
  rw [← hpDiag_eq]
  let b : B.obj.obj (op V) := (cIso.hom.app B).hom.app (op V) ψ
  have hinv_b : (cIso.inv.app B).hom.app (op V) b = ψ :=
    congrArg (fun m => (m.hom.app (op V)) ψ) (cIso.hom_inv_id_app B)
  have hcinv_def : cIso.inv.app B = M.adj.homEquiv B B (α.hom.app B) := by
    apply (M.adj.homEquiv B B).symm.injective
    rw [Equiv.symm_apply_apply]
    have hc := conjugateEquiv_counit Adjunction.id M.adj α.hom B
    exact hc.trans (Category.comp_id _)
  have hinv_eval : ((cIso.inv.app B).hom.app (op V) b : P.obj V ⟶ B).hom.app (op V) pDiag = b := by
    have h1 : ((cIso.inv.app B).hom.app (op V) b : P.obj V ⟶ B) =
        (uliftYoneda.{u + 1}.leftKanExtensionUnit P).app V ≫
          (uliftYoneda.{u + 1}.leftKanExtension P).map (uliftYonedaEquiv.{u + 1}.symm b) ≫
            α.hom.app B :=
      (congrArg (fun m => (m.hom.app (op V) b : P.obj V ⟶ B)) hcinv_def).trans
        (etale_adj_homEquiv_app (𝟙 X.toSchPseudofunctor) hX hX B B (α.hom.app B) V b)
    let β : uliftYoneda.{u + 1} ⋙ A ≅ P := NatIso.ofComponents
      (fun W => haveI := (etaleIdentitySectionPairLaws hX).2 W
        asIso (etaleIdentityPairOnRepresentable hX W))
      (fun a => (etaleIdentitySectionPairLaws hX).1 a)
    have : A.IsLeftKanExtension β.inv :=
      Presheaf.isLeftKanExtension_along_uliftYoneda_of_preservesColimits.{u + 1} β
    let e : uliftYoneda.{u + 1}.leftKanExtension P ≅ A :=
      Functor.leftKanExtensionUnique _ (uliftYoneda.{u + 1}.leftKanExtensionUnit P) A β.inv
    have hkan :
        (uliftYoneda.{u + 1}.leftKanExtensionUnit P).app V ≫
          (uliftYoneda.{u + 1}.leftKanExtension P).map (uliftYonedaEquiv.{u + 1}.symm b) ≫
            α.hom.app B =
        β.inv.app V ≫ A.map (uliftYonedaEquiv.{u + 1}.symm b) ≫
          (sheafificationAdjunction (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).counit.app B := by
      change (uliftYoneda.{u + 1}.leftKanExtensionUnit P).app V ≫
          (uliftYoneda.{u + 1}.leftKanExtension P).map (uliftYonedaEquiv.{u + 1}.symm b) ≫
            e.hom.app (I.obj B) ≫
              (sheafificationAdjunction (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).counit.app B = _
      have hnat :
          (uliftYoneda.{u + 1}.leftKanExtension P).map (uliftYonedaEquiv.{u + 1}.symm b) ≫
            e.hom.app (I.obj B) =
          e.hom.app (uliftYoneda.{u + 1}.obj V) ≫ A.map (uliftYonedaEquiv.{u + 1}.symm b) :=
        e.hom.naturality (uliftYonedaEquiv.{u + 1}.symm b)
      have hfac :
          (uliftYoneda.{u + 1}.leftKanExtensionUnit P).app V ≫
            e.hom.app (uliftYoneda.{u + 1}.obj V) = β.inv.app V := by
        simp [e, Functor.leftKanExtensionUnique_hom]
      rw [← Category.assoc ((uliftYoneda.{u + 1}.leftKanExtension P).map _), hnat,
        ← Category.assoc ((uliftYoneda.{u + 1}.leftKanExtensionUnit P).app V),
        ← Category.assoc ((uliftYoneda.{u + 1}.leftKanExtensionUnit P).app V),
        hfac, Category.assoc]
    have hcomp_id : etaleIdentityPairOnRepresentable hX V ≫ ((cIso.inv.app B).hom.app (op V) b : P.obj V ⟶ B) =
        A.map (uliftYonedaEquiv.{u + 1}.symm b) ≫
          (sheafificationAdjunction (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).counit.app B := by
      rw [h1, hkan]
      change β.hom.app V ≫ β.inv.app V ≫ _ = _
      rw [← Category.assoc, β.hom_inv_id_app, Category.id_comp]
    have hadj := congrArg
      ((sheafificationAdjunction (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).homEquiv
        (uliftYoneda.{u + 1}.obj V) B) hcomp_id
    rw [(sheafificationAdjunction (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).homEquiv_naturality_right] at hadj
    have hrhs_adj :
        ((sheafificationAdjunction (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).homEquiv
          (uliftYoneda.{u + 1}.obj V) B)
          (A.map (uliftYonedaEquiv.{u + 1}.symm b) ≫
            (sheafificationAdjunction (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).counit.app B) =
        uliftYonedaEquiv.{u + 1}.symm b := by
      rw [← (sheafificationAdjunction (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).homEquiv_counit]
      exact ((sheafificationAdjunction (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).homEquiv
        (uliftYoneda.{u + 1}.obj V) B).apply_symm_apply (uliftYonedaEquiv.{u + 1}.symm b)
    rw [hrhs_adj] at hadj
    have hy := congrArg uliftYonedaEquiv.{u + 1} hadj
    exact (uliftYonedaEquiv_comp _ _).symm.trans
      (hy.trans (uliftYonedaEquiv.{u + 1}.apply_symm_apply b))
  rw [hinv_b] at hinv_eval
  exact hinv_eval.symm

end HodgeAtoms.Stack
