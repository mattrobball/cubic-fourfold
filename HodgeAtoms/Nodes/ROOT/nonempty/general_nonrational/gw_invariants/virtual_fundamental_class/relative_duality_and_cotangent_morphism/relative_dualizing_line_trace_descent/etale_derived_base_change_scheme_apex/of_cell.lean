module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.etale_derived_base_change_scheme_apex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.schemeNodalSquareCell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.etale_derived_base_change_scheme_apex.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_pasting_mate_pasting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_comparison_of_cell.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_triangle_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.api
import StacksFrontier.AlgebraicGeometry.FunctorsAndMorphisms.IntegralTransformQcoh.SourceChangeCoherence.ChainComp

public noncomputable section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.SchemeEtaleZariski

universe u

attribute [local instance] _root_.Child1

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

local notation "DM[" X "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X)
local notation "Oet[" X "]" => ringCatSheaf (structureSheafCommRing
  (StackInGroupoids.toSchPseudofunctor X))
local notation "Cell[" Y "," X ";" f "," g "]" =>
  @Iso _ (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- The scheme-apex étale base-change comparison on any Cartesian square of schemes
in universe `u` equals the direct cell base-change comparison associated to
`schemeNodalSquareCell sq`. -/
theorem etaleDerivedBaseChangeSchemeApex_eq_ofCell {C S C' S' : Scheme.{u}}
    (f : C ⟶ S) (g : S' ⟶ S) (f' : C' ⟶ S') (g' : C' ⟶ C)
    (sq : IsPullback g' f' f g)
    (hP : IsDeligneMumford (twoFibreProductStack (schemeStackMap f) (schemeStackMap g)))
    (A : DerivedCategory.{u + 1} (SheafOfModules.{u + 1} (Oet[schemeStack C]))) :
    etaleDerivedBaseChangeSchemeApex f g f' g' sq hP A =
      (dmDerivedBaseChangeComparisonOfCell (schemeStackMap f) (schemeStackMap g)
        (schemeStackMap g') (schemeStackMap f') (schemeNodalSquareCell sq)
        (DM[C]) (DM[S]) (DM[C']) (DM[S'])
        (dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose (DM[S]) (DM[S']) (DM[C'])
          (schemeStackMap g) (schemeStackMap f'))
        (dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose (DM[S]) (DM[C]) (DM[C'])
          (schemeStackMap f) (schemeStackMap g'))).app A := by
  let X := schemeStack C
  let B := schemeStack S
  let Y := schemeStack C'
  let T := schemeStack S'
  let fS : StackInGroupoids.Hom X B := schemeStackMap f
  let gS : StackInGroupoids.Hom T B := schemeStackMap g
  let kS : StackInGroupoids.Hom Y X := schemeStackMap g'
  let qS : StackInGroupoids.Hom Y T := schemeStackMap f'
  let hX : IsDeligneMumford X := DM[C]
  let hS : IsDeligneMumford B := DM[S]
  let hY : IsDeligneMumford Y := DM[C']
  let hT : IsDeligneMumford T := DM[S']
  let P := twoFibreProductStack fS gS
  let p : StackInGroupoids.Hom P X := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} fS gS
  let r : StackInGroupoids.Hom P T := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} fS gS
  let model := cartesianStackApex f g f' g' sq
  let e : StackInGroupoids.Hom Y P := model.1.hom
  let ep' : Cell[Y,X;e.vcomp p,kS] := model.2.1
  let eq' : Cell[Y,T;e.vcomp r,qS] := model.2.2
  let γ : Cell[Y,B;kS.vcomp fS, qS.vcomp gS] := schemeNodalSquareCell sq
  have hglue :
      (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) ep' fS).hom ≫ γ.hom =
        (Pseudofunctor.StrongTrans.associator e p fS).hom ≫
          (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) e
            (twoFibreProductComm.{u, u + 1} fS gS)).hom ≫
          (Pseudofunctor.StrongTrans.associator e r gS).inv ≫
          (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) eq' gS).hom := by
    ext i x
    exact Discrete.hom_eq
  obtain ⟨-, -, hVert, -, -, -, -, _⟩ :=
    dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose_spec
  have hTRefl : ∀ {P' Q' : StackInGroupoids.{u}} (hP' : IsDeligneMumford P')
      (hQ' : IsDeligneMumford Q') (t : StackInGroupoids.Hom Q' P'),
      dmEtaleDerivedTwoMorphism hP' hQ'
        (@Iso.refl _ (Pseudofunctor.StrongTrans.homCategory
          (F := Q'.toSchPseudofunctor) (G := P'.toSchPseudofunctor)) t) = Iso.refl _ := by
    intro P' Q' hP' hQ' t
    set e0 := dmEtaleDerivedTwoMorphism hP' hQ'
      (@Iso.refl _ (Pseudofunctor.StrongTrans.homCategory
        (F := Q'.toSchPseudofunctor) (G := P'.toSchPseudofunctor)) t) with he0
    have hh := hVert hP' hQ'
      (@Iso.refl _ (Pseudofunctor.StrongTrans.homCategory
        (F := Q'.toSchPseudofunctor) (G := P'.toSchPseudofunctor)) t)
      (@Iso.refl _ (Pseudofunctor.StrongTrans.homCategory
        (F := Q'.toSchPseudofunctor) (G := P'.toSchPseudofunctor)) t)
    simp only [Iso.trans_refl] at hh
    calc e0 = Iso.refl _ ≪≫ e0 := (Iso.refl_trans e0).symm
      _ = (e0.symm ≪≫ e0) ≪≫ e0 := by rw [e0.symm_self_id]
      _ = e0.symm ≪≫ (e0 ≪≫ e0) := by rw [Iso.trans_assoc]
      _ = e0.symm ≪≫ e0 := (congrArg (fun x => e0.symm ≪≫ x) hh).symm
      _ = Iso.refl _ := e0.symm_self_id
  have hTsymm : ∀ {P' Q' : StackInGroupoids.{u}} (hP' : IsDeligneMumford P')
      (hQ' : IsDeligneMumford Q') {u₀ v₀ : StackInGroupoids.Hom Q' P'}
      (θ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := Q'.toSchPseudofunctor) (G := P'.toSchPseudofunctor)) u₀ v₀),
      dmEtaleDerivedTwoMorphism hP' hQ' θ.symm =
        (dmEtaleDerivedTwoMorphism hP' hQ' θ).symm := by
    intro P' Q' hP' hQ' u₀ v₀ θ
    have h := hVert hP' hQ' θ θ.symm
    rw [Iso.self_symm_id, hTRefl] at h
    have h2 : (dmEtaleDerivedTwoMorphism hP' hQ' θ).hom ≫
        (dmEtaleDerivedTwoMorphism hP' hQ' θ.symm).hom = 𝟙 _ := by
      simpa using congrArg Iso.hom h.symm
    apply Iso.ext
    simp only [Iso.symm_hom]
    have h3 : (dmEtaleDerivedTwoMorphism hP' hQ' θ).inv =
        (dmEtaleDerivedTwoMorphism hP' hQ' θ.symm).hom := by
      calc (dmEtaleDerivedTwoMorphism hP' hQ' θ).inv =
            (dmEtaleDerivedTwoMorphism hP' hQ' θ).inv ≫
              ((dmEtaleDerivedTwoMorphism hP' hQ' θ).hom ≫
                (dmEtaleDerivedTwoMorphism hP' hQ' θ.symm).hom) := by
            rw [h2, Category.comp_id]
        _ = ((dmEtaleDerivedTwoMorphism hP' hQ' θ).inv ≫
              (dmEtaleDerivedTwoMorphism hP' hQ' θ).hom) ≫
              (dmEtaleDerivedTwoMorphism hP' hQ' θ.symm).hom :=
            (Category.assoc _ _ _).symm
        _ = (dmEtaleDerivedTwoMorphism hP' hQ' θ.symm).hom := by
            rw [Iso.inv_hom_id, Category.id_comp]
    exact h3.symm
  have hwL : ∀ {P' Q' R' : SchPseudofunctor.{u}} (u' : P' ⟶ Q') (v' : Q' ⟶ R'),
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) u' (Iso.refl v') =
        Iso.refl (u' ≫ v') := by
    intro P' Q' R' u' v'
    apply Iso.ext
    simp only [Bicategory.whiskerLeftIso_hom, Iso.refl_hom, Bicategory.whiskerLeft_id]
  have R1 := dmPastingTriangleReassociate gS r e (r.vcomp gS) qS (qS.vcomp gS) hT hS hP hY
    (Iso.refl _) eq'
    ((Pseudofunctor.StrongTrans.associator e r gS).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) eq' gS) (Iso.refl _)
    (by
      calc Pseudofunctor.StrongTrans.associator e r gS ≪≫
            Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) e (Iso.refl _) ≪≫
            ((Pseudofunctor.StrongTrans.associator e r gS).symm ≪≫
              Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) eq' gS)
          = Pseudofunctor.StrongTrans.associator e r gS ≪≫
            ((Pseudofunctor.StrongTrans.associator e r gS).symm ≪≫
              Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) eq' gS) := by
            rw [hwL]; simp only [Iso.trans_refl, Iso.refl_trans]
        _ = Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) eq' gS := by
            simp only [← Iso.trans_assoc, Iso.self_symm_id, Iso.refl_trans]
        _ = Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) eq' gS ≪≫ Iso.refl _ :=
            (Iso.trans_refl _).symm)
  have R2 := dmPastingTriangleReassociate fS p e (r.vcomp gS) kS (kS.vcomp fS)
    hX hS hP hY (twoFibreProductComm.{u, u + 1} fS gS) ep'
    (((Pseudofunctor.StrongTrans.associator e r gS).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) eq' gS) ≪≫ γ.symm) (Iso.refl _)
    (by
      apply Iso.ext
      simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom,
        Bicategory.whiskerRightIso_hom, Iso.refl_hom, Category.comp_id,
        Category.assoc]
      have hglue2 : (Bicategory.whiskerRight (B := SchPseudofunctor.{u}) ep'.hom fS) ≫ γ.hom =
          (Pseudofunctor.StrongTrans.associator e p fS).hom ≫
            (Bicategory.whiskerLeft (B := SchPseudofunctor.{u}) e
              (twoFibreProductComm.{u, u + 1} fS gS).hom) ≫
            (Pseudofunctor.StrongTrans.associator e r gS).inv ≫
            (Bicategory.whiskerRight (B := SchPseudofunctor.{u}) eq'.hom gS) := by
        simpa only [Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom] using hglue
      rw [← Category.assoc, ← Category.assoc] at hglue2
      rw [← Category.assoc, ← Category.assoc, ← Category.assoc, ← hglue2]
      rw [Category.assoc, Iso.hom_inv_id] <;> rfl)
  have Tc2rel : dmEtaleDerivedTriangleComparison (r.vcomp gS) e (kS.vcomp fS)
        (((Pseudofunctor.StrongTrans.associator e r gS).symm ≪≫
          Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) eq' gS) ≪≫ γ.symm) hP hS hY =
      dmEtaleDerivedTriangleComparison (r.vcomp gS) e (qS.vcomp gS)
        ((Pseudofunctor.StrongTrans.associator e r gS).symm ≪≫
          Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) eq' gS) hP hS hY ≪≫
        (dmEtaleDerivedTwoMorphism hS hY γ).symm := by
    rw [dmEtaleDerivedTriangleComparison_eq, dmEtaleDerivedTriangleComparison_eq,
      hVert, hTsymm]
    exact (Iso.trans_assoc _ _ _).symm
  have hTfkrel : dmEtaleDerivedTriangleComparison fS kS (qS.vcomp gS) γ hX hS hY =
      dmEtaleDerivedTriangleComparison fS kS (kS.vcomp fS) (Iso.refl _) hX hS hY ≪≫
        dmEtaleDerivedTwoMorphism hS hY γ := by
    rw [dmEtaleDerivedTriangleComparison_eq, dmEtaleDerivedTriangleComparison_eq]
    simp only [hTRefl, Iso.trans_refl]
  have hTfkapp : ∀ D : DerivedCategory.{u + 1} (SheafOfModules.{u + 1} (Oet[B])),
      (dmEtaleDerivedTriangleComparison fS kS (qS.vcomp gS) γ hX hS hY).inv.app D =
        (dmEtaleDerivedTwoMorphism hS hY γ).inv.app D ≫
        (dmEtaleDerivedTriangleComparison fS kS (kS.vcomp fS) (Iso.refl _)
          hX hS hY).inv.app D := by
    intro D
    rw [hTfkrel]
    simp only [Iso.trans_inv, NatTrans.comp_app]
  set PLiso : dmStackDerivedPullback gS hS hT ⋙ dmStackDerivedPullback qS hT hY ≅
      dmStackDerivedPullback fS hS hX ⋙ dmStackDerivedPullback kS hX hY :=
    dmEtaleDerivedTriangleComparison gS qS (qS.vcomp gS) (Iso.refl _) hT hS hY ≪≫
      (dmEtaleDerivedTriangleComparison fS kS (qS.vcomp gS) γ hX hS hY).symm with hPLdef
  set PPiso : dmStackDerivedPullback gS hS hT ⋙ dmStackDerivedPullback r hT hP ≅
      dmStackDerivedPullback fS hS hX ⋙ dmStackDerivedPullback p hX hP :=
    dmEtaleDerivedTriangleComparison gS r (r.vcomp gS) (Iso.refl _) hT hS hP ≪≫
      (dmEtaleDerivedTriangleComparison fS p (r.vcomp gS)
        (twoFibreProductComm.{u, u + 1} fS gS) hX hS hP).symm with hPPdef
  set Qiso : dmStackDerivedPullback gS hS hT ⋙ dmStackDerivedPullback qS hT hY ≅
      dmStackDerivedPullback fS hS hX ⋙ dmStackDerivedPullback kS hX hY :=
    Functor.isoWhiskerLeft (dmStackDerivedPullback gS hS hT)
        ((Functor.leftUnitor (dmStackDerivedPullback qS hT hY)) ≪≫
          (dmEtaleDerivedTriangleComparison r e qS eq' hP hT hY).symm) ≪≫
      Functor.isoWhiskerRight PPiso (dmStackDerivedPullback e hP hY) ≪≫
      Functor.isoWhiskerLeft (dmStackDerivedPullback fS hS hX)
        (dmEtaleDerivedTriangleComparison p e kS ep' hP hX hY) with hQdef
  set Niso : dmStackDerivedPullback fS hS hX ⋙ dmStackDerivedPullback kS hX hY ≅
      dmStackDerivedPullback (kS.vcomp fS) hS hY :=
    dmEtaleDerivedTriangleComparison fS kS (kS.vcomp fS) (Iso.refl _) hX hS hY with hNdef
  have hNormIso : PLiso ≪≫ Niso = Qiso ≪≫ Niso := by
    apply Iso.ext
    ext D
    have R1app := congr_app (congrArg Iso.hom R1) D
    have R2app := congr_app (congrArg Iso.hom R2) D
    have Tc2app := congr_app (congrArg Iso.hom Tc2rel) D
    simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
      Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
      Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Functor.associator_hom_app, Functor.leftUnitor_hom_app,
      Category.id_comp, Category.assoc] at R1app R2app
    simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app] at Tc2app
    simp only [hPLdef, hQdef, hPPdef, hNdef, Iso.trans_hom, Iso.symm_hom,
      NatTrans.comp_app, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
      Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Functor.associator_hom_app, Functor.leftUnitor_hom_app,
      Category.id_comp, Category.assoc, hTfkapp, Iso.inv_hom_id_app] at ⊢
    rw [← R2app, Tc2app, Functor.map_comp,
      Category.assoc
        ((dmStackDerivedPullback e hP hY).map
          ((dmEtaleDerivedTriangleComparison gS r (r.vcomp gS) (Iso.refl _) hT hS hP).hom.app D))
        ((dmStackDerivedPullback e hP hY).map
          ((dmEtaleDerivedTriangleComparison fS p (r.vcomp gS)
            (twoFibreProductComm.{u, u + 1} fS gS) hX hS hP).inv.app D)) _,
      ← Category.assoc
        ((dmStackDerivedPullback e hP hY).map
          ((dmEtaleDerivedTriangleComparison fS p (r.vcomp gS)
            (twoFibreProductComm.{u, u + 1} fS gS) hX hS hP).inv.app D))
        ((dmStackDerivedPullback e hP hY).map
          ((dmEtaleDerivedTriangleComparison fS p (r.vcomp gS)
            (twoFibreProductComm.{u, u + 1} fS gS) hX hS hP).hom.app D)) _,
      ← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp,
      ← Category.assoc
        ((dmStackDerivedPullback e hP hY).map
          ((dmEtaleDerivedTriangleComparison gS r (r.vcomp gS) (Iso.refl _) hT hS hP).hom.app D)) _ _,
      R1app]
    simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
    exact congrArg (fun x => (dmEtaleDerivedTriangleComparison gS qS (qS.vcomp gS)
      (Iso.refl _) hT hS hY).hom.app D ≫ x) (Category.comp_id _)
  have hIso : PLiso = Qiso := by
    have e1 : PLiso = (PLiso ≪≫ Niso) ≪≫ Niso.symm := by
      simp only [Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]
    rw [e1, hNormIso]
    simp only [Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]
  have hPL : PLiso.hom =
      ((dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose hS hT hY gS qS).symm ≪≫
        (dmEtaleDerivedTwoMorphism hS hY γ).symm ≪≫
        dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose hS hX hY fS kS).hom := by
    simp only [hPLdef, dmEtaleDerivedTriangleComparison_eq, Iso.trans_hom, Iso.symm_hom,
      Iso.trans_symm, Iso.symm_inv, hTRefl, Iso.refl_hom, Category.comp_id,
      Category.id_comp, Category.assoc]
  have hPP : PPiso.hom =
      ((dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose hS hT hP gS r).symm ≪≫
        (dmEtaleDerivedTwoMorphism hS hP (twoFibreProductComm.{u, u + 1} fS gS)).symm ≪≫
        dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose hS hX hP fS p).hom := by
    simp only [hPPdef, dmEtaleDerivedTriangleComparison_eq, Iso.trans_hom, Iso.symm_hom,
      Iso.trans_symm, Iso.symm_inv, hTRefl, Iso.refl_hom, Category.comp_id,
      Category.id_comp, Category.assoc]
    rfl
  have hQ : Qiso.hom = Functor.whiskerLeft (dmStackDerivedPullback gS hS hT)
        ((Functor.leftUnitor (dmStackDerivedPullback qS hT hY)).hom ≫
          (dmEtaleDerivedTriangleComparison r e qS eq' hP hT hY).inv) ≫
      Functor.whiskerRight
        (((dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose hS hT hP gS r).symm ≪≫
          (dmEtaleDerivedTwoMorphism hS hP (twoFibreProductComm.{u, u + 1} fS gS)).symm ≪≫
          dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose hS hX hP fS p).hom)
        (dmStackDerivedPullback e hP hY) ≫
      Functor.whiskerLeft (dmStackDerivedPullback fS hS hX)
        (dmEtaleDerivedTriangleComparison p e kS ep' hP hX hY).hom := by
    simp only [hQdef, Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerLeft_hom,
      Functor.isoWhiskerRight_hom, hPP]
  have hPull : ((dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose hS hT hY gS qS).symm ≪≫
        (dmEtaleDerivedTwoMorphism hS hY γ).symm ≪≫
        dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose hS hX hY fS kS).hom =
      Functor.whiskerLeft (dmStackDerivedPullback gS hS hT)
        ((Functor.leftUnitor (dmStackDerivedPullback qS hT hY)).hom ≫
          (dmEtaleDerivedTriangleComparison r e qS eq' hP hT hY).inv) ≫
      Functor.whiskerRight
        (((dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose hS hT hP gS r).symm ≪≫
          (dmEtaleDerivedTwoMorphism hS hP (twoFibreProductComm.{u, u + 1} fS gS)).symm ≪≫
          dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose hS hX hP fS p).hom)
        (dmStackDerivedPullback e hP hY) ≫
      Functor.whiskerLeft (dmStackDerivedPullback fS hS hX)
        (dmEtaleDerivedTriangleComparison p e kS ep' hP hX hY).hom := by
    rw [← hPL, ← hQ]
    exact congrArg Iso.hom hIso
  have hBase : dmDerivedBaseChangeComparison fS gS hX hS hT hP =
      mateEquiv (derivedPullbackDirectImageAdjunction _ _
          (inducedEtaleRingedToposMorphism fS hS hX)).derivedAdj
        (derivedPullbackDirectImageAdjunction _ _
          (inducedEtaleRingedToposMorphism r hT hP)).derivedAdj
        (((dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose hS hT hP gS r).symm ≪≫
          (dmEtaleDerivedTwoMorphism hS hP (twoFibreProductComm.{u, u + 1} fS gS)).symm ≪≫
          dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose hS hX hP fS p).hom) :=
    dmDerivedBaseChangeComparisonOfCell_eq fS gS p r (twoFibreProductComm.{u, u + 1} fS gS)
      hX hS hP hT
      (dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose hS hT hP gS r)
      (dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose hS hX hP fS p)
  have hMate := Stacks.AlgebraicGeometry.mateEquiv_vpaste
    (derivedPullbackDirectImageAdjunction _ _
      (inducedEtaleRingedToposMorphism fS hS hX)).derivedAdj
    (derivedPullbackDirectImageAdjunction _ _
      (inducedEtaleRingedToposMorphism r hT hP)).derivedAdj
    (derivedPullbackDirectImageAdjunction _ _
      (inducedEtaleRingedToposMorphism qS hT hY)).derivedAdj
    (((dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose hS hT hP gS r).symm ≪≫
      (dmEtaleDerivedTwoMorphism hS hP (twoFibreProductComm.{u, u + 1} fS gS)).symm ≪≫
      dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose hS hX hP fS p).hom)
    ((Functor.leftUnitor (dmStackDerivedPullback qS hT hY)).hom ≫
      (dmEtaleDerivedTriangleComparison r e qS eq' hP hT hY).inv)
    (𝟙 (dmStackDerivedPullback gS hS hT ⋙ 𝟭 _))
    (dmEtaleDerivedTriangleComparison p e kS ep' hP hX hY).hom
  have hbridge : Functor.whiskerLeft (Sheaf.ringedToposTotalLeftPullback _ _
        (inducedEtaleRingedToposMorphism fS hS hX))
        (dmEtaleDerivedTriangleComparison p e kS ep' hP hX hY).hom =
      Functor.whiskerLeft (dmStackDerivedPullback fS hS hX)
        (dmEtaleDerivedTriangleComparison p e kS ep' hP hX hY).hom := rfl
  rw [hbridge] at hMate
  have hPaste : Functor.whiskerRight (𝟙 (dmStackDerivedPullback gS hS hT ⋙ 𝟭 _))
        (Sheaf.ringedToposTotalLeftPullback _ _
          (inducedEtaleRingedToposMorphism qS hT hY)) ≫
      ((Functor.whiskerLeft (dmStackDerivedPullback gS hS hT)
          ((Functor.leftUnitor (dmStackDerivedPullback qS hT hY)).hom ≫
            (dmEtaleDerivedTriangleComparison r e qS eq' hP hT hY).inv) ≫
        Functor.whiskerRight
          (((dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose hS hT hP gS r).symm ≪≫
            (dmEtaleDerivedTwoMorphism hS hP (twoFibreProductComm.{u, u + 1} fS gS)).symm ≪≫
            dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose hS hX hP fS p).hom)
          (dmStackDerivedPullback e hP hY)) ≫
      Functor.whiskerLeft (dmStackDerivedPullback fS hS hX)
        (dmEtaleDerivedTriangleComparison p e kS ep' hP hX hY).hom) =
      ((dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose hS hT hY gS qS).symm ≪≫
        (dmEtaleDerivedTwoMorphism hS hY γ).symm ≪≫
        dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose hS hX hY fS kS).hom := by
    have hw : Functor.whiskerRight (𝟙 (dmStackDerivedPullback gS hS hT ⋙ 𝟭 _))
          (Sheaf.ringedToposTotalLeftPullback _ _
            (inducedEtaleRingedToposMorphism qS hT hY)) = 𝟙 _ :=
      Functor.whiskerRight_id _
    rw [hw, Category.id_comp]
    exact (Category.assoc _ _ _).trans hPull.symm
  rw [hPaste] at hMate
  have hApp := congr_app hMate A
  rw [etaleDerivedBaseChangeSchemeApex_eq, etaleDerivedBaseChangeViaApex_eq]
  dsimp only
  rw [etaleBaseChangeMateAt_eq, hBase, etaleApexPushforwardComparison_eq,
    etaleApexPullbackComparisonAt_eq, dmDerivedBaseChangeComparisonOfCell_eq]
  refine Eq.trans ?_ hApp.symm
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.rightUnitor_inv_app, NatTrans.id_app, Category.id_comp,
    Category.assoc, dmStackDerivedPullback_eq, Functor.id_map] <;>
  exact (Category.id_comp _).symm

end HodgeAtoms.SchemeEtaleZariski
