module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.defs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.unitNatural.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.unitNatural.factors
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalTraceRigidity.api

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.Scheme.Modules (pullback)

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

set_option quotPrecheck false in
local notation "R[" f "]" => Stacks.Duality.derivedPushforward f

/-- The comparison of the sheaf of a module with its derived direct image is natural for maps in the
derived category. -/
theorem affineDirectImageUnit_natural {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B)
    {M N : ModuleCat.{u} B} {m n : ℤ} (σ : (DerivedCategory.singleFunctor (ModuleCat.{u} B) m).obj M ⟶
      (DerivedCategory.singleFunctor (ModuleCat.{u} B) n).obj N) :
    affineDirectImageUnit φ m M ≫ R[Spec.map (CommRingCat.ofHom φ)].map (tildeDerivedMap σ) =
      tildeDerivedMap (((ModuleCat.restrictScalars φ).mapDerivedCategorySingleFunctor m).inv.app M ≫
        (ModuleCat.restrictScalars φ).mapDerivedCategory.map σ ≫
          ((ModuleCat.restrictScalars φ).mapDerivedCategorySingleFunctor n).hom.app N) ≫
        affineDirectImageUnit φ n N := by
  let Rs : ModuleCat.{u} B ⥤ ModuleCat.{u} A := ModuleCat.restrictScalars φ
  let TA : ModuleCat.{u} A ⥤ Scheme.Modules (Spec (CommRingCat.of A)) :=
    tilde.functor (CommRingCat.of A)
  let TB : ModuleCat.{u} B ⥤ Scheme.Modules (Spec (CommRingCat.of B)) :=
    tilde.functor (CommRingCat.of B)
  let f : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of A) :=
    Spec.map (CommRingCat.ofHom φ)
  let P : Scheme.Modules (Spec (CommRingCat.of B)) ⥤
      Scheme.Modules (Spec (CommRingCat.of A)) := Scheme.Modules.pushforward f
  let Rf : DerivedCategory (Scheme.Modules (Spec (CommRingCat.of B))) ⥤
      DerivedCategory (Scheme.Modules (Spec (CommRingCat.of A))) :=
    Stacks.Duality.derivedPushforward f
  let QmodB : CochainComplex (ModuleCat.{u} B) ℤ ⥤ DerivedCategory (ModuleCat.{u} B) :=
    DerivedCategory.Q (C := ModuleCat.{u} B)
  let QmodA : CochainComplex (ModuleCat.{u} A) ℤ ⥤ DerivedCategory (ModuleCat.{u} A) :=
    DerivedCategory.Q (C := ModuleCat.{u} A)
  let QShB : CochainComplex (Scheme.Modules (Spec (CommRingCat.of B))) ℤ ⥤
      DerivedCategory (Scheme.Modules (Spec (CommRingCat.of B))) :=
    DerivedCategory.Q (C := Scheme.Modules (Spec (CommRingCat.of B)))
  let QShA : CochainComplex (Scheme.Modules (Spec (CommRingCat.of A))) ℤ ⥤
      DerivedCategory (Scheme.Modules (Spec (CommRingCat.of A))) :=
    DerivedCategory.Q (C := Scheme.Modules (Spec (CommRingCat.of A)))
  letI : TA.Additive := tildeAdditive A
  letI : Limits.PreservesFiniteLimits TA := preservesFiniteLimits_tildeFunctor
  letI : TA.IsLeftAdjoint := (tilde.adjunction (R := CommRingCat.of A)).isLeftAdjoint
  letI : Limits.PreservesFiniteColimits TA := inferInstance
  letI : TB.Additive := tildeAdditive B
  letI : Limits.PreservesFiniteLimits TB := preservesFiniteLimits_tildeFunctor
  letI : TB.IsLeftAdjoint := (tilde.adjunction (R := CommRingCat.of B)).isLeftAdjoint
  letI : Limits.PreservesFiniteColimits TB := inferInstance
  let eTB : QmodB ⋙ TB.mapDerivedCategory ≅
      TB.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ QShB :=
    TB.mapDerivedCategoryFactors
  let F₁' : DerivedCategory (ModuleCat.{u} B) ⥤
      DerivedCategory (Scheme.Modules (Spec (CommRingCat.of A))) :=
    Rs.mapDerivedCategory ⋙ TA.mapDerivedCategory
  let F₂' : DerivedCategory (ModuleCat.{u} B) ⥤
      DerivedCategory (Scheme.Modules (Spec (CommRingCat.of A))) :=
    TB.mapDerivedCategory ⋙ Rf
  let F₁ : CochainComplex (ModuleCat.{u} B) ℤ ⥤
      DerivedCategory (Scheme.Modules (Spec (CommRingCat.of A))) :=
    (Rs ⋙ TA).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ QShA
  let F₂ : CochainComplex (ModuleCat.{u} B) ℤ ⥤
      DerivedCategory (Scheme.Modules (Spec (CommRingCat.of A))) :=
    TB.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ QShB ⋙ Rf
  let e₁ : QmodB ⋙ F₁' ≅ F₁ := compDerivedFactorsIso Rs TA
  let e₂ : QmodB ⋙ F₂' ≅ F₂ :=
    (Functor.associator QmodB TB.mapDerivedCategory Rf).symm ≪≫
      Functor.isoWhiskerRight eTB Rf ≪≫
      Functor.associator (TB.mapHomologicalComplex (ComplexShape.up ℤ)) QShB Rf
  letI hL₁ : Localization.Lifting QmodB
      (HomologicalComplex.quasiIso (ModuleCat.{u} B) (ComplexShape.up ℤ)) F₁ F₁' := ⟨e₁⟩
  letI hL₂ : Localization.Lifting QmodB
      (HomologicalComplex.quasiIso (ModuleCat.{u} B) (ComplexShape.up ℤ)) F₂ F₂' := ⟨e₂⟩
  have hiso₁ : Localization.Lifting.iso QmodB
      (HomologicalComplex.quasiIso (ModuleCat.{u} B) (ComplexShape.up ℤ)) F₁ F₁' = e₁ := by
    dsimp only [Localization.Lifting.iso, hL₁]
  have hiso₂ : Localization.Lifting.iso QmodB
      (HomologicalComplex.quasiIso (ModuleCat.{u} B) (ComplexShape.up ℤ)) F₂ F₂' = e₂ := by
    dsimp only [Localization.Lifting.iso, hL₂]
  let natIsoRT : Rs ⋙ TA ≅ TB ⋙ P :=
    NatIso.ofComponents
      (fun X => tildeRestrictScalarsIsoPushforward (CommRingCat.ofHom φ) X)
      (fun {X Y} g => tildeRestrictScalarsIsoPushforward_natural (CommRingCat.ofHom φ) g)
  let hRT : (Rs ⋙ TA).mapHomologicalComplex (ComplexShape.up ℤ) ⟶
      (TB ⋙ P).mapHomologicalComplex (ComplexShape.up ℤ) :=
    (NatIso.mapHomologicalComplex natIsoRT (ComplexShape.up ℤ)).hom
  let τ : F₁ ⟶ F₂ :=
    Functor.whiskerRight hRT QShA ≫
      Functor.whiskerLeft (TB.mapHomologicalComplex (ComplexShape.up ℤ))
        (Scheme.Modules.rightDerivedPushforwardUnit f)
  let η : F₁' ⟶ F₂' :=
    Localization.liftNatTrans QmodB
      (HomologicalComplex.quasiIso (ModuleCat.{u} B) (ComplexShape.up ℤ))
      F₁ F₂ F₁' F₂' τ
  have hη : ∀ {M : ModuleCat.{u} B} (m : ℤ),
      η.app ((DerivedCategory.singleFunctor (ModuleCat.{u} B) m).obj M) =
        TA.mapDerivedCategory.map ((Rs.mapDerivedCategorySingleFunctor m).hom.app M) ≫
          (TA.mapDerivedCategorySingleFunctor m).hom.app (Rs.obj M) ≫
            affineDirectImageUnit φ m M ≫
              Rf.map ((TB.mapDerivedCategorySingleFunctor m).inv.app M) := by
    intro M m
    let K : CochainComplex (ModuleCat.{u} B) ℤ :=
      (HomologicalComplex.single (ModuleCat.{u} B) (ComplexShape.up ℤ) m).obj M
    let sRs := HomologicalComplex.singleMapHomologicalComplex Rs (ComplexShape.up ℤ) m
    let sTA := HomologicalComplex.singleMapHomologicalComplex TA (ComplexShape.up ℤ) m
    let sTB := HomologicalComplex.singleMapHomologicalComplex TB (ComplexShape.up ℤ) m
    let sP := HomologicalComplex.singleMapHomologicalComplex P (ComplexShape.up ℤ) m
    let sBoth := HomologicalComplex.singleMapHomologicalComplex (Rs ⋙ TA) (ComplexShape.up ℤ) m
    let isoTC := tildeRestrictScalarsIsoPushforward (CommRingCat.ofHom φ) M
    let αm : (HomologicalComplex.single (Scheme.Modules (Spec (CommRingCat.of A)))
          (ComplexShape.up ℤ) m).obj (TA.obj (Rs.obj M)) ⟶
        (P.mapHomologicalComplex (ComplexShape.up ℤ)).obj
          ((HomologicalComplex.single (Scheme.Modules (Spec (CommRingCat.of B)))
            (ComplexShape.up ℤ) m).obj (TB.obj M)) :=
      (HomologicalComplex.single (Scheme.Modules (Spec (CommRingCat.of A)))
          (ComplexShape.up ℤ) m).map isoTC.hom ≫ sP.inv.app (TB.obj M)
    let KshB : CochainComplex (Scheme.Modules (Spec (CommRingCat.of B))) ℤ :=
      (HomologicalComplex.single (Scheme.Modules (Spec (CommRingCat.of B)))
        (ComplexShape.up ℤ) m).obj (TB.obj M)
    change η.app (QmodB.obj K) = _
    rw [Localization.liftNatTrans_app, hiso₁, hiso₂]
    have he1 : e₁.hom.app K =
        TA.mapDerivedCategory.map ((Rs.mapDerivedCategorySingleFunctor m).hom.app M) ≫
          (TA.mapDerivedCategorySingleFunctor m).hom.app (Rs.obj M) ≫
            inv (QShA.map (sBoth.hom.app M)) := by
      simpa [K, sBoth, e₁] using compDerivedFactorsIso_hom_app_single (F := Rs) (G := TA) m M
    have hτ : τ.app K =
        QShA.map (hRT.app K) ≫
          (Scheme.Modules.rightDerivedPushforwardUnit f).app
            ((TB.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) := by
      simp [τ, Functor.whiskerRight_app, Functor.whiskerLeft_app]
    have he2 : e₂.inv.app K = Rf.map (eTB.inv.app K) := by
      simp [e₂, eTB]
      exact Category.id_comp _
    rw [he1, hτ, he2]
    have htB : (TB.mapDerivedCategorySingleFunctor m).hom.app M =
        eTB.hom.app K ≫ QShB.map (sTB.hom.app M) := by
      simp only [Functor.comp_obj, Functor.mapDerivedCategorySingleFunctor,
        DerivedCategory.singleFunctorIsoCompQ, Functor.isoWhiskerRight_refl,
        Functor.isoWhiskerLeft_refl, Iso.refl_symm, Iso.refl_trans, Iso.trans_hom,
        Functor.isoWhiskerLeft_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom, Iso.refl_hom,
        NatTrans.comp_app, Functor.associator_hom_app, Functor.whiskerLeft_app,
        Functor.associator_inv_app, DerivedCategory.Q_obj_single_obj, Functor.whiskerRight_app,
        NatTrans.id_app, Category.comp_id, Category.id_comp]
      exact Category.id_comp _
    have htBinv : (TB.mapDerivedCategorySingleFunctor m).inv.app M =
        inv (QShB.map (sTB.hom.app M)) ≫ eTB.inv.app K := by
      have hf : inv ((TB.mapDerivedCategorySingleFunctor m).hom.app M) =
          (TB.mapDerivedCategorySingleFunctor m).inv.app M :=
        IsIso.inv_eq_of_inv_hom_id
          (Iso.inv_hom_id_app (TB.mapDerivedCategorySingleFunctor m) M)
      rw [← hf]
      apply IsIso.inv_eq_of_hom_inv_id
      have hcomp :
          (eTB.hom.app K ≫ QShB.map (sTB.hom.app M)) ≫
              (inv (QShB.map (sTB.hom.app M)) ≫ eTB.inv.app K) = 𝟙 _ := by
        calc
          (eTB.hom.app K ≫ QShB.map (sTB.hom.app M)) ≫
                (inv (QShB.map (sTB.hom.app M)) ≫ eTB.inv.app K)
              = eTB.hom.app K ≫
                  ((QShB.map (sTB.hom.app M) ≫ inv (QShB.map (sTB.hom.app M))) ≫
                    eTB.inv.app K) := by
                simp only [Category.assoc]
          _ = eTB.hom.app K ≫ eTB.inv.app K := by
                rw [IsIso.hom_inv_id, Category.id_comp]
          _ = 𝟙 _ := Iso.hom_inv_id_app eTB K
      rwa [htB]
    have hchain :
        hRT.app K ≫ (P.mapHomologicalComplex (ComplexShape.up ℤ)).map (sTB.hom.app M) =
          sBoth.hom.app M ≫ αm := by
      have hnat := Stacks.HomologicalComplex.singleMapHomologicalComplex_natTrans
        (c := ComplexShape.up ℤ) (F := Rs ⋙ TA) (G := TB ⋙ P) natIsoRT.hom m M
      have hcomp := Stacks.HomologicalComplex.singleMapHomologicalComplex_comp
        (c := ComplexShape.up ℤ) (F := TB) (G := P) m M
      have hnat' := hnat
      rw [← hcomp] at hnat'
      have hrt_app : natIsoRT.hom.app M = isoTC.hom := rfl
      have hX :
          ((NatTrans.mapHomologicalComplex natIsoRT.hom (ComplexShape.up ℤ)).app
              ((HomologicalComplex.single (ModuleCat B) (ComplexShape.up ℤ) m).obj M) ≫
            (P.mapHomologicalComplex (ComplexShape.up ℤ)).map
              ((HomologicalComplex.singleMapHomologicalComplex TB (ComplexShape.up ℤ) m).hom.app M)) ≫
            (HomologicalComplex.singleMapHomologicalComplex P (ComplexShape.up ℤ) m).hom.app
              (TB.obj M) =
          (HomologicalComplex.singleMapHomologicalComplex (Rs ⋙ TA) (ComplexShape.up ℤ) m).hom.app M ≫
            (HomologicalComplex.single (Scheme.Modules (Spec (CommRingCat.of A)))
              (ComplexShape.up ℤ) m).map isoTC.hom := by
        have h := hnat'
        rw [hrt_app] at h
        rw [Category.assoc]
        exact h
      have hsp : sP.hom.app (TB.obj M) ≫ sP.inv.app (TB.obj M) = 𝟙 _ :=
        Iso.hom_inv_id_app sP (TB.obj M)
      calc
        hRT.app K ≫ (P.mapHomologicalComplex (ComplexShape.up ℤ)).map (sTB.hom.app M)
            = ((hRT.app K ≫ (P.mapHomologicalComplex (ComplexShape.up ℤ)).map
                  (sTB.hom.app M)) ≫ sP.hom.app (TB.obj M)) ≫ sP.inv.app (TB.obj M) := by
                rw [Category.assoc, hsp]
                exact (Category.comp_id _).symm
        _ = (sBoth.hom.app M ≫
              (HomologicalComplex.single (Scheme.Modules (Spec (CommRingCat.of A)))
                (ComplexShape.up ℤ) m).map isoTC.hom) ≫ sP.inv.app (TB.obj M) := by
                exact congrArg (fun z => z ≫ sP.inv.app (TB.obj M)) hX
        _ = sBoth.hom.app M ≫ αm := rfl
    have hunit := (Scheme.Modules.rightDerivedPushforwardUnit f).naturality (sTB.hom.app M)
    have hunit' :
        QShA.map ((P.mapHomologicalComplex (ComplexShape.up ℤ)).map (sTB.hom.app M)) ≫
            (Scheme.Modules.rightDerivedPushforwardUnit f).app KshB =
          (Scheme.Modules.rightDerivedPushforwardUnit f).app
              ((TB.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≫
            Rf.map (QShB.map (sTB.hom.app M)) := by
      simpa [KshB, Functor.comp_map] using hunit
    have hUD : affineDirectImageUnit φ m M =
        QShA.map αm ≫
          (Scheme.Modules.rightDerivedPushforwardUnit f).app KshB := by
      rw [affineDirectImageUnit_eq_map φ m M]
      rfl
    have hfix : inv (QShA.map (sBoth.hom.app M)) ≫
        QShA.map (hRT.app K) ≫ QShA.map ((P.mapHomologicalComplex (ComplexShape.up ℤ)).map
          (sTB.hom.app M)) = QShA.map αm := by
      have hQ : QShA.map (hRT.app K) ≫
            QShA.map ((P.mapHomologicalComplex (ComplexShape.up ℤ)).map (sTB.hom.app M)) =
          QShA.map (sBoth.hom.app M) ≫ QShA.map αm := by
        have := congrArg QShA.map hchain
        simpa only [Functor.map_comp] using this
      rw [hQ, ← Category.assoc, IsIso.inv_hom_id]
      exact Category.id_comp _
    have hcancel : QShA.map ((P.mapHomologicalComplex (ComplexShape.up ℤ)).map (sTB.hom.app M)) ≫
        ((Scheme.Modules.rightDerivedPushforwardUnit f).app KshB ≫
          Rf.map (inv (QShB.map (sTB.hom.app M)))) =
        (Scheme.Modules.rightDerivedPushforwardUnit f).app
          ((TB.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) := by
      have hc : Rf.map (QShB.map (sTB.hom.app M)) ≫
          Rf.map (inv (QShB.map (sTB.hom.app M))) = 𝟙 _ := by
        rw [← CategoryTheory.Functor.map_comp]
        simp only [IsIso.hom_inv_id, CategoryTheory.Functor.map_id]
      rw [← Category.assoc, hunit']
      simp only [Category.assoc]
      rw [hc]
      exact Category.comp_id _
    have hinner :
        inv (QShA.map (sBoth.hom.app M)) ≫ QShA.map (hRT.app K) ≫
            (Scheme.Modules.rightDerivedPushforwardUnit f).app
              ((TB.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≫
            Rf.map (eTB.inv.app K) =
          affineDirectImageUnit φ m M ≫
            Rf.map ((TB.mapDerivedCategorySingleFunctor m).inv.app M) := by
      rw [hUD, htBinv, Functor.map_comp]
      simp only [Category.assoc]
      rw [← hfix]
      simp only [Category.assoc]
      rw [← hcancel]
      simp only [Category.assoc]
    simp only [Category.assoc]
    rw [hinner]
  have hd : ∀ {M : ModuleCat.{u} B} (m : ℤ),
      let d : F₁'.obj ((DerivedCategory.singleFunctor (ModuleCat.{u} B) m).obj M) ≅
          (DerivedCategory.singleFunctor (Scheme.Modules (Spec (CommRingCat.of A))) m).obj
            (TA.obj (Rs.obj M)) :=
        Iso.trans (TA.mapDerivedCategory.mapIso ((Rs.mapDerivedCategorySingleFunctor m).app M))
          ((TA.mapDerivedCategorySingleFunctor m).app (Rs.obj M))
      d.hom = TA.mapDerivedCategory.map ((Rs.mapDerivedCategorySingleFunctor m).hom.app M) ≫
          (TA.mapDerivedCategorySingleFunctor m).hom.app (Rs.obj M) ∧
      (d.inv = (TA.mapDerivedCategorySingleFunctor m).inv.app (Rs.obj M) ≫
          TA.mapDerivedCategory.map ((Rs.mapDerivedCategorySingleFunctor m).inv.app M)) := by
    intro M m
    constructor <;> rfl
  have hnatη := η.naturality σ
  have hnatη' : TA.mapDerivedCategory.map (Rs.mapDerivedCategory.map σ) ≫
      η.app ((DerivedCategory.singleFunctor (ModuleCat.{u} B) n).obj N) =
      η.app ((DerivedCategory.singleFunctor (ModuleCat.{u} B) m).obj M) ≫
        Rf.map (TB.mapDerivedCategory.map σ) := by
    simpa [F₁', F₂', Functor.comp_map] using hnatη
  have hm := hη (M := M) m
  have hn := hη (M := N) n
  let dm : F₁'.obj ((DerivedCategory.singleFunctor (ModuleCat.{u} B) m).obj M) ≅
      (DerivedCategory.singleFunctor (Scheme.Modules (Spec (CommRingCat.of A))) m).obj
        (TA.obj (Rs.obj M)) :=
    Iso.trans (TA.mapDerivedCategory.mapIso ((Rs.mapDerivedCategorySingleFunctor m).app M))
      ((TA.mapDerivedCategorySingleFunctor m).app (Rs.obj M))
  let dn : F₁'.obj ((DerivedCategory.singleFunctor (ModuleCat.{u} B) n).obj N) ≅
      (DerivedCategory.singleFunctor (Scheme.Modules (Spec (CommRingCat.of A))) n).obj
        (TA.obj (Rs.obj N)) :=
    Iso.trans (TA.mapDerivedCategory.mapIso ((Rs.mapDerivedCategorySingleFunctor n).app N))
      ((TA.mapDerivedCategorySingleFunctor n).app (Rs.obj N))
  have hdm : dm.hom = TA.mapDerivedCategory.map
      ((Rs.mapDerivedCategorySingleFunctor m).hom.app M) ≫
        (TA.mapDerivedCategorySingleFunctor m).hom.app (Rs.obj M) :=
    (hd (M := M) m).1
  have hdn : dn.hom = TA.mapDerivedCategory.map
      ((Rs.mapDerivedCategorySingleFunctor n).hom.app N) ≫
        (TA.mapDerivedCategorySingleFunctor n).hom.app (Rs.obj N) :=
    (hd (M := N) n).1
  have hdmi : dm.inv = (TA.mapDerivedCategorySingleFunctor m).inv.app (Rs.obj M) ≫
      TA.mapDerivedCategory.map ((Rs.mapDerivedCategorySingleFunctor m).inv.app M) :=
    (hd (M := M) m).2
  have hdni : dn.inv = (TA.mapDerivedCategorySingleFunctor n).inv.app (Rs.obj N) ≫
      TA.mapDerivedCategory.map ((Rs.mapDerivedCategorySingleFunctor n).inv.app N) :=
    (hd (M := N) n).2
  have hηm : dm.inv ≫ η.app ((DerivedCategory.singleFunctor (ModuleCat.{u} B) m).obj M) =
      affineDirectImageUnit φ m M ≫
        Rf.map ((TB.mapDerivedCategorySingleFunctor m).inv.app M) := by
    calc
      dm.inv ≫ η.app ((DerivedCategory.singleFunctor (ModuleCat.{u} B) m).obj M)
          = dm.inv ≫
              (TA.mapDerivedCategory.map ((Rs.mapDerivedCategorySingleFunctor m).hom.app M) ≫
                (TA.mapDerivedCategorySingleFunctor m).hom.app (Rs.obj M) ≫
                  affineDirectImageUnit φ m M ≫
                    Rf.map ((TB.mapDerivedCategorySingleFunctor m).inv.app M)) := by
            rw [hm]
      _ = (dm.inv ≫ dm.hom) ≫
            affineDirectImageUnit φ m M ≫
              Rf.map ((TB.mapDerivedCategorySingleFunctor m).inv.app M) := by
            rw [hdm]
            simp only [Category.assoc]
      _ = affineDirectImageUnit φ m M ≫
            Rf.map ((TB.mapDerivedCategorySingleFunctor m).inv.app M) := by
            rw [Iso.inv_hom_id]
            exact Category.id_comp _
  have hηn : η.app ((DerivedCategory.singleFunctor (ModuleCat.{u} B) n).obj N) ≫
      Rf.map ((TB.mapDerivedCategorySingleFunctor n).hom.app N) =
      dn.hom ≫ affineDirectImageUnit φ n N := by
    have hcancel' :
        Rf.map ((TB.mapDerivedCategorySingleFunctor n).inv.app N) ≫
            Rf.map ((TB.mapDerivedCategorySingleFunctor n).hom.app N) =
          𝟙 (Rf.obj ((DerivedCategory.singleFunctor (Scheme.Modules (Spec (CommRingCat.of B))) n).obj
            ((tilde.functor (CommRingCat.of B)).obj N))) := by
      rw [← CategoryTheory.Functor.map_comp, Iso.inv_hom_id_app]
      exact CategoryTheory.Functor.map_id _ _
    calc
      η.app ((DerivedCategory.singleFunctor (ModuleCat.{u} B) n).obj N) ≫
          Rf.map ((TB.mapDerivedCategorySingleFunctor n).hom.app N)
          = (TA.mapDerivedCategory.map ((Rs.mapDerivedCategorySingleFunctor n).hom.app N) ≫
              (TA.mapDerivedCategorySingleFunctor n).hom.app (Rs.obj N) ≫
                affineDirectImageUnit φ n N ≫
                  Rf.map ((TB.mapDerivedCategorySingleFunctor n).inv.app N)) ≫
              Rf.map ((TB.mapDerivedCategorySingleFunctor n).hom.app N) := by
            rw [hn]
      _ = (TA.mapDerivedCategory.map ((Rs.mapDerivedCategorySingleFunctor n).hom.app N) ≫
              (TA.mapDerivedCategorySingleFunctor n).hom.app (Rs.obj N)) ≫
            affineDirectImageUnit φ n N := by
            simp only [Category.assoc]
            rw [hcancel']
            rw [Category.comp_id (affineDirectImageUnit φ n N)]
      _ = dn.hom ≫ affineDirectImageUnit φ n N := by
            rw [hdn]
  -- the main calculation
  rw [tildeDerivedMap_eq σ]
  have hR : tildeDerivedMap
      (((ModuleCat.restrictScalars φ).mapDerivedCategorySingleFunctor m).inv.app M ≫
        (ModuleCat.restrictScalars φ).mapDerivedCategory.map σ ≫
          ((ModuleCat.restrictScalars φ).mapDerivedCategorySingleFunctor n).hom.app N) =
      dm.inv ≫ TA.mapDerivedCategory.map (Rs.mapDerivedCategory.map σ) ≫ dn.hom := by
    rw [tildeDerivedMap_eq]
    rw [hdmi, hdn]
    simp only [Functor.map_comp, Category.assoc]
    rfl
  rw [hR]
  simp only [Functor.map_comp]
  have hchainFinal :
      affineDirectImageUnit φ m M ≫
          (Rf.map ((TB.mapDerivedCategorySingleFunctor m).inv.app M) ≫
            Rf.map (TB.mapDerivedCategory.map σ) ≫
            Rf.map ((TB.mapDerivedCategorySingleFunctor n).hom.app N)) =
        dm.inv ≫ TA.mapDerivedCategory.map (Rs.mapDerivedCategory.map σ) ≫ dn.hom ≫
          affineDirectImageUnit φ n N := by
    calc
      affineDirectImageUnit φ m M ≫
          (Rf.map ((TB.mapDerivedCategorySingleFunctor m).inv.app M) ≫
            Rf.map (TB.mapDerivedCategory.map σ) ≫
            Rf.map ((TB.mapDerivedCategorySingleFunctor n).hom.app N))
          = (dm.inv ≫ η.app ((DerivedCategory.singleFunctor (ModuleCat.{u} B) m).obj M)) ≫
              (Rf.map (TB.mapDerivedCategory.map σ) ≫
                Rf.map ((TB.mapDerivedCategorySingleFunctor n).hom.app N)) := by
            rw [← Category.assoc, ← hηm]
      _ = dm.inv ≫
            (η.app ((DerivedCategory.singleFunctor (ModuleCat.{u} B) m).obj M) ≫
              Rf.map (TB.mapDerivedCategory.map σ)) ≫
            Rf.map ((TB.mapDerivedCategorySingleFunctor n).hom.app N) := by
            simp only [Category.assoc]
      _ = dm.inv ≫
            (TA.mapDerivedCategory.map (Rs.mapDerivedCategory.map σ) ≫
              η.app ((DerivedCategory.singleFunctor (ModuleCat.{u} B) n).obj N)) ≫
            Rf.map ((TB.mapDerivedCategorySingleFunctor n).hom.app N) := by
            rw [hnatη']
      _ = dm.inv ≫ TA.mapDerivedCategory.map (Rs.mapDerivedCategory.map σ) ≫
            (η.app ((DerivedCategory.singleFunctor (ModuleCat.{u} B) n).obj N) ≫
              Rf.map ((TB.mapDerivedCategorySingleFunctor n).hom.app N)) := by
            simp only [Category.assoc]
      _ = dm.inv ≫ TA.mapDerivedCategory.map (Rs.mapDerivedCategory.map σ) ≫ dn.hom ≫
            affineDirectImageUnit φ n N := by
            rw [hηn]
  simpa only [Category.assoc] using hchainFinal

end HodgeAtoms

