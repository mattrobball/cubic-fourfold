module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.etale_pullback_basic_section
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.etale_pullback_basic_section

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Cast-evaluation is evaluation of the transported section, for a variable
module. -/
theorem etaleDirectImageCastEval_eq_cast
    {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    {A : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor))}
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (t : ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g hX hX')).obj A).val.obj
      (op V))
    (W : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
    (p : ((sectionPairFunctor g hX hX').obj V).obj.obj (op W)) :
    etaleDirectImageCastEval g hX hX' V t W p =
      (cast (inducedEtaleDirectImage_obj_eq g hX hX' A (op V)) t).hom.app (op W) p := by
  rfl

/-- Unfolding equation for `stackFiniteLocallyFree_etalePullbackBasicSection`
as a function: it evaluates `stackFiniteLocallyFree_etalePullbackBasicSectionEvalNatTrans`
at the given étale object and section pair. -/
theorem stackFiniteLocallyFree_etalePullbackBasicSection_def :
    @stackFiniteLocallyFree_etalePullbackBasicSection.{u} =
      fun {X X' : StackInGroupoids.{u}}
        (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
        (F : StackFiniteLocallyFreeModule X)
        (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
        (s : ModuleCat.sectionsSubmodule (etaleSectionsFunctor F.carrier V))
        (W : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
        (p : ((sectionPairFunctor g hX hX').obj V).obj.obj (op W)) =>
        (stackFiniteLocallyFree_etalePullbackBasicSectionEvalNatTrans g hX hX' F V s).hom.app
          (op W) p := by
  have eval_heq_of_heq :
      ∀ {X' : StackInGroupoids.{u}}
        {P Q₁ Q₂ : Sheaf (etaleTopology X'.toSchPseudofunctor) (Type (u + 1))}
        (_hQ : Q₁ = Q₂) (e₁ : P ⟶ Q₁) (e₂ : P ⟶ Q₂) (_he : HEq e₁ e₂)
        (W : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor) (p : P.obj.obj (op W)),
        HEq (e₁.hom.app (op W) p) (e₂.hom.app (op W) p) := by
    intro X' P Q₁ Q₂ hQ e₁ e₂ he W p
    cases hQ
    cases he
    exact HEq.rfl
  have sheaf_Q_eq :
      ∀ {X X' : StackInGroupoids.{u}}
        (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
        (p1 q1 : (etaleTopology X.toSchPseudofunctor).HasSheafCompose
          (forget₂ CommRingCat RingCat.{u + 1}))
        (p2 q2 : (etaleTopology X'.toSchPseudofunctor).HasSheafCompose
          (forget₂ CommRingCat RingCat.{u + 1}))
        (p3 q3 : (etaleTopology X'.toSchPseudofunctor).HasSheafCompose
          (forget AddCommGrpCat.{u + 1}))
        (p4 q4 : HasWeakSheafify (etaleTopology X'.toSchPseudofunctor) AddCommGrpCat.{u + 1})
        (p5 q5 : (etaleTopology X'.toSchPseudofunctor).WEqualsLocallyBijective
          AddCommGrpCat.{u + 1})
        (M1 : SheafOfModules.{u + 1}
          (@TauCeti.SheafOfModules.ringCatSheaf _ _ _
            (structureSheafCommRing X.toSchPseudofunctor) p1))
        (M2 : SheafOfModules.{u + 1}
          (@TauCeti.SheafOfModules.ringCatSheaf _ _ _
            (structureSheafCommRing X.toSchPseudofunctor) q1))
        (_hM : HEq M1 M2),
        (SheafOfModules.toSheaf _ ⋙
            @sheafCompose _ _ _ _ _ _ _ (forget AddCommGrpCat.{u + 1}) p3).obj
          ((@Sheaf.modulePullback _ _ _ _ _ _ p1 p2 p4 p5 _ _
              (inducedEtaleRingedToposMorphism g hX hX')).obj M1) =
        (SheafOfModules.toSheaf _ ⋙
            @sheafCompose _ _ _ _ _ _ _ (forget AddCommGrpCat.{u + 1}) q3).obj
          ((@Sheaf.modulePullback _ _ _ _ _ _ q1 q2 q4 q5 _ _
              (inducedEtaleRingedToposMorphism g hX hX')).obj M2) := by
    intro X X' g hX hX' p1 q1 p2 q2 p3 q3 p4 q4 p5 q5 M1 M2 hM
    cases Subsingleton.elim p1 q1
    cases Subsingleton.elim p2 q2
    cases Subsingleton.elim p3 q3
    cases Subsingleton.elim p4 q4
    cases Subsingleton.elim p5 q5
    cases hM
    rfl
  delta stackFiniteLocallyFree_etalePullbackBasicSection
  funext X X' g hX hX' F V s W p
  refine eq_of_heq (eval_heq_of_heq ?hQ _ _ ?he W p)
  case hQ =>
    refine sheaf_Q_eq g hX hX' _ _ _ _ _ _ _ _ _ _ _ _ ?_
    exact HEq.rfl
  case he =>
    exact HEq.rfl

/-- Unfolding equation for `stackFiniteLocallyFree_etalePullbackBasicSectionEvalNatTrans`
as a function: it transports the adjunction-unit section along the direct-image
section-pair identification. -/
theorem stackFiniteLocallyFree_etalePullbackBasicSectionEvalNatTrans_def :
    @stackFiniteLocallyFree_etalePullbackBasicSectionEvalNatTrans.{u} =
      fun {X X' : StackInGroupoids.{u}}
        (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
        (F : StackFiniteLocallyFreeModule X)
        (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
        (s : ModuleCat.sectionsSubmodule (etaleSectionsFunctor F.carrier V)) =>
        let t :=
          (((Sheaf.modulePullbackDirectImageAdjunction
                (structureSheafCommRing X.toSchPseudofunctor)
                (structureSheafCommRing X'.toSchPseudofunctor)
                (inducedEtaleRingedToposMorphism g hX hX')).unit.app
              ((SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
                (stackFiniteLocallyFree_toEtale F))).val.app (op V)
            (cast (restrictScalars_etale_obj_eq hX F (op V)).symm
              (stackFiniteLocallyFree_toEtaleSection F (op V) s)))
        cast (inducedEtaleDirectImage_obj_eq g hX hX'
            ((Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism g hX hX')).obj
              ((SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
                (stackFiniteLocallyFree_toEtale F)))
            (op V)) t := by
  have cast_heq_of_heq :
      ∀ {α₁ β₁ α₂ β₂ : Type (u + 1)} (h₁ : α₁ = β₁) (h₂ : α₂ = β₂)
        (t₁ : α₁) (t₂ : α₂), HEq t₁ t₂ → HEq (cast h₁ t₁) (cast h₂ t₂) := by
    intro α₁ β₁ α₂ β₂ h₁ h₂ t₁ t₂ ht
    exact (cast_heq h₁ t₁).trans (ht.trans (cast_heq h₂ t₂).symm)
  have unit_app_heq :
      ∀ {X X' : StackInGroupoids.{u}}
        (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
        (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
        (p1 q1 : (etaleTopology X.toSchPseudofunctor).HasSheafCompose
          (forget₂ CommRingCat RingCat.{u + 1}))
        (p2 q2 : (etaleTopology X'.toSchPseudofunctor).HasSheafCompose
          (forget₂ CommRingCat RingCat.{u + 1}))
        (p4 q4 : HasWeakSheafify (etaleTopology X'.toSchPseudofunctor) AddCommGrpCat.{u + 1})
        (p5 q5 : (etaleTopology X'.toSchPseudofunctor).WEqualsLocallyBijective
          AddCommGrpCat.{u + 1})
        (M1 : SheafOfModules.{u + 1}
          (@TauCeti.SheafOfModules.ringCatSheaf _ _ _
            (structureSheafCommRing X.toSchPseudofunctor) p1))
        (M2 : SheafOfModules.{u + 1}
          (@TauCeti.SheafOfModules.ringCatSheaf _ _ _
            (structureSheafCommRing X.toSchPseudofunctor) q1))
        (_hM : HEq M1 M2)
        (s1 : M1.val.obj (op V)) (s2 : M2.val.obj (op V)) (_hs : HEq s1 s2),
        HEq
          (((@Sheaf.modulePullbackDirectImageAdjunction _ _ _ _ _ _ p1 p2 p4 p5
              (structureSheafCommRing X.toSchPseudofunctor)
              (structureSheafCommRing X'.toSchPseudofunctor)
              (inducedEtaleRingedToposMorphism g hX hX')).unit.app M1).val.app (op V) s1)
          (((@Sheaf.modulePullbackDirectImageAdjunction _ _ _ _ _ _ q1 q2 q4 q5
              (structureSheafCommRing X.toSchPseudofunctor)
              (structureSheafCommRing X'.toSchPseudofunctor)
              (inducedEtaleRingedToposMorphism g hX hX')).unit.app M2).val.app (op V) s2) := by
    intro X X' g hX hX' V p1 q1 p2 q2 p4 q4 p5 q5 M1 M2 hM s1 s2 hs
    cases Subsingleton.elim p1 q1
    cases Subsingleton.elim p2 q2
    cases Subsingleton.elim p4 q4
    cases Subsingleton.elim p5 q5
    cases hM
    cases hs
    exact HEq.rfl
  delta stackFiniteLocallyFree_etalePullbackBasicSectionEvalNatTrans
  funext X X' g hX hX' F V s
  refine eq_of_heq (cast_heq_of_heq _ _ _ _ ?ht)
  case ht =>
    refine unit_app_heq g hX hX' V _ _ _ _ _ _ _ _ _ _ ?hM _ _ ?hs
    · exact HEq.rfl
    · exact (cast_heq _ _).trans (cast_heq _ _).symm

end HodgeAtoms.Stack
