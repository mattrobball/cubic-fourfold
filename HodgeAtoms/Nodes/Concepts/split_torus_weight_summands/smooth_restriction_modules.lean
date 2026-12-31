module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.smooth_restriction_composition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.smooth_restriction_adjunct
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.smooth_comparison_eval
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.smooth_atlas_module_restriction_qcoh
import StacksFrontier.LinearAlgebra.ExteriorPower.SemilinearDerived

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans IsMulCommutative

namespace HodgeAtoms.Stack

universe u

/-- Test the component of a whiskered adjoint by its unit equation. -/
theorem isIso_whiskered_adjunct_of_unit
    {C D E : Type*} [Category C] [Category D] [Category E]
    {L : D ⥤ E} {R : E ⥤ D} (adj : L ⊣ R)
    {F : C ⥤ D} {H : C ⥤ E} (ν : F ⟶ H ⋙ R) (M : C)
    (P : (F.obj M ⟶ R.obj (L.obj (F.obj M))) → Prop)
    (Q : (F.obj M ⟶ R.obj (H.obj M)) → Prop)
    (hw : P (adj.unit.app (F.obj M))) (hv : Q (ν.app M))
    (h : ∀ (t : L.obj (F.obj M) ⟶ H.obj M) (w : F.obj M ⟶ R.obj (L.obj (F.obj M)))
       (v : F.obj M ⟶ R.obj (H.obj M)), v = w ≫ R.map t → P w → Q v → IsIso t) :
    IsIso ((((adj.whiskerRight C).homEquiv F H).symm ν).app M) := by
  rw [Stacks.CategoryTheory.Adjunction.whiskerRight_homEquiv_symm_app]
  refine h _ _ _ ?_ hw hv
  exact ((adj.homEquiv (F.obj M) (H.obj M)).apply_symm_apply (ν.app M)).symm.trans
    (adj.homEquiv_apply _ _ _)

attribute [local irreducible] Sheaf.modulePullback Sheaf.modulePullbackDirectImageAdjunction
  Sheaf.moduleDirectImage inducedEtaleRingedToposMorphism

local notation "Small" X:max => AlgebraicSpaceEtaleObject (StackInGroupoids.toSchPseudofunctor X) @Etale
local notation "Lisse" X:max => AlgebraicSpaceEtaleObject (StackInGroupoids.toSchPseudofunctor X) @Smooth

variable {P X Z : StackInGroupoids.{u}}
  (p : P.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
  (q : X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
  (hq : IsRepresentableWith (HoldsViaSome @Smooth) q)
  (hpq : IsRepresentableWith (HoldsViaSome @Smooth) (p ≫ q))
  (hX : IsDeligneMumford X) (hP : IsDeligneMumford P)

/-- The adjoint of the section-pair map is invertible on quasi-coherent modules. -/
theorem smoothRestrictionComposition_eta_isIso_of_isQuasicoherent
    (M : SheafOfModules.{u + 1} (chartStructureSheaf Z.toSchPseudofunctor @Smooth))
    (hM : M.IsQuasicoherent) :
    IsIso ((((Sheaf.modulePullbackDirectImageAdjunction
        (structureSheafCommRing X.toSchPseudofunctor)
        (structureSheafCommRing P.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism p hX hP)).whiskerRight
        (SheafOfModules.{u + 1} (chartStructureSheaf Z.toSchPseudofunctor @Smooth))).homEquiv
        (smoothAtlasModuleRestriction q hq hX).choose
        (smoothAtlasModuleRestriction (p ≫ q) hpq hP).choose |>.symm
      (smoothRestrictionComposition_exists p q hq hpq hX hP).choose).app M) := by
  have hw := etaleSectionPullback_apply p hX hP ((smoothAtlasModuleRestriction q hq hX).choose.obj M)
  have hv := smoothRestrictionComposition_eval p q hq hpq hX hP M
  have ht := smoothRestriction_isIso_of_adjunct p q hq hpq hX hP M hM
    (smoothAtlasModuleRestriction_preserves_isQuasicoherent q hq hX M hM)
  have iso := isIso_whiskered_adjunct_of_unit
    (L := Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing P.toSchPseudofunctor) (inducedEtaleRingedToposMorphism p hX hP))
    (R := Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism p hX hP))
    (Sheaf.modulePullbackDirectImageAdjunction
      (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing P.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism p hX hP))
    (F := (smoothAtlasModuleRestriction q hq hX).choose)
    (H := (smoothAtlasModuleRestriction (p ≫ q) hpq hP).choose)
    (smoothRestrictionComposition_exists p q hq hpq hX hP).choose M
    (fun w => ∀ (U : Small X) (W : Small P)
        (s : (sectionPairPresheaf p U hX hP).obj (op W))
        (x : ((smoothAtlasModuleRestriction q hq hX).choose.obj M).val.obj (op U)),
        etaleSectionPullbackPub p hX hP ((smoothAtlasModuleRestriction q hq hX).choose.obj M) U W s x =
          etaleEvalPub p hX hP (M := ((smoothAtlasModuleRestriction q hq hX).choose.obj M))
            (P := ((Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
          (structureSheafCommRing P.toSchPseudofunctor)
          (inducedEtaleRingedToposMorphism p hX hP)).obj ((smoothAtlasModuleRestriction q hq hX).choose.obj M))) w U W s x)
    (fun v => ∀ (U : Small X) (W : Small P)
        (s : (sectionPairPresheaf p U hX hP).obj (op W))
        (x : ((smoothAtlasModuleRestriction q hq hX).choose.obj M).val.obj (op U)),
        let α : smoothChart (p ≫ q) hpq W ⟶ smoothChart q hq U :=
          ⟨s.1, (Bicategory.associator W.v p q).symm ≪≫
            Bicategory.whiskerRightIso s.2.symm q ≪≫
              Bicategory.associator (HodgeAtoms.Stack.ofPresheafHom s.1.hom) U.v q⟩
        smoothRestrictionSectionEquiv (p ≫ q) hpq hP M W
          (etaleEvalPub p hX hP (M := ((smoothAtlasModuleRestriction q hq hX).choose.obj M))
            (P := ((smoothAtlasModuleRestriction (p ≫ q) hpq hP).choose.obj M)) v U W s x) =
          M.val.map α.op (smoothRestrictionSectionEquiv q hq hX M U x))
  refine iso ?_ ?_ ?_
  · exact hw
  · intro U W s x
    exact hv U W s x
  · exact ht

end HodgeAtoms.Stack
