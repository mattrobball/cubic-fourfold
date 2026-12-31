module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.smooth_restriction_composition
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.smooth_restriction_affine
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.smooth_section_pair_cover
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.laws
import StacksFrontier.AlgebraicGeometry.Spaces.AffineChartwiseIsomorphismDetection

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans IsMulCommutative

namespace HodgeAtoms.Stack

universe u



local notation "Small" X:max => AlgebraicSpaceEtaleObject (StackInGroupoids.toSchPseudofunctor X) @Etale
local notation "Lisse" X:max => AlgebraicSpaceEtaleObject (StackInGroupoids.toSchPseudofunctor X) @Smooth

variable {P X Z : StackInGroupoids.{u}}
  (p : P.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
  (q : X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
  (hq : IsRepresentableWith (HoldsViaSome @Smooth) q)
  (hpq : IsRepresentableWith (HoldsViaSome @Smooth) (p ≫ q))
  (hX : IsDeligneMumford X) (hP : IsDeligneMumford P)

attribute [local irreducible] Sheaf.modulePullback
  Sheaf.moduleDirectImage inducedEtaleRingedToposMorphism

/-- Evaluation of a composite with a direct image on a specified section. -/
theorem etaleSectionPullback_transpose_eval
    {N : DifferentialStackModules X} {A B : DifferentialStackModules P}
    (t : A ⟶ B)
    (w : N ⟶ (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism p hX hP)).obj A)
    (v : N ⟶ (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism p hX hP)).obj B)
    (hv : v = w ≫ (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism p hX hP)).map t)
    (U : Small X) (W : Small P) (s : (sectionPairPresheaf p U hX hP).obj (op W))
    (x : N.val.obj (op U)) (y : A.val.obj (op W))
    (hy : y = etaleEvalPub p hX hP (P := A) w U W s x) :
    t.val.app (op W) y = etaleEvalPub p hX hP (P := B) v U W s x :=
  (congrArg (fun a : A.val.obj (op W) => t.val.app (op W) a) hy).trans
    (etaleEvalPub_naturality_pub p hX hP (M := N) (N := N) (P := A) (Q := B)
      (𝟙 N) t w v ((Category.id_comp v).trans hv) U W s x).symm

/-- Test a candidate pullback comparison by its adjoint on section pairs. -/
theorem smoothRestriction_isIso_of_adjunct
    (M : SheafOfModules.{u + 1} (chartStructureSheaf Z.toSchPseudofunctor @Smooth))
    (hM : M.IsQuasicoherent)
    (hF : ((smoothAtlasModuleRestriction q hq hX).choose.obj M).IsQuasicoherent)
    (t : (Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
        (structureSheafCommRing P.toSchPseudofunctor) (inducedEtaleRingedToposMorphism p hX hP)).obj
          ((smoothAtlasModuleRestriction q hq hX).choose.obj M) ⟶
      (smoothAtlasModuleRestriction (p ≫ q) hpq hP).choose.obj M)
    (w : ((smoothAtlasModuleRestriction q hq hX).choose.obj M) ⟶
      (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism p hX hP)).obj ((Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
          (structureSheafCommRing P.toSchPseudofunctor)
          (inducedEtaleRingedToposMorphism p hX hP)).obj ((smoothAtlasModuleRestriction q hq hX).choose.obj M)))
    (v : ((smoothAtlasModuleRestriction q hq hX).choose.obj M) ⟶
      (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism p hX hP)).obj ((smoothAtlasModuleRestriction (p ≫ q) hpq hP).choose.obj M))
    (heq : v = w ≫ (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism p hX hP)).map t)
    (hw : ∀ (U : Small X) (W : Small P)
        (s : (sectionPairPresheaf p U hX hP).obj (op W))
        (x : ((smoothAtlasModuleRestriction q hq hX).choose.obj M).val.obj (op U)),
        etaleSectionPullbackPub p hX hP ((smoothAtlasModuleRestriction q hq hX).choose.obj M) U W s x =
          etaleEvalPub p hX hP (M := ((smoothAtlasModuleRestriction q hq hX).choose.obj M))
            (P := ((Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
          (structureSheafCommRing P.toSchPseudofunctor)
          (inducedEtaleRingedToposMorphism p hX hP)).obj ((smoothAtlasModuleRestriction q hq hX).choose.obj M))) w U W s x)
    (hv : ∀ (U : Small X) (W : Small P)
        (s : (sectionPairPresheaf p U hX hP).obj (op W))
        (x : ((smoothAtlasModuleRestriction q hq hX).choose.obj M).val.obj (op U)),
        let α : smoothChart (p ≫ q) hpq W ⟶ smoothChart q hq U :=
          ⟨s.1, (Bicategory.associator W.v p q).symm ≪≫
            Bicategory.whiskerRightIso s.2.symm q ≪≫
              Bicategory.associator (HodgeAtoms.Stack.ofPresheafHom s.1.hom) U.v q⟩
        smoothRestrictionSectionEquiv (p ≫ q) hpq hP M W
          (etaleEvalPub p hX hP (M := ((smoothAtlasModuleRestriction q hq hX).choose.obj M))
            (P := ((smoothAtlasModuleRestriction (p ≫ q) hpq hP).choose.obj M)) v U W s x) =
          M.val.map α.op (smoothRestrictionSectionEquiv q hq hX M U x)) :
    IsIso t := by
  let F := (smoothAtlasModuleRestriction q hq hX).choose
  refine Stacks.SheafOfModules.isIso_of_hasEnoughObjects_bijective_val_app t
    (affineSectionPair_hasEnoughObjects p hX hP) ?_
  intro W hW
  obtain ⟨hW, U, hU, ⟨s⟩⟩ := hW
  let α : smoothChart (p ≫ q) hpq W ⟶ smoothChart q hq U :=
    ⟨s.1, (Bicategory.associator W.v p q).symm ≪≫
      Bicategory.whiskerRightIso s.2.symm q ≪≫
        Bicategory.associator (HodgeAtoms.Stack.ofPresheafHom s.1.hom) U.v q⟩
  have ht (x : (F.obj M).val.obj (op U)) :
      smoothRestrictionSectionEquiv (p ≫ q) hpq hP M W
        (t.val.app (op W) (etaleSectionPullbackPub p hX hP (F.obj M) U W s x)) =
        M.val.map α.op (smoothRestrictionSectionEquiv q hq hX M U x) := by
    let B := (smoothAtlasModuleRestriction (p ≫ q) hpq hP).choose.obj M
    let A := (Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing P.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism p hX hP)).obj (F.obj M)
    have ev₀ := etaleSectionPullback_transpose_eval p hX hP
      (N := F.obj M) (A := A) (B := B) t
      w v heq U W s x (etaleSectionPullbackPub p hX hP (F.obj M) U W s x)
      (hw U W s x)
    exact (congrArg (smoothRestrictionSectionEquiv (p ≫ q) hpq hP M W) ev₀).trans
      (hv U W s x)
  exact smoothRestriction_affine_bijective p q hq hpq hX hP M hM hF U W hU hW s α rfl t ht

end HodgeAtoms.Stack
