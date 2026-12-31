module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.smooth_restriction_composition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.laws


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

/-- The section-pair formula expressed using evaluation of the direct image. -/
theorem smoothRestrictionComposition_eval
    (M : SheafOfModules.{u + 1} (chartStructureSheaf Z.toSchPseudofunctor @Smooth))
    (U : Small X) (W : Small P) (s : (sectionPairPresheaf p U hX hP).obj (op W))
    (x : ((smoothAtlasModuleRestriction q hq hX).choose.obj M).val.obj (op U)) :
    let α : smoothChart (p ≫ q) hpq W ⟶ smoothChart q hq U :=
      ⟨s.1, (Bicategory.associator W.v p q).symm ≪≫
        Bicategory.whiskerRightIso s.2.symm q ≪≫
          Bicategory.associator (HodgeAtoms.Stack.ofPresheafHom s.1.hom) U.v q⟩
    smoothRestrictionSectionEquiv (p ≫ q) hpq hP M W
      (etaleEvalPub p hX hP (M := (smoothAtlasModuleRestriction q hq hX).choose.obj M)
        (P := (smoothAtlasModuleRestriction (p ≫ q) hpq hP).choose.obj M)
        ((smoothRestrictionComposition_exists p q hq hpq hX hP).choose.app M) U W s x) =
      M.val.map α.op (smoothRestrictionSectionEquiv q hq hX M U x) := by
  intro α
  rw [etaleEvalPub_apply]
  exact (smoothRestrictionComposition_exists p q hq hpq hX hP).choose_spec M U W x s

end HodgeAtoms.Stack
