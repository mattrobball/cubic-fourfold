module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.smooth_restriction_composition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_function_linear
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.affine_pullback_sections.chart_sections_of_basis
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.smooth_section_base_change
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.lisse_affine_sections_base_change_final

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.stack_coherence

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans IsMulCommutative

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

local notation "Small" X:max => AlgebraicSpaceEtaleObject (StackInGroupoids.toSchPseudofunctor X) @Etale
local notation "Lisse" X:max => AlgebraicSpaceEtaleObject (StackInGroupoids.toSchPseudofunctor X) @Smooth

variable {P X Z : StackInGroupoids.{u}}
  (p : P.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
  (q : X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
  (hq : IsRepresentableWith (HoldsViaSome @Smooth) q)
  (hpq : IsRepresentableWith (HoldsViaSome @Smooth) (p ≫ q))
  (hX : IsDeligneMumford X) (hP : IsDeligneMumford P)

/-- A map out of the pullback which acts on generators by restriction of lisse
sections is bijective on an affine pair of charts. -/
theorem smoothRestriction_affine_bijective
    (M : SheafOfModules.{u + 1} (chartStructureSheaf Z.toSchPseudofunctor @Smooth))
    (hM : M.IsQuasicoherent)
    (hF : ((smoothAtlasModuleRestriction q hq hX).choose.obj M).IsQuasicoherent)
    (U : Small X) (W : Small P) (hU : IsAffineEtaleObject U) (hW : IsAffineEtaleObject W)
    (s : (sectionPairPresheaf p U hX hP).obj (op W))
    (α : smoothChart (p ≫ q) hpq W ⟶ smoothChart q hq U)
    (hα : EtaleSiteHom.φ α = s.1)
    (t : (Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing P.toSchPseudofunctor) (inducedEtaleRingedToposMorphism p hX hP)).obj ((smoothAtlasModuleRestriction q hq hX).choose.obj M) ⟶
      (smoothAtlasModuleRestriction (p ≫ q) hpq hP).choose.obj M)
    (ht : ∀ x, smoothRestrictionSectionEquiv (p ≫ q) hpq hP M W
        (t.val.app (op W) (etaleSectionPullbackPub p hX hP
          ((smoothAtlasModuleRestriction q hq hX).choose.obj M) U W s x)) =
        M.val.map α.op (smoothRestrictionSectionEquiv q hq hX M U x)) :
    Function.Bijective (t.val.app (op W)).hom := by
  let F := (smoothAtlasModuleRestriction q hq hX).choose.obj M
  let H := (smoothAtlasModuleRestriction (p ≫ q) hpq hP).choose.obj M
  let U' := smoothChart q hq U
  let W' := smoothChart (p ≫ q) hpq W
  let O := chartStructureSheaf Z.toSchPseudofunctor @Smooth
  let K := chartEtaleTopology Z.toSchPseudofunctor @Smooth
  let D := structurePresheaf Z.toSchPseudofunctor @Smooth ⋙ forget₂ CommRingCat RingCat
  have : IsIso (toSheafify K D) := isIso_toSheafify K (structurePresheaf_isSheaf_smoothChart Z)
  let e (V : Lisse Z) : globalFunctions V.V.obj ≃+* O.obj.obj (op V) :=
    RingEquiv.ofBijective ((toSheafify K D).app (op V)).hom
      (ConcreteCategory.bijective_of_isIso ((toSheafify K D).app (op V)))
  have comm (V : Lisse Z) : IsMulCommutative (O.obj.obj (op V)) := by
    refine ⟨⟨fun x y => ?_⟩⟩
    apply (e V).symm.injective
    rw [map_mul, map_mul, mul_comm]
  let : IsMulCommutative (O.obj.obj (op U')) := comm U'
  let : IsMulCommutative (O.obj.obj (op W')) := comm W'
  letI : Algebra (O.obj.obj (op U')) (O.obj.obj (op W')) := (O.obj.map α.op).hom.toAlgebra
  letI : Module (O.obj.obj (op U')) (M.val.obj (op W')) :=
    Module.compHom _ (O.obj.map α.op).hom
  let : IsScalarTower (O.obj.obj (op U')) (O.obj.obj (op W')) (M.val.obj (op W')) :=
    ⟨fun r a x => by rw [Algebra.smul_def]; exact mul_smul _ _ _⟩
  letI : Algebra (globalFunctions U.V.obj) (globalFunctions W.V.obj) :=
    (globalFunctionsMap s.1.hom).toAlgebra
  let iU : globalFunctions U.V.obj →+* (structureSheafCommRing X.toSchPseudofunctor).obj.obj (op U) :=
    ((toSheafify (etaleTopology X.toSchPseudofunctor)
      (structurePresheaf X.toSchPseudofunctor)).app (op U)).hom
  let iW : globalFunctions W.V.obj →+* (structureSheafCommRing P.toSchPseudofunctor).obj.obj (op W) :=
    ((toSheafify (etaleTopology P.toSchPseudofunctor)
      (structurePresheaf P.toSchPseudofunctor)).app (op W)).hom
  letI : Module (globalFunctions U.V.obj) (F.val.obj (op U)) := Module.compHom _ iU
  letI : Module (globalFunctions W.V.obj) (H.val.obj (op W)) := Module.compHom _ iW
  letI : Module (globalFunctions W.V.obj)
      (((Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing P.toSchPseudofunctor) (inducedEtaleRingedToposMorphism p hX hP)).obj F).val.obj (op W)) := Module.compHom _ iW
  have he : ∀ r : globalFunctions U.V.obj,
      O.obj.map α.op (e U' r) = e W' (globalFunctionsMap s.1.hom r) := by
    intro r
    have hn := ConcreteCategory.congr_hom ((toSheafify K D).naturality α.op) r
    change e W' (globalFunctionsMap (EtaleSiteHom.φ α).hom r) = O.obj.map α.op (e U' r) at hn
    rw [hα] at hn
    exact hn.symm
  have hu' : IsAffineSchemeChart U' := by
    obtain ⟨A, hA, ⟨eA⟩⟩ := hU
    exact isAffineSchemeChart_of_iso hA eA
  have hw' : IsAffineSchemeChart W' := by
    obtain ⟨A, hA, ⟨eA⟩⟩ := hW
    exact isAffineSchemeChart_of_iso hA eA
  refine bijective_of_section_base_change
    (R := globalFunctions U.V.obj) (S := globalFunctions W.V.obj)
    (R' := ↥(O.obj.obj (op U'))) (S' := ↥(O.obj.obj (op W')))
    (A := ↥(F.val.obj (op U))) (B := ↥(((Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing P.toSchPseudofunctor) (inducedEtaleRingedToposMorphism p hX hP)).obj F).val.obj (op W)))
    (C := ↥(H.val.obj (op W)))
    (etaleSectionPullbackPub p hX hP F U W s)
    (etaleSectionPullbackPub_add p hX hP F U W s) ?_ ?_ (e U') (e W') he
    (smoothRestrictionSectionEquiv q hq hX M U)
    (smoothRestrictionSectionEquiv (p ≫ q) hpq hP M W)
    (smoothRestrictionSectionEquiv_add q hq hX M U)
    (smoothRestrictionSectionEquiv_add (p ≫ q) hpq hP M W) ?_ ?_
    (M.val.map α.op).hom
    (lisseAffineSectionsIsBaseChange Z M hM (U := U') (V := W') hu' hw' α)
    (t.val.app (op W)).hom (map_add (t.val.app (op W)).hom) ?_ ht
  · intro r x
    have e := etaleSectionPullbackPub_smul p hX hP F U W s r x
    rw [chartRingSection_eq, chartRingSection_eq] at e
    exact e
  · intro Q _ _ g ga gs
    have hu := etaleSectionPullback_existsUnique p hX hP F hF U hU W hW s Q g ga
      (fun r x => by rw [chartRingSection_eq]; exact gs r x)
    unfold etalePullback at hu
    unfold HodgeAtoms.dmModulePullback at hu
    simp only [chartRingSection_eq] at hu
    exact hu
  · intro r x
    change smoothRestrictionSectionEquiv q hq hX M U (iU r • x) = _
    rw [smoothRestrictionSectionEquiv_smul]
    exact congrArg (· • smoothRestrictionSectionEquiv q hq hX M U x)
      (smoothRestrictionRingMap_toSheafify q hq hX U r)
  · intro r x
    change smoothRestrictionSectionEquiv (p ≫ q) hpq hP M W (iW r • x) = _
    rw [smoothRestrictionSectionEquiv_smul]
    exact congrArg (· • smoothRestrictionSectionEquiv (p ≫ q) hpq hP M W x)
      (smoothRestrictionRingMap_toSheafify (p ≫ q) hpq hP W r)
  · intro r x
    exact map_smul (t.val.app (op W)).hom (iW r) x

end HodgeAtoms.Stack
