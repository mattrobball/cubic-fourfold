module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.dual_section_class
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.dual_section_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_square3.module_pullback_preserves_finite_locally_free
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.dual_realization.two_term_realization.signed

public section

set_option autoImplicit false
set_option cleanup.letToHave false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces MonoidalCategory MonoidalClosed
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
open HomologicalComplex

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory etaleSite_hasPullbacks CategoryTheory.uliftCategory

attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max

section

variable {S : Scheme.{0}} (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
  (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
  (hStk : F.IsStack (Scheme.fppfTopology.over S))
  (site : @StackBigFlatSite S F (fun T => hF (op T)))

set_option quotPrecheck false in
local notation "J𝒻(" F ", " site ")" => (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
  (StackBigFlatSite.siteTopology site)
set_option quotPrecheck false in
local notation "R𝒻(" site ")" => StackBigFlatSite.structureSheafAsSmall.{0, 1, 1} site
set_option quotPrecheck false in
local notation "Xₛ" => (StackOver.ofSlice F hF hStk).X
set_option quotPrecheck false in
local notation "Rₑ" => structureSheafCommRing (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor
set_option quotPrecheck false in
local notation "R𝒻" => StackBigFlatSite.structureSheafAsSmall.{0, 1, 1} site
set_option quotPrecheck false in
local notation "J𝒻" => (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
  (StackBigFlatSite.siteTopology site)
variable [GrothendieckTopology.HasSheafCompose J𝒻(F, site) (forget₂ CommRingCat.{1} RingCat.{1})]
  [HasSheafify J𝒻(F, site) AddCommGrpCat.{1}] [GrothendieckTopology.WEqualsLocallyBijective J𝒻(F, site) AddCommGrpCat.{1}]
  [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf R𝒻(site)))]
  [HasDerivedCategory.{1} (Sheaf J𝒻(F, site) AddCommGrpCat.{1})]

set_option quotPrecheck false in
local notation "Pic(" h ", " E ")" => dmStackDualPicard F hF hStk site h (bigFlatToSmallEtaleRingedTopos F hF hStk site h) E

set_option quotPrecheck false in
local notation "dual(" h ", " E ")" => (SheafOfModules.toSheaf (ringCatSheaf R𝒻)).mapDerivedCategory.obj
  ((DmStackDualComplex F hF hStk site h (bigFlatToSmallEtaleRingedTopos F hF hStk site h)
    (HodgeAtoms.derivedSheafMonoidalClosedData R𝒻)).obj (op E))

/-- A map of sheaves of abelian groups which is an isomorphism is bijective on sections. -/
theorem sheafIso_app_bijective {D : Type*} [Category* D] {J : GrothendieckTopology D}
    {A B : Sheaf J AddCommGrpCat.{1}} (f : A ⟶ B) [IsIso f] (W : D) :
    Function.Bijective (f.hom.app (op W)) := by
  have : IsIso f.hom := (sheafToPresheaf J AddCommGrpCat.{1}).map_isIso f
  exact ConcreteCategory.bijective_of_isIso (f.hom.app (op W))

set_option quotPrecheck false in
local notation "H1dual(" h ", " K ")" => ((DerivedCategory.homologyFunctor (Sheaf J𝒻 AddCommGrpCat.{1}) 1).obj
      ((SheafOfModules.toSheaf (ringCatSheaf R𝒻)).mapDerivedCategory.obj
        ((DmStackDualComplex F hF hStk site h (bigFlatToSmallEtaleRingedTopos F hF hStk site h)
          (HodgeAtoms.derivedSheafMonoidalClosedData R𝒻)).obj (op K)))).obj

set_option backward.isDefEq.respectTransparency false in
/-- A section of the pulled back dual of the negative term of a presentation has at most one class. -/
theorem IsDualSectionClass.unique {hX : IsDeligneMumford Xₛ}
    {K : DerivedCategory (SheafOfModules.{1} (ringCatSheaf Rₑ))} {P : GlobalTwoTermPresentation Xₛ hX K}
    {W : AsSmall.{1} (Pseudofunctor.CoGrothendieck F)} {cl cl' : (H1dual(hX, K)).obj (op W)}
    {t : ((Sheaf.modulePullback Rₑ R𝒻 (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)).obj P.neg.dual).val.obj (op W)}
    (h : IsDualSectionClass F hF hStk site hX P W cl t) (h' : IsDualSectionClass F hF hStk site hX P W cl' t) :
    cl = cl' := by
  obtain ⟨_, h⟩ := (isDualSectionClass_iff F hF hStk site hX P W cl t).mp h
  obtain ⟨_, h'⟩ := (isDualSectionClass_iff F hF hStk site hX P W cl' t).mp h'
  exact (sheafIso_app_bijective _ W).injective (h.trans h'.symm)

set_option backward.isDefEq.respectTransparency false in
/-- Every section of the pulled back dual of the negative term of a presentation has a class. -/
theorem exists_isDualSectionClass (hX : IsDeligneMumford Xₛ)
    {K : DerivedCategory (SheafOfModules.{1} (ringCatSheaf Rₑ))} (P : GlobalTwoTermPresentation Xₛ hX K)
    (W : AsSmall.{1} (Pseudofunctor.CoGrothendieck F))
    (t : ((Sheaf.modulePullback Rₑ R𝒻 (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)).obj P.neg.dual).val.obj (op W)) :
    ∃ cl : (H1dual(hX, K)).obj (op W), IsDualSectionClass F hF hStk site hX P W cl t := by
  let v := bigFlatToSmallEtaleRingedTopos F hF hStk site hX
  let : (Sheaf.modulePullback Rₑ R𝒻 v).Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso Rₑ R𝒻 v).choose
  refine (exists_presentedRealization Rₑ R𝒻 v P.differential P.neg_locallyFree P.zero_locallyFree
    (HodgeAtoms.modulePullback_preserves_isFiniteLocallyFree Rₑ R𝒻 v P.neg P.neg_locallyFree)
    (HodgeAtoms.modulePullback_preserves_isFiniteLocallyFree Rₑ R𝒻 v P.zero P.zero_locallyFree) P.iso).elim fun ε h => ?_
  refine h.elim fun r hr => ?_
  have := hr.2.1
  refine Exists.imp (fun (cl : (H1dual(hX, K)).obj (op W)) hcl =>
    (isDualSectionClass_iff F hF hStk site hX P W cl t).mpr ⟨hr.2.1, hcl⟩) ?_
  exact (sheafIso_app_bijective _ W).surjective _

end

end HodgeAtoms.Stack
