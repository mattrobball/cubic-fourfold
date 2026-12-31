module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionOver
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionIsos
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionAssoc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionCoh
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionPentagon
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionUnitRestrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionZeroRestrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionMulRestrict

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Limits Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Cones CategoricalPullback
open CategoryTheory.Pseudofunctor.CoGrothendieck
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension.SliceExtension
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack.SmoothAmbientConeQuotient

universe u

/-- The ten named coherence clauses give the coherence predicate, for arbitrary data. The
data types are left to unification with the clause predicates, so that the kernel checks the
application by substitution. -/
private lemma coherentComparisons_of_clauses {S : Scheme.{u}} (X Z : StackInGroupoids.{u})
    (πZ : StackInGroupoids.Hom Z X) (πX : StackInGroupoids.Hom X (schemeStack S))
    (zeroSection : _) (zeroSection_over : _) (action : _) (action_over : _) (unitIso : _)
    (zeroIso : _) (assocIso : _) (restrictSection : _)
    (h₁ : coherentUnitOver X Z πZ πX action action_over unitIso)
    (h₂ : coherentZeroOver X Z πZ πX zeroSection zeroSection_over action action_over zeroIso)
    (h₃ : coherentMulOver X Z πZ πX action action_over assocIso)
    (h₄ : coherentUnitTriangleOuter X Z πZ πX action unitIso assocIso)
    (h₅ : coherentUnitTriangleInner X Z πZ πX action unitIso assocIso)
    (h₆ : coherentAssocPentagon X Z πZ πX action assocIso)
    (h₇ : coherentRestrictSectionIdentity X Z πZ πX @restrictSection)
    (h₈ : coherentUnitRestrict X Z πZ πX action unitIso @restrictSection)
    (h₉ : coherentZeroRestrict X Z πZ πX zeroSection action zeroIso @restrictSection)
    (h₁₀ : coherentMulRestrict X Z πZ πX action assocIso @restrictSection) :
    coherentComparisons X Z πZ πX zeroSection zeroSection_over action action_over unitIso
      zeroIso assocIso @restrictSection :=
  ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩

attribute [local instance] CategoryTheory.uliftCategory

namespace ConeQuotientSetup

attribute [local instance] instLocalSmallBridge

variable {X : Scheme.{0}} (S : ConeQuotientSetup X)

/-- The ten coherence clauses for the scaffold comparisons of the quotient action on `S.Z`. -/
private lemma quotientAction_coherence :
    coherentComparisons (schemeStack X) S.Z.X S.Z.toBase (schemeStackMap (𝟙 X))
      S.zeroSectionTrans S.zeroSectionTrans_over S.actionTrans S.actionTrans_over
      S.quotientUnitIso S.quotientZeroIso S.quotientAssocIso
      (fun f s => restrictSectionOfStackOver S.Z f s) :=
  @coherentComparisons_of_clauses X (schemeStack X) S.Z.X S.Z.toBase (schemeStackMap (𝟙 X))
    S.zeroSectionTrans S.zeroSectionTrans_over S.actionTrans S.actionTrans_over
    S.quotientUnitIso S.quotientZeroIso S.quotientAssocIso
    (fun f s => restrictSectionOfStackOver S.Z f s)
    S.quotient_coh_unitOver S.quotient_coh_zeroOver S.quotient_coh_mulOver
    S.quotient_coh_unitOuter S.quotient_coh_unitInner S.quotient_coh_assocPentagon
    S.quotient_coh_restrictSectionIdentity S.quotient_coh_unitRestrict
    S.quotient_coh_zeroRestrict S.quotient_coh_mulRestrict

/-- The pointed contracting affine-line action on the slice-extension stack `S.Z` of a cone
quotient setup: the scaffold action and zero section on `S.Z`, with the unit, zero and
multiplication comparisons of scalar pushforward on the slice quotient, coherent by the ten
comparison clauses. -/
def quotientAction : Cones.PointedContractingA1Action (schemeStack X) S.Z.X S.Z.toBase
    (schemeStackMap (𝟙 X)) :=
  @Cones.PointedContractingA1Action.mk X (schemeStack X) S.Z.X S.Z.toBase
    (schemeStackMap (𝟙 X)) S.zeroSectionTrans S.zeroSectionTrans_over S.actionTrans
    S.actionTrans_over S.quotientUnitIso S.quotientZeroIso S.quotientAssocIso
    (fun f s => restrictSectionOfStackOver S.Z f s) S.quotientAction_coherence

/-- The zero section of `quotientAction` is the scaffold zero section. -/
lemma quotientAction_zeroSection :
    S.quotientAction.zeroSection = S.zeroSectionTrans := by
  rw [quotientAction]

/-- The action of `quotientAction` is the scaffold action. -/
lemma quotientAction_action :
    S.quotientAction.action = S.actionTrans := by
  rw [quotientAction]

/-- Acting by a scalar through the scaffold action is acting through `quotientAction`. -/
lemma quotientAction_scalarAction (T : Scheme.{0}) (r : Γ(T, ⊤)) :
    scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T r ⋙
        (S.actionTrans.app ⟨op T⟩).toFunctor =
      scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T r ⋙
        (S.quotientAction.action.app ⟨op T⟩).toFunctor := by
  rw [S.quotientAction_action]

/-- The scalar-section restriction comparison of `quotientAction` is that of the stack over
`X`. -/
lemma quotientAction_restrictSection {T T' : Scheme.{0}} (f : T' ⟶ T) (s : Γ(T, ⊤)) :
    S.quotientAction.restrictSection f s = restrictSectionOfStackOver S.Z f s := by
  rw [quotientAction]

/-- Acting by a scalar under `quotientAction` on included fibre objects is including the
scaled objects. -/
def quotientCompare (T : Over X) (r : Γ(T.left, ⊤)) :
    S.fibFunctor T ⋙
        (scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T.left r ⋙
          (S.quotientAction.action.app ⟨op T.left⟩).toFunctor) ≅
      S.scaleQ T r ⋙ S.fibFunctor T :=
  NatIso.ofComponents (fun x => S.actionAtScalarIsoMk T.left r T.hom x) (fun {_ _} u =>
    (Iso.eq_comp_inv _).mp
      ((S.actionTrans_scalar_map_mk T.left r T.hom u).trans (Category.assoc _ _ _).symm))

/-- The unit comparison of `quotientAction` is that of scalar pushforward. -/
lemma quotientAction_unitIso_app (T : Over X) (x : S.Q.obj ⟨op T⟩) :
    (S.quotientAction.unitIso T.left).hom.app ((S.fibFunctor T).obj x) ≫
        (S.quotientCompare T 1).hom.app x =
      (S.fibFunctor T).map ((S.scaleQUnitIso T).hom.app x) :=
  (Iso.eq_comp_inv (S.actionAtScalarIsoMk T.left 1 T.hom x)).mp
    (S.quotientUnitIso_hom_app_mk T.left T.hom x)

/-- The multiplication comparison of `quotientAction` is the scaffold one. -/
lemma assocIso_heq (T : Scheme.{0}) (r t : Γ(T, ⊤)) :
    HEq (S.quotientAction.assocIso T r t) (S.quotientAssocIso T r t) := by
  delta quotientAction
  exact HEq.rfl

/-- The components of `quotientCompare` are the scaffold comparisons. -/
lemma quotientCompare_hom_heq (T : Over X) (r : Γ(T.left, ⊤)) (x : S.Q.obj ⟨op T⟩) :
    HEq ((S.quotientCompare T r).hom.app x) (S.actionAtScalarIsoMk T.left r T.hom x).hom := by
  delta quotientCompare quotientAction
  exact HEq.rfl

/-- The included zero object over `T` is the zero section of `quotientAction` at the base
point of `T`. -/
def quotientAction_zeroSectionIso (T : Over X) :
    (S.fibFunctor T).obj (S.zeroQuotObj T) ≅
      (S.quotientAction.zeroSection.app ⟨op T.left⟩).toFunctor.obj
        (show (schemeStack X).toSchPseudofunctor.obj ⟨op T.left⟩ from ⟨⟨T.hom⟩⟩) :=
  eqToIso (S.zeroSectionTrans_obj T.hom).symm

/-- The zero comparison of `quotientAction` is that of scalar pushforward. -/
lemma quotientAction_zeroIso_app (T : Over X) (x : S.Q.obj ⟨op T⟩) :
    (S.quotientAction.zeroIso T.left).hom.app ((S.fibFunctor T).obj x) =
      (S.quotientCompare T 0).hom.app x ≫
        (S.fibFunctor T).map ((S.scaleQZeroIso T).hom.app x) ≫
        (S.quotientAction_zeroSectionIso T).hom :=
  S.quotientZeroIso_hom_app_mk T.left T.hom x

/-- Restriction along a map of tests over `X` of an included fibre object is the inclusion of
the restricted object. -/
lemma pull_obj_fibOver {T T' : Over X} (f : T' ⟶ T) (x : S.Q.obj ⟨op T⟩) :
    (S.Z.X.toSchPseudofunctor.map f.left.op.toLoc).toFunctor.obj ((S.fibFunctor T).obj x) =
      (S.fibFunctor T').obj ((S.Q.map f.op.toLoc).toFunctor.obj x) := by
  obtain ⟨U', ⟨⟨⟩⟩, g'⟩ := T'
  obtain ⟨fL, ⟨⟨⟨⟩⟩⟩, hf⟩ := f
  change U' ⟶ X at g'
  change U' ⟶ T.left at fL
  obtain rfl : fL ≫ T.hom = g' := hf.trans (Category.comp_id _)
  exact S.pull_obj_fibFunctor fL T.hom x

end ConeQuotientSetup

end HodgeAtoms.Stack.SmoothAmbientConeQuotient
