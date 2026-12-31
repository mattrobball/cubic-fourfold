module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.behrend_fantechi_open_restriction_datum.etale_postcomp_pullback_iso
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_test_pullback_initial_sections_chart
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.projective_bundle_test_etale_pullback.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PowerPresentationSequences
import StacksFrontier.AlgebraicGeometry.Topologies.ModuleTypesIsoInvariance
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison.api

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false in
/-- The identity étale chart of a scheme `T`, restricted to the whole open. -/
local notation "chartTop " T:max => (zariskiRestrictionSiteFunctor (schemeStack T).toSchPseudofunctor T
  (((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object).v
  (((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object).isEtale).obj ⊤

set_option quotPrecheck false in
/-- An étale module of `Y` viewed over the commutative structure sheaf. -/
local notation "restrictL " Y:max L:max =>
  ((SheafOfModules.restrictScalars (structureSheafComparison Y).hom).obj L :
    SheafOfModules (ringCatSheaf (structureSheafCommRing (Y).toSchPseudofunctor)))

/-- An isomorphism of sheaves of modules followed by its inverse is the identity on sections. -/
theorem sheafOfModules_iso_hom_inv_apply {C : Type*} [Category C]
    {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u + 1}} {A B : SheafOfModules.{u + 1} R}
    (φ : A ≅ B) (X : Cᵒᵖ) (a : A.val.obj X) :
    φ.inv.val.app X (φ.hom.val.app X a) = a := by
  have h := Stacks.Root.SheafOfModules.comp_val_app_apply φ.hom φ.inv X a
  rw [Iso.hom_inv_id] at h
  exact h.symm

/-- The inverse of an isomorphism of sheaves of modules followed by it is the identity on
sections. -/
theorem sheafOfModules_iso_inv_hom_apply {C : Type*} [Category C]
    {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u + 1}} {A B : SheafOfModules.{u + 1} R}
    (φ : A ≅ B) (X : Cᵒᵖ) (b : B.val.obj X) :
    φ.hom.val.app X (φ.inv.val.app X b) = b := by
  have h := Stacks.Root.SheafOfModules.comp_val_app_apply φ.inv φ.hom X b
  rw [Iso.inv_hom_id] at h
  exact h.symm

/-- The components of a natural isomorphism of functors to sheaves of modules are injective
on sections. -/
theorem natIso_app_val_injective {D C : Type*} [Category D] [Category C]
    {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u + 1}}
    {G H : D ⥤ SheafOfModules.{u + 1} R} (φ : G ≅ H) (M : D) (X : Cᵒᵖ)
    {a b : (G.obj M).val.obj X} (h : (φ.hom.app M).val.app X a = (φ.hom.app M).val.app X b) :
    a = b := by
  rw [← sheafOfModules_iso_hom_inv_apply (φ.app M) X a,
    ← sheafOfModules_iso_hom_inv_apply (φ.app M) X b]
  exact congrArg (fun z => ((φ.app M).inv.val.app X) z) h

/-- Restriction of a presheaf of modules along an isomorphism of objects is an additive
equivalence on sections. -/
private noncomputable def presheafOfModulesIsoRestrictAddEquiv {C : Type*} [Category C]
    {R : Cᵒᵖ ⥤ RingCat.{u + 1}} (M : PresheafOfModules.{u + 1} R) {X Y : C} (θ : X ≅ Y) :
    M.obj (op Y) ≃+ M.obj (op X) where
  toFun s := M.map θ.hom.op s
  invFun m := M.map θ.inv.op m
  left_inv s := by
    show M.map θ.inv.op (M.map θ.hom.op s) = s
    erw [← PresheafOfModules.map_comp_apply]
    rw [← op_comp, Iso.inv_hom_id, op_id]
    exact Stacks.PresheafOfModules.map_id_apply _ _ _
  right_inv m := by
    show M.map θ.hom.op (M.map θ.inv.op m) = m
    erw [← PresheafOfModules.map_comp_apply]
    rw [← op_comp, Iso.hom_inv_id, op_id]
    exact Stacks.PresheafOfModules.map_id_apply _ _ _
  map_add' a b := by
    first
    | exact (M.map θ.hom.op).hom.map_add a b
    | erw [map_add]

set_option backward.isDefEq.respectTransparency false in
/-- For an étale chart `U` of `Y` with initial element `j`, sections of `L` over `U` are the
sections over the whole-open identity chart of the scheme of `j` of the ordinary étale pullback
of `L` at the point of `j`: restrict along the chart isomorphism, then apply the inverse
comparison with module pullback and the inverse of the ordinary étale pullback comparison. -/
@[blueprint "HodgeAtoms.Stack.initialSectionsEquivOf"]
noncomputable def initialSectionsEquivOf {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (L : SheafOfModules.{u+1} (structureSheaf Y.toSchPseudofunctor))
    (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) (j : U.V.obj.Elements)
    (i : IsInitial j)
    (C : letI := (etalePostcomp_isContinuous hY (schemeStack_isDeligneMumford (etaleElemToCoGroth U j).base)
        (projectiveBundlePoint (etaleElemToCoGroth U j)) (initialPoint_etale U j i))
      Sheaf.modulePullback (structureSheafCommRing Y.toSchPseudofunctor)
        (structureSheafCommRing (schemeStack (etaleElemToCoGroth U j).base).toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism (projectiveBundlePoint (etaleElemToCoGroth U j)) hY
          (schemeStack_isDeligneMumford (etaleElemToCoGroth U j).base)) ≅
        SheafOfModules.pushforward.{u + 1}
          (F := etalePostcompFunctor (projectiveBundlePoint (etaleElemToCoGroth U j))
            (initialPoint_etale U j i))
          (etalePostcompRingCatIso hY (schemeStack_isDeligneMumford (etaleElemToCoGroth U j).base)
            (projectiveBundlePoint (etaleElemToCoGroth U j)) (initialPoint_etale U j i)).hom) :
    L.val.obj (op U) ≃+ (projectiveBundleTestEtalePullback hY L
      (projectiveBundlePoint (etaleElemToCoGroth U j))).val.obj
      (op (chartTop (etaleElemToCoGroth U j).base)) :=
  letI := etalePostcomp_isContinuous hY
    (schemeStack_isDeligneMumford (etaleElemToCoGroth U j).base)
    (projectiveBundlePoint (etaleElemToCoGroth U j)) (initialPoint_etale U j i)
  (presheafOfModulesIsoRestrictAddEquiv (restrictL Y L).val (initialChartIso U j i)).trans
    (((Stacks.SheafOfModules.Intrinsic.isoSectionsLinearEquiv (C.app (restrictL Y L))
        (op (chartTop (etaleElemToCoGroth U j).base))).toAddEquiv).symm.trans
      ((Stacks.SheafOfModules.Intrinsic.isoSectionsLinearEquiv
        (projectiveBundleTestEtalePullbackIso hY L
          (projectiveBundlePoint (etaleElemToCoGroth U j)))
        (op (chartTop (etaleElemToCoGroth U j).base))).toAddEquiv).symm)

set_option backward.isDefEq.respectTransparency false in
/-- The value of `initialSectionsEquivOf`: restriction along the chart isomorphism, then the
inverse comparison with module pullback, then the inverse ordinary étale pullback comparison. -/
theorem initialSectionsEquivOf_apply {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (L : SheafOfModules.{u+1} (structureSheaf Y.toSchPseudofunctor))
    (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) (j : U.V.obj.Elements)
    (i : IsInitial j)
    (C : letI := (etalePostcomp_isContinuous hY (schemeStack_isDeligneMumford (etaleElemToCoGroth U j).base)
        (projectiveBundlePoint (etaleElemToCoGroth U j)) (initialPoint_etale U j i))
      Sheaf.modulePullback (structureSheafCommRing Y.toSchPseudofunctor)
        (structureSheafCommRing (schemeStack (etaleElemToCoGroth U j).base).toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism (projectiveBundlePoint (etaleElemToCoGroth U j)) hY
          (schemeStack_isDeligneMumford (etaleElemToCoGroth U j).base)) ≅
        SheafOfModules.pushforward.{u + 1}
          (F := etalePostcompFunctor (projectiveBundlePoint (etaleElemToCoGroth U j))
            (initialPoint_etale U j i))
          (etalePostcompRingCatIso hY (schemeStack_isDeligneMumford (etaleElemToCoGroth U j).base)
            (projectiveBundlePoint (etaleElemToCoGroth U j)) (initialPoint_etale U j i)).hom)
    (s : L.val.obj (op U)) :
    initialSectionsEquivOf hY L U j i C s =
      (projectiveBundleTestEtalePullbackIso hY L
        (projectiveBundlePoint (etaleElemToCoGroth U j))).inv.val.app
        (op (chartTop (etaleElemToCoGroth U j).base))
        ((C.inv.app (restrictL Y L)).val.app
          (op (chartTop (etaleElemToCoGroth U j).base))
          ((restrictL Y L).val.map (initialChartIso U j i).hom.op s)) := by
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Undoing the two comparisons on a value of `initialSectionsEquivOf` gives the restriction
along the chart isomorphism. -/
theorem initialSectionsEquivOf_compIso {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (L : SheafOfModules.{u+1} (structureSheaf Y.toSchPseudofunctor))
    (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) (j : U.V.obj.Elements)
    (i : IsInitial j)
    (C : letI := (etalePostcomp_isContinuous hY (schemeStack_isDeligneMumford (etaleElemToCoGroth U j).base)
        (projectiveBundlePoint (etaleElemToCoGroth U j)) (initialPoint_etale U j i))
      Sheaf.modulePullback (structureSheafCommRing Y.toSchPseudofunctor)
        (structureSheafCommRing (schemeStack (etaleElemToCoGroth U j).base).toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism (projectiveBundlePoint (etaleElemToCoGroth U j)) hY
          (schemeStack_isDeligneMumford (etaleElemToCoGroth U j).base)) ≅
        SheafOfModules.pushforward.{u + 1}
          (F := etalePostcompFunctor (projectiveBundlePoint (etaleElemToCoGroth U j))
            (initialPoint_etale U j i))
          (etalePostcompRingCatIso hY (schemeStack_isDeligneMumford (etaleElemToCoGroth U j).base)
            (projectiveBundlePoint (etaleElemToCoGroth U j)) (initialPoint_etale U j i)).hom)
    (s : L.val.obj (op U)) :
    (C.hom.app (restrictL Y L)).val.app
        (op (chartTop (etaleElemToCoGroth U j).base))
        ((projectiveBundleTestEtalePullbackIso hY L
          (projectiveBundlePoint (etaleElemToCoGroth U j))).hom.val.app
          (op (chartTop (etaleElemToCoGroth U j).base)) (initialSectionsEquivOf hY L U j i C s)) =
      (restrictL Y L).val.map (initialChartIso U j i).hom.op s := by
  rw [initialSectionsEquivOf_apply]
  erw [sheafOfModules_iso_inv_hom_apply]
  exact sheafOfModules_iso_inv_hom_apply (C.app (restrictL Y L)) _ _

end HodgeAtoms.Stack
