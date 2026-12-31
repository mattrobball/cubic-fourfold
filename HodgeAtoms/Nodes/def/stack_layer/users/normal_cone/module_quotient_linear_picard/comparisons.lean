module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_picard_identity_square
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.module_scalar_data
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.local_additivity
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.scalar_chosen_data
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.module_scalar_data.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.module_scalar_data.eqToIso_pushforward_app_toMap
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.scalar_chosen_data.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.local_ext

/-!
# Comparisons of scalar pushforwards on classes of sections

The sum comparison of the chosen Picard structure is the sum comparison of the contracted product
followed by the comparison of the two tensor products, and the inverse of the restriction
comparison sends classes of sections to classes of sections.
-/

public section

universe w v u

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [∀ V : C, HasWeakSheafify (J.over V) (Type w)]
  [∀ V : C, (J.over V).WEqualsLocallyBijective (Type w)]

variable {O : Sheaf J RingCat.{w}} {M N : SheafOfModules.{w} O} (d : M ⟶ N)

/-- The inverse of the restriction comparison of scalar pushforwards sends classes of sections to
classes of sections. -/
theorem scalarRestrictionIso_inv_class {U V : C} (g : V ⟶ U) (s : O.obj.obj (op U))
    (x : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map d) U) (W : Over V)
    (p : x.torsor.sheaf.obj.obj (op ((Over.map g).obj W))) :
    ((scalarRestrictionIso d g s).inv.app x).toIso.hom.hom.hom.app (op W)
        (moduleScalarGen d V (O.obj.map g.op s)
          ((QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map d) g).obj x)
          W p) =
      moduleScalarGen d U s x ((Over.map g).obj W) p := by
  refine (congrArg (((scalarRestrictionIso d g s).inv.app x).toIso.hom.hom.hom.app (op W))
    (scalarRestrictionIso_gen d g s x W p).symm).trans ?_
  exact congrArg (fun k => k.toIso.hom.hom.hom.app (op W)
    (moduleScalarGen d U s x ((Over.map g).obj W) p)) ((scalarRestrictionIso d g s).hom_inv_id_app x)

/-- An isomorphism between the pushforward along a sum and the chosen product of the pushforwards
which sends products of classes to classes is the sum comparison for the contracted product
followed by the comparison of the two tensor products. -/
theorem moduleScalarAdd_comparison (U : C) (s t : O.obj.obj (op U))
    {c : (J.overPullback AddCommGrpCat U).map ((SheafOfModules.toSheaf O).map d) ≫
        (_root_.SheafOfModules.sliceSMul N U s + _root_.SheafOfModules.sliceSMul N U t) =
      (_root_.SheafOfModules.sliceSMul M U s + _root_.SheafOfModules.sliceSMul M U t) ≫
        (J.overPullback AddCommGrpCat U).map ((SheafOfModules.toSheaf O).map d)}
    (h : moduleScalar d U (s + t) = QuotientObject.pushforward (J := J.over U)
      (_root_.SheafOfModules.sliceSMul M U s + _root_.SheafOfModules.sliceSMul M U t)
      (_root_.SheafOfModules.sliceSMul N U s + _root_.SheafOfModules.sliceSMul N U t) c)
    (x : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map d) U)
    (e : (QuotientObject.pushforward (J := J.over U)
        (_root_.SheafOfModules.sliceSMul M U s + _root_.SheafOfModules.sliceSMul M U t)
        (_root_.SheafOfModules.sliceSMul N U s + _root_.SheafOfModules.sliceSMul N U t) c).obj x ≅
      (Classical.choose (abelianQuotientStack_picardStructure J _ _
        ((SheafOfModules.toSheaf O).map d)) U).tensorObj ((moduleScalar d U s).obj x)
          ((moduleScalar d U t).obj x))
    (he : ∀ (W : Over U) (p : x.torsor.sheaf.obj.obj (op W))
        (ν ν' : (((SheafOfModules.toSheaf O).obj M).over U).obj.obj (op W)),
      e.inv.toIso.hom.hom.hom.app (op W)
          (quotientPicardSection J _ _ ((SheafOfModules.toSheaf O).map d) U _ _ W
            (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj M).over U) (op W)
              (Multiplicative.ofAdd ν) • moduleScalarGen d U s x W p)
            (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj M).over U) (op W)
              (Multiplicative.ofAdd ν') • moduleScalarGen d U t x W p)) =
        abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj M).over U) (op W)
            (Multiplicative.ofAdd (ν + ν')) •
          (x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
            (_root_.SheafOfModules.sliceSMul M U s +
              _root_.SheafOfModules.sliceSMul M U t))).hom.app (op W) p) :
    (eqToIso h).hom.app x ≫ e.hom =
      (moduleScalarAdd d U s t).hom.app x ≫
        @Functor.LaxMonoidal.μ (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map d) U) _
          (Classical.choose (abelianQuotientStack_picardStructure J _ _
            ((SheafOfModules.toSheaf O).map d)) U)
          (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map d) U) _
          (sliceContractedMonoidal J _ _ ((SheafOfModules.toSheaf O).map d) U) (𝟭 _)
          (quotientPicardIdentityBraided _ _
            ((SheafOfModules.toSheaf O).map d) U).toMonoidal.toLaxMonoidal
          ((moduleScalar d U s).obj x) ((moduleScalar d U t).obj x) := by
  refine sliceQuotient_hom_ext_of_local J _ _ _ U (fun W => x.torsor.sheaf.obj.obj (op W))
    (sliceQuotient_sections_local J _ _ _ U x) (fun W p => moduleScalarGen d U (s + t) x W p)
    fun W p => ?_
  have h₁ := SmoothAmbientConeQuotient.eqToIso_pushforward_app_toMap
    (sliceSMul_add M U s t) (sliceSMul_add N U s t)
    (sliceSMul_comm d U (s + t)) c h x W p
  have h₂ := he W p 0 0
  simp only [ofAdd_zero, map_one, one_smul, add_zero] at h₂
  have h₃ : e.hom.toIso.hom.hom.hom.app (op W)
      ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
        (_root_.SheafOfModules.sliceSMul M U s +
          _root_.SheafOfModules.sliceSMul M U t))).hom.app (op W) p) =
      quotientPicardSection J _ _ ((SheafOfModules.toSheaf O).map d) U _ _ W
        (moduleScalarGen d U s x W p) (moduleScalarGen d U t x W p) :=
    (congrArg (e.hom.toIso.hom.hom.hom.app (op W)) h₂.symm).trans
      (congrArg (fun k => k.toIso.hom.hom.hom.app (op W)
        (quotientPicardSection J _ _ ((SheafOfModules.toSheaf O).map d) U _ _ W
          (moduleScalarGen d U s x W p) (moduleScalarGen d U t x W p))) e.inv_hom_id)
  refine ((congrArg (e.hom.toIso.hom.hom.hom.app (op W)) h₁).trans h₃).trans ?_
  exact ((congrArg _ (moduleScalarAdd_hom_gen d U s t x W p)).trans
    (quotientPicardIdentityBraided_section _ _ _ U _ _ W _ _)).symm

/-- Let an isomorphism from the pushforward along multiplication by zero to a constant functor send
the class of every section to the zero section of a trivialization. For every other trivialized
object over the zero section there is an isomorphism from the pushforward along the zero chain map
to the constant functor at that object with the same property, and the two agree through the
comparison of the trivializations. -/
theorem exists_moduleScalarZero_comparison (U : C)
    {T P : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map d) U}
    (eT : Sheaf.Torsor.trivial ((abelianSheafToGrpSheaf (J.over U)).obj
      (((SheafOfModules.toSheaf O).obj M).over U)) ≅ T.torsor)
    (hT : ∀ (W : Over U) (a : (((SheafOfModules.toSheaf O).obj M).over U).obj.obj (op W)),
      T.toB W (eT.hom.hom.hom.app (op W)
          (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj M).over U) (op W)
            (Multiplicative.ofAdd a))) =
        ((J.overPullback AddCommGrpCat U).map ((SheafOfModules.toSheaf O).map d)).hom.app
            (op W) a +
          (((SheafOfModules.toSheaf O).obj N).over U).obj.map
            (Over.homMk W.hom (by simp) : W ⟶ Over.mk (𝟙 U)).op 0)
    (eP : QuotientObject.Trivialization J _ _ ((SheafOfModules.toSheaf O).map d) U P 0)
    {c : (J.overPullback AddCommGrpCat U).map ((SheafOfModules.toSheaf O).map d) ≫
        (0 : ((SheafOfModules.toSheaf O).obj N).over U ⟶ ((SheafOfModules.toSheaf O).obj N).over U) =
      (0 : ((SheafOfModules.toSheaf O).obj M).over U ⟶ ((SheafOfModules.toSheaf O).obj M).over U) ≫
        (J.overPullback AddCommGrpCat U).map ((SheafOfModules.toSheaf O).map d)}
    (h : moduleScalar d U 0 = QuotientObject.pushforward (J := J.over U) 0 0 c)
    (k : moduleScalar d U 0 ≅ (Functor.const _).obj P)
    (hk : ∀ (x : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map d) U) (W : Over U)
        (p : x.torsor.sheaf.obj.obj (op W)),
      (k.hom.app x).toIso.hom.hom.hom.app (op W) (moduleScalarGen d U 0 x W p) =
        eP.iso.hom.hom.hom.app (op W)
          (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj M).over U) (op W)
            (Multiplicative.ofAdd 0))) :
    ∃ (κ : QuotientObject.pushforward (J := J.over U) 0 0 c ≅ (Functor.const _).obj T)
      (z : T ≅ P),
      (∀ (x : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map d) U) (W : Over U)
          (p : x.torsor.sheaf.obj.obj (op W)),
        (κ.hom.app x).toIso.hom.hom.hom.app (op W)
            ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
              (0 : ((SheafOfModules.toSheaf O).obj M).over U ⟶
                ((SheafOfModules.toSheaf O).obj M).over U))).hom.app (op W) p) =
          eT.hom.hom.hom.app (op W)
            (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj M).over U) (op W)
              (Multiplicative.ofAdd 0))) ∧
      z.hom.toIso = eT.symm ≪≫ eP.iso ∧
      ∀ x, (eqToIso h ≪≫ κ).hom.app x ≫ z.hom = k.hom.app x := by
  have hinv : ∀ (W : Over U) (q : T.torsor.sheaf.obj.obj (op W)),
      eT.hom.hom.hom.app (op W) (eT.inv.hom.hom.app (op W) q) = q := fun W q =>
    congrArg (fun k : T.torsor ⟶ T.torsor => k.hom.hom.app (op W) q) eT.inv_hom_id
  have hinv' : ∀ (W : Over U) (q : (Sheaf.Torsor.trivial ((abelianSheafToGrpSheaf (J.over U)).obj
      (((SheafOfModules.toSheaf O).obj M).over U))).sheaf.obj.obj (op W)),
      eT.inv.hom.hom.app (op W) (eT.hom.hom.hom.app (op W) q) = q := fun W q =>
    congrArg (fun k : Sheaf.Torsor.trivial ((abelianSheafToGrpSheaf (J.over U)).obj
      (((SheafOfModules.toSheaf O).obj M).over U)) ⟶ Sheaf.Torsor.trivial _ =>
        k.hom.hom.app (op W) q) eT.hom_inv_id
  let f : T ⟶ P := ⟨eT.symm ≪≫ eP.iso, fun W q => by
    obtain ⟨a, ha⟩ := (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj M).over U)
      (op W)).surjective (eT.inv.hom.hom.app (op W) q)
    change P.toB W (eP.iso.hom.hom.hom.app (op W) (eT.inv.hom.hom.app (op W) q)) = T.toB W q
    refine (congrArg (fun r => P.toB W (eP.iso.hom.hom.hom.app (op W) r)) ha.symm).trans ?_
    refine (eP.toB_eq W a.toAdd).trans ((hT W a.toAdd).symm.trans ?_)
    exact congrArg (T.toB W) ((congrArg (eT.hom.hom.hom.app (op W)) ha).trans (hinv W q))⟩
  haveI : IsIso f := IsGroupoid.all_isIso f
  let z : T ≅ P := asIso f
  refine ⟨(eqToIso h).symm ≪≫ k ≪≫ (Functor.const _).mapIso z.symm, z, fun x W p => ?_, rfl,
    fun x => ?_⟩
  · have h₁ := SmoothAmbientConeQuotient.eqToIso_pushforward_app_toMap
      (sliceSMul_zero M U).symm (sliceSMul_zero N U).symm
      c (sliceSMul_comm d U 0) h.symm x W p
    have h₂ : z.hom.toIso.hom.hom.hom.app (op W) (eT.hom.hom.hom.app (op W)
        (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj M).over U) (op W)
          (Multiplicative.ofAdd 0))) =
        eP.iso.hom.hom.hom.app (op W)
          (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj M).over U) (op W)
            (Multiplicative.ofAdd 0)) :=
      congrArg (eP.iso.hom.hom.hom.app (op W)) (hinv' W _)
    refine (congrArg (fun r => z.inv.toIso.hom.hom.hom.app (op W)
      ((k.hom.app x).toIso.hom.hom.hom.app (op W) r)) h₁).trans ?_
    refine (congrArg (z.inv.toIso.hom.hom.hom.app (op W)) ((hk x W p).trans h₂.symm)).trans ?_
    exact congrArg (fun k => k.toIso.hom.hom.hom.app (op W) (eT.hom.hom.hom.app (op W)
        (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj M).over U) (op W)
          (Multiplicative.ofAdd 0)))) z.hom_inv_id
  · have h₁ : (eqToIso h).hom.app x ≫ (eqToIso h).inv.app x = 𝟙 _ := (eqToIso h).hom_inv_id_app x
    change ((eqToIso h).hom.app x ≫ (eqToIso h).inv.app x ≫ k.hom.app x ≫ z.inv) ≫ z.hom = _
    rw [reassoc_of% h₁, Category.assoc, z.inv_hom_id]
    exact Category.comp_id _

end HodgeAtoms.Stack
