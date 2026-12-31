module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.quotient_linear_scalar_compatibility
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.module_quotient_linear_picard.data
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.quotient_linear_scalar_compatibility
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.scalar_compatibility_public.QuotientScalarCompatibility
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.scalar_compatibility
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.scalar_compatibility_public.zero
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.scalar_compatibility_public.mul
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.scalar_compatibility_public.add
import all HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.module_quotient_linear_picard.data
import all HodgeAtoms.Nodes.«def».structure_sheaf_linear_picard_stack.linear_picard_transport.pullback_data
import all HodgeAtoms.Nodes.«def».structure_sheaf_linear_picard_stack.linear_picard_transport.data
import all HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.module_scalar_data
import all HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.scalar_chosen_data
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.module_quotient_linear_picard.comparisons
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_picard_unit_section
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.module_scalar_zero_comparison
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.slice_monoidal_contracted_product_public.sliceMonoidalContractedProduct

/-!
# The linear structure of a module quotient stack is compatible with scalar pushforward

The linear Picard structure of the quotient stack of a morphism of modules for its chosen Picard
structure satisfies the compatibility with the scalar pushforwards: every comparison is the
identity.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u v w

private theorem choose_congr {α : Type*} {p q : α → Prop} (h : p = q) (hp : ∃ x, p x)
    (hq : ∃ x, q x) : hp.choose = hq.choose := by
  subst h
  rfl

private theorem comp_eq_one {E : Type*} [Category* E] {X Y : E} (m : X ⟶ Y) :
    (𝟙 X ≫ 𝟙 X) ≫ m = m := by simp

private theorem comp_eq_mul {E E' : Type*} [Category* E] [Category* E'] (T : E ⥤ E') {X : E'}
    {Y : E} (m : X ⟶ T.obj Y) :
    (𝟙 X ≫ 𝟙 X) ≫ m = m ≫ (𝟙 (T.obj Y) ≫ 𝟙 (T.obj Y)) ≫ T.map (𝟙 Y ≫ 𝟙 Y) := by simp

private theorem comp_eq_add {E : Type*} [Category* E] [MonoidalCategory E] {X Y Z : E}
    {m k : X ⟶ Y ⊗ Z} (h : m = k) :
    (𝟙 X ≫ 𝟙 X) ≫ m = k ≫ 𝟙 (Y ⊗ Z) ≫ ((𝟙 Y ≫ 𝟙 Y) ⊗ₘ (𝟙 Z ≫ 𝟙 Z)) := by
  subst h
  simp

private theorem comp_eq_restriction {E E' : Type*} [Category* E] [Category* E'] (S : E' ⥤ E')
    (P : E ⥤ E') {X : E} {Y : E'} (m : P.obj X ⟶ S.obj Y) :
    m ≫ (𝟙 (S.obj Y) ≫ 𝟙 (S.obj Y)) ≫ S.map (𝟙 Y ≫ 𝟙 Y) =
      (𝟙 (P.obj X) ≫ 𝟙 (P.obj X)) ≫ P.map (𝟙 X ≫ 𝟙 X) ≫ m := by simp

private theorem comp_eq_zero {E : Type*} [Category* E] {X Y Z : E} {m : X ⟶ Y} {z : Y ⟶ Z}
    {k : X ⟶ Z} (h : m ≫ z = k) : (𝟙 X ≫ 𝟙 X) ≫ m ≫ z = k ≫ 𝟙 Z := by
  subst h
  simp

private theorem transport_add_eq {E : Type*} [Category* E] [MonoidalCategory E] {X Y Z P : E}
    (a : X ⟶ Y ⊗ Z) (m : Y ⊗ Z ⟶ P) :
    (𝟙 X ≫ 𝟙 X) ≫ a ≫ ((𝟙 Y ≫ 𝟙 Y) ⊗ₘ (𝟙 Z ≫ 𝟙 Z)) ≫ m = a ≫ m := by simp

section Module

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
  {O : Sheaf J RingCat.{w}} {M N : SheafOfModules.{w} O} (d : M ⟶ N)

private theorem scalarChosenBraided_eq (U : C) (s : O.obj.obj (op U)) :
    scalarChosenBraided d U s =
      (QuotientObject.pushforward_local_additive (d := (SheafOfModules.toSheaf O).map d)
        (d' := (SheafOfModules.toSheaf O).map d) U
        (_root_.SheafOfModules.sliceSMul M U s) (_root_.SheafOfModules.sliceSMul M U s)
        (_root_.SheafOfModules.sliceSMul N U s) (_root_.SheafOfModules.sliceSMul N U s)
        (sliceSMul_comm d U s) (sliceSMul_comm d U s)).1.choose := by
  refine choose_congr ?_ _ _
  funext F
  simp only [quotientPicardSection_eq_choose]

/-- The comparison of a scalar functor followed by the identity with the identity followed by the
scalar functor is monoidal, for any monoidal structure equal to the chosen one. -/
private theorem scalarChosen_unit_isMonoidal (U : C) (s : O.obj.obj (op U)) :
    letI := Classical.choose (abelianQuotientStack_picardStructure J _ _
      ((SheafOfModules.toSheaf O).map d)) U
    letI := Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J _ _
      ((SheafOfModules.toSheaf O).map d))) U
    ∀ (t : (moduleScalar d U s).Braided), scalarChosenBraided d U s = t →
      @NatTrans.IsMonoidal _ _ _ _ _ _ (moduleScalar d U s ⋙ 𝟭 _) (𝟭 _ ⋙ moduleScalar d U s)
        ((moduleScalar d U s).rightUnitor ≪≫ (moduleScalar d U s).leftUnitor.symm).hom
        (@Functor.LaxMonoidal.comp _ _ _ _ _ _ _ _ _ (moduleScalar d U s) (𝟭 _)
          (scalarChosenBraided d U s).toMonoidal.toLaxMonoidal inferInstance)
        (@Functor.LaxMonoidal.comp _ _ _ _ _ _ _ _ _ (𝟭 _) (moduleScalar d U s) inferInstance
          t.toMonoidal.toLaxMonoidal) := by
  intro t ht
  subst ht
  letI := Classical.choose (abelianQuotientStack_picardStructure J _ _
    ((SheafOfModules.toSheaf O).map d)) U
  refine isMonoidal_identity_square _ _ _ _ inferInstance inferInstance (moduleScalar d U s)
    (scalarChosenBraided d U s).toMonoidal (scalarChosenBraided d U s).toMonoidal _
    (fun _ => Category.id_comp _) fun x y => ?_
  exact (Category.id_comp _).trans ((Category.comp_id _).symm.trans
    (congrArg (fun k => _ ≫ k) ((moduleScalar d U s).map_id _).symm))

private theorem trivialization_unit (U : C) (W : Over U)
    (y : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map d) U)
    (q : y.torsor.sheaf.obj.obj (op W)) :
    ((Classical.choose (abelianQuotientStack_picardStructure J _ _
      ((SheafOfModules.toSheaf O).map d)) U).leftUnitor
        y).hom.toIso.hom.hom.hom.app (op W)
      (quotientPicardSection J _ _ ((SheafOfModules.toSheaf O).map d) U _ y W
        (((abelianQuotientStack_picardStructure J _ _ ((SheafOfModules.toSheaf
          O).map d)).choose_spec.choose_spec.choose_spec.1
            U).2.2.2.1.choose.iso.hom.hom.hom.app (op W) (abelianSheafToGrpSheafObjEquiv
          (((SheafOfModules.toSheaf O).obj M).over U) (op W)
            (Multiplicative.ofAdd 0))) q) = q := by
  rw [quotientPicardSection_eq_choose]
  exact (((abelianQuotientStack_picardStructure J _ _ ((SheafOfModules.toSheaf
    O).map d)).choose_spec.choose_spec.choose_spec.1 U).2.2.2.1.choose_spec y W q).1

end Module

section Linear

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (O : Sheaf J CommRingCat.{w}) [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
  {M N : SheafOfModules.{w} (ringCatSheaf O)} (d : M ⟶ N)

private theorem pullbackData_scalarAdd_app (U : C) (s t : O.obj.obj (op U))
    (x : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf (ringCatSheaf O)).map d) U) :
    ((quotientPicardPullbackData O d).scalarAdd U s t).hom.app x =
      (moduleScalarAdd d U s t).hom.app x ≫
        @Functor.LaxMonoidal.μ
          (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf (ringCatSheaf O)).map d) U) _
          (Classical.choose (abelianQuotientStack_picardStructure J _ _
            ((SheafOfModules.toSheaf (ringCatSheaf O)).map d)) U)
          (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf (ringCatSheaf O)).map d) U) _
          (sliceContractedMonoidal J _ _ ((SheafOfModules.toSheaf (ringCatSheaf O)).map d) U) (𝟭 _)
          (quotientPicardIdentityBraided _ _
            ((SheafOfModules.toSheaf (ringCatSheaf O)).map d) U).toMonoidal.toLaxMonoidal
          ((moduleScalar d U s).obj x) ((moduleScalar d U t).obj x) :=
  ((quotientPicardPullbackData O d).scalarAdd_map U s t x).trans
    (@transport_add_eq (sliceQuotientObjects J _ _
        ((SheafOfModules.toSheaf (ringCatSheaf O)).map d) U) _
      (sliceContractedMonoidal J _ _ ((SheafOfModules.toSheaf (ringCatSheaf O)).map d) U)
      _ _ _ _ ((moduleScalarAdd d U s t).hom.app x) _)

/-- The zero comparison sends the class of every section to the zero section of the unit. -/
private theorem pullbackData_scalarZero_class (U : C)
    (eP : QuotientObject.Trivialization J _ _
      ((SheafOfModules.toSheaf (ringCatSheaf O)).map d) U
      (Classical.choose (abelianQuotientStack_picardStructure J _ _
        ((SheafOfModules.toSheaf (ringCatSheaf O)).map d)) U).tensorUnit 0)
    (heP : ∀ (W : Over U)
        (y : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf (ringCatSheaf O)).map d) U)
        (q : y.torsor.sheaf.obj.obj (op W)),
      ((Classical.choose (abelianQuotientStack_picardStructure J _ _
        ((SheafOfModules.toSheaf (ringCatSheaf O)).map d)) U).leftUnitor
          y).hom.toIso.hom.hom.hom.app (op W)
        (quotientPicardSection J _ _ ((SheafOfModules.toSheaf (ringCatSheaf O)).map d) U _ y W
          (eP.iso.hom.hom.hom.app (op W) (abelianSheafToGrpSheafObjEquiv
            (((SheafOfModules.toSheaf (ringCatSheaf O)).obj M).over U) (op W)
              (Multiplicative.ofAdd 0))) q) = q)
    (x : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf (ringCatSheaf O)).map d) U)
    (W : Over U) (p : x.torsor.sheaf.obj.obj (op W)) :
    (((quotientPicardPullbackData O d).scalarZero U).hom.app x).toIso.hom.hom.hom.app (op W)
        (moduleScalarGen d U 0 x W p) =
      eP.iso.hom.hom.hom.app (op W) (abelianSheafToGrpSheafObjEquiv
        (((SheafOfModules.toSheaf (ringCatSheaf O)).obj M).over U) (op W)
          (Multiplicative.ofAdd 0)) := by
  have laws := contractedProductSliceLaws J _ _
    ((SheafOfModules.toSheaf (ringCatSheaf O)).map d) U
  have hmap := (quotientPicardPullbackData O d).scalarZero_map U x
  have hgen := moduleScalarZero_hom_gen d U
    (sliceContractedSection J _ _ ((SheafOfModules.toSheaf (ringCatSheaf O)).map d) U)
    (Classical.choose laws.1.2.2.2.1) (fun x y W a p q => (laws.1.2.1 x y W a p q).1)
    (fun y W q => (Classical.choose_spec laws.1.2.2.2.1 y W q).1) x W p
  have hunit := quotientPicardIdentityBraided_unit _ _
    ((SheafOfModules.toSheaf (ringCatSheaf O)).map d) U W _
    (fun y q => (Classical.choose_spec laws.1.2.2.2.1 y W q).1) _ (heP W)
  refine (congrArg (fun k => k.toIso.hom.hom.hom.app (op W) (moduleScalarGen d U 0 x W p))
    hmap).trans ?_
  exact (congrArg _ hgen).trans hunit

/-- The identity of a quotient fibre is monoidal from the linear structure to the chosen Picard
structure. -/
private noncomputable abbrev linearIdentityMonoidal (U : C) :
    @Functor.Monoidal (sliceQuotientObjects J _ _
        ((SheafOfModules.toSheaf (ringCatSheaf O)).map d) U) _
      ((quotientPicardLinear O d).monoidal U)
      (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf (ringCatSheaf O)).map d) U) _
      (quotientPicardMonoidal J (Arrow.mk
        ((SheafOfModules.toSheaf (ringCatSheaf O)).map d)) ⟨op U⟩)
      (𝟭 (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf (ringCatSheaf O)).map d) U)) :=
  letI : MonoidalCategory (sliceQuotientObjects J _ _
      ((SheafOfModules.toSheaf (ringCatSheaf O)).map d) U) :=
    quotientPicardMonoidal J (Arrow.mk ((SheafOfModules.toSheaf (ringCatSheaf O)).map d)) ⟨op U⟩
  (inferInstance : (𝟭 (sliceQuotientObjects J _ _
    ((SheafOfModules.toSheaf (ringCatSheaf O)).map d) U)).Monoidal)

/-- The unit comparison of the linear structure is the canonical one. -/
private theorem linear_one (U : C) :
    letI : MonoidalCategory (sliceQuotientObjects J _ _
        ((SheafOfModules.toSheaf (ringCatSheaf O)).map d) U) :=
      (quotientPicardLinear O d).monoidal U
    QuotientScalarOperationComparison.one O (ringCatSheaf O).property d U
      (fun s => sliceSMul_comm d U s) (𝟭 (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf (ringCatSheaf O)).map d) U))
      ((quotientPicardLinear O d).scalar U)
      (fun s => (moduleScalar d U s).rightUnitor ≪≫ (moduleScalar d U s).leftUnitor.symm)
      ((quotientPicardLinear O d).scalarOne U) := by
  exact ⟨QuotientObject.pushforward_congr (sliceSMul_one M U) (sliceSMul_one N U) _ (by simp),
    fun x => comp_eq_one
      (E := (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf (ringCatSheaf O)).map d) U))
      ((moduleScalarOne d U).hom.app x)⟩

/-- The zero comparison of the linear structure is the canonical one. -/
private theorem linear_zero (U : C) :
    letI : MonoidalCategory (sliceQuotientObjects J _ _
        ((SheafOfModules.toSheaf (ringCatSheaf O)).map d) U) :=
      (quotientPicardLinear O d).monoidal U
    QuotientScalarOperationComparison.zero O (ringCatSheaf O).property d U
      (fun s => sliceSMul_comm d U s) (𝟭 (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf (ringCatSheaf O)).map d) U))
      ((quotientPicardLinear O d).scalar U)
      (fun s => (moduleScalar d U s).rightUnitor ≪≫ (moduleScalar d U s).leftUnitor.symm)
      (linearIdentityMonoidal O d U)
      ((quotientPicardLinear O d).scalarZero U) := by
  obtain ⟨κ, z, h₁, h₂, h₃⟩ := exists_moduleScalarZero_comparison d U
    (trivialQuotientObject_exists J _ _
      ((SheafOfModules.toSheaf (ringCatSheaf O)).map d) U 0).choose_spec.choose
    (trivialQuotientObject_exists J _ _
      ((SheafOfModules.toSheaf (ringCatSheaf O)).map d) U 0).choose_spec.choose_spec
    ((abelianQuotientStack_picardStructure J _ _ ((SheafOfModules.toSheaf
      (ringCatSheaf O)).map d)).choose_spec.choose_spec.choose_spec.1 U).2.2.2.1.choose
    (QuotientObject.pushforward_congr (sliceSMul_zero M U) (sliceSMul_zero N U) _ (by simp))
    ((quotientPicardPullbackData O d).scalarZero U)
    (pullbackData_scalarZero_class O d U _ (trivialization_unit d U))
  refine ⟨QuotientObject.pushforward_congr (sliceSMul_zero M U) (sliceSMul_zero N U) _ (by simp),
    κ, z, h₁, ?_, ?_⟩
  · exact h₂
  · exact fun x => comp_eq_zero (h₃ x)

/-- The product comparison of the linear structure is the canonical one. -/
private theorem linear_mul (U : C) :
    letI : MonoidalCategory (sliceQuotientObjects J _ _
        ((SheafOfModules.toSheaf (ringCatSheaf O)).map d) U) :=
      (quotientPicardLinear O d).monoidal U
    QuotientScalarOperationComparison.mul O (ringCatSheaf O).property d U
      (fun s => sliceSMul_comm d U s) (𝟭 (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf (ringCatSheaf O)).map d) U))
      ((quotientPicardLinear O d).scalar U)
      (fun s => (moduleScalar d U s).rightUnitor ≪≫ (moduleScalar d U s).leftUnitor.symm)
      ((quotientPicardLinear O d).scalarMul U) := by
  exact fun s t => ⟨QuotientObject.pushforward_congr (sliceSMul_mul M U s t)
      (sliceSMul_mul N U s t) _ _, fun x => comp_eq_mul (moduleScalar d U s)
        ((moduleScalarMul d U s t).hom.app x)⟩

/-- The sum comparison of the linear structure is the canonical one. -/
private theorem linear_add (U : C) :
    letI : MonoidalCategory (sliceQuotientObjects J _ _
        ((SheafOfModules.toSheaf (ringCatSheaf O)).map d) U) :=
      (quotientPicardLinear O d).monoidal U
    QuotientScalarOperationComparison.add O (ringCatSheaf O).property d U
      (fun s => sliceSMul_comm d U s) (𝟭 (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf (ringCatSheaf O)).map d) U))
      ((quotientPicardLinear O d).scalar U)
      (fun s => (moduleScalar d U s).rightUnitor ≪≫ (moduleScalar d U s).leftUnitor.symm)
      (linearIdentityMonoidal O d U)
      ((quotientPicardLinear O d).scalarAdd U) := by
  refine fun s t => ⟨QuotientObject.pushforward_congr (sliceSMul_add M U s t)
    (sliceSMul_add N U s t) _ _, fun x => ?_⟩
  have hs := (QuotientObject.pushforward_local_additive
    (d := (SheafOfModules.toSheaf (ringCatSheaf O)).map d)
    (d' := (SheafOfModules.toSheaf (ringCatSheaf O)).map d) U
    (_root_.SheafOfModules.sliceSMul M U s) (_root_.SheafOfModules.sliceSMul M U t)
    (_root_.SheafOfModules.sliceSMul N U s) (_root_.SheafOfModules.sliceSMul N U t)
    (sliceSMul_comm d U s) (sliceSMul_comm d U t)).2
  have h := moduleScalarAdd_comparison d U s t (QuotientObject.pushforward_congr
    (sliceSMul_add M U s t) (sliceSMul_add N U s t) _ _) x (hs.choose.app x)
    (fun W p ν ν' => hs.choose_spec x W p ν ν')
  exact @comp_eq_add (sliceQuotientObjects J _ _
      ((SheafOfModules.toSheaf (ringCatSheaf O)).map d) U) _
    (Classical.choose (abelianQuotientStack_picardStructure J _ _
      ((SheafOfModules.toSheaf (ringCatSheaf O)).map d)) U) _ _ _ _ _
    (h.trans (pullbackData_scalarAdd_app O d U s t x).symm)

/-- The linear Picard structure of the quotient stack of a morphism of modules for its chosen
Picard structure is compatible with the pushforwards along scalar multiplication. -/
@[blueprint "module_quotient_linear_compatible"]
theorem quotientPicardLinear_compatibility :
    QuotientLinearScalarCompatibility O d (quotientPicardLinear O d) := by
  refine ⟨fun _ => rfl, fun _ => HEq.rfl, fun _ _ _ => HEq.rfl, fun U s => sliceSMul_comm d U s,
    fun U s => (moduleScalar d U s).rightUnitor ≪≫ (moduleScalar d U s).leftUnitor.symm,
    fun U s => ?_, fun U => ⟨?_, ?_, ?_, ?_⟩, fun {U V} f s => ?_⟩
  · exact scalarChosen_unit_isMonoidal d U s _ (scalarChosenBraided_eq d U s)
  · exact linear_one O d U
  · exact linear_zero O d U
  · exact linear_mul O d U
  · exact linear_add O d U
  · refine ⟨scalarRestrictionIso d f s, fun x W p => scalarRestrictionIso_inv_class d f s x W p,
      fun x => ?_⟩
    exact comp_eq_restriction (moduleScalar d V (O.obj.map f.op s))
      (QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf (ringCatSheaf O)).map d) f)
      ((scalarRestrictionIso d f s).hom.app x)

end Linear

/-! ### Structures pulled back from the linear structure of the quotient stack -/

section Glue

variable {E : Type*} [Category* E]

private theorem glue_one {X Y Z : E} {m : X ⟶ Y} {c o : Y ⟶ Z} {k : X ⟶ Z}
    (h : (𝟙 Y ≫ 𝟙 Y) ≫ c = o) (hk : k = m ≫ o) : m ≫ c = k := by
  rw [hk, ← h]
  simp

private theorem glue_mul {E' : Type*} [Category* E'] (T : E' ⥤ E) {X Y W : E} {V V' : E'}
    {m : X ⟶ Y} {c q : Y ⟶ T.obj V} {t : V' ⟶ V} {t' : V ⟶ V'} {s : W ⟶ T.obj V'}
    {s' : T.obj V' ⟶ W} {k : X ⟶ W}
    (h : (𝟙 Y ≫ 𝟙 Y) ≫ c = q ≫ (𝟙 (T.obj V) ≫ 𝟙 (T.obj V)) ≫ T.map (𝟙 V ≫ 𝟙 V))
    (hk : k = m ≫ q ≫ T.map t' ≫ s') (hs : s' ≫ s = 𝟙 _) (ht : t' ≫ t = 𝟙 _) :
    m ≫ c = k ≫ s ≫ T.map t := by
  have h' : c = q := by simpa using h
  rw [hk, h']
  simp only [Category.assoc, reassoc_of% hs, ← T.map_comp, ht, T.map_id, Category.comp_id]

private theorem glue_add [MonoidalCategory E] {X Y A B A' B' W : E} {m : X ⟶ Y}
    {c q : Y ⟶ A ⊗ B} {a : A' ⟶ A} {a' : A ⟶ A'} {b : B' ⟶ B} {b' : B ⟶ B'}
    {n : A' ⊗ B' ⟶ W} {n' : W ⟶ A' ⊗ B'} {k : X ⟶ W} {e : A ⊗ B ⟶ A ⊗ B} (he : e = 𝟙 _)
    (h : (𝟙 Y ≫ 𝟙 Y) ≫ c = q ≫ e ≫ ((𝟙 A ≫ 𝟙 A) ⊗ₘ (𝟙 B ≫ 𝟙 B)))
    (hk : k = m ≫ q ≫ (a' ⊗ₘ b') ≫ n) (hn : n ≫ n' = 𝟙 _) (ha : a' ≫ a = 𝟙 _)
    (hb : b' ≫ b = 𝟙 _) : m ≫ c = k ≫ n' ≫ (a ⊗ₘ b) := by
  subst he
  have h' : c = q := by simpa using h
  rw [hk, h']
  simp only [Category.assoc, reassoc_of% hn, MonoidalCategory.tensorHom_comp_tensorHom, ha, hb,
    MonoidalCategory.id_tensorHom_id, Category.comp_id]

private theorem glue_zero {X Y Z P W : E} {m : X ⟶ Y} {c : Y ⟶ Z} {z : Z ⟶ P} {q : Y ⟶ P}
    {n : P ⟶ W} {n' : W ⟶ P} {k : X ⟶ W} {e : P ⟶ P} (he : e = 𝟙 _)
    (h : (𝟙 Y ≫ 𝟙 Y) ≫ c ≫ z = q ≫ e) (hk : k = m ≫ q ≫ n) (hn : n ≫ n' = 𝟙 _) :
    m ≫ c ≫ z = k ≫ n' := by
  subst he
  have h' : c ≫ z = q := by simpa using h
  rw [hk, h']
  simp only [Category.assoc, hn, Category.comp_id]

private theorem glue_restriction {E' : Type*} [Category* E'] (S : E' ⥤ E) (T : E ⥤ E)
    {X W : E} {A B : E'} {Y Y' : E} {r : X ⟶ S.obj A} {a : A ⟶ B} {q c : S.obj B ⟶ T.obj Y}
    {p : Y' ⟶ Y} {p' : Y ⟶ Y'} {s : W ⟶ T.obj Y'} {s' : T.obj Y' ⟶ W} {k : X ⟶ W}
    (h : q ≫ (𝟙 (T.obj Y) ≫ 𝟙 (T.obj Y)) ≫ T.map (𝟙 Y ≫ 𝟙 Y) =
      (𝟙 (S.obj B) ≫ 𝟙 (S.obj B)) ≫ S.map (𝟙 B ≫ 𝟙 B) ≫ c)
    (hk : k = r ≫ S.map a ≫ q ≫ T.map p' ≫ s') (hs : s' ≫ s = 𝟙 _) (hp : p' ≫ p = 𝟙 _) :
    k ≫ s ≫ T.map p = r ≫ S.map a ≫ c := by
  have h' : q = c := by simpa using h
  rw [hk, h']
  simp only [Category.assoc, reassoc_of% hs, ← T.map_comp, hp, T.map_id, Category.comp_id]

end Glue

section PulledBack

universe v' u'

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (O : Sheaf J CommRingCat.{w}) [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
  {M N : SheafOfModules.{w} (ringCatSheaf O)} (d : M ⟶ N)
  {P : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', u'}}
  (D : LinearPicardPullbackData (quotientPicardLinear O d) P)

/-- The comparison functor to the quotient fibre is monoidal for the chosen Picard structure. -/
noncomputable def quotientPullbackMonoidal (U : C) :
    @Functor.Monoidal (P.obj ⟨op U⟩) _ (D.linearPicardPullback.monoidal U)
      (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf (ringCatSheaf O)).map d) U) _
      (quotientPicardMonoidal J (Arrow.mk
        ((SheafOfModules.toSheaf (ringCatSheaf O)).map d)) ⟨op U⟩) (D.functor U) :=
  letI := D.monoidal U
  letI := D.symmetric U
  letI := (quotientPicardLinear O d).monoidal U
  letI := (quotientPicardLinear O d).symmetric U
  (D.functorBraided U).toMonoidal

/-- The comparison functors to the quotient fibres commute with restriction. -/
noncomputable def quotientPullbackRestriction {U V : C} (f : V ⟶ U) :
    (P.map f.op.toLoc).toFunctor ⋙ D.functor V ≅
      D.functor U ⋙ QuotientObject.pullbackFunctor J _ _
        ((SheafOfModules.toSheaf (ringCatSheaf O)).map d) f :=
  D.naturality f.op.toLoc

private theorem pulledBack_one (U : C) :
    QuotientScalarOperationComparison.one O (ringCatSheaf O).property d U
      (fun s => sliceSMul_comm d U s) (D.functor U) (D.scalar U) (D.scalarIso U)
      (D.scalarOne U) := by
  obtain ⟨eq, h⟩ := linear_one O d U
  exact ⟨eq, fun x => glue_one (h ((D.functor U).obj x)) (D.scalarOne_map U x)⟩

private theorem pulledBack_mul (U : C) :
    QuotientScalarOperationComparison.mul O (ringCatSheaf O).property d U
      (fun s => sliceSMul_comm d U s) (D.functor U) (D.scalar U) (D.scalarIso U)
      (D.scalarMul U) := by
  intro s t
  obtain ⟨eq, h⟩ := linear_mul O d U s t
  exact ⟨eq, fun x => glue_mul (moduleScalar d U s) (h ((D.functor U).obj x))
    (D.scalarMul_map U s t x) ((D.scalarIso U s).inv_hom_id_app ((D.scalar U t).obj x))
    ((D.scalarIso U t).inv_hom_id_app x)⟩

private theorem pulledBack_add (U : C) :
    @QuotientScalarOperationComparison.add _ _ J O (ringCatSheaf O).property _ _ d _ _ _ _ U
      (fun s => sliceSMul_comm d U s) (D.functor U) (D.scalar U) (D.scalarIso U)
      (D.monoidal U) (quotientPullbackMonoidal O d D U) (D.scalarAdd U) := by
  intro s t
  obtain ⟨eq, h⟩ := linear_add O d U s t
  refine ⟨eq, fun x => ?_⟩
  exact @glue_add (sliceQuotientObjects J _ _
      ((SheafOfModules.toSheaf (ringCatSheaf O)).map d) U) _
    ((quotientPicardLinear O d).monoidal U) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl
    (h ((D.functor U).obj x)) (D.scalarAdd_map U s t x)
    (@Functor.Monoidal.μ_δ _ _ (D.monoidal U) _ _ ((quotientPicardLinear O d).monoidal U)
      (D.functor U) (quotientPullbackMonoidal O d D U) ((D.scalar U s).obj x)
      ((D.scalar U t).obj x))
    ((D.scalarIso U s).inv_hom_id_app x) ((D.scalarIso U t).inv_hom_id_app x)

private theorem pulledBack_zero (U : C) :
    @QuotientScalarOperationComparison.zero _ _ J O (ringCatSheaf O).property _ _ d _ _ _ _ U
      (fun s => sliceSMul_comm d U s) (D.functor U) (D.scalar U) (D.scalarIso U)
      (D.monoidal U) (quotientPullbackMonoidal O d D U) (D.scalarZero U) := by
  obtain ⟨eq, κ, z, h₁, h₂, h⟩ := linear_zero O d U
  refine ⟨eq, κ, z, h₁, h₂, fun x => ?_⟩
  exact glue_zero rfl (h ((D.functor U).obj x)) (D.scalarZero_map U x)
    (@Functor.Monoidal.ε_η _ _ (D.monoidal U) _ _ ((quotientPicardLinear O d).monoidal U)
      (D.functor U) (quotientPullbackMonoidal O d D U))

set_option quotPrecheck false in
/-- The chosen tensor product of a quotient fibre. -/
local notation "tensorQ[" U "]" => Classical.choose (abelianQuotientStack_picardStructure J _ _
  ((SheafOfModules.toSheaf (ringCatSheaf O)).map d)) U

set_option quotPrecheck false in
/-- A quotient fibre. -/
local notation "fibreQ[" U "]" => sliceQuotientObjects J _ _
  ((SheafOfModules.toSheaf (ringCatSheaf O)).map d) U

private theorem pulledBack_isMonoidal (U : C) (s : O.obj.obj (op U)) :
    letI := tensorQ[U]
    letI := Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J _ _
      ((SheafOfModules.toSheaf (ringCatSheaf O)).map d))) U
    ∀ (t : (moduleScalar d U s).Braided), scalarChosenBraided d U s = t →
      @NatTrans.IsMonoidal (P.obj ⟨op U⟩) _ (D.monoidal U) fibreQ[U] _ tensorQ[U]
        (D.scalar U s ⋙ D.functor U)
        (D.functor U ⋙ moduleScalar d U s) (D.scalarIso U s).hom
        (@Functor.LaxMonoidal.comp (P.obj ⟨op U⟩) _ (D.monoidal U) (P.obj ⟨op U⟩) _
          (D.monoidal U) fibreQ[U] _ tensorQ[U] (D.scalar U s) (D.functor U)
          (letI := D.monoidal U; letI := D.symmetric U;
            (D.scalarBraided U s).toMonoidal.toLaxMonoidal)
          (@Functor.Monoidal.toLaxMonoidal (P.obj ⟨op U⟩) _ (D.monoidal U) fibreQ[U] _ tensorQ[U]
            (D.functor U) (quotientPullbackMonoidal O d D U)))
        (@Functor.LaxMonoidal.comp (P.obj ⟨op U⟩) _ (D.monoidal U) fibreQ[U] _ tensorQ[U]
          fibreQ[U] _ tensorQ[U] (D.functor U) (moduleScalar d U s)
          (@Functor.Monoidal.toLaxMonoidal (P.obj ⟨op U⟩) _ (D.monoidal U) fibreQ[U] _ tensorQ[U]
            (D.functor U) (quotientPullbackMonoidal O d D U)) t.toMonoidal.toLaxMonoidal) := by
  intro t ht
  subst ht
  exact D.scalarIso_isMonoidal U s

/-- A linear Picard structure pulled back from the linear structure of the quotient stack of a
morphism of modules is compatible with the pushforwards along scalar multiplication. -/
theorem quotientScalarCompatibility_of_pullback :
    QuotientScalarCompatibility O (ringCatSheaf O).property d D.linearPicardPullback D.functor
      (quotientPullbackMonoidal O d D) (quotientPullbackRestriction O d D) := by
  refine ⟨fun U s => sliceSMul_comm d U s, D.scalarIso, fun U s => ?_,
    fun U => ⟨pulledBack_one O d D U, pulledBack_zero O d D U, pulledBack_mul O d D U,
      pulledBack_add O d D U⟩, fun {U V} f s => ?_⟩
  · exact pulledBack_isMonoidal O d D U s _ (scalarChosenBraided_eq d U s)
  · refine ⟨scalarRestrictionIso d f s, fun x W p => scalarRestrictionIso_inv_class d f s x W p,
      fun x => ?_⟩
    exact glue_restriction (QuotientObject.pullbackFunctor J _ _
        ((SheafOfModules.toSheaf (ringCatSheaf O)).map d) f) (moduleScalar d V (O.obj.map f.op s))
      (comp_eq_restriction (moduleScalar d V (O.obj.map f.op s))
        (QuotientObject.pullbackFunctor J _ _
          ((SheafOfModules.toSheaf (ringCatSheaf O)).map d) f)
        ((scalarRestrictionIso d f s).hom.app ((D.functor U).obj x)))
      (D.scalarRestriction_map f s x)
      ((D.scalarIso V (O.obj.map f.op s)).inv_hom_id_app
        ((P.map f.op.toLoc).toFunctor.obj x))
      ((D.naturality f.op.toLoc).inv_hom_id_app x)

end PulledBack

end HodgeAtoms.Stack
