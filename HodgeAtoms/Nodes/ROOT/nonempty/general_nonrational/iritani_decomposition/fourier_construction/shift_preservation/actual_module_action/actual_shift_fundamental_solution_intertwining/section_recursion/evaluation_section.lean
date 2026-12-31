module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.action_section
import HodgeAtoms.Nodes.Concepts.stable_map_universal_target_under_postcomposition.two_fiber_product_action
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.pointArrowLift
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.flat_pullback_compat.section_divisor_flat_pullback_local_orders.vertical_bridge_chart
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotient_chart.etale_chart
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.faces_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
import HodgeAtoms.Nodes.«def».stack_layer.group_scheme_action_product_map.api
public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry AlgebraicTopology.Singular TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj Bicategory Pseudofunctor.StrongTrans MonoidalCategory TensorProduct Classical

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- Lift the same torus point for every marked evaluation, with strict
projection to the given presentation and prescribed group coordinate. -/
theorem fixedEvaluationSection (F : SmoothProjectiveComplexVariety)
    (M : StackOver S)
    (A : FppfSliceStack S)
    (inc : StackOver.Hom (StackOver.ofSlice A.val A.property.1 A.property.2) M)
    (w : StackOver.Hom ⟨schemeStack F.scheme, schemeStackMap F.structureMap⟩
      (StackOver.ofSlice A.val A.property.1 A.property.2))
    (s : 𝟙_ (Over S) ⟶ (T).X) :
    let Z := StackOver.ofSlice A.val A.property.1 A.property.2
    let T' := splitTorusOver S (ULift.{0} (Fin 1))
    let W := groupSchemeActionProduct T'.X Z
    let P := groupSchemeActionProduct (T).X M
    let q : StackInGroupoids.Hom W.X Z.X := groupSchemeActionProjectionPseudofunctor T'.X Z
    let p : StackInGroupoids.Hom P.X M.X := groupSchemeActionProjectionPseudofunctor (T).X M
    let h : StackInGroupoids.Hom W.X P.X :=
      groupSchemeActionProductChangeGroup (splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))).hom.hom.hom Z ≫
        (groupSchemeActionProductMap (T).X inc).left
    ∃ (u : StackInGroupoids.Hom (schemeStack F.scheme) W.X),
      u.vcomp (actFst (G := T'.X) Z.toBase) = schemeStackMap (F.structureMap ≫
        (s ≫ (splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))).inv.hom.hom).left) ∧
      u.vcomp q = w.left ∧
      (u.vcomp h).vcomp (actFst (G := (T).X) M.toBase) = schemeStackMap (F.structureMap ≫ s.left) ∧
      (u.vcomp h).vcomp p = w.left.vcomp inc.left := by
  intro Z T' W P q p h
  have hαT' : (schemeOverStack T'.X).toBase = schemeStackMap T'.X.hom := by rfl
  have hsF : (s ≫ (splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))).inv.hom.hom).left ≫
      T'.X.hom = 𝟙 S := (s ≫ (splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))).inv.hom.hom).w
  have hwbase : w.left.vcomp Z.toBase = schemeStackMap F.structureMap :=
    CategoryTheory.Over.w w
  have ha' : (schemeStackMap (F.structureMap ≫
        (s ≫ (splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))).inv.hom.hom).left)).vcomp
        (schemeOverStack T'.X).toBase = schemeStackMap F.structureMap := by
    rw [hαT', ← schemeStackMap_comp_eq, Category.assoc, hsF, Category.comp_id]
  let u : StackInGroupoids.Hom (schemeStack F.scheme) W.X :=
    TauCeti.Stack.twoFiberProduct.lift (schemeOverStack T'.X).toBase Z.toBase
      (schemeStackMap (F.structureMap ≫
        (s ≫ (splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))).inv.hom.hom).left))
      w.left (eqToIso (ha'.trans hwbase.symm))
  have hu1 : u.vcomp (actFst (G := T'.X) Z.toBase) =
      schemeStackMap (F.structureMap ≫
        (s ≫ (splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))).inv.hom.hom).left) :=
    twoFiberProduct_lift_comp_fst_eq _ _ _
  have hu2 : u.vcomp q = w.left := twoFiberProduct_lift_comp_snd_eq _ _ _
  have hι : ((splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))).inv.hom.hom).left ≫
      ((splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))).hom.hom.hom).left = 𝟙 (T).X.left := by
    have hh := congrArg (fun f => f.hom.hom.left)
      (splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))).inv_hom_id
    exact hh
  have hρ : (s ≫ (splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))).inv.hom.hom).left ≫
      ((splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))).hom.hom.hom).left = s.left := by
    rw [Over.comp_left, Category.assoc, hι, Category.comp_id]
  have hhfst : h.vcomp (actFst (G := (T).X) M.toBase) =
      (actFst (G := T'.X) Z.toBase).vcomp
        (schemeStackMap ((splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))).hom.hom.hom).left) := by
    show ((groupSchemeActionProductChangeGroup
        (splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))).hom.hom.hom Z).vcomp
        (groupSchemeActionProductMap (T).X inc).left).vcomp
        (actFst (G := (T).X) M.toBase) = _
    calc _ = (groupSchemeActionProductChangeGroup
            (splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))).hom.hom.hom Z).vcomp
          ((groupSchemeActionProductMap (T).X inc).left.vcomp
            (actFst (G := (T).X) M.toBase)) :=
        strongTrans_vcomp_assoc _ _ _
      _ = (groupSchemeActionProductChangeGroup
            (splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))).hom.hom.hom Z).vcomp
          (actFst (G := (T).X) Z.toBase) :=
        congrArg _ (groupSchemeActionProductMap_left_fst (T).X inc)
      _ = (actFst (G := T'.X) Z.toBase).vcomp
          (schemeStackMap ((splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))).hom.hom.hom).left) :=
        groupSchemeActionProductChangeGroup_fst _ Z
  have hsnd_eq : (u.vcomp h).vcomp p = w.left.vcomp inc.left := by
    calc (u.vcomp h).vcomp p = u.vcomp (h.vcomp p) := strongTrans_vcomp_assoc _ _ _
      _ = u.vcomp (q.vcomp inc.left) := by
        congr 1
        show ((groupSchemeActionProductChangeGroup
            (splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))).hom.hom.hom Z).vcomp
            (groupSchemeActionProductMap (T).X inc).left).vcomp
            (groupSchemeActionProjectionPseudofunctor (T).X M) =
          (groupSchemeActionProjectionPseudofunctor T'.X Z).vcomp inc.left
        calc _ = (groupSchemeActionProductChangeGroup
                (splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))).hom.hom.hom Z).vcomp
              ((groupSchemeActionProductMap (T).X inc).left.vcomp
                (groupSchemeActionProjectionPseudofunctor (T).X M)) :=
            strongTrans_vcomp_assoc _ _ _
          _ = (groupSchemeActionProductChangeGroup
                (splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))).hom.hom.hom Z).vcomp
              ((groupSchemeActionProjectionPseudofunctor (T).X Z).vcomp inc.left) :=
            congrArg _ (groupSchemeActionProductMap_left_snd (T).X inc)
          _ = ((groupSchemeActionProductChangeGroup
                (splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))).hom.hom.hom Z).vcomp
              (groupSchemeActionProjectionPseudofunctor (T).X Z)).vcomp inc.left :=
            (strongTrans_vcomp_assoc _ _ _).symm
          _ = (groupSchemeActionProjectionPseudofunctor T'.X Z).vcomp inc.left :=
            congrArg (fun φ => φ.vcomp inc.left)
              (groupSchemeActionProductChangeGroup_snd
                (splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))).hom.hom.hom Z)
      _ = (u.vcomp q).vcomp inc.left := (strongTrans_vcomp_assoc _ _ _).symm
      _ = w.left.vcomp inc.left := by rw [hu2]
  refine ⟨u, hu1, hu2, ?_, hsnd_eq⟩
  rw [strongTrans_vcomp_assoc, hhfst, ← strongTrans_vcomp_assoc, hu1,
    ← schemeStackMap_comp_eq, Category.assoc, hρ]

end HodgeAtoms
