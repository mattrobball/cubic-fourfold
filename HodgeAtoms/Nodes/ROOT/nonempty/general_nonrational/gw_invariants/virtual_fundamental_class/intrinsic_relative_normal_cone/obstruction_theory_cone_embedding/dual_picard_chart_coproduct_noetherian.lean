module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.atlas_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.str

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

/-- A scheme chart mapping representably and smoothly into a stack locally of finite type over
a locally Noetherian base is locally Noetherian, provided its structure morphism to the base is
the base morphism read off from the chart map. -/
theorem isLocallyNoetherian_chartScheme {Base : Scheme.{u}} [IsLocallyNoetherian Base]
    {X : StackOver Base} (hX : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack X)
    {U : Scheme.{u}} (v : (schemeStack U).toSchPseudofunctor ⟶ X.X.toSchPseudofunctor)
    (hv : IsRepresentableWith (HoldsViaSome @Smooth) v)
    (sU : U ⟶ Base) (hsU : v ≫ X.toBase ≅ HodgeAtoms.schemeStackMap sU) :
    IsLocallyNoetherian U := by
  let idU : ULift.{u + 1} (Discrete (U ⟶ U)) := ⟨⟨𝟙 U⟩⟩
  let x : X.X.toSchPseudofunctor.obj (.mk (op U)) :=
    (v.app ⟨op U⟩).toFunctor.obj idU
  have hlf : LocallyOfFiniteType (X.str x) :=
    chartStr_locallyOfFiniteType X hX v hv
  letI hdisc : ∀ T : LocallyDiscrete Schemeᵒᵖ,
      IsDiscrete ((schemeStack Base).toSchPseudofunctor.obj T) := by
    intro T
    unfold HodgeAtoms.Stack.schemeStack
    infer_instance
  have heq : v ≫ X.toBase = HodgeAtoms.schemeStackMap sU :=
    Pseudofunctor.StrongTrans.eq_of_iso_of_isDiscrete hsU
  have hobj : (X.toBase.app ⟨op U⟩).toFunctor.obj x =
      ((HodgeAtoms.schemeStackMap sU).app ⟨op U⟩).toFunctor.obj idU := by
    have h := congrArg
      (fun φ : (schemeStack U).toSchPseudofunctor ⟶
          (schemeStack Base).toSchPseudofunctor =>
        (φ.app ⟨op U⟩).toFunctor.obj idU) heq
    rw [Pseudofunctor.StrongTrans.comp_app, Cat.Hom.comp_toFunctor] at h
    exact h
  have hpt : X.str x = sU := by
    have h := congrArg (pt (yoneda.obj Base)) hobj
    have hleft : pt (yoneda.obj Base)
        ((X.toBase.app ⟨op U⟩).toFunctor.obj x) = X.str x := rfl
    have hright : pt (yoneda.obj Base)
        (((HodgeAtoms.schemeStackMap sU).app ⟨op U⟩).toFunctor.obj idU) = sU := by
      have hobjS : ((HodgeAtoms.schemeStackMap sU).app ⟨op U⟩).toFunctor.obj idU =
          (show ULift.{u + 1} (Discrete (U ⟶ Base)) from ⟨⟨sU⟩⟩) := by
        rw [HodgeAtoms.schemeStackMap_def]
        exact congrArg (fun k : U ⟶ Base =>
          (show ULift.{u + 1} (Discrete (U ⟶ Base)) from ⟨⟨k⟩⟩)) (Category.id_comp sU)
      rw [hobjS]
      rfl
    exact hleft.symm.trans (h.trans hright)
  have hlf' : LocallyOfFiniteType sU := by
    rw [← hpt]
    exact hlf
  exact hlf'.isLocallyNoetherian

end HodgeAtoms
