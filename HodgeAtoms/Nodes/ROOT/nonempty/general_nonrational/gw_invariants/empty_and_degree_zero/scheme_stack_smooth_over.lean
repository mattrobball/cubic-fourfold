module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Scheme
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_over
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.qcqs_algebraic_space_agreement
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map

@[expose] public noncomputable section

open AlgebraicGeometry HodgeAtoms.Stack Opposite
open CategoryTheory TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

universe u

namespace HodgeAtoms

/-- The stack represented by a scheme smooth over S is smooth over S. -/
@[blueprint "scheme_stack_smooth_over"]
theorem schemeStack_smoothOver {S U : Scheme.{u}} (f : U ⟶ S) (hf : Smooth f) :
    IsSmoothOver (⟨schemeStack U, schemeStackMap f⟩ : StackOver S) := by
  let 𝒳 : StackOver S := ⟨schemeStack U, schemeStackMap f⟩
  let idMap : (schemeStack U).toSchPseudofunctor.StrongTrans (schemeStack U).toSchPseudofunctor :=
    Pseudofunctor.StrongTrans.id _
  have hIdHom : homOfStrongTrans idMap = 𝟙 (yoneda.obj U) := by
    ext b x
    rfl
  have hMapHom : homOfStrongTrans (schemeStackMap f) = yoneda.map f := by
    ext b x
    rfl
  have hGpd : IsGroupoidValued (schemeStack U).toSchPseudofunctor := fun _ => inferInstance
  have hRep (P : MorphismProperty Scheme.{u}) (hId : ∀ W : Scheme.{u}, P (𝟙 W)) :
      IsRepresentableWith (HoldsViaSome P) idMap := by
    refine ⟨hGpd, hGpd, fun T t => ?_⟩
    let g : T ⟶ U := yoneda.preimage (homOfStrongTrans t)
    have hg : yoneda.map g = homOfStrongTrans t := yoneda.map_preimage _
    have hp : IsPullback (yoneda.map g) (𝟙 (yoneda.obj T))
        (homOfStrongTrans idMap) (homOfStrongTrans t) := by
      simpa [hIdHom, hg] using (IsPullback.of_id_snd (f := yoneda.map g))
    obtain ⟨R, he, hto⟩ := exists_spaceRep_toBase_eq
      (X := AlgSpace.ofScheme.obj U) (Y := AlgSpace.ofScheme.obj U)
      (m := idMap) (t := t) (IsAlgebraicSpace.yoneda_obj T) hp
    let e : yoneda.obj T ≅ R.space := (eqToIso he).symm
    let π : EtalePresentation R.space :=
      ⟨T, e.hom, (EtaleAtlas.of_isIso (𝟙 (yoneda.obj T))).comp_iso e⟩
    refine ⟨R, π, ?_⟩
    have hπ : π.a ≫ R.toBase = yoneda.map (𝟙 T) := by
      rw [hto, yoneda.map_id]
      simp [π, e]
    have hpre : yoneda.preimage (π.a ≫ R.toBase) = 𝟙 T :=
      (congrArg yoneda.preimage hπ).trans (yoneda.preimage_map (𝟙 T))
    exact hpre.symm ▸ hId T
  have hSmoothId : MorphismProperty.ContainsIdentities @Smooth :=
    HasRingHomProperty.containsIdentities (P := @Smooth) (fun R _ => RingHom.Smooth.id R)
  refine ⟨⟨U, idMap, hRep @Smooth fun W => hSmoothId.id_mem W,
      hRep @Surjective fun _ => inferInstance⟩, ?_⟩
  have hobj : (idMap.app (.mk (op U))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩) =
      (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩) := rfl
  have hstr : 𝒳.str ((idMap.app (.mk (op U))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)) = f := by
    rw [hobj]
    change pt (yoneda.obj S) (((schemeStackMap f).app (.mk (op U))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)) = f
    have : pt (yoneda.obj S) (((schemeStackMap f).app (.mk (op U))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)) =
        (homOfStrongTrans (schemeStackMap f)).app (op U) (𝟙 U) := rfl
    rw [this, hMapHom]
    rfl
  exact hstr.symm ▸ hf

end HodgeAtoms
