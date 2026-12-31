module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import TauCeti.CategoryTheory.Sites.Descent.Yoneda

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry CategoryTheory.Limits

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- A point of a stack with a smooth atlas lifts through the atlas after a smooth surjective
cover: for `yS` in the fibre of `F` over `T` and a smooth atlas `A` of `F`, there are a scheme
`Z`, a smooth surjective morphism `q : Z ⟶ T` and a morphism `s : Z ⟶ A.U` such that the
pullback of `yS` along `q` is isomorphic, in the fibre of `F` over `Z`, to the image of `s`
under the atlas map. The cover is an étale presentation chart of a representation of
`A.U ×_F T`, smooth and surjective by representability of the atlas map. -/
@[blueprint "def.stack_layer.users.chow_quotient.normalization_from_coarse_affine_library_comparison_project_model_chart.space_rep_of_fibre_data_ess_surj_atlas_cover"]
theorem normalization_from_coarse_affine_library_comparison_project_model_chart_space_rep_of_fibre_data_ess_surj_atlas_cover
    {F : SchPseudofunctor.{u}} (A : SmoothAtlas F) {T : Scheme.{u}}
    (yS : F.obj (.mk (op T))) :
    ∃ (Z : Scheme.{u}) (q : Z ⟶ T) (s : Z ⟶ A.U), Smooth q ∧ Surjective q ∧
      Nonempty ((F.map q.op.toLoc).toFunctor.obj yS ≅
        (A.map.app (.mk (op Z))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (Z ⟶ A.U)) from ⟨⟨s⟩⟩)) := by
  classical
  let τ : (schemeStack T).toSchPseudofunctor.StrongTrans F :=
    Pseudofunctor.yonedaPullbackObj F T yS
  obtain ⟨R, π, hπsm⟩ := A.isSmooth.2.2 T τ
  obtain ⟨R₂, hR₂⟩ := A.isSurjective.2.2 T τ
  have hsurj : HoldsViaSome @Surjective R.toBase :=
    (representation_invariance (Or.inr (Or.inl rfl)) R₂ R).1 hR₂
  have hevery : HoldsViaEvery @Surjective R.toBase :=
    (holdsViaSome_iff_holdsViaEvery (Or.inr (Or.inl rfl)) R.isAlgebraicSpace _).1 hsurj
  let g : π.U ⟶ T := yoneda.preimage (π.a ≫ R.toBase)
  have hsm : Smooth g := hπsm
  have hsurj' : Surjective g := hevery π
  let x : R.space.obj (op π.U) := π.a.app (op π.U) (𝟙 π.U)
  let c := (R.equiv (op π.U)).obj
    (show ULift.{u + 1} (Discrete (R.space.obj (op π.U))) from ⟨⟨x⟩⟩)
  have h1 : R.toBase.app (op π.U) x = g :=
    (congrArg (fun f => f.app (op π.U) (𝟙 π.U))
      (yoneda.map_preimage (π.a ≫ R.toBase))).symm
  have hc : c.snd = (show ULift.{u + 1} (Discrete (π.U ⟶ T)) from ⟨⟨g⟩⟩) := by
    change (show ULift.{u + 1} (Discrete (π.U ⟶ T)) from ⟨⟨R.toBase.app (op π.U) x⟩⟩) = _
    rw [h1]
  refine ⟨π.U, g, c.fst.down.as, hsm, hsurj', ⟨?_⟩⟩
  have hisoτ : (τ.app (.mk (op π.U))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (π.U ⟶ T)) from ⟨⟨g⟩⟩) ≅
      (A.map.app (.mk (op π.U))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (π.U ⟶ A.U)) from ⟨⟨c.fst.down.as⟩⟩) :=
    eqToIso (congrArg ((τ.app (.mk (op π.U))).toFunctor.obj) hc.symm) ≪≫ c.iso.symm
  have hτ : (τ.app (.mk (op π.U))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (π.U ⟶ T)) from ⟨⟨g⟩⟩) =
      (F.map g.op.toLoc).toFunctor.obj yS :=
    Pseudofunctor.yonedaPullbackApp_toFunctor_obj F T yS (.mk (op π.U))
      (show ULift.{u + 1} (Discrete ((yoneda.obj T).obj (op π.U))) from ⟨⟨g⟩⟩)
  exact (eqToIso hτ.symm) ≪≫ hisoτ

end HodgeAtoms.Stack.IntegralSubstack
