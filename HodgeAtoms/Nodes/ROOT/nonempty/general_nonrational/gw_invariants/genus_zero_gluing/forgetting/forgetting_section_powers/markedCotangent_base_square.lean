module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Scheme
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_inclusion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.relabeling_data_public.IsCoherentSliceComparison
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.coherent_slice_inclusion_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.stack_contraction
import HodgeAtoms.Nodes.«def».stack_layer.lift_strong_trans_iso

public section

open CategoryTheory Bicategory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- A coherent slice comparison between distinct slice pseudofunctors is compatible with
arbitrary lifted comparisons of their slice inclusions. -/
theorem markedCotangent_base_square {S : Scheme.{0}}
    {F G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {iF : F ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension F)}
    {iG : G ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension G)}
    (hiF : IsSliceInclusion.{1, 0, 0, 1} F iF)
    (hiG : IsSliceInclusion.{1, 0, 0, 1} G iG)
    (q : F ⟶ G) (Q : sliceExtension F ⟶ sliceExtension G)
    (hQ : IsCoherentSliceComparison rfl rfl q Q) :
    let P := (Over.forget S).op.toPseudofunctor
    let H := sliceExtension F
    let H' := sliceExtension G
    ∀ (jF : F.comp catULift.{1} ⟶ P.comp (H.comp catULift.{1}))
      (eF : ∀ a, jF.app a ≅ (liftStrongTrans.{1} iF).app a)
      (_ : ∀ {a b} (f : a ⟶ b),
        (F.comp catULift.{1}).map f ◁ (eF b).hom ≫ ((liftStrongTrans.{1} iF).naturality f).hom =
          (jF.naturality f).hom ≫ (eF a).hom ▷ (P.comp (H.comp catULift.{1})).map f)
      (jG : G.comp catULift.{1} ⟶ P.comp (H'.comp catULift.{1}))
      (eG : ∀ a, jG.app a ≅ (liftStrongTrans.{1} iG).app a)
      (_ : ∀ {a b} (f : a ⟶ b),
        (G.comp catULift.{1}).map f ◁ (eG b).hom ≫ ((liftStrongTrans.{1} iG).naturality f).hom =
          (jG.naturality f).hom ≫ (eG a).hom ▷ (P.comp (H'.comp catULift.{1})).map f),
      Nonempty (jF ≫ P.whiskerLeft (liftStrongTrans.{1} Q) ≅
        liftStrongTrans.{1} q ≫ jG) := by
  intro P H H' jF eF heF jG eG heG
  obtain ⟨h⟩ := IsCoherentSliceComparison.nonempty_sliceInclusion_iso hiF hiG q Q hQ
  obtain ⟨a⟩ := liftStrongTrans_vcomp_iso.{1} iF (P.whiskerLeft Q)
  obtain ⟨b⟩ := liftStrongTrans_vcomp_iso.{1} q iG
  let jF' : F.comp catULift.{1} ⟶ (P.comp H).comp catULift.{1} :=
    { app := jF.app
      naturality := jF.naturality
      naturality_naturality := jF.naturality_naturality
      naturality_id := fun t => by
        have hId : (((P.comp H).comp catULift.{1}).mapId t).hom =
            ((P.comp (H.comp catULift.{1})).mapId t).hom := by
          simp [Pseudofunctor.comp, PrelaxFunctor.map₂Iso]
          rfl
        rw [hId]
        exact jF.naturality_id t
      naturality_comp := fun f g => by
        have hComp : (((P.comp H).comp catULift.{1}).mapComp f g).hom =
            ((P.comp (H.comp catULift.{1})).mapComp f g).hom := by
          simp [Pseudofunctor.comp, PrelaxFunctor.map₂Iso]
          rfl
        rw [hComp]
        exact jF.naturality_comp f g }
  let jG' : G.comp catULift.{1} ⟶ (P.comp H').comp catULift.{1} :=
    { app := jG.app
      naturality := jG.naturality
      naturality_naturality := jG.naturality_naturality
      naturality_id := fun t => by
        have hId : (((P.comp H').comp catULift.{1}).mapId t).hom =
            ((P.comp (H'.comp catULift.{1})).mapId t).hom := by
          simp [Pseudofunctor.comp, PrelaxFunctor.map₂Iso]
          rfl
        rw [hId]
        exact jG.naturality_id t
      naturality_comp := fun f g => by
        have hComp : (((P.comp H').comp catULift.{1}).mapComp f g).hom =
            ((P.comp (H'.comp catULift.{1})).mapComp f g).hom := by
          simp [Pseudofunctor.comp, PrelaxFunctor.map₂Iso]
          rfl
        rw [hComp]
        exact jG.naturality_comp f g }
  let lF : jF' ≅ liftStrongTrans.{1} iF := Pseudofunctor.StrongTrans.isoMk eF heF
  let lG : jG' ≅ liftStrongTrans.{1} iG := Pseudofunctor.StrongTrans.isoMk eG heG
  let m := whiskerRightIso lF (liftStrongTrans.{1} (P.whiskerLeft Q)) ≪≫
    a.symm ≪≫ liftStrongTransIso h ≪≫ b ≪≫ whiskerLeftIso (liftStrongTrans.{1} q) lG.symm
  refine ⟨Pseudofunctor.StrongTrans.isoMk (fun t => Pseudofunctor.StrongTrans.isoApp m t) ?_⟩
  intro x y f
  rw [Pseudofunctor.StrongTrans.isoApp_hom, Pseudofunctor.StrongTrans.isoApp_hom]
  exact m.hom.as.naturality f

end HodgeAtoms.Stack
