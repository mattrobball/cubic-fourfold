module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.coarse_moduli_space_dm_stack
public import Mathlib.Topology.Sober
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.geometric_point_bijection.api
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- A point generic in the stack maps to a point generic in its coarse space. -/
@[blueprint "coarse_space_point_generic_of_obj"]
theorem coarseSpace_point_generic_of_obj {B : Scheme.{u}} (X : StackOver B)
    (hDM : IsDeligneMumford X.X) (hSep : dmFiniteTypeProperStacks.IsSeparatedStack X)
    (hFT : dmFiniteTypeProperStacks.IsFiniteTypeStack X) (M : AlgSpace.{u})
    (π : StackInGroupoids.Hom X.X (ofAlgSpace M))
    (hCoarse : coarseModuliSpaceDMStack X hDM hSep hFT M π)
    {T : Scheme.{u}} (x : X.X.toSchPseudofunctor.obj (.mk (op T))) (t : T)
    (ht : IsGenericPoint (StackPoints.ofObj x t) Set.univ) :
    IsGenericPoint
      (Points.map (yonedaEquiv.symm (pt M.obj ((π.app (.mk (op T))).toFunctor.obj x)))
        (schemePoint T t)) Set.univ := by
  let f : StackPoints X.X → Points M.obj :=
    Quot.lift
      (fun a => Points.mk ⟨a.S, a.isSpecOfField, pt M.obj ((π.app (.mk (op a.S))).toFunctor.obj a.x)⟩)
      (by
        rintro a b ⟨L, hL, i, j, ⟨e⟩⟩
        refine Points.sound ⟨L, hL, i, j, ?_⟩
        have e' : ((ofAlgSpace M).toSchPseudofunctor.map i.op.toLoc).toFunctor.obj
              ((π.app (.mk (op a.S))).toFunctor.obj a.x) ≅
            ((ofAlgSpace M).toSchPseudofunctor.map j.op.toLoc).toFunctor.obj
              ((π.app (.mk (op b.S))).toFunctor.obj b.x) :=
          (Cat.Hom.toNatIso (π.naturality i.op.toLoc)).symm.app a.x ≪≫
            (π.app (.mk (op L))).toFunctor.mapIso e ≪≫
            (Cat.Hom.toNatIso (π.naturality j.op.toLoc)).app b.x
        exact (pt_map M.obj i _).symm.trans ((hom_eq M.obj e'.hom).trans (pt_map M.obj j _)))
  have hf_obj : ∀ {U : Scheme.{u}} (z : X.X.toSchPseudofunctor.obj (.mk (op U))) (y : U),
      f (StackPoints.ofObj z y) =
        Points.map (yonedaEquiv.symm (pt M.obj ((π.app (.mk (op U))).toFunctor.obj z)))
          (schemePoint U y) := by
    intro U z y
    simp only [StackPoints.ofObj, f, schemePoint, Points.map_mk]
    congr 1
    have hnat :=
      hom_eq M.obj ((Cat.Hom.toNatIso (π.naturality (U.fromSpecResidueField y).op.toLoc)).hom.app z)
    simpa [yonedaEquiv] using hnat.trans (pt_map M.obj (U.fromSpecResidueField y) _)
  have hf_cont : Continuous f := by
    refine continuous_iSup_dom.2 fun U => continuous_iSup_dom.2 fun p => ?_
    rw [continuous_coinduced_dom]
    let z : X.X.toSchPseudofunctor.obj (.mk (op U)) :=
      (p.app (.mk (op U))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)
    let u : yoneda.obj U ⟶ M.obj :=
      yonedaEquiv.symm (pt M.obj ((π.app (.mk (op U))).toFunctor.obj z))
    have hfun : (f ∘ StackPoints.ofScheme p) = fun y => Points.map u (schemePoint U y) := by
      funext y
      exact hf_obj z y
    rw [hfun]
    exact continuous_iSup_rng (i := U) (continuous_iSup_rng (i := u) continuous_coinduced_rng)
  have hf_surj : Function.Surjective f := by
    refine Points.ind fun a => ?_
    obtain ⟨K, hK, ⟨e⟩⟩ := a.isSpecOfField
    let _ : Field K := hK.toField
    let Kbar : Type u := AlgebraicClosure K
    let ι : Spec (.of Kbar) ⟶ a.S :=
      Spec.map (CommRingCat.ofHom (algebraMap K Kbar)) ≫ e.inv
    let m' : M.obj.obj (op (Spec (.of Kbar))) := M.obj.map ι.op a.x
    obtain ⟨y, hq'⟩ := hCoarse.2.exists_obj Kbar m'
    let hKbar : IsSpecOfField (Spec (.of Kbar)) :=
      ⟨.of Kbar, Field.toIsField _, ⟨Iso.refl _⟩⟩
    refine ⟨Quot.mk _ ⟨Spec (.of Kbar), hKbar, y⟩, ?_⟩
    change Points.mk ⟨Spec (.of Kbar), hKbar,
      pt M.obj ((π.app (.mk (op (Spec (.of Kbar))))).toFunctor.obj y)⟩ = Points.mk a
    have hm : pt M.obj ((π.app (.mk (op (Spec (.of Kbar))))).toFunctor.obj y) = m' := hq'
    rw [hm]
    exact Points.sound ⟨Spec (.of Kbar), hKbar, 𝟙 (Spec (.of Kbar)), ι, by simp [m']⟩
  have himg : IsGenericPoint (f (StackPoints.ofObj x t)) (closure (f '' Set.univ)) :=
    ht.image hf_cont
  rw [Set.image_univ, hf_surj.range_eq, closure_univ, hf_obj x t] at himg
  exact himg

end HodgeAtoms.Stack
