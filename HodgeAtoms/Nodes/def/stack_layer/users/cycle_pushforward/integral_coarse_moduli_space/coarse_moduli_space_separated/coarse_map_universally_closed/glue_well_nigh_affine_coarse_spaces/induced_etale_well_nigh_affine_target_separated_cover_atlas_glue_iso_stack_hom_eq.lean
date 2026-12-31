module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.descent_along_local_lifts
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
import StacksFrontier.AlgebraicGeometry.Descent.Germs.MorphismDescent

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

universe u

/-- Maps into a scheme stack are determined by their restriction along `a`, given local
lifts through `a` after flat locally finitely presented surjective base changes: the two
values at any object become equal after such a base change (an epimorphism), hence are
equal, and an isomorphism into the discrete-valued scheme stack is an equality. -/
@[blueprint "glue_iso_stack_hom_eq_of_restriction"]
theorem schemeStackHom_eq_of_localLifts {W : StackInGroupoids.{u}} {P T : Scheme.{u}}
    {a : StackInGroupoids.Hom (schemeStack P) W}
    (hlift : ∀ {S : Scheme.{u}} (w : W.toSchPseudofunctor.obj (.mk (op S))),
      ∃ (V : Scheme.{u}) (e : V ⟶ S) (s : V ⟶ P),
        Flat e ∧ LocallyOfFinitePresentation e ∧ Surjective e ∧
        Nonempty ((a.app (.mk (op V))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (V ⟶ P)) from ⟨⟨s⟩⟩) ≅
          (W.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj w))
    {F G' : StackInGroupoids.Hom W (schemeStack T)}
    (hmod : Nonempty (Pseudofunctor.StrongTrans.Modification (a.vcomp F) (a.vcomp G'))) :
    F = G' := by
  obtain ⟨μ⟩ := hmod
  have hsub : ∀ {b : LocallyDiscrete Scheme.{u}ᵒᵖ}
      {x y : (schemeStack T).toSchPseudofunctor.obj b}
      (f g : x ⟶ y), f = g := by
    intro b x y f g
    have h : ∀ a c : (x.down ⟶ y.down), a = c := fun a c => by cases a; cases c; rfl
    exact h f g
  have hobj : ∀ {S : Scheme.{u}} (w : W.toSchPseudofunctor.obj (.mk (op S))),
      Pseudofunctor.ofPresheaf.objEquiv (op S)
          ((F.app (.mk (op S))).toFunctor.obj w) =
        Pseudofunctor.ofPresheaf.objEquiv (op S)
          ((G'.app (.mk (op S))).toFunctor.obj w) := by
    intro S w
    obtain ⟨V, e, s, hflat, hlfp, hsurj, ⟨α⟩⟩ := hlift w
    have := hflat
    have := hsurj
    have key : ∀ (H : StackInGroupoids.Hom W (schemeStack T)),
        e ≫ Pseudofunctor.ofPresheaf.objEquiv (op S)
            ((H.app (.mk (op S))).toFunctor.obj w) =
          Pseudofunctor.ofPresheaf.objEquiv (op V)
            (((a.vcomp H).app (.mk (op V))).toFunctor.obj ⟨⟨s⟩⟩) := by
      intro H
      calc e ≫ Pseudofunctor.ofPresheaf.objEquiv (op S)
              ((H.app (.mk (op S))).toFunctor.obj w)
          = Pseudofunctor.ofPresheaf.objEquiv (op V)
              (((schemeStack T).toSchPseudofunctor.map e.op.toLoc).toFunctor.obj
                ((H.app (.mk (op S))).toFunctor.obj w)) := rfl
        _ = Pseudofunctor.ofPresheaf.objEquiv (op V)
              ((H.app (.mk (op V))).toFunctor.obj
                ((W.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj w)) :=
            Pseudofunctor.ofPresheaf.eq_of_hom
              ((Cat.Hom.toNatIso (H.naturality e.op.toLoc)).app w).inv
        _ = Pseudofunctor.ofPresheaf.objEquiv (op V)
              ((H.app (.mk (op V))).toFunctor.obj
                ((a.app (.mk (op V))).toFunctor.obj ⟨⟨s⟩⟩)) :=
            (Pseudofunctor.ofPresheaf.eq_of_hom
              ((H.app (.mk (op V))).toFunctor.map α.hom)).symm
        _ = Pseudofunctor.ofPresheaf.objEquiv (op V)
              (((a.vcomp H).app (.mk (op V))).toFunctor.obj ⟨⟨s⟩⟩) := rfl
    have hμ : Pseudofunctor.ofPresheaf.objEquiv (op V)
          (((a.vcomp F).app (.mk (op V))).toFunctor.obj ⟨⟨s⟩⟩) =
        Pseudofunctor.ofPresheaf.objEquiv (op V)
          (((a.vcomp G').app (.mk (op V))).toFunctor.obj ⟨⟨s⟩⟩) :=
      Pseudofunctor.ofPresheaf.eq_of_hom ((μ.app (.mk (op V))).toNatTrans.app ⟨⟨s⟩⟩)
    have heq : e ≫ Pseudofunctor.ofPresheaf.objEquiv (op S)
          ((F.app (.mk (op S))).toFunctor.obj w) =
        e ≫ Pseudofunctor.ofPresheaf.objEquiv (op S)
          ((G'.app (.mk (op S))).toFunctor.obj w) := by
      rw [key F, key G', hμ]
    exact Stacks.AlgebraicGeometry.eq_of_comp_eq_of_surjective_of_flat e heq
  haveI : ∀ b : LocallyDiscrete Scheme.{u}ᵒᵖ,
      CategoryTheory.IsDiscrete ((schemeStack T).toSchPseudofunctor.obj b) :=
    fun b => Pseudofunctor.isDiscrete_ofPresheaf_obj (yoneda.obj T) b
  refine Pseudofunctor.StrongTrans.eq_of_iso_of_isDiscrete ?_
  refine Pseudofunctor.StrongTrans.isoMk (fun b => Cat.Hom.isoMk
    (NatIso.ofComponents (fun x => Pseudofunctor.ofPresheaf.isoMk (hobj x))
      (fun _ => hsub _ _))) ?_
  intro b c f
  ext x
  exact hsub _ _

end HodgeAtoms.Stack
