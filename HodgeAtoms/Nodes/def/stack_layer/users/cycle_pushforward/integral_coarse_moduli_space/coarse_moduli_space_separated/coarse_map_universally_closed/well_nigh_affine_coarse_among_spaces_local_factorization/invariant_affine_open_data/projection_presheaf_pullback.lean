module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition_public.mapNatTransHomOfStrongTransIso
import TauCeti.CategoryTheory.Sites.Descent.Discrete.TwoFiberProduct

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

universe u

/-- The outer 2-Cartesian square of the pasting lemma, whose corners `P`, `VA`
and `V` are schemes and whose remaining corner is the algebraic space `A`,
is a pullback square of presheaves on schemes: there is a morphism
`q : P ⟶ VA` (the one induced by `pW'` followed by `snd`) making
`yoneda.map q`, `yoneda.map pV`, `a` and the presheaf map underlying `v`
followed by `h` a pullback square. -/
@[blueprint "invariant_affine_open_data_projection_presheaf_pullback"]
theorem invariantAffineOpenData_projection_presheafPullback
    (W : StackInGroupoids.{u})
    (V : Scheme.{u})
    (v : StackInGroupoids.Hom (schemeStack V) W)
    (A : AlgSpace.{u}) (h : StackInGroupoids.Hom W (ofAlgSpace A))
    (VA : Scheme.{u})
    (a : yoneda.obj VA ⟶ A.obj)
    (W' : StackInGroupoids.{u})
    (snd : StackInGroupoids.Hom W' (schemeStack VA))
    (P : Scheme.{u}) (pV : P ⟶ V) (pW' : StackInGroupoids.Hom (schemeStack P) W')
    (hOuter : HodgeAtoms.Stack.IsTwoCartesian (C := schemeStack V) (D := ofAlgSpace A) (pW'.vcomp snd)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map pV))
      (HodgeAtoms.Stack.ofPresheafHom a) (v.vcomp h)) :
    ∃ q : P ⟶ VA, CategoryTheory.IsPullback (yoneda.map q) (yoneda.map pV) a
      (homOfStrongTrans (v.vcomp h)) := by
  obtain ⟨cell, hcell⟩ := hOuter.exists_lift_isEquivalence
  have htop : Pseudofunctor.ofPresheafMap (homOfStrongTrans (pW'.vcomp snd)) =
      pW'.vcomp snd :=
    Pseudofunctor.StrongTrans.eq_of_iso_of_isDiscrete
      (mapNatTransHomOfStrongTransIso _)
  have hbot : Pseudofunctor.ofPresheafMap (homOfStrongTrans (v.vcomp h)) =
      v.vcomp h :=
    Pseudofunctor.StrongTrans.eq_of_iso_of_isDiscrete
      (mapNatTransHomOfStrongTransIso _)
  have hpb : CategoryTheory.IsPullback (homOfStrongTrans (pW'.vcomp snd))
      (yoneda.map pV) a (homOfStrongTrans (v.vcomp h)) := by
    revert hcell cell htop hbot
    generalize hfp : homOfStrongTrans (pW'.vcomp snd) = fp
    generalize hbp : homOfStrongTrans (v.vcomp h) = bp
    generalize htopdef : pW'.vcomp snd = top'
    generalize hbotdef : v.vcomp h = bot'
    generalize hFm : Pseudofunctor.ofPresheafMap fp = Fm
    generalize hBm : Pseudofunctor.ofPresheafMap bp = Bm
    intro cell hcell htop hbot
    subst htop
    subst hbot
    subst hFm
    subst hBm
    exact (TauCeti.Stack.twoFiberProduct.isPullback_iff_isEquivalence_lift_ofPresheafMap_app
      cell).mpr (fun ⟨b⟩ => hcell b)
  refine ⟨yoneda.preimage (homOfStrongTrans (pW'.vcomp snd)), ?_⟩
  have hpre : yoneda.map (yoneda.preimage (homOfStrongTrans (pW'.vcomp snd))) =
      homOfStrongTrans (pW'.vcomp snd) :=
    Functor.map_preimage yoneda _
  rw [hpre]
  exact hpb

end HodgeAtoms.Stack
