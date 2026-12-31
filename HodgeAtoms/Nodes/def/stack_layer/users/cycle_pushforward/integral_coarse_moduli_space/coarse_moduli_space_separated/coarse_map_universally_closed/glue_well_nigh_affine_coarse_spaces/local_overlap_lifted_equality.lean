module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.local_overlap_pointwise

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- At a scheme point lifting to the presenting scheme `V_i`, the two local maps
agree: the point of `V_i` gives an object of `W_i` over the point lying over the
given point of `U_i` (through the modification identifying `v_i` followed by `w_i`
with `q_i`), the local lifting hypothesis at `j` gives an object of `W_j` with the
same image in `X`, and the pointwise computation identifies both values with the
value of `h` at that object of `X`. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_local_overlap_lifted_equality"]
theorem glueWellNighAffine_localOverlap_liftedEquality (X Wi Wj : StackInGroupoids.{u})
    (fi : StackInGroupoids.Hom Wi X) (fj : StackInGroupoids.Hom Wj X)
    (Ui Uj : Scheme.{u})
    (wi : StackInGroupoids.Hom Wi (schemeStack Ui))
    (wj : StackInGroupoids.Hom Wj (schemeStack Uj))
    (Vi : Scheme.{u}) (vi : StackInGroupoids.Hom (schemeStack Vi) Wi) (qi : Vi ⟶ Ui)
    (hqi_mod : Nonempty (Pseudofunctor.StrongTrans.Modification
      ((vi).vcomp wi) (HodgeAtoms.Stack.ofPresheafHom (yoneda.map qi))))
    (M' : AlgSpace.{u}) (π' : StackInGroupoids.Hom X (ofAlgSpace M'))
    (gi : AlgSpace.ofScheme.obj Ui ⟶ M') (gj : AlgSpace.ofScheme.obj Uj ⟶ M')
    (hπi : ∀ (T : Scheme.{u}) (z : Wi.toSchPseudofunctor.obj ⟨op T⟩),
      pt M'.obj (((π'.app ⟨op T⟩).toFunctor.obj ((fi.app ⟨op T⟩).toFunctor.obj z))) =
        (gi).hom.app (op T) (pt (yoneda.obj Ui) (((wi.app ⟨op T⟩).toFunctor.obj z))))
    (hliftj : ∀ (T : Scheme.{u}) (y : X.toSchPseudofunctor.obj ⟨op T⟩) (uj : T ⟶ Uj),
      pt M'.obj (((π'.app ⟨op T⟩).toFunctor.obj y)) = (gj).hom.app (op T) uj →
      ∃ z : Wj.toSchPseudofunctor.obj ⟨op T⟩,
        ∃ _e : ((fj.app ⟨op T⟩).toFunctor.obj z) ≅ y,
        pt (yoneda.obj Uj) (((wj.app ⟨op T⟩).toFunctor.obj z)) = uj)
    (A : AlgSpace.{u}) (h : StackInGroupoids.Hom X (ofAlgSpace A))
    (di : AlgSpace.ofScheme.obj Ui ⟶ A) (dj : AlgSpace.ofScheme.obj Uj ⟶ A)
    (hμi : letI : Category (StackInGroupoids.Hom Wi (ofAlgSpace A)) :=
        Pseudofunctor.StrongTrans.homCategory
      Nonempty (Pseudofunctor.StrongTrans.Modification
        ((wi).vcomp (HodgeAtoms.Stack.ofPresheafHom (di).hom))
        ((fi).vcomp h)))
    (hμj : letI : Category (StackInGroupoids.Hom Wj (ofAlgSpace A)) :=
        Pseudofunctor.StrongTrans.homCategory
      Nonempty (Pseudofunctor.StrongTrans.Modification
        ((wj).vcomp (HodgeAtoms.Stack.ofPresheafHom (dj).hom))
        ((fj).vcomp h)))
    (T : Scheme.{u}) (uiT : T ⟶ Ui) (ujT : T ⟶ Uj) (vT : T ⟶ Vi)
    (hgjT : (gi).hom.app (op T) uiT = (gj).hom.app (op T) ujT)
    (hqi : vT ≫ qi = uiT) :
    (di).hom.app (op T) uiT = (dj).hom.app (op T) ujT := by
  classical
  obtain ⟨μ⟩ := hqi_mod
  have hzp : pt (yoneda.obj Ui)
      (((wi.app ⟨op T⟩).toFunctor.obj
        ((vi.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk vT))))) = uiT := by
    have h1 := hom_eq (yoneda.obj Ui)
      ((μ.app ⟨op T⟩).toNatTrans.app (ULift.up (Discrete.mk vT)))
    rw [← hqi]
    exact h1
  obtain ⟨zj, ej, hzj⟩ := hliftj T
    (((fi.app ⟨op T⟩).toFunctor.obj
      ((vi.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk vT)))))
    ujT (by rw [hπi T _, hzp]; exact hgjT)
  have hi := glueWellNighAffine_localOverlap_pointwise X Wi fi Ui wi A h
    di hμi T uiT _ (((fi.app ⟨op T⟩).toFunctor.obj
      ((vi.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk vT))))) (Iso.refl _) hzp
  have hj := glueWellNighAffine_localOverlap_pointwise X Wj fj Uj wj A h
    dj hμj T ujT zj _ ej hzj
  exact hi.trans hj.symm

end HodgeAtoms.Stack
