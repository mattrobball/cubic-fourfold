module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- At an object of `W` over a scheme, the value of the local map `d` at the
underlying point of `U` is the value of `h` at the image object in `X`. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_local_overlap_pointwise"]
theorem glueWellNighAffine_localOverlap_pointwise (X W : StackInGroupoids.{u})
    (f : StackInGroupoids.Hom W X) (U : Scheme.{u})
    (w : StackInGroupoids.Hom W (schemeStack U))
    (A : AlgSpace.{u}) (h : StackInGroupoids.Hom X (ofAlgSpace A))
    (d : AlgSpace.ofScheme.obj U ⟶ A)
    (hμ : letI : Category (StackInGroupoids.Hom W (ofAlgSpace A)) :=
        Pseudofunctor.StrongTrans.homCategory
      Nonempty (Pseudofunctor.StrongTrans.Modification
        ((w).vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom))
        ((f).vcomp h)))
    (L : Scheme.{u}) (uL : L ⟶ U)
    (z : W.toSchPseudofunctor.obj ⟨op L⟩) (y : X.toSchPseudofunctor.obj ⟨op L⟩)
    (e : ((f.app ⟨op L⟩).toFunctor.obj z) ≅ y)
    (hz : pt (yoneda.obj U) (((w.app ⟨op L⟩).toFunctor.obj z)) = uL) :
    d.hom.app (op L) uL = pt A.obj (((h.app ⟨op L⟩).toFunctor.obj y)) := by
  obtain ⟨μ⟩ := hμ
  have hmod := hom_eq A.obj ((μ.app ⟨op L⟩).toNatTrans.app z)
  have hL : pt A.obj
      (((w.vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)).app ⟨op L⟩).toFunctor.obj z) =
      d.hom.app (op L) uL := by
    rw [← hz]
    rfl
  have hR : pt A.obj (((f.vcomp h).app ⟨op L⟩).toFunctor.obj z) =
      pt A.obj (((h.app ⟨op L⟩).toFunctor.obj y)) :=
    hom_eq A.obj ((h.app ⟨op L⟩).toFunctor.map e.hom)
  exact hL.symm.trans (hmod.trans hR)

end HodgeAtoms.Stack
