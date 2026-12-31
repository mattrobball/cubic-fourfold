module

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_object_class.exists_unique
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_public.pullback_2
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_public.QuotientIso
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor_public.pullbackCompIso
import TauCeti.CategoryTheory.Sites.Abelian.LocallySurjective
import TauCeti.CategoryTheory.Sites.ShortExact
import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.CategoryTheory.Sites.Limits
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_object_class.locally_iso_of_image

/-!
# Local isomorphism of quotient objects with equal cokernel classes

If two objects `x` and `y` of `[B/A](U)` have the same class in `(cokernel d)(U)`, then there is
a covering sieve `S ∈ J U` such that for every `g : V ⟶ U` in `S`, the pullbacks `g^* x` and
`g^* y` are isomorphic in `[B/A](V)`.
-/

public section

universe w v u

open CategoryTheory CategoryTheory.Limits Opposite

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{w}]
  {A B : Sheaf J AddCommGrpCat.{w}} {d : A ⟶ B}

/-- Exactness of `A ⟶ B ⟶ cokernel d` on sections: any section of `B` over `V` killed by
`cokernel.π d` lies locally in the image of `d`. -/
theorem cokernel_pi_zero_locally_in_image {V : C} (b : B.obj.obj (op V))
    (hb : (cokernel.π d).hom.app (op V) b = 0) :
    Presheaf.imageSieve d.hom b ∈ J V := by
  let sc : ShortComplex (Sheaf J AddCommGrpCat.{w}) :=
    ShortComplex.mk d (cokernel.π d) (cokernel.condition d)
  have hex : sc.Exact := sc.exact_of_g_is_cokernel (cokernelIsCokernel d)
  have : Epi (kernel.lift (cokernel.π d) d (cokernel.condition d)) :=
    (sc.exact_iff_epi_kernel_lift).mp hex
  have : Sheaf.IsLocallySurjective (kernel.lift (cokernel.π d) d (cokernel.condition d)) :=
    Sheaf.isLocallySurjective_of_epi_addCommGrp _
  let scK : ShortComplex (Sheaf J AddCommGrpCat.{w}) :=
    ShortComplex.mk (kernel.ι (cokernel.π d)) (cokernel.π d) (kernel.condition _)
  obtain ⟨z, hz⟩ := scK.exists_app_eq_of_isLimit (kernelIsKernel (cokernel.π d)) (op V) b hb
  refine J.superset_covering ?_
    (Presheaf.imageSieve_mem J (kernel.lift (cokernel.π d) d (cokernel.condition d)).hom z)
  rintro W f ⟨a, ha⟩
  refine ⟨a, ?_⟩
  have hfac : kernel.lift (cokernel.π d) d (cokernel.condition d) ≫ kernel.ι (cokernel.π d) = d :=
    kernel.lift_ι _ _ _
  calc
    d.hom.app (op W) a
        = (kernel.lift (cokernel.π d) d (cokernel.condition d) ≫
            kernel.ι (cokernel.π d)).hom.app (op W) a := by rw [hfac]
    _ = (kernel.ι (cokernel.π d)).hom.app (op W)
          ((kernel.lift (cokernel.π d) d (cokernel.condition d)).hom.app (op W) a) :=
        ConcreteCategory.comp_apply _ _ a
    _ = (kernel.ι (cokernel.π d)).hom.app (op W) ((kernel (cokernel.π d)).obj.map f.op z) :=
        congrArg ((kernel.ι (cokernel.π d)).hom.app (op W)) ha
    _ = B.obj.map f.op ((kernel.ι (cokernel.π d)).hom.app (op V) z) :=
        NatTrans.naturality_apply (kernel.ι (cokernel.π d)).hom f.op z
    _ = B.obj.map f.op b := congrArg (B.obj.map f.op) hz

/-- If two objects `x` and `y` of `[B/A](U)` have the same cokernel class in `(cokernel d)(U)`,
then there is a covering sieve `S ∈ J U` such that `g^* x ≅ g^* y` for every `g : V ⟶ U` in `S`. -/
theorem quotientObjectClass_locally_iso (U : C) (x y : sliceQuotientObjects J A B d U)
    (hxy : quotientObjectClass U x = quotientObjectClass U y) :
    ∃ S : Sieve U, S ∈ J U ∧
      ∀ ⦃V : C⦄ (g : V ⟶ U), S g →
        Nonempty (QuotientObject.pullback J A B d g x ≅ QuotientObject.pullback J A B d g y) := by
  have key : ∀ {V : C} (b b' : B.obj.obj (op V)),
      (cokernel.π d).hom.app (op V) b = (cokernel.π d).hom.app (op V) b' →
        Presheaf.imageSieve d.hom (b - b') ∈ J V := fun b b' h =>
    cokernel_pi_zero_locally_in_image _ (by rw [map_sub, h, sub_self])
  refine quotientObject_locally_iso_of_imageSieve U x y fun V g px py => ?_
  exact key _ _ ((quotientObjectClass_spec U x (Over.mk g) px).trans
    ((congrArg ((Limits.cokernel d).obj.map g.op) hxy).trans
      (quotientObjectClass_spec U y (Over.mk g) py).symm))

end HodgeAtoms.Stack
