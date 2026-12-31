module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.lift_comp_inclusion
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.factor_proper_separated.cancel_ff.representable_cancel
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.atlas_common_refinement
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import StacksFrontier.AlgebraicGeometry.Descent.SchemeProperty.Reduced
import StacksFrontier.AlgebraicGeometry.Spaces.ReducedClosedSubspace

/-!
# An etale scheme chart of an integral stack is reduced

Step 2 of the decomposition of
`dense_open_of_nonzero_rational_section`: any scheme `D` with a representable etale chart
`t : h_D -> X` to an integral stack `X` (with every object of `X` in the integral closed
substack) is reduced. No surjectivity of `t` is assumed.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Let `X` be a stack over `B` with an integral closed substack `hX` containing every object
of `X`, and let `t : h_D -> X` be representable etale. Then `D` is reduced: lift `t` to the
closed substack, transfer representability along the inclusion, pull a reduced etale surjective
atlas back over the lifted chart, and descend reducedness along the resulting etale surjection
from a smooth chart over the (reduced) atlas scheme. -/
@[blueprint "dense_open_chart_reduced"]
theorem etaleChart_isReduced_of_integralClosedSubstack {B : Scheme.{u}} (X : StackOver B)
    (hX : IntegralSubstack.IntegralClosedSubstack X)
    (_hall : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : X.X.toSchPseudofunctor.obj T),
      hX.W.objects.prop T x)
    {D : Scheme.{u}} (t : StackInGroupoids.Hom (schemeStack D) X.X)
    (ht : IsRepresentableWith (HoldsViaSome @Etale) t) :
    AlgebraicGeometry.IsReduced D := by
  classical
  letI : (hX.W.objects : X.X.toSchPseudofunctor.ObjectProperty).IsClosedUnderMapObj :=
    hX.W.isClosedUnderMapObj
  have hlift : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (w : (schemeStack D).toSchPseudofunctor.obj T),
      hX.W.objects.prop T ((t.app T).toFunctor.obj w) :=
    fun T w => _hall T _
  let tW : StackInGroupoids.Hom (schemeStack D) hX.W.toStack := hX.W.lift t hlift
  have htW : IsRepresentableWith (HoldsViaSome @Etale) tW := by
    have hcomp : Pseudofunctor.StrongTrans.vcomp tW
        (Pseudofunctor.ObjectProperty.ι hX.W.objects) = t :=
      hX.W.lift_comp_inclusion t hlift
    have htcomp : IsRepresentableWith (HoldsViaSome @Etale)
        (Pseudofunctor.StrongTrans.vcomp tW
          (Pseudofunctor.ObjectProperty.ι hX.W.objects)) := by
      rw [hcomp]
      exact ht
    refine isRepresentableWith_of_comp_fullyFaithful tW
      (Pseudofunctor.ObjectProperty.ι hX.W.objects)
      (fun T => inferInstance) (fun T => ?_) ?_
    · have hι : (hX.W.objects.ι.app ⟨op T⟩).toFunctor =
          (hX.W.objects.prop ⟨op T⟩).ι := rfl
      rw [hι]
      exact ⟨CategoryTheory.Functor.FullyFaithful.full
          (CategoryTheory.ObjectProperty.fullyFaithfulι (hX.W.objects.prop ⟨op T⟩)),
        CategoryTheory.Functor.FullyFaithful.faithful
          (CategoryTheory.ObjectProperty.fullyFaithfulι (hX.W.objects.prop ⟨op T⟩))⟩
    exact htcomp
  obtain ⟨U, p, hpE, hpS⟩ := hX.etaleAtlas_exists
  haveI : AlgebraicGeometry.IsReduced U := hX.etaleAtlases_reduced U p hpE hpS
  obtain ⟨R, π, hπE⟩ := hpE.2.2 D tW
  obtain ⟨R₂, hR₂S⟩ := hpS.2.2 D tW
  have hS : HoldsViaSome @Surjective R.toBase :=
    (representation_invariance (P := HoldsViaSome @Surjective) (Or.inr (Or.inl rfl))
      R₂ R).mp hR₂S
  have hπS : Surjective (yoneda.preimage (π.a ≫ R.toBase)) :=
    (holdsViaSome_iff_holdsViaEvery (Or.inr (Or.inl rfl))
      R.isAlgebraicSpace R.toBase).mp hS π
  obtain ⟨R', hR'⟩ := htW.2.2 U p
  have hR'Smooth : HoldsViaSome @Smooth R'.toBase := by
    obtain ⟨π', hπ'⟩ := hR'
    refine ⟨π', ?_⟩
    haveI := hπ'
    infer_instance
  obtain ⟨O', hspace, -⟩ :=
    atlas_pair_common_smooth_refinement_chart_projection_swapped_representation p tW R
  have hO'Smooth : HoldsViaSome @Smooth O'.toBase :=
    (representation_invariance (Or.inl rfl) R' O').mp hR'Smooth
  let e : R.space ≅ O'.space := eqToIso hspace.symm
  let π' : EtalePresentation O'.space :=
    ⟨π.U, π.a ≫ e.hom, π.isEtaleAtlas.comp_iso e⟩
  have hπ'Smooth : Smooth (yoneda.preimage (π'.a ≫ O'.toBase)) :=
    (holdsViaSome_iff_holdsViaEvery (Or.inl rfl)
      O'.isAlgebraicSpace O'.toBase).mp hO'Smooth π'
  haveI : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπE
  haveI : Surjective (yoneda.preimage (π.a ≫ R.toBase)) := hπS
  haveI : AlgebraicGeometry.IsReduced π.U :=
    Stacks.AlgebraicGeometry.isReduced_of_smooth (yoneda.preimage (π'.a ≫ O'.toBase))
  exact Stacks.AlgebraicGeometry.isReduced_of_flat_of_surjective
    (yoneda.preimage (π.a ≫ R.toBase))

end HodgeAtoms.Stack
