module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.atlas_common_refinement
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_exists_of_source_equiv
import HodgeAtoms.Nodes.«def».stack_layer.space_representation_iso_over_point
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points.api
import HodgeAtoms.Nodes.«def».stack_layer.nonempty_modification_of_eq
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt

/-!
# Transport of a `SpaceRep` to `pOver.left ×_𝒳 a𝒳`

Step of
`finite_inertia_slice_quotient_algebraic_smooth_atlas_presentation_transport_comparison_b0_restriction_eq_over`:
given `S` representing `a0 ×_𝒳 t`, a 2-isomorphism `a𝒳 ≅ a0` and a 2-isomorphism
`t ≅ (yoneda.map eT) ≫ pOver.left`, transport `S` to a representation of
`pOver.left ×_𝒳 a𝒳` whose representing space is isomorphic to `S.space` over `U'` through
`S.toSource`.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Limits
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Transport of `S : SpaceRep a0 t` along `αa : a𝒳 ≅ a0` and `β : t ≅ (yoneda.map eT) ≫
pOver.left`, with the two factors swapped and the scheme isomorphism `eT` absorbed, gives a
representation `R` of `pOver.left ×_𝒳 a𝒳` and an isomorphism `R.space ≅ S.space` carrying
`S.toSource` to `R.toBase`. -/
@[blueprint "finite_inertia_slice_quotient_algebraic_smooth_atlas_presentation_transport_comparison_b0_restriction_eq_over_transport"]
theorem finiteInertia_sliceQuotientAlgebraic_smoothAtlas_presentation_transport_comparisonB0_restrictionEqOver_transport
    (U' Ua T : Scheme.{u})
    (𝒳 : StackOver (⊤_ Scheme.{u}))
    (a0 : StackInGroupoids.Hom (schemeStack U') 𝒳.X)
    (a𝒳 : (schemeStack U').toSchPseudofunctor.StrongTrans 𝒳.X.toSchPseudofunctor)
    (pOver : StackOver.Hom
      (schemeOverStack (Over.mk (Limits.terminal.from Ua))) 𝒳)
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans 𝒳.X.toSchPseudofunctor)
    (S : SpaceRep a0 t)
    (eT : T ≅ Ua)
    (αa : @Iso _ Pseudofunctor.StrongTrans.homCategory a𝒳 a0)
    (β : @Iso _ Pseudofunctor.StrongTrans.homCategory t
      (Pseudofunctor.StrongTrans.vcomp
        (Pseudofunctor.ofPresheafMap (CategoryTheory.yoneda.map eT.hom))
        pOver.left)) :
    ∃ (R : SpaceRep pOver.left a𝒳) (φ : R.space ≅ S.space),
      φ.hom ≫ S.toSource = R.toBase := by
  -- Step 1: swap the two factors of `S`, giving `O' : SpaceRep t a0` on the same space.
  obtain ⟨O', hspace, hswap⟩ :=
    atlas_pair_common_smooth_refinement_chart_projection_swapped_representation a0 t S
  have hcast : ∀ (b : Scheme.{u}ᵒᵖ) (x : O'.space.obj b),
      (eqToIso hspace).hom.app b x = hspace ▸ x := by
    intro b x
    have hgen : ∀ {F G : SchemePresheaf.{u}} (h : F = G) (y : F.obj b),
        (eqToIso h).hom.app b y = h ▸ y := by
      intro F G h y
      cases h
      rfl
    exact hgen hspace x
  have hSwap : (eqToIso hspace).hom ≫ S.toSource = O'.toBase := by
    ext b x
    change S.toSource.app b ((eqToIso hspace).hom.app b x) = O'.toBase.app b x
    rw [hcast, SpaceRep.toSource_app, SpaceRep.toBase_app, SpaceRep.objOf_eq]
    exact hswap b x
  -- Step 2: absorb `eT`, giving a representation of `pOver.left ×_𝒳 a0`.
  let eA : StackInGroupoids.Hom (schemeStack T) (schemeStack Ua) :=
    Pseudofunctor.ofPresheafMap (yoneda.map eT.hom)
  let eA' : StackInGroupoids.Hom (schemeStack Ua) (schemeStack T) :=
    Pseudofunctor.ofPresheafMap (yoneda.map eT.inv)
  have hAA' : eA.vcomp eA' = Pseudofunctor.StrongTrans.id _ :=
    strongTrans_eq_of_pt (P := yoneda.obj T) (fun B x => by
      show pt (yoneda.obj T) x ≫ eT.hom ≫ eT.inv = pt (yoneda.obj T) x
      exact (congrArg (fun q => pt (yoneda.obj T) x ≫ q) eT.hom_inv_id).trans
        (Category.comp_id _))
  have hA'A : eA'.vcomp eA = Pseudofunctor.StrongTrans.id _ :=
    strongTrans_eq_of_pt (P := yoneda.obj Ua) (fun B x => by
      show pt (yoneda.obj Ua) x ≫ eT.inv ≫ eT.hom = pt (yoneda.obj Ua) x
      exact (congrArg (fun q => pt (yoneda.obj Ua) x ≫ q) eT.inv_hom_id).trans
        (Category.comp_id _))
  obtain ⟨ηAA'⟩ := nonempty_modification_of_eq hAA'
  obtain ⟨ηA'A⟩ := nonempty_modification_of_eq hA'A
  obtain ⟨R₂, e₂, hR₂⟩ :=
    SpaceRep.exists_of_sourceEquiv eA eA' ηAA' ηA'A β.inv.as O'
  -- Step 3: transport the point `a0` to `a𝒳` along `αa.symm`, keeping the `S`-iso property.
  let P : BaseHomProperty.{u} :=
    fun {F W} p => ∃ e : F ≅ S.space, HEq p (e.hom ≫ S.toSource)
  have hP : P R₂.toBase := by
    refine ⟨e₂ ≪≫ eqToIso hspace, ?_⟩
    apply heq_of_eq
    rw [Iso.trans_hom, Category.assoc, hSwap]
    exact hR₂
  obtain ⟨R', hP'⟩ := SpaceRep.iso_congr_point αa.symm R₂ hP
  obtain ⟨φ, hφ⟩ : ∃ e : R'.space ≅ S.space, HEq R'.toBase (e.hom ≫ S.toSource) :=
    hP'
  exact ⟨R', φ, (eq_of_heq hφ).symm⟩

end HodgeAtoms.Stack
