module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.isom_space
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.dm_separated_finite_self_isom
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum.finite_presheaf_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.closedSubstack_inherits_stack_properties
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import TauCeti.AlgebraicGeometry.Morphisms.StalkMap
import Hironaka.Scheme.Smooth.ExceptionalBaseChange

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- The automorphism space of a field-valued point `r` of an integral closed
substack `Y` is represented by a scheme finite and etale over `Spec F`.
Finiteness is finite inertia (Vistoli, Lemma 1.13, journal page 620:
inertia is finite when the stack is separated of finite type over a
scheme), and the diagonal is unramified (Proposition 7.15, journal
pages 665-666). Lemma 1.13 does not conclude etale: etaleness over `Spec F`
is the field case, since a finite unramified scheme over a field is
flat, hence etale. (Item 1.18 is normalization, not this.) -/
@[blueprint "generic_chart_aut_finite_etale"]
theorem genericChart_aut_finiteEtale {K : Type u} [Field K]
    {X : StackOver (Spec (CommRingCat.of K))}
    (Y : IntegralClosedSubstack X)
    (F : Type u) [Field F]
    (r : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) Y.W.toStack) :
    ∃ (Rr : SpaceRep r r) (AutF : Scheme.{u}) (e : yoneda.obj AutF ≅ Rr.isomSpace),
      IsFinite (yoneda.preimage (e.hom ≫ Rr.isomToBase)) ∧
      Etale (yoneda.preimage (e.hom ≫ Rr.isomToBase)) := by
  classical
  obtain ⟨hDM, hSep, -⟩ := closedSubstack_inherits_stack_properties X Y
  obtain ⟨Rr, -⟩ :=
    (hDM.isAlgebraicStack.diagonal (Spec (CommRingCat.of F)) r).2.2
      (Spec (CommRingCat.of F)) r
  have hfin : MorphismProperty.presheaf @IsFinite Rr.isomToBase :=
    dmSeparated_finiteSelfIsom _ hDM hSep _ r Rr
  obtain ⟨AutF, e, hAutFin⟩ := (finite_presheaf_iff Rr.isomToBase).mp hfin
  refine ⟨Rr, AutF, e, hAutFin, ?_⟩
  -- The structure map `f : AutF ⟶ Spec F` is finite (above); we show it is
  -- formally unramified, by descending along the etale surjection from an
  -- etale presentation of the automorphism space, and flat over a field.
  set f : AutF ⟶ Spec (CommRingCat.of F) :=
    yoneda.preimage (e.hom ≫ Rr.isomToBase) with hf_def
  have hUnram : ∃ π : EtalePresentation Rr.isomSpace,
      FormallyUnramified (yoneda.preimage (π.a ≫ Rr.isomToBase)) ∧
        LocallyOfFiniteType (yoneda.preimage (π.a ≫ Rr.isomToBase)) :=
    (dm_etale_atlas_criterion _ hDM.isAlgebraicStack).mpr hDM _ r r Rr
  obtain ⟨π, hπUnram, hπLFT⟩ := hUnram
  set q : π.U ⟶ AutF := yoneda.preimage (π.a ≫ e.inv) with hq_def
  have hqf : q ≫ f = yoneda.preimage (π.a ≫ Rr.isomToBase) := by
    apply yoneda.map_injective
    simp only [hq_def, hf_def, yoneda.map_comp, yoneda.map_preimage]
    simp [Category.assoc]
  have hqAtlas : TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas (yoneda.map q) := by
    rw [hq_def, yoneda.map_preimage]
    exact π.isEtaleAtlas.comp_iso e.symm
  obtain ⟨hqEt, hqSurj⟩ :=
    (TauCeti.AlgebraicGeometry.Spaces.etaleAtlas_yoneda_map_iff q).mp hqAtlas
  haveI : Etale q := hqEt
  haveI : Surjective q := hqSurj
  haveI : IsFinite f := hAutFin
  haveI : Flat f := AlgebraicGeometry.flat_of_field f
  haveI : FormallyUnramified (q ≫ f) := by
    rw [hqf]
    exact hπUnram
  haveI : LocallyOfFiniteType (q ≫ f) := by
    rw [hqf]
    exact hπLFT
  haveI : FormallyUnramified f := FormallyUnramified.of_comp_surjective q f
  exact Etale.of_formallyUnramified_of_flat f

end HodgeAtoms.Stack
