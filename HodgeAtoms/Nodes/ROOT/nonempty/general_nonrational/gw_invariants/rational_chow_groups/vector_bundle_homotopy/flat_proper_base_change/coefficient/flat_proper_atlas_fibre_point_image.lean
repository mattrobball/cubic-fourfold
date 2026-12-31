module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.def.stack_layer.representation_source_projection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_map_of_scheme_comp
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofObj_app_schemeMap
import HodgeAtoms.Nodes.«def».chow.stack_coarse_generic_point_eq_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.def.stack_layer.space_rep_comparison_mono
import Mathlib.RingTheory.HopkinsLevitzki

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open CategoryTheory.Limits
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- A point of a scheme representing the fibre of `aU ≫ q` over `rV` maps
under `q` to the point `rV`: the representing 2-fibre product point over the
test scheme `T` restricts along the residue field of `t` to an isomorphism in
the fibre of `V` over that field between the two composites. Step of
`flat_proper_atlas_fibre_generic_point`. -/
@[blueprint "flat_proper_atlas_fibre_point_image"]
theorem flatProperAtlasFibrePointImage {W V : StackInGroupoids.{u}}
    (q : StackInGroupoids.Hom W V)
    (F : Type u) [Field F]
    (rV : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) V)
    (U : Scheme.{u})
    (aU : StackInGroupoids.Hom (schemeStack U) W)
    (R : SpaceRep (aU.vcomp q) rV) (T : Scheme.{u})
    (e : yoneda.obj T ≅ R.space) (h : T ⟶ U)
    (hh : yoneda.map h = e.hom ≫ R.toSource) :
    ∀ t : T, stackPointsMap q (StackPoints.ofScheme aU (h t)) =
      StackPoints.ofScheme rV (IsLocalRing.closedPoint F) := by
  intro t
  rw [stackPointsMap_ofScheme_comp]
  -- Restrict the representing point of `R` along `Spec κ(t) → T`.
  let x : R.space.obj (op (Spec (T.residueField t))) :=
    e.hom.app (op (Spec (T.residueField t))) (T.fromSpecResidueField t)
  have hsrc :
      R.toSource.app (op (Spec (T.residueField t))) x =
        T.fromSpecResidueField t ≫ h := by
    have hcongr :=
      congrArg (fun (f : yoneda.obj T ⟶ yoneda.obj U) =>
        f.app (op (Spec (T.residueField t))) (T.fromSpecResidueField t)) hh
    simp only [NatTrans.comp_app, types_comp_apply] at hcongr
    exact hcongr.symm.trans rfl
  let s : Spec (T.residueField t) ⟶ Spec (CommRingCat.of F) :=
    R.toBase.app (op (Spec (T.residueField t))) x
  -- Components as the raw fibre objects used by `ofObj_app_schemeMap`.
  have hfst :
      (R.objOf x).fst =
        (⟨⟨T.fromSpecResidueField t ≫ h⟩⟩ :
          (schemeStack U).toSchPseudofunctor.obj
            ⟨op (Spec (T.residueField t))⟩) := by
    apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U)
      (op (Spec (T.residueField t)))).injective
    have h1 := SpaceRep.objOf_fst (S := R) (d := op (Spec (T.residueField t))) x
    rw [h1, hsrc, objEquiv_schemePt]
    rfl
  have hsnd :
      (R.objOf x).snd =
        (⟨⟨s⟩⟩ :
          (schemeStack (Spec (CommRingCat.of F))).toSchPseudofunctor.obj
            ⟨op (Spec (T.residueField t))⟩) := by
    apply (Pseudofunctor.ofPresheaf.objEquiv
      (P := yoneda.obj (Spec (CommRingCat.of F)))
      (op (Spec (T.residueField t)))).injective
    have h1 := SpaceRep.objOf_snd (S := R) (d := op (Spec (T.residueField t))) x
    rw [h1, objEquiv_schemePt]
    rfl
  -- Unique point of `Spec κ(t)` and of `Spec F`.
  let pt : Spec (T.residueField t) := IsLocalRing.closedPoint (T.residueField t)
  have hpt_t : T.fromSpecResidueField t pt = t :=
    Scheme.fromSpecResidueField_apply t pt
  have hs_pt : s pt = IsLocalRing.closedPoint F := by
    have : Subsingleton (Spec (CommRingCat.of F)) :=
      inferInstanceAs (Subsingleton (PrimeSpectrum F))
    exact Subsingleton.elim _ _
  -- Rewrite both sides via `ofObj_app_schemeMap`.
  rw [show h t = (T.fromSpecResidueField t ≫ h) pt by
    simp [Scheme.Hom.comp_apply, hpt_t]]
  rw [← StackPoints.ofObj_app_schemeMap (aU.vcomp q)
    (T.fromSpecResidueField t ≫ h) pt]
  rw [← hs_pt, ← StackPoints.ofObj_app_schemeMap rV s pt]
  -- Cast along the component equalities and apply the fibre iso of `R.objOf x`.
  refine coarseGenericPoint_eq_of_iso _ _ ?_ pt
  exact
    (eqToIso (congrArg ((aU.vcomp q).app
      ⟨op (Spec (T.residueField t))⟩).toFunctor.obj hfst)).symm ≪≫
      (R.objOf x).iso ≪≫
      eqToIso (congrArg (rV.app
        ⟨op (Spec (T.residueField t))⟩).toFunctor.obj hsnd)

end HodgeAtoms.Stack
