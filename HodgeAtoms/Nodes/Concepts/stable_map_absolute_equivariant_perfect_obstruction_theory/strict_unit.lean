module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nodalCartesianDerivedComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_triangle_comparison
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.square_iso
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cancel_face
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.face_paste
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.push_unit
import HodgeAtoms.Nodes.Concepts.dm_cotangent_torus_linearization_laws.pasted_cell
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.comm_eq_of_square_eq.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_refinement_base_change.isTwoCartesianWithCell_identity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.cartesianSquareCell.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nodalCartesianDerivedComparison.api

import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.square_mk.api

public section

open CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

universe u

namespace HodgeAtoms

attribute [local instance] HasDerivedCategory.standard _root_.Child1

set_option backward.isDefEq.respectTransparency false

local notation "Square[" Y ";" k "," p ";" f "," a "]" =>
  @HodgeAtoms.Stack.TwoCartesianSquareAt _ _ _ _ _ Y f a k p
local notation "Cell[" Y "," X ";" f "," g "]" =>
  @Iso _ (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "K[" f "," hS "," hX "]" => ringedToposTotalLeftPullback _ _ (E[f,hS,hX])
local notation "F[" f "," hS "," hX "]" => unboundedTotalDirectImage (E[f,hS,hX])

local notation "eqCell" h:arg =>
  @CategoryTheory.eqToIso (@Quiver.Hom SchPseudofunctor _ _ _)
    (Bicategory.homCategory (B := SchPseudofunctor) _ _) _ _ h

/-- For strictly commuting action and projection squares the unit equation
passes to derived direct image by cancellation against the identity square. -/
theorem nodalCartesianDerivedComparison_strictUnit
    {X S Y T : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom X S} {q : StackInGroupoids.Hom Y T}
    {k l : StackInGroupoids.Hom Y X} {g h : StackInGroupoids.Hom T S}
    {i : StackInGroupoids.Hom X Y} {j : StackInGroupoids.Hom S T}
    (P : Square[Y.toSchPseudofunctor; k, q; f, g])
    (A : Square[Y.toSchPseudofunctor; l, q; f, h])
    {p : k.vcomp f = q.vcomp g} {a : l.vcomp f = q.vcomp h}
    (hP : cartesianSquareCell P = eqCell p) (hA : cartesianSquareCell A = eqCell a)
    (d : i.vcomp q = f.vcomp j)
    (cP : i.vcomp k = Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    (cA : i.vcomp l = Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    (bP : j.vcomp g = Pseudofunctor.StrongTrans.id S.toSchPseudofunctor)
    (bA : j.vcomp h = Pseudofunctor.StrongTrans.id S.toSchPseudofunctor)
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    (L : DerivedCategory.{u + 1} (Mod[X]))
    (α : (K[k,hX,hY]).obj L ≅ (K[l,hX,hY]).obj L)
    (z : (K[g,hS,hT]).obj ((F[f,hS,hX]).obj L) ≅ (K[h,hS,hT]).obj ((F[f,hS,hX]).obj L))
    (hz : z.hom ≫ nodalCartesianDerivedComparison A hX hS hY hT L =
      nodalCartesianDerivedComparison P hX hS hY hT L ≫ (F[q,hT,hY]).map α.hom)
    (hα : (dmStackDerivedPullback i hY hX).mapIso α =
      dmDerivedUnitIso hX hY inferInstance inferInstance cP cA L) :
    (dmStackDerivedPullback j hT hS).mapIso z =
      dmDerivedUnitIso hS hT inferInstance inferInstance bP bA ((F[f,hS,hX]).obj L) := by
  let ix := Pseudofunctor.StrongTrans.id X.toSchPseudofunctor
  let is₀ := Pseudofunctor.StrongTrans.id S.toSchPseudofunctor
  have es : ix.vcomp f = f.vcomp is₀ :=
    (Category.id_comp (obj := StackInGroupoids.{u}) f).trans
      (Category.comp_id (obj := StackInGroupoids.{u}) f).symm
  have hu := unitors_eqToIso (F := X.toSchPseudofunctor) (G := S.toSchPseudofunctor) f es
  have hv : IsTwoCartesianWithCell f is₀ ix f (eqCell es) := by
    rw [← hu]
    exact isTwoCartesianWithCell_identity f
  have hp : IsTwoCartesianWithCell f g k q (eqCell p) :=
    IsTwoCartesianWithCell.of_square P.square P.apex_eq P.fst_heq P.snd_heq
      ((TwoCartesianSquareAt.comm_heq P).symm.trans
        (heq_of_eq ((cartesianSquareCell_eq_comm P).symm.trans hP)))
  have hd := withCell_cancel_eq p es d cP bP hp hv
  obtain ⟨sv, av, fv, gv, cv⟩ := hv.exists_square
  let V := TwoCartesianSquareAt.mk sv av fv gv
  have hV : cartesianSquareCell V = eqCell es :=
    (cartesianSquareCell_eq_comm V).trans (eq_of_heq ((TwoCartesianSquareAt.comm_heq V).trans (by rw [show V.square = sv from TwoCartesianSquareAt.square_mk _ _ _ _]; exact cv)))
  obtain ⟨sd, ad, fd, gd, cd⟩ := hd.exists_square
  let D := TwoCartesianSquareAt.mk sd ad fd gd
  have hD : cartesianSquareCell D = eqCell d :=
    (cartesianSquareCell_eq_comm D).trans (eq_of_heq ((TwoCartesianSquareAt.comm_heq D).trans (by rw [show D.square = sd from TwoCartesianSquareAt.square_mk _ _ _ _]; exact cd)))
  have hm := nodalCartesianDerivedComparison_identity f hX hS V (hV.trans hu.symm) L
  have : Mono (nodalCartesianDerivedComparison V hX hS hX hS L) := by
    refine @mono_of_mono _ _ _ _ _ _ ((F[f,hS,hX]).map ((dmDerivedPullbackIdentityIso X hX).hom.app L)) ?_
    rw [hm]
    infer_instance
  exact nodalCartesianDerivedComparison_unit P A D V cP cA bP bA
    (strictFacePasting P D V cP bP hP hD hV)
    (strictFacePasting A D V cA bA hA hD hV) hX hS hY hT L α z hz hα

end HodgeAtoms
