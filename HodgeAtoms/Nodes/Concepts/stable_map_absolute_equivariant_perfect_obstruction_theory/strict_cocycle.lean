module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nodalCartesianDerivedComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_triangle_comparison
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.square_iso
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cancel_face
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.face_paste
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.push_cocycle
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.paste_eq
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

/-- A Cartesian projection at the triple product and the strict face identities
suffice for the derived direct image cocycle. -/
theorem nodalCartesianDerivedComparison_strictCocycle
    {X S Y T Z W : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom X S} {q : StackInGroupoids.Hom Y T}
    {r : StackInGroupoids.Hom Z W}
    {k l : StackInGroupoids.Hom Y X} {g h : StackInGroupoids.Hom T S}
    {i₀ i₁ i₂ : StackInGroupoids.Hom Z Y} {j₀ j₁ j₂ : StackInGroupoids.Hom W T}
    {u₀ u₁ u₂ : StackInGroupoids.Hom Z X} {v₀ v₁ v₂ : StackInGroupoids.Hom W S}
    (P : Square[Y.toSchPseudofunctor; k, q; f, g])
    (A : Square[Y.toSchPseudofunctor; l, q; f, h])
    {p : k.vcomp f = q.vcomp g} {a : l.vcomp f = q.vcomp h}
    (hP : cartesianSquareCell P = eqCell p) (hA : cartesianSquareCell A = eqCell a)
    (d₀ : i₀.vcomp q = r.vcomp j₀) (t₀ : u₀.vcomp f = r.vcomp v₀)
    (d₁ : i₁.vcomp q = r.vcomp j₁) (t₁ : u₁.vcomp f = r.vcomp v₁)
    (d₂ : i₂.vcomp q = r.vcomp j₂) (t₂ : u₂.vcomp f = r.vcomp v₂)
    (hv₀ : IsTwoCartesianWithCell f v₀ u₀ r (eqCell t₀))
    (cP₀ : i₀.vcomp k = u₀) (bP₀ : j₀.vcomp g = v₀)
    (cA₀ : i₀.vcomp l = u₁) (bA₀ : j₀.vcomp h = v₁)
    (cP₁ : i₁.vcomp k = u₀) (bP₁ : j₁.vcomp g = v₀)
    (cA₁ : i₁.vcomp l = u₂) (bA₁ : j₁.vcomp h = v₂)
    (cP₂ : i₂.vcomp k = u₁) (bP₂ : j₂.vcomp g = v₁)
    (cA₂ : i₂.vcomp l = u₂) (bA₂ : j₂.vcomp h = v₂)
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    (hZ : IsDeligneMumford Z) (hW : IsDeligneMumford W)
    (L : DerivedCategory.{u + 1} (Mod[X]))
    (α : (K[k,hX,hY]).obj L ≅ (K[l,hX,hY]).obj L)
    (z : (K[g,hS,hT]).obj ((F[f,hS,hX]).obj L) ≅ (K[h,hS,hT]).obj ((F[f,hS,hX]).obj L))
    (hz : z.hom ≫ nodalCartesianDerivedComparison A hX hS hY hT L =
      nodalCartesianDerivedComparison P hX hS hY hT L ≫ (F[q,hT,hY]).map α.hom)
    (hm : ∀ V₂ : Square[Z.toSchPseudofunctor; u₂, r; f, v₂],
      Mono (nodalCartesianDerivedComparison V₂ hX hS hZ hW L))
    (hα : (dmStackDerivedPullback i₁ hY hZ).mapIso α =
      dmDerivedCocycleIso hX hY hZ inferInstance inferInstance inferInstance
        (cP₁.trans cP₀.symm) (cA₀.trans cP₂.symm) (cA₂.trans cA₁.symm) L α) :
    (dmStackDerivedPullback j₁ hT hW).mapIso z =
      dmDerivedCocycleIso hS hT hW inferInstance inferInstance inferInstance
        (bP₁.trans bP₀.symm) (bA₀.trans bP₂.symm) (bA₂.trans bA₁.symm) ((F[f,hS,hX]).obj L) z := by
  have hp : IsTwoCartesianWithCell f g k q (eqCell p) :=
    IsTwoCartesianWithCell.of_square P.square P.apex_eq P.fst_heq P.snd_heq
      ((TwoCartesianSquareAt.comm_heq P).symm.trans
        (heq_of_eq ((cartesianSquareCell_eq_comm P).symm.trans hP)))
  have ha : IsTwoCartesianWithCell f h l q (eqCell a) :=
    IsTwoCartesianWithCell.of_square A.square A.apex_eq A.fst_heq A.snd_heq
      ((TwoCartesianSquareAt.comm_heq A).symm.trans
        (heq_of_eq ((cartesianSquareCell_eq_comm A).symm.trans hA)))
  have hd₀ := withCell_cancel_eq p t₀ d₀ cP₀ bP₀ hp hv₀
  have hd₁ := withCell_cancel_eq p t₀ d₁ cP₁ bP₁ hp hv₀
  have hv₁ := withCell_paste_eq a t₁ d₀ cA₀ bA₀ ha hd₀
  have hd₂ := withCell_cancel_eq p t₁ d₂ cP₂ bP₂ hp hv₁
  have hv₂ := withCell_paste_eq a t₂ d₁ cA₁ bA₁ ha hd₁
  obtain ⟨s₀D, e₀D, f₀D, g₀D, c₀D⟩ := hd₀.exists_square
  let D₀ := TwoCartesianSquareAt.mk s₀D e₀D f₀D g₀D
  have hD₀ : cartesianSquareCell D₀ = eqCell d₀ :=
    (cartesianSquareCell_eq_comm D₀).trans (eq_of_heq ((TwoCartesianSquareAt.comm_heq D₀).trans (by
      rw [show D₀.square = s₀D from TwoCartesianSquareAt.square_mk _ _ _ _]
      exact c₀D)))
  obtain ⟨s₀V, e₀V, f₀V, g₀V, c₀V⟩ := hv₀.exists_square
  let V₀ := TwoCartesianSquareAt.mk s₀V e₀V f₀V g₀V
  have hV₀ : cartesianSquareCell V₀ = eqCell t₀ :=
    (cartesianSquareCell_eq_comm V₀).trans (eq_of_heq ((TwoCartesianSquareAt.comm_heq V₀).trans (by
      rw [show V₀.square = s₀V from TwoCartesianSquareAt.square_mk _ _ _ _]
      exact c₀V)))
  obtain ⟨s₁D, e₁D, f₁D, g₁D, c₁D⟩ := hd₁.exists_square
  let D₁ := TwoCartesianSquareAt.mk s₁D e₁D f₁D g₁D
  have hD₁ : cartesianSquareCell D₁ = eqCell d₁ :=
    (cartesianSquareCell_eq_comm D₁).trans (eq_of_heq ((TwoCartesianSquareAt.comm_heq D₁).trans (by
      rw [show D₁.square = s₁D from TwoCartesianSquareAt.square_mk _ _ _ _]
      exact c₁D)))
  obtain ⟨s₁V, e₁V, f₁V, g₁V, c₁V⟩ := hv₁.exists_square
  let V₁ := TwoCartesianSquareAt.mk s₁V e₁V f₁V g₁V
  have hV₁ : cartesianSquareCell V₁ = eqCell t₁ :=
    (cartesianSquareCell_eq_comm V₁).trans (eq_of_heq ((TwoCartesianSquareAt.comm_heq V₁).trans (by
      rw [show V₁.square = s₁V from TwoCartesianSquareAt.square_mk _ _ _ _]
      exact c₁V)))
  obtain ⟨s₂D, e₂D, f₂D, g₂D, c₂D⟩ := hd₂.exists_square
  let D₂ := TwoCartesianSquareAt.mk s₂D e₂D f₂D g₂D
  have hD₂ : cartesianSquareCell D₂ = eqCell d₂ :=
    (cartesianSquareCell_eq_comm D₂).trans (eq_of_heq ((TwoCartesianSquareAt.comm_heq D₂).trans (by
      rw [show D₂.square = s₂D from TwoCartesianSquareAt.square_mk _ _ _ _]
      exact c₂D)))
  obtain ⟨s₂V, e₂V, f₂V, g₂V, c₂V⟩ := hv₂.exists_square
  let V₂ := TwoCartesianSquareAt.mk s₂V e₂V f₂V g₂V
  have hV₂ : cartesianSquareCell V₂ = eqCell t₂ :=
    (cartesianSquareCell_eq_comm V₂).trans (eq_of_heq ((TwoCartesianSquareAt.comm_heq V₂).trans (by
      rw [show V₂.square = s₂V from TwoCartesianSquareAt.square_mk _ _ _ _]
      exact c₂V)))
  have := hm V₂
  exact nodalCartesianDerivedComparison_cocycle P A D₀ V₀ D₁ V₁ D₂ V₂
    cP₀ bP₀ cA₀ bA₀ cP₁ bP₁ cA₁ bA₁ cP₂ bP₂ cA₂ bA₂
    (strictFacePasting P D₀ V₀ cP₀ bP₀ hP hD₀ hV₀)
    (strictFacePasting A D₀ V₁ cA₀ bA₀ hA hD₀ hV₁)
    (strictFacePasting P D₁ V₀ cP₁ bP₁ hP hD₁ hV₀)
    (strictFacePasting A D₁ V₂ cA₁ bA₁ hA hD₁ hV₂)
    (strictFacePasting P D₂ V₁ cP₂ bP₂ hP hD₂ hV₁)
    (strictFacePasting A D₂ V₂ cA₂ bA₂ hA hD₂ hV₂)
    hX hS hY hT hZ hW L α z hz hα

end HodgeAtoms
