module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.descends
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.restricted_truncated_family
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.is_descended_moving_coefficient
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_obstruction_arrow
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom

import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.stage_splitting.component_splitting.moving_vanishing.moving_zero
import HodgeAtoms.Nodes.Concepts.classical_fixed_cotangent_obstruction_map.trivial_descent
import HodgeAtoms.Nodes.Concepts.classical_fixed_cotangent_obstruction_map.trivial_descent.api
import HodgeAtoms.Nodes.Concepts.classical_fixed_cotangent_obstruction_map.linearization_squares
import HodgeAtoms.Nodes.Concepts.classical_fixed_cotangent_obstruction_map.cotangent_equivariant
import HodgeAtoms.Nodes.Concepts.dm_cotangent_torus_linearization_laws.linearization_triangle
import HodgeAtoms.Nodes.Concepts.dm_cotangent_action_square_isos
import HodgeAtoms.Nodes.Concepts.dm_cotangent_action_descent.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.IsDmSmallQcoh.api
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.coordinate_isogeny.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.coinduced_module.faces_affine_flat
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.coinduced_module.coinduced_homology
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_bundle_resolution_public.weightTorus.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_qcoh
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.stage_splitting.component_splitting.moving_vanishing.of_iso
public import HodgeAtoms.Nodes.Concepts.is_restricted_action_groupoid_iso
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands_public.SplitTorusWeightSummandsObjData

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option autoImplicit false
attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

/-- An invariance statement does not change when the source complex is replaced by an equal one. -/
theorem invariant_of_eq_source {F Y : StackInGroupoids.{0}} (hF : IsDeligneMumford F)
    (hY : IsDeligneMumford Y) (a p : StackInGroupoids.Hom Y F) (ha : a = p)
    {K K' M : DerivedCategory (DifferentialStackModules F)} (e : K = K')
    (s : (dmStackDerivedPullback p hF hY).obj K ≅ (dmStackDerivedPullback a hF hY).obj K)
    (s' : (dmStackDerivedPullback p hF hY).obj K' ≅ (dmStackDerivedPullback a hF hY).obj K')
    (hs : s' = e ▸ s) (c : K' ⟶ M)
    (h : (s' ≪≫ dmStackDerivedPullbackEqualityAppIso a p ha hF hY K').hom ≫
      (dmStackDerivedPullback p hF hY).map c = (dmStackDerivedPullback p hF hY).map c) :
    (s ≪≫ dmStackDerivedPullbackEqualityAppIso a p ha hF hY K).hom ≫
        (dmStackDerivedPullback p hF hY).map ((eqToIso e).hom ≫ c) =
      (dmStackDerivedPullback p hF hY).map ((eqToIso e).hom ≫ c) := by
  subst e
  subst hs
  rw [eqToIso_refl, Iso.refl_hom, Category.id_comp]
  exact h

variable {S : Scheme.{0}} {G : Over S} [GrpObj G] {X : StackOver S}
    (Y : StackInGroupoidsOn.{1, 0, 0, 1} (Scheme.fppfTopology.over S))
local notation "Bs" => (⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩ : StackOver S)
local notation "Tor" => splitTorusOver S (ULift.{0} (Fin 1))
local notation "Fix" => (StackOver.ofSlice Y.val Y.property.1 Y.property.2)
local notation "prF" => groupSchemeActionProjectionPseudofunctor (Tor).X Fix
local notation "prX" => groupSchemeActionProjectionPseudofunctor G X
local notation "triv" => trivialDmStackGroupAction Tor Y

/-- For a map from a stack with trivial action into a stack with an equivariant
obstruction arrow, restriction and cotangent comparison kill the moving summand. -/
theorem movingIncl_comp_restricted_of_iso
    {actX : DmStackGroupAction (S := S) (G := G) X.X X.toBase}
    {actB : DmStackGroupAction (S := S) (G := G) (Bs).X (Bs).toBase}
    (m : EquivariantDmStackMorphism X.X (Bs).X X.toBase (Bs).toBase X.toBase actX actB)
    (hb : actB.smul = groupSchemeActionProjectionPseudofunctor G Bs)
    (hF : IsDeligneMumford (Fix).X) (hX : IsDeligneMumford X.X)
    (hTX : IsDeligneMumford (groupSchemeActionProduct G X).X)
    (hS : IsAlgebraicStack (schemeStack S))
    (hTB : IsAlgebraicStack (groupSchemeActionProduct G Bs).X)
    (A : RelativeDmCotangentPresentation X.toBase) (B : RelativeDmCotangentPresentation m.onProduct)
    (C : RelativeDmCotangentPresentation (Fix).toBase)
    (hG : Flat G.hom) (ρ : (Tor).X ⟶ G) (i : StackInGroupoids.Hom (Fix).X X.X)
    (cell : (i ≫ X.toBase : (Fix).X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) ≅
      (Fix).toBase ≫ 𝟙 (schemeStack S).toSchPseudofunctor)
    {K : DerivedCategory (DifferentialStackModules X.X)}
    (φ : K ⟶ (DerivedCategory.TStructure.t.truncGE (-1)).obj (A.cotangentObject hX hS))
    (oK : (dmStackDerivedPullback (X := X.X) (X' := (groupSchemeActionProduct G X).X)
        prX hX hTX).obj K ≅
      (dmStackDerivedPullback (X := X.X) (X' := (groupSchemeActionProduct G X).X)
        actX.smul hX hTX).obj K)
    (hφ : dmTruncatedPullback (X := X.X) (Y := (groupSchemeActionProduct G X).X) prX hX hTX φ ≫
        (DerivedCategory.TStructure.t.truncGE (-1)).map
          (dmCotangentTorusLinearization m hX hS hTX hTB A B hG).hom =
      oK.hom ≫ dmTruncatedPullback (X := X.X) (Y := (groupSchemeActionProduct G X).X)
        actX.smul hX hTX φ)
    {K' : DerivedCategory (DifferentialStackModules (Fix).X)}
    (e : K' = (dmStackDerivedPullback i hX hF).obj K)
    (desc : EquivariantActionGroupoidDescent S (Tor).X hF triv K'
      (groupSchemeActionProduct_isDeligneMumford Tor Fix hF) (smallEtaleHasDerivedCategory _)
      (groupSchemeActionTriple_isDeligneMumford Tor Fix hF) (smallEtaleHasDerivedCategory _))
    (W : SplitTorusWeightSummandsObjData 1 Y hF K' desc)
    (s : (dmStackDerivedPullback (X := (Fix).X) (X' := (groupSchemeActionProduct (Tor).X Fix).X)
          prF hF (groupSchemeActionProduct_isDeligneMumford Tor Fix hF)).obj ((dmStackDerivedPullback i hX hF).obj K) ≅
      (dmStackDerivedPullback (X := (Fix).X) (X' := (groupSchemeActionProduct (Tor).X Fix).X)
          (triv).smul hF (groupSchemeActionProduct_isDeligneMumford Tor Fix hF)).obj
        ((dmStackDerivedPullback i hX hF).obj K))
    (he : s = e ▸ desc.descentIso)
    (coord : StackInGroupoids.Hom (schemeStack (Tor).X.left) (schemeStack G.left))
    (hcoord : coord = schemeStackMap ρ.left)
    (hs : IsRestrictedActionGroupoidIso (F := (Fix).X) (X := X.X)
      (TF := (groupSchemeActionProduct (Tor).X Fix).X) (TX := (groupSchemeActionProduct G X).X)
      (U := schemeStack (Tor).X.left) (V := schemeStack G.left) i coord
      (actFst (G := G) X.toBase) (actFst (G := (Tor).X) (Fix).toBase)
      prX actX.smul prF (triv).smul hX hF hTX (groupSchemeActionProduct_isDeligneMumford Tor Fix hF) K oK s) :
    W.movingIncl ≫ (eqToIso e).hom ≫ dmTruncatedPullback i hX hF φ ≫
      (DerivedCategory.TStructure.t.truncGE (-1)).map
        (RelativeDmCotangentDescent hX hF hS hS X.toBase (Fix).toBase i
          (𝟙 (schemeStack S).toSchPseudofunctor) cell A C).val = 0 := by
  have hM := isDmSmallQcoh_truncGE hF (C.cotangentObject hF hS)
    ((isDmSmallQcoh_iff hF _).mpr (relativeDmCotangent_cohomology_isQuasicoherent C hF hS)) (-1)
  refine movingIncl_comp_eq_zero_of_invariant 1 Y hF desc W hM _ ?_
  rw [trivialActionDescentAut_def]
  have hTF := groupSchemeActionProduct_isDeligneMumford Tor Fix hF
  have ha := trivialDmStackGroupAction_smul_eq_proj Tor Y
  refine invariant_of_eq_source (F := (Fix).X) (Y := (groupSchemeActionProduct (Tor).X Fix).X)
    hF hTF (triv).smul prF ha e desc.descentIso s he _ ?_
  have ht := groupSchemeActionProduct_isDeligneMumford Tor Bs (schemeStack_isDeligneMumford S)
  exact restricted_truncated_arrow_of_iso (X := X) (F := Fix) (G := G) (H := (Tor).X)
    m (trivialCotangentEquivariantMorphism 1 Y) hb (trivialSchemeStackGroupAction_smul_eq_proj
      (S := S) (G := (Tor).X)) ha hF hX hTF hTX hS hTB ht.isAlgebraicStack A B C
    (trivialCotangentProductPresentation 1 Y hF) hG (splitTorusOver_flat S (ULift.{0} (Fin 1)))
    ρ i cell φ oK hφ s coord hcoord hs

end HodgeAtoms
