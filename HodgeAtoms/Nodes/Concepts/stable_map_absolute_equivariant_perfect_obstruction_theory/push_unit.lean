module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nodalCartesianDerivedComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_triangle_comparison
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.square_iso
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.base_face
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.unit_face
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.coeff_unit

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

/-- A unital linearization of the coefficients induces the unit identity
on a direct image compatible with the two base changes. -/
theorem nodalCartesianDerivedComparison_unit
    {X S Y T : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom X S} {q : StackInGroupoids.Hom Y T}
    {k l : StackInGroupoids.Hom Y X} {g h : StackInGroupoids.Hom T S}
    {i : StackInGroupoids.Hom X Y} {j : StackInGroupoids.Hom S T}
    (P : Square[Y.toSchPseudofunctor; k, q; f, g])
    (A : Square[Y.toSchPseudofunctor; l, q; f, h])
    (D : Square[X.toSchPseudofunctor; i, f; q, j])
    (V : Square[X.toSchPseudofunctor; Pseudofunctor.StrongTrans.id X.toSchPseudofunctor, f;
      f, Pseudofunctor.StrongTrans.id S.toSchPseudofunctor])
    (cP : i.vcomp k = Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    (cA : i.vcomp l = Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    (bP : j.vcomp g = Pseudofunctor.StrongTrans.id S.toSchPseudofunctor)
    (bA : j.vcomp h = Pseudofunctor.StrongTrans.id S.toSchPseudofunctor)
    (wP : Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (eqToIso cP) f ≪≫
        cartesianSquareCell V =
      (Pseudofunctor.StrongTrans.associator i k f ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) i (cartesianSquareCell P) ≪≫
        (Pseudofunctor.StrongTrans.associator i q g).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (cartesianSquareCell D) g ≪≫
        Pseudofunctor.StrongTrans.associator f j g) ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) f (eqToIso bP))
    (wA : Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (eqToIso cA) f ≪≫
        cartesianSquareCell V =
      (Pseudofunctor.StrongTrans.associator i l f ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) i (cartesianSquareCell A) ≪≫
        (Pseudofunctor.StrongTrans.associator i q h).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (cartesianSquareCell D) h ≪≫
        Pseudofunctor.StrongTrans.associator f j h) ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) f (eqToIso bA))
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    (L : DerivedCategory.{u + 1} (Mod[X]))
    (α : (K[k,hX,hY]).obj L ≅ (K[l,hX,hY]).obj L)
    (z : (K[g,hS,hT]).obj ((F[f,hS,hX]).obj L) ≅ (K[h,hS,hT]).obj ((F[f,hS,hX]).obj L))
    (hz : z.hom ≫ nodalCartesianDerivedComparison A hX hS hY hT L =
      nodalCartesianDerivedComparison P hX hS hY hT L ≫ (F[q,hT,hY]).map α.hom)
    [Mono (nodalCartesianDerivedComparison V hX hS hX hS L)]
    (hα : (dmStackDerivedPullback i hY hX).mapIso α =
      dmDerivedUnitIso hX hY inferInstance inferInstance cP cA L) :
    (dmStackDerivedPullback j hT hS).mapIso z =
      dmDerivedUnitIso hS hT inferInstance inferInstance bP bA ((F[f,hS,hX]).obj L) := by
  have hc := dmDerivedUnitIso_triangle hX hY cP cA L α hα
  have e := nodalCartesianDerivedComparison_face P D V (eqToIso cP) (eqToIso bP) wP
    A V (eqToIso cA) (eqToIso bA) wA hX hS hY hT hX hS L α.hom z.hom hz
  refine dmDerivedUnitIso_of_face hS hT bP bA ((F[f,hS,hX]).obj L) z
    (nodalCartesianDerivedComparison V hX hS hX hS L) ?_
  dsimp only at e
  erw [e, hc, (F[f,hS,hX]).map_id, Category.comp_id]

end HodgeAtoms
