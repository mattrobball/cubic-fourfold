module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nodalCartesianDerivedComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_triangle_comparison
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.square_iso
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.base_face
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cocycle_faces
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.coeff_faces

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

/-- The derived direct image of a coefficient cocycle satisfies the
cocycle law when its comparison commutes with base change and the three
Cartesian face squares paste to common vertex squares. -/
theorem nodalCartesianDerivedComparison_cocycle
    {X S Y T Z W : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom X S} {q : StackInGroupoids.Hom Y T}
    {r : StackInGroupoids.Hom Z W}
    {k l : StackInGroupoids.Hom Y X} {g h : StackInGroupoids.Hom T S}
    {i₀ i₁ i₂ : StackInGroupoids.Hom Z Y} {j₀ j₁ j₂ : StackInGroupoids.Hom W T}
    {u₀ u₁ u₂ : StackInGroupoids.Hom Z X} {v₀ v₁ v₂ : StackInGroupoids.Hom W S}
    (P : Square[Y.toSchPseudofunctor; k, q; f, g])
    (A : Square[Y.toSchPseudofunctor; l, q; f, h])
    (D₀ : Square[Z.toSchPseudofunctor; i₀, r; q, j₀])
    (V₀ : Square[Z.toSchPseudofunctor; u₀, r; f, v₀])
    (D₁ : Square[Z.toSchPseudofunctor; i₁, r; q, j₁])
    (V₁ : Square[Z.toSchPseudofunctor; u₁, r; f, v₁])
    (D₂ : Square[Z.toSchPseudofunctor; i₂, r; q, j₂])
    (V₂ : Square[Z.toSchPseudofunctor; u₂, r; f, v₂])
    (cP₀ : i₀.vcomp k = u₀) (bP₀ : j₀.vcomp g = v₀)
    (cA₀ : i₀.vcomp l = u₁) (bA₀ : j₀.vcomp h = v₁)
    (cP₁ : i₁.vcomp k = u₀) (bP₁ : j₁.vcomp g = v₀)
    (cA₁ : i₁.vcomp l = u₂) (bA₁ : j₁.vcomp h = v₂)
    (cP₂ : i₂.vcomp k = u₁) (bP₂ : j₂.vcomp g = v₁)
    (cA₂ : i₂.vcomp l = u₂) (bA₂ : j₂.vcomp h = v₂)
    (wP₀ : Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (eqToIso cP₀) f ≪≫
        cartesianSquareCell V₀ =
      (Pseudofunctor.StrongTrans.associator i₀ k f ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) i₀ (cartesianSquareCell P) ≪≫
        (Pseudofunctor.StrongTrans.associator i₀ q g).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (cartesianSquareCell D₀) g ≪≫
        Pseudofunctor.StrongTrans.associator r j₀ g) ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r (eqToIso bP₀))
    (wA₀ : Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (eqToIso cA₀) f ≪≫
        cartesianSquareCell V₁ =
      (Pseudofunctor.StrongTrans.associator i₀ l f ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) i₀ (cartesianSquareCell A) ≪≫
        (Pseudofunctor.StrongTrans.associator i₀ q h).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (cartesianSquareCell D₀) h ≪≫
        Pseudofunctor.StrongTrans.associator r j₀ h) ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r (eqToIso bA₀))
    (wP₁ : Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (eqToIso cP₁) f ≪≫
        cartesianSquareCell V₀ =
      (Pseudofunctor.StrongTrans.associator i₁ k f ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) i₁ (cartesianSquareCell P) ≪≫
        (Pseudofunctor.StrongTrans.associator i₁ q g).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (cartesianSquareCell D₁) g ≪≫
        Pseudofunctor.StrongTrans.associator r j₁ g) ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r (eqToIso bP₁))
    (wA₁ : Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (eqToIso cA₁) f ≪≫
        cartesianSquareCell V₂ =
      (Pseudofunctor.StrongTrans.associator i₁ l f ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) i₁ (cartesianSquareCell A) ≪≫
        (Pseudofunctor.StrongTrans.associator i₁ q h).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (cartesianSquareCell D₁) h ≪≫
        Pseudofunctor.StrongTrans.associator r j₁ h) ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r (eqToIso bA₁))
    (wP₂ : Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (eqToIso cP₂) f ≪≫
        cartesianSquareCell V₁ =
      (Pseudofunctor.StrongTrans.associator i₂ k f ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) i₂ (cartesianSquareCell P) ≪≫
        (Pseudofunctor.StrongTrans.associator i₂ q g).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (cartesianSquareCell D₂) g ≪≫
        Pseudofunctor.StrongTrans.associator r j₂ g) ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r (eqToIso bP₂))
    (wA₂ : Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (eqToIso cA₂) f ≪≫
        cartesianSquareCell V₂ =
      (Pseudofunctor.StrongTrans.associator i₂ l f ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) i₂ (cartesianSquareCell A) ≪≫
        (Pseudofunctor.StrongTrans.associator i₂ q h).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (cartesianSquareCell D₂) h ≪≫
        Pseudofunctor.StrongTrans.associator r j₂ h) ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r (eqToIso bA₂))
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    (hZ : IsDeligneMumford Z) (hW : IsDeligneMumford W)
    (L : DerivedCategory.{u + 1} (Mod[X]))
    (α : (K[k,hX,hY]).obj L ≅ (K[l,hX,hY]).obj L)
    (z : (K[g,hS,hT]).obj ((F[f,hS,hX]).obj L) ≅ (K[h,hS,hT]).obj ((F[f,hS,hX]).obj L))
    (hz : z.hom ≫ nodalCartesianDerivedComparison A hX hS hY hT L =
      nodalCartesianDerivedComparison P hX hS hY hT L ≫ (F[q,hT,hY]).map α.hom)
    [Mono (nodalCartesianDerivedComparison V₂ hX hS hZ hW L)]
    (hα : (dmStackDerivedPullback i₁ hY hZ).mapIso α =
      dmDerivedCocycleIso hX hY hZ inferInstance inferInstance inferInstance
        (cP₁.trans cP₀.symm) (cA₀.trans cP₂.symm) (cA₂.trans cA₁.symm) L α) :
    (dmStackDerivedPullback j₁ hT hW).mapIso z =
      dmDerivedCocycleIso hS hT hW inferInstance inferInstance inferInstance
        (bP₁.trans bP₀.symm) (bA₀.trans bP₂.symm) (bA₂.trans bA₁.symm) ((F[f,hS,hX]).obj L) z := by
  have hc := dmDerivedCocycleIso_triangle hX hY hZ
    (cP₁.trans cP₀.symm) (cA₀.trans cP₂.symm) (cA₂.trans cA₁.symm)
    cP₀ cP₁ cA₀ cP₂ cA₂ cA₁ L α hα
  have e₀ := nodalCartesianDerivedComparison_face P D₀ V₀ (eqToIso cP₀) (eqToIso bP₀) wP₀
    A V₁ (eqToIso cA₀) (eqToIso bA₀) wA₀ hX hS hY hT hZ hW L α.hom z.hom hz
  have e₁ := nodalCartesianDerivedComparison_face P D₁ V₀ (eqToIso cP₁) (eqToIso bP₁) wP₁
    A V₂ (eqToIso cA₁) (eqToIso bA₁) wA₁ hX hS hY hT hZ hW L α.hom z.hom hz
  have e₂ := nodalCartesianDerivedComparison_face P D₂ V₁ (eqToIso cP₂) (eqToIso bP₂) wP₂
    A V₂ (eqToIso cA₂) (eqToIso bA₂) wA₂ hX hS hY hT hZ hW L α.hom z.hom hz
  refine dmDerivedCocycleIso_of_faces hS hT hW
    (bP₁.trans bP₀.symm) (bA₀.trans bP₂.symm) (bA₂.trans bA₁.symm)
    bP₀ bP₁ bA₀ bP₂ bA₂ bA₁ ((F[f,hS,hX]).obj L) z
    (nodalCartesianDerivedComparison V₀ hX hS hZ hW L)
    (nodalCartesianDerivedComparison V₁ hX hS hZ hW L)
    (nodalCartesianDerivedComparison V₂ hX hS hZ hW L) _ _ _ ?_ e₀ e₁ e₂
  exact ((F[r,hW,hZ]).map_comp _ _).symm.trans (congrArg (F[r,hW,hZ]).map hc)

end HodgeAtoms
