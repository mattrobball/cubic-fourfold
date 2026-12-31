module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nodalCartesianDerivedComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_triangle_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.trace_duality_base_change.nodal_cartesian_comparison_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.trace_duality_base_change.coefficient_comparison_paste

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

/-- Pull a comparison between two direct images along a further Cartesian
square. On the composite squares the coefficient map is transported by the
two triangle comparisons. -/
theorem nodalCartesianDerivedComparison_face
    {X S Y T Z W : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom X S}
    {k : StackInGroupoids.Hom Y X} {g : StackInGroupoids.Hom T S}
    {q : StackInGroupoids.Hom Y T}
    {i : StackInGroupoids.Hom Z Y} {j : StackInGroupoids.Hom W T}
    {r : StackInGroupoids.Hom Z W}
    {kOuter : StackInGroupoids.Hom Z X} {gOuter : StackInGroupoids.Hom W S}
    {k₂ : StackInGroupoids.Hom Y X} {g₂ : StackInGroupoids.Hom T S}
    {kOuter₂ : StackInGroupoids.Hom Z X} {gOuter₂ : StackInGroupoids.Hom W S}
    (sq₁ : Square[Y.toSchPseudofunctor; k, q; f, g])
    (sq₂ : Square[Z.toSchPseudofunctor; i, r; q, j])
    (outer : Square[Z.toSchPseudofunctor; kOuter, r; f, gOuter])
    (curveCell : Cell[Z,X;i.vcomp k,kOuter])
    (baseCell : Cell[W,S;j.vcomp g,gOuter])
    (hcoh : Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) curveCell f ≪≫
        cartesianSquareCell outer =
      (Pseudofunctor.StrongTrans.associator i k f ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) i (cartesianSquareCell sq₁) ≪≫
        (Pseudofunctor.StrongTrans.associator i q g).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (cartesianSquareCell sq₂) g ≪≫
        Pseudofunctor.StrongTrans.associator r j g) ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r baseCell)
    (sq₁₂ : Square[Y.toSchPseudofunctor; k₂, q; f, g₂])
    (outer₂ : Square[Z.toSchPseudofunctor; kOuter₂, r; f, gOuter₂])
    (curveCell₂ : Cell[Z,X;i.vcomp k₂,kOuter₂])
    (baseCell₂ : Cell[W,S;j.vcomp g₂,gOuter₂])
    (hcoh₂ : Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) curveCell₂ f ≪≫
        cartesianSquareCell outer₂ =
      (Pseudofunctor.StrongTrans.associator i k₂ f ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) i (cartesianSquareCell sq₁₂) ≪≫
        (Pseudofunctor.StrongTrans.associator i q g₂).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (cartesianSquareCell sq₂) g₂ ≪≫
        Pseudofunctor.StrongTrans.associator r j g₂) ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r baseCell₂)
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    (hZ : IsDeligneMumford Z) (hW : IsDeligneMumford W)
    (A : DerivedCategory.{u + 1} (Mod[X]))
    (α : (K[k,hX,hY]).obj A ⟶ (K[k₂,hX,hY]).obj A)
    (z : (K[g,hS,hT]).obj ((F[f,hS,hX]).obj A) ⟶
      (K[g₂,hS,hT]).obj ((F[f,hS,hX]).obj A))
    (hz : z ≫ nodalCartesianDerivedComparison sq₁₂ hX hS hY hT A =
      nodalCartesianDerivedComparison sq₁ hX hS hY hT A ≫ (F[q,hT,hY]).map α) :
    let D := (F[f,hS,hX]).obj A
    let θ := dmEtaleDerivedTriangleComparison g j gOuter baseCell hT hS hW
    let θ₂ := dmEtaleDerivedTriangleComparison g₂ j gOuter₂ baseCell₂ hT hS hW
    let ξ := dmEtaleDerivedTriangleComparison k i kOuter curveCell hY hX hZ
    let ξ₂ := dmEtaleDerivedTriangleComparison k₂ i kOuter₂ curveCell₂ hY hX hZ
    (K[j,hT,hW]).map z ≫ θ₂.hom.app D ≫ nodalCartesianDerivedComparison outer₂ hX hS hZ hW A =
      θ.hom.app D ≫ nodalCartesianDerivedComparison outer hX hS hZ hW A ≫
        (F[r,hW,hZ]).map (ξ.inv.app A ≫ (K[i,hY,hZ]).map α ≫ ξ₂.hom.app A) := by
  dsimp only
  rw [← nodalCartesianDerivedComparison_paste sq₁ sq₂ outer curveCell baseCell hcoh hX hS hY hT hZ hW A,
    ← nodalCartesianDerivedComparison_paste sq₁₂ sq₂ outer₂ curveCell₂ baseCell₂ hcoh₂ hX hS hY hT hZ hW A]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc, ← Functor.map_comp]
  rw [← Category.assoc, ← Functor.map_comp, hz, Functor.map_comp, Category.assoc,
    ← Category.assoc ((K[j,hT,hW]).map ((F[q,hT,hY]).map α)),
    nodalCartesianDerivedComparison_naturality sq₂ hY hT hZ hW α]
  simp only [Category.assoc, Functor.map_comp]

end HodgeAtoms
