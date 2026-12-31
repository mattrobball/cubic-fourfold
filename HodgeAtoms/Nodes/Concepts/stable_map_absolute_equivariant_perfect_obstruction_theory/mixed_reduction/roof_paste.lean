module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nodalCartesianDerivedComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_triangle_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.trace_duality_base_change.nodal_cartesian_comparison_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.trace_duality_base_change.coefficient_comparison_paste

public import HodgeAtoms.Nodes.Concepts.dm_derived_pullback_square_of_two_cell
import HodgeAtoms.Nodes.Concepts.dm_derived_pullback_square_of_two_cell.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_triangle_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws

public import Mathlib.CategoryTheory.CommSq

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

/-- Compare both sides of the kernel-pair square with the same composite. -/
theorem dmPullbackSquare_triangle {W U V X : StackInGroupoids.{u}}
    (q : StackInGroupoids.Hom U X) (a : StackInGroupoids.Hom W U)
    (p : StackInGroupoids.Hom V X) (b : StackInGroupoids.Hom W V)
    (c : Cell[W,X;a.vcomp q,b.vcomp p])
    (hX : IsDeligneMumford X) (hU : IsDeligneMumford U)
    (hV : IsDeligneMumford V) (hW : IsDeligneMumford W)
    (K : DerivedCategory (DifferentialStackModules X)) :
    (dmDerivedPullbackSquareOfTwoCell q a p b c hX hU hV hW).hom.app K ≫
      (dmEtaleDerivedTriangleComparison p b (b.vcomp p) (Iso.refl _) hV hX hW).hom.app K =
      (dmEtaleDerivedTriangleComparison q a (b.vcomp p) c hU hX hW).hom.app K := by
  obtain ⟨-, -, -, -, -, -, -, hCompEq⟩ :=
    dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose_spec
  rw [dmDerivedPullbackSquareOfTwoCell_hom_app, dmEtaleDerivedTriangleComparison_eq,
    dmEtaleDerivedTriangleComparison_eq, hCompEq, hCompEq]
  simp only [Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom, Category.assoc,
    Iso.hom_inv_id_app, dmEtaleDerivedTwoMorphism_refl_app, Category.comp_id]

/-- Pull a comparison between direct images on different stacks along a further Cartesian
square. On the composite squares the coefficient map is transported by the
two triangle comparisons. -/
theorem nodalCartesianDerivedComparison_roofFace
    {X S X₂ S₂ Y T Z W : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom X S} {f₂ : StackInGroupoids.Hom X₂ S₂}
    {k : StackInGroupoids.Hom Y X} {g : StackInGroupoids.Hom T S}
    {q : StackInGroupoids.Hom Y T}
    {i : StackInGroupoids.Hom Z Y} {j : StackInGroupoids.Hom W T}
    {r : StackInGroupoids.Hom Z W}
    {kOuter : StackInGroupoids.Hom Z X} {gOuter : StackInGroupoids.Hom W S}
    {k₂ : StackInGroupoids.Hom Y X₂} {g₂ : StackInGroupoids.Hom T S₂}
    {kOuter₂ : StackInGroupoids.Hom Z X₂} {gOuter₂ : StackInGroupoids.Hom W S₂}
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
    (sq₁₂ : Square[Y.toSchPseudofunctor; k₂, q; f₂, g₂])
    (outer₂ : Square[Z.toSchPseudofunctor; kOuter₂, r; f₂, gOuter₂])
    (curveCell₂ : Cell[Z,X₂;i.vcomp k₂,kOuter₂])
    (baseCell₂ : Cell[W,S₂;j.vcomp g₂,gOuter₂])
    (hcoh₂ : Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) curveCell₂ f₂ ≪≫
        cartesianSquareCell outer₂ =
      (Pseudofunctor.StrongTrans.associator i k₂ f₂ ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) i (cartesianSquareCell sq₁₂) ≪≫
        (Pseudofunctor.StrongTrans.associator i q g₂).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (cartesianSquareCell sq₂) g₂ ≪≫
        Pseudofunctor.StrongTrans.associator r j g₂) ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r baseCell₂)
    (hX₂ : IsDeligneMumford X₂) (hS₂ : IsDeligneMumford S₂)
    (A₂ : DerivedCategory.{u + 1} (Mod[X₂]))
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    (hZ : IsDeligneMumford Z) (hW : IsDeligneMumford W)
    (A : DerivedCategory.{u + 1} (Mod[X]))
    (α : (K[k,hX,hY]).obj A ⟶ (K[k₂,hX₂,hY]).obj A₂)
    (z : (K[g,hS,hT]).obj ((F[f,hS,hX]).obj A) ⟶
      (K[g₂,hS₂,hT]).obj ((F[f₂,hS₂,hX₂]).obj A₂))
    (hz : z ≫ nodalCartesianDerivedComparison sq₁₂ hX₂ hS₂ hY hT A₂ =
      nodalCartesianDerivedComparison sq₁ hX hS hY hT A ≫ (F[q,hT,hY]).map α) :
    let D := (F[f,hS,hX]).obj A
    let θ := dmEtaleDerivedTriangleComparison g j gOuter baseCell hT hS hW
    let θ₂ := dmEtaleDerivedTriangleComparison g₂ j gOuter₂ baseCell₂ hT hS₂ hW
    let ξ := dmEtaleDerivedTriangleComparison k i kOuter curveCell hY hX hZ
    let ξ₂ := dmEtaleDerivedTriangleComparison k₂ i kOuter₂ curveCell₂ hY hX₂ hZ
    (K[j,hT,hW]).map z ≫ θ₂.hom.app ((F[f₂,hS₂,hX₂]).obj A₂) ≫
      nodalCartesianDerivedComparison outer₂ hX₂ hS₂ hZ hW A₂ =
      θ.hom.app D ≫ nodalCartesianDerivedComparison outer hX hS hZ hW A ≫
        (F[r,hW,hZ]).map (ξ.inv.app A ≫ (K[i,hY,hZ]).map α ≫ ξ₂.hom.app A₂) := by
  dsimp only
  rw [← nodalCartesianDerivedComparison_paste sq₁ sq₂ outer curveCell baseCell hcoh hX hS hY hT hZ hW A,
    ← nodalCartesianDerivedComparison_paste sq₁₂ sq₂ outer₂ curveCell₂ baseCell₂ hcoh₂ hX₂ hS₂ hY hT hZ hW A₂]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc, ← Functor.map_comp]
  rw [← Category.assoc, ← Functor.map_comp, hz, Functor.map_comp, Category.assoc,
    ← Category.assoc ((K[j,hT,hW]).map ((F[q,hT,hY]).map α)),
    nodalCartesianDerivedComparison_naturality sq₂ hY hT hZ hW α]
  simp only [Category.assoc, Functor.map_comp]

/-- Check a direct image marking on the kernel pair by its three pulled
back faces. Only the final base change comparison needs to be monic. -/
theorem directImageMarking_of_faces {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) {U V W : C} {A B E G P Q X Y Z : D}
    (a : A ⟶ E) (b : B ⟶ G) (h : A ⟶ B)
    (i : E ⟶ P) (j : G ⟶ Q) (k : P ⟶ Q)
    (l₀ : A ≅ X) (l₁ : B ≅ X) (r₀ : E ≅ Y) (r₁ : G ≅ Z)
    (s₀ : P ≅ Y) (s₁ : Q ≅ Z)
    (u : X ⟶ F.obj U) (v : Y ⟶ F.obj V) (w : Z ⟶ F.obj W) [Mono w]
    (α : U ⟶ V) (β : U ⟶ W) (δ : V ⟶ W)
    (hl : h ≫ l₁.hom = l₀.hom) (hr : i ≫ s₀.hom = r₀.hom) (hs : j ≫ s₁.hom = r₁.hom)
    (ha : a ≫ r₀.hom ≫ v = l₀.hom ≫ u ≫ F.map α)
    (hb : b ≫ r₁.hom ≫ w = l₁.hom ≫ u ≫ F.map β)
    (hk : k ≫ s₁.hom ≫ w = s₀.hom ≫ v ≫ F.map δ)
    (hc : α ≫ δ = β) :
    CommSq (a ≫ i) h k (b ≫ j) := by
  constructor
  apply (cancel_mono (s₁.hom ≫ w)).mp
  rw [Category.assoc, hk, Category.assoc, ← Category.assoc i, hr, ← Category.assoc _ v, ← Category.assoc a (r₀.hom ≫ v), ha]
  simp only [Category.assoc, ← F.map_comp, hc]
  rw [← Category.assoc j, hs, hb, ← Category.assoc h, hl]

end HodgeAtoms
