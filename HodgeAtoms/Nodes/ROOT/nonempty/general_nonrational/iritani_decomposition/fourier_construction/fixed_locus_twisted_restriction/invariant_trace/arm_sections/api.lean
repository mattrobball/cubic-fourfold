module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.invariant_trace
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.invariant_trace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.unit_triangle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nodalCartesianDerivedComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_triangle_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.trace_duality_base_change.nodal_cartesian_comparison_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.trace_duality_base_change.coefficient_comparison_paste

public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.base_face

public section

open CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

universe u

namespace HodgeAtoms

attribute [local instance] HasDerivedCategory.standard _root_.Child1

set_option cleanup.letToHave false

local notation "Square[" Y ";" k "," p ";" f "," a "]" =>
  @HodgeAtoms.Stack.TwoCartesianSquareAt _ _ _ _ _ Y f a k p
local notation "Cell[" Y "," X ";" f "," g "]" =>
  @Iso _ (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "K[" f "," hS "," hX "]" => ringedToposTotalLeftPullback _ _ (E[f,hS,hX])
local notation "F[" f "," hS "," hX "]" => unboundedTotalDirectImage (E[f,hS,hX])

/-- Transport the action on sections along the fixed comparison. The
operator on the pulled family uses base change by the induced map of
curves, followed by the coefficient map from the action to the projection. -/
theorem bigJFixed_arm_sections {X M Y T Z W : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom X M} {q : StackInGroupoids.Hom Y T}
    {l k : StackInGroupoids.Hom Y X} {b a : StackInGroupoids.Hom T M}
    {j : StackInGroupoids.Hom W T} {r : StackInGroupoids.Hom Z W}
    {θ : StackInGroupoids.Hom Z X} {τ : StackInGroupoids.Hom W M}
    (sp : Square[Y.toSchPseudofunctor; l, q; f, b])
    (sa : Square[Y.toSchPseudofunctor; k, q; f, a])
    (outer : Square[Z.toSchPseudofunctor; θ, r; f, τ])
    (ep : Cell[W,M;j.vcomp b,τ]) (ea : Cell[W,M;j.vcomp a,τ])
    {i : StackInGroupoids.Hom Z Y} (sq₂ : Square[Z.toSchPseudofunctor; i, r; q, j])
    (e : Cell[Z,X;i.vcomp l,θ]) {k₀ : StackInGroupoids.Hom Z Z}
    (sq₀ : Square[Z.toSchPseudofunctor; k₀, r; r, Pseudofunctor.StrongTrans.id W.toSchPseudofunctor])
    (outer₂ : Square[Z.toSchPseudofunctor; k₀.vcomp θ, r; f, τ]) (e₂ : Cell[Z,X;i.vcomp k,k₀.vcomp θ])
    (hp : IsNodalSquarePaste sp sq₂ outer e ep)
    (ha : IsNodalSquarePaste sa sq₂ outer₂ e₂ ea)
    (h₀ : IsNodalSquarePaste outer sq₀ outer₂ (Iso.refl _)
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) τ))
    (hX : IsDeligneMumford X) (hM : IsDeligneMumford M)
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    (hZ : IsDeligneMumford Z) (hW : IsDeligneMumford W)
    (A : DerivedCategory.{u + 1} (Mod[X]))
    (α : (K[k,hX,hY]).obj A ⟶ (K[l,hX,hY]).obj A)
    (s : (K[a,hM,hT]).obj ((F[f,hM,hX]).obj A) ⟶
      (K[b,hM,hT]).obj ((F[f,hM,hX]).obj A))
    (hs : s ≫ nodalCartesianDerivedComparison sp hX hM hY hT A =
      nodalCartesianDerivedComparison sa hX hM hY hT A ≫ (F[q,hT,hY]).map α) :
    let D := (F[f,hM,hX]).obj A
    let L := (K[θ,hX,hZ]).obj A
    let δ := dmEtaleDerivedTriangleComparison a j τ ea hT hM hW
    let ε := dmEtaleDerivedTriangleComparison b j τ ep hT hM hW
    let ξ := dmEtaleDerivedTriangleComparison k i (k₀.vcomp θ) e₂ hY hX hZ
    let η := dmEtaleDerivedTriangleComparison l i θ e hY hX hZ
    let μ := dmEtaleDerivedTriangleComparison θ k₀ (k₀.vcomp θ) (Iso.refl _) hZ hX hZ
    let y := nodalCartesianDerivedComparison outer hX hM hZ hW A
    (δ.inv.app D ≫ (K[j,hT,hW]).map s ≫ ε.hom.app D) ≫ y =
      y ≫ (dmDerivedPullbackIdentityIso W hW).inv.app ((F[r,hW,hZ]).obj L) ≫
        nodalCartesianDerivedComparison sq₀ hZ hW hZ hW L ≫
          (F[r,hW,hZ]).map (μ.hom.app A ≫ ξ.inv.app A ≫ (K[i,hY,hZ]).map α ≫ η.hom.app A) := by
  intro D L δ ε ξ η μ y
  unfold IsNodalSquarePaste at ha hp h₀
  have hf := nodalCartesianDerivedComparison_face sa sq₂ outer₂ e₂ ea ha
    sp outer e ep hp hX hM hY hT hZ hW A α s hs
  have ht := nodalCartesianDerivedComparison_paste outer sq₀ outer₂ (Iso.refl _)
    (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) τ) h₀ hX hM hZ hW hZ hW A
  rw [bigJFixed_unit_triangle] at ht
  have hn := (dmDerivedPullbackIdentityIso W hW).inv.naturality y
  rw [CategoryTheory.Functor.id_map] at hn
  change (K[j,hT,hW]).map s ≫ ε.hom.app D ≫ y =
    δ.hom.app D ≫ _ ≫ (F[r,hW,hZ]).map (ξ.inv.app A ≫ (K[i,hY,hZ]).map α ≫ η.hom.app A) at hf
  erw [Category.assoc, Category.assoc, hf, Iso.inv_hom_id_app_assoc, ← ht]
  erw [Category.assoc, Category.assoc, Category.assoc,
    ← Category.assoc _ ((K[Pseudofunctor.StrongTrans.id W.toSchPseudofunctor,hW,hW]).map y),
    ← hn, Category.assoc, ← Functor.map_comp]
  rfl
end HodgeAtoms
