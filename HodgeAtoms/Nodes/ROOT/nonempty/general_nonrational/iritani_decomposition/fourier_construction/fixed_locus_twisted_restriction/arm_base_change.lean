module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.invariant_trace.arm_sections.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_associator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.trace_duality_base_change.coefficient_comparison_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws

public section

open CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image



namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1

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

/-- The operator on the original derived sections is intertwined by map
base change with the one induced by the self-map of the pulled curve. -/
theorem bigJFixed_arm_base_change {X M Y T Z W : StackInGroupoids.{0}}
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
      (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) τ))
    (hX : IsDeligneMumford X) (hM : IsDeligneMumford M)
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    (hZ : IsDeligneMumford Z) (hW : IsDeligneMumford W)
    {U : StackInGroupoids.{0}} (hU : IsDeligneMumford U)
    (F : StackInGroupoids.Hom X U) (K : DerivedCategory (Mod[U])) :
    let A := (dmStackDerivedPullback F hU hX).obj K
    ∀ (α : (K[k,hX,hY]).obj A ⟶ (K[l,hX,hY]).obj A)
    (s : (K[a,hM,hT]).obj ((F[f,hM,hX]).obj A) ⟶
      (K[b,hM,hT]).obj ((F[f,hM,hX]).obj A)),
    s ≫ nodalCartesianDerivedComparison sp hX hM hY hT A =
      nodalCartesianDerivedComparison sa hX hM hY hT A ≫ (F[q,hT,hY]).map α →
    let D := (F[f,hM,hX]).obj A
    let δ := dmEtaleDerivedTriangleComparison a j τ ea hT hM hW
    let ε := dmEtaleDerivedTriangleComparison b j τ ep hT hM hW
    let ξ := dmEtaleDerivedTriangleComparison k i (k₀.vcomp θ) e₂ hY hX hZ
    let η := dmEtaleDerivedTriangleComparison l i θ e hY hX hZ
    let c := dmDerivedPullbackCompIso F θ hU hX hZ
    let d := dmDerivedPullbackCompIso F (k₀.vcomp θ) hU hX hZ
    let G := θ.vcomp F
    let w := (Bicategory.associator (B := SchPseudofunctor.{0}) k₀ θ F).symm
    let χ := d.hom.app K ≫ ξ.inv.app A ≫ (K[i,hY,hZ]).map α ≫ η.hom.app A ≫ c.inv.app K
    let y := mapBaseChange hM hX hZ hU f F θ hW (cartesianSquareCell outer).symm (Iso.refl _) K
    (δ.inv.app D ≫ (K[j,hT,hW]).map s ≫ ε.hom.app D) ≫ y =
      y ≫ (dmDerivedPullbackIdentityIso W hW).inv.app _ ≫
        mapBaseChange hW hZ hZ hU r G k₀ hW (cartesianSquareCell sq₀).symm w K ≫
          (F[r,hW,hZ]).map χ := by
  intro A α s hs D δ ε ξ η c d G w χ y
  have h := bigJFixed_arm_sections sp sa outer ep ea sq₂ e sq₀ outer₂ e₂ hp ha h₀
    hX hM hY hT hZ hW A α s hs
  have hn := (dmDerivedPullbackIdentityIso W hW).inv.naturality ((F[r,hW,hZ]).map (c.inv.app K))
  rw [CategoryTheory.Functor.id_map] at hn
  have hb := nodalCartesianDerivedComparison_naturality sq₀ hZ hW hZ hW (c.inv.app K)
  have hc := bigJFixed_arm_associator hX hZ hU F θ k₀ K
  unfold y
  erw [bigJFixed_arm_mate hU hM hX hW hZ F outer,
    bigJFixed_arm_mate hU hW hZ hW hZ G sq₀,
    dmEtaleDerivedTwoMorphism_refl_app, Category.comp_id]
  erw [← Category.assoc _ (nodalCartesianDerivedComparison outer hX hM hZ hW A), h]
  erw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, Category.assoc]
  erw [← Category.assoc ((F[r,hW,hZ]).map (c.inv.app K)), hn,
    Category.assoc, ← Category.assoc _ (nodalCartesianDerivedComparison sq₀ hZ hW hZ hW ((dmStackDerivedPullback G hU hZ).obj K)),
    hb, Category.assoc, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
  unfold χ
  erw [← hc]
  repeat first | rw [Category.assoc] | erw [Category.assoc]
  rfl

end HodgeAtoms
