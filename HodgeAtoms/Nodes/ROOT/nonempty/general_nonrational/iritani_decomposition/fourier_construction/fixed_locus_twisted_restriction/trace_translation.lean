module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.line_translation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.resolved_translation
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.tensor_face
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.trace_duality_base_change.triangle_comparison_monoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal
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

open MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
attribute [local instance] CategoryTheory.Sheaf.pullback_symmetric_monoidal
set_option cleanup.letToHave false
local notation "Shift[" X "]" => DerivedCategory.singleFunctor (Mod[X]) (-1)

/-- For a resolved trace complex on a family with trivial curve action,
translation acts through the pulled coefficient alone. -/
theorem bigJFixed_trace_translation
    {X S Y T Z W : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom X S}
    {k : StackInGroupoids.Hom Y X} {g : StackInGroupoids.Hom T S}
    {q : StackInGroupoids.Hom Y T}
    {i : StackInGroupoids.Hom Z Y} {j : StackInGroupoids.Hom W T}
    {r : StackInGroupoids.Hom Z W}
    {kOuter : StackInGroupoids.Hom Z X} {gOuter : StackInGroupoids.Hom W S}
    {k₂ : StackInGroupoids.Hom Y X} {g₂ : StackInGroupoids.Hom T S}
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
    (curveCell₂ : Cell[Z,X;i.vcomp k₂,kOuter])
    (baseCell₂ : Cell[W,S;j.vcomp g₂,gOuter])
    (hcoh₂ : Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) curveCell₂ f ≪≫
        cartesianSquareCell outer =
      (Pseudofunctor.StrongTrans.associator i k₂ f ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) i (cartesianSquareCell sq₁₂) ≪≫
        (Pseudofunctor.StrongTrans.associator i q g₂).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (cartesianSquareCell sq₂) g₂ ≪≫
        Pseudofunctor.StrongTrans.associator r j g₂) ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r baseCell₂)
    {tr : SchemeNodalTraceFamily.{u}} (system : NodalTraceDescentSystem tr)
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    (hZ : IsDeligneMumford Z) (hW : IsDeligneMumford W)
    (hf : hasAffineNodalSchemeCharts f) (hq : hasAffineNodalSchemeCharts q)
    (hr : hasAffineNodalSchemeCharts r) :
    let H := (Shift[X]).obj (system.descent f hX hS hf).data.line
    let ξ := dmEtaleDerivedTriangleComparison k i kOuter curveCell hY hX hZ
    let ξ₂ := dmEtaleDerivedTriangleComparison k₂ i kOuter curveCell₂ hY hX hZ
    let θ := dmEtaleDerivedTriangleComparison g j gOuter baseCell hT hS hW
    let θ₂ := dmEtaleDerivedTriangleComparison g₂ j gOuter baseCell₂ hT hS hW
    ∀ (A : DerivedCategory.{u + 1} (Mod[X]))
      (α : (K[k,hX,hY]).obj A ⟶ (K[k₂,hX,hY]).obj A)
      (η : (K[k,hX,hY]).obj H ⟶ (K[k₂,hX,hY]).obj H)
      (w : (K[k,hX,hY]).obj (A ⊗ H) ⟶ (K[k₂,hX,hY]).obj (A ⊗ H))
      (z : (K[g,hS,hT]).obj ((F[f,hS,hX]).obj (A ⊗ H)) ⟶
        (K[g₂,hS,hT]).obj ((F[f,hS,hX]).obj (A ⊗ H)))
      {V : DerivedCategory.{u + 1} (Mod[S])}
      (e : V ≅ (F[f,hS,hX]).obj (A ⊗ H))
      (v : (K[g,hS,hT]).obj V ⟶ (K[g₂,hS,hT]).obj V),
      η ≫ shiftedLinePullback E[k₂,hX,hY] _ _ (system.lineBaseChange sq₁₂ hX hS hY hT hf hq).hom =
        shiftedLinePullback E[k,hX,hY] _ _ (system.lineBaseChange sq₁ hX hS hY hT hf hq).hom →
      μ (K[k,hX,hY]) A H ≫ w = (α ⊗ₘ η) ≫ μ (K[k₂,hX,hY]) A H →
      z ≫ nodalCartesianDerivedComparison sq₁₂ hX hS hY hT (A ⊗ H) =
        nodalCartesianDerivedComparison sq₁ hX hS hY hT (A ⊗ H) ≫ (F[q,hT,hY]).map w →
      z ≫ (K[g₂,hS,hT]).map e.inv = (K[g,hS,hT]).map e.inv ≫ v →
      let L := K[kOuter,hX,hZ]
      let y := (K[gOuter,hS,hW]).map e.hom ≫
        nodalCartesianDerivedComparison outer hX hS hZ hW (A ⊗ H) ≫
        (F[r,hW,hZ]).map (δ L A H)
      let t := ξ.inv.app A ≫ (K[i,hY,hZ]).map α ≫ ξ₂.hom.app A
      (θ.inv.app V ≫ (K[j,hT,hW]).map v ≫ θ₂.hom.app V) ≫ y =
        y ≫ (F[r,hW,hZ]).map (t ▷ L.obj H) := by
  intro H ξ ξ₂ θ θ₂ A α η w z V e v he hw hz hv L y t
  have h := bigJFixed_resolved_translation sq₁ sq₂ outer curveCell baseCell hcoh
    sq₁₂ curveCell₂ baseCell₂ hcoh₂ hX hS hY hT hZ hW (A ⊗ H) w z hz e v hv
  have hl := bigJFixed_line_translation sq₁ sq₂ outer curveCell baseCell hcoh
    sq₁₂ curveCell₂ baseCell₂ hcoh₂ system hX hS hY hT hZ hW hf hq hr η he
  have := dmEtaleDerivedTriangleComparison_isMonoidal k i kOuter curveCell hY hX hZ
  have := dmEtaleDerivedTriangleComparison_isMonoidal k₂ i kOuter curveCell₂ hY hX hZ
  have hm := monoidalFaceTensor (F := K[k,hX,hY]) (G := K[k₂,hX,hY]) (K := K[i,hY,hZ])
    (P := L) (A := L) ξ ξ₂ α η w hw
  have ht : (ξ.inv.app (A ⊗ H) ≫ (K[i,hY,hZ]).map w ≫ ξ₂.hom.app (A ⊗ H)) ≫ δ L A H =
      δ L A H ≫ (t ▷ L.obj H) := by
    rw [← cancel_epi (μ L A H), ← Category.assoc, hm]
    erw [hl]
    simp
    change t ⊗ₘ 𝟙 (L.obj H) = _
    simp
  dsimp only [y]
  conv_lhs =>
    rhs
    rw [← Category.assoc]
  rw [← Category.assoc, h, Category.assoc, ← Functor.map_comp, ht,
    Functor.map_comp]
  simp only [Category.assoc]

end HodgeAtoms
