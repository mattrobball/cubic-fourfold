module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.invariant_trace
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.invariant_trace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.central_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.closed_additive
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.target_duality
public section

open CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

universe u

namespace HodgeAtoms.Stack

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

/-- The translation on a marked trace complex singles out the central
obstruction arrow when the comparison of coefficients is a split quotient
with moving kernel. -/
theorem bigJFixed_central_transport
    {X M Y T Z W : StackInGroupoids.{0}}
    {f : StackInGroupoids.Hom X M}
    {k : StackInGroupoids.Hom Y X} {g : StackInGroupoids.Hom T M}
    {i : StackInGroupoids.Hom Z Y} {j : StackInGroupoids.Hom W T}
    {r : StackInGroupoids.Hom Z W}
    {kOuter : StackInGroupoids.Hom Z X} {gOuter : StackInGroupoids.Hom W M}
    {k₂ : StackInGroupoids.Hom Y X} {g₂ : StackInGroupoids.Hom T M}
    (outer : Square[Z.toSchPseudofunctor; kOuter, r; f, gOuter])
    (curveCell : Cell[Z,X;i.vcomp k,kOuter])
    (baseCell : Cell[W,M;j.vcomp g,gOuter])
    (curveCell₂ : Cell[Z,X;i.vcomp k₂,kOuter])
    (baseCell₂ : Cell[W,M;j.vcomp g₂,gOuter])
    (hX : IsDeligneMumford X) (hM₀ : IsDeligneMumford M)
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    (hZ : IsDeligneMumford Z) (hW : IsDeligneMumford W)
    {A H : DerivedCategory (Mod[X])} {V : DerivedCategory (Mod[M])}
    (e : V ≅ (F[f,hM₀,hX]).obj (A ⊗ H))
    (α : (K[k,hX,hY]).obj A ⟶ (K[k₂,hX,hY]).obj A)
    (v : (K[g,hM₀,hT]).obj V ⟶ (K[g₂,hM₀,hT]).obj V)
    (tr : IsTraceTranslation (i := i) (j := j) (k := k) (k₂ := k₂) (g := g) (g₂ := g₂)
      outer curveCell baseCell curveCell₂ baseCell₂ hX hM₀ hY hT hZ hW (A := A) (H := H) e α v) :
    let θ := dmEtaleDerivedTriangleComparison g j gOuter baseCell hT hM₀ hW
    let θ₂ := dmEtaleDerivedTriangleComparison g₂ j gOuter baseCell₂ hT hM₀ hW
    let ξ := dmEtaleDerivedTriangleComparison k i kOuter curveCell hY hX hZ
    let ξ₂ := dmEtaleDerivedTriangleComparison k₂ i kOuter curveCell₂ hY hX hZ
    let L := K[kOuter,hX,hZ]
    let R := F[r,hW,hZ]
    let G := K[gOuter,hM₀,hW]
    let t : L.obj A ⟶ L.obj A := ξ.inv.app A ≫ (K[i,hY,hZ]).map α ≫ ξ₂.hom.app A
    let u : G.obj V ⟶ G.obj V := θ.inv.app V ≫ (K[j,hT,hW]).map v ≫ θ₂.hom.app V
    ∀ {B J N : DerivedCategory (Mod[Z])}
      (p : L.obj A ⟶ B) (s : B ⟶ L.obj A),
      s ≫ p = 𝟙 B → t ≫ p = p → s ≫ t = s → IsIso (t - 𝟙 _ + p ≫ s) →
    ∀ {O E : DerivedCategory (Mod[W])}
      (e₁ : G.obj V ≅ R.obj (L.obj A ⊗ N)) (e₂ : O ≅ R.obj (B ⊗ N))
      (l : L.obj H ⟶ J) (b : J ⟶ N),
      e₁.hom = G.map e.hom ≫ nodalCartesianDerivedComparison outer hX hM₀ hZ hW (A ⊗ H) ≫
        R.map (δ L A H ≫ (L.obj A ◁ l)) ≫ R.map (L.obj A ◁ b) →
    ∀ (φ : G.obj V ⟶ E) (ψ : O ⟶ E), φ = e₁.hom ≫ R.map (p ▷ N) ≫ e₂.inv ≫ ψ →
    ∃ Q : Retract O (G.obj V), Q.r = e₁.hom ≫ R.map (p ▷ N) ≫ e₂.inv ∧
      φ = Q.r ≫ ψ ∧ Q.i ≫ (u - 𝟙 _) = 0 ∧ (u - 𝟙 _) ≫ Q.r = 0 ∧
      IsIso (u - 𝟙 _ + Q.r ≫ Q.i) := by
  intro θ θ₂ ξ ξ₂ L R G t u B J N p s hs hp hi ht O E e₁ e₂ l b he φ ψ hφ
  haveI := derivedSheafMonoidalClosedData (structureSheafCommRing Z.toSchPseudofunctor)
  have : MonoidalPreadditive (DerivedCategory (Mod[Z])) := bigJFixed_closed_additive _
  have adj := (derivedPullbackDirectImageAdjunction _ _ E[r,hW,hZ]).derivedAdj
  have : R.IsRightAdjoint := adj.isRightAdjoint
  have : R.PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_preserves_terminal_object
  have : R.Additive := Functor.additive_of_preserves_binary_products _
  unfold IsTraceTranslation at tr
  refine bigJFixed_central_projection R p s hs t hp hi ht e₁ e₂ u _ tr l b ?_ φ ψ hφ
  rw [he, R.map_comp]
  simp only [Category.assoc]
  rfl

end HodgeAtoms.Stack
