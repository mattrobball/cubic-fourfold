module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.trace_translation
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

/-- Compatibility of the outer Cartesian cell with the two inner squares,
including the specified changes of the curve and base legs. -/
def IsNodalSquarePaste
    {X S₀ Y T Z W : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom X S₀}
    {k : StackInGroupoids.Hom Y X} {g : StackInGroupoids.Hom T S₀}
    {q : StackInGroupoids.Hom Y T}
    {i : StackInGroupoids.Hom Z Y} {j : StackInGroupoids.Hom W T}
    {r : StackInGroupoids.Hom Z W}
    {kOuter : StackInGroupoids.Hom Z X} {gOuter : StackInGroupoids.Hom W S₀}
    (sq₁ : Square[Y.toSchPseudofunctor; k, q; f, g])
    (sq₂ : Square[Z.toSchPseudofunctor; i, r; q, j])
    (outer : Square[Z.toSchPseudofunctor; kOuter, r; f, gOuter])
    (curveCell : Cell[Z,X;i.vcomp k,kOuter])
    (baseCell : Cell[W,S₀;j.vcomp g,gOuter])
    : Prop :=
  Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) curveCell f ≪≫
        cartesianSquareCell outer =
      (Pseudofunctor.StrongTrans.associator i k f ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) i (cartesianSquareCell sq₁) ≪≫
        (Pseudofunctor.StrongTrans.associator i q g).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (cartesianSquareCell sq₂) g ≪≫
        Pseudofunctor.StrongTrans.associator r j g) ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r baseCell

/-- The trace base change identifies the translated source with the
direct image of the translated coefficient tensored with the unchanged line. -/
def IsTraceTranslation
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
    (v : (K[g,hM₀,hT]).obj V ⟶ (K[g₂,hM₀,hT]).obj V) : Prop :=
    let θ := dmEtaleDerivedTriangleComparison g j gOuter baseCell hT hM₀ hW
    let θ₂ := dmEtaleDerivedTriangleComparison g₂ j gOuter baseCell₂ hT hM₀ hW
    let ξ := dmEtaleDerivedTriangleComparison k i kOuter curveCell hY hX hZ
    let ξ₂ := dmEtaleDerivedTriangleComparison k₂ i kOuter curveCell₂ hY hX hZ
    let L := K[kOuter,hX,hZ]
    let y := (K[gOuter,hM₀,hW]).map e.hom ≫
      nodalCartesianDerivedComparison outer hX hM₀ hZ hW (A ⊗ H) ≫
      (F[r,hW,hZ]).map (δ L A H)
    let t := ξ.inv.app A ≫ (K[i,hY,hZ]).map α ≫ ξ₂.hom.app A
    (θ.inv.app V ≫ (K[j,hT,hW]).map v ≫ θ₂.hom.app V) ≫ y =
      y ≫ (F[r,hW,hZ]).map (t ▷ L.obj H)

end HodgeAtoms
