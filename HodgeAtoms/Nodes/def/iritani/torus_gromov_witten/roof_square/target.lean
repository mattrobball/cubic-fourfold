module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.relative_theory_base_change_helpers
public import HodgeAtoms.Nodes.Concepts.dm_cotangent_action_square_isos
public import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.relative_theory_base_change
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_square.differential
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

public noncomputable section
namespace HodgeAtoms.Stack

local notation "Ring[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "St" Z:max => StackInGroupoids.toSchPseudofunctor Z

attribute [local irreducible] instCategoryDerivedCategory
attribute [local instance_reducible] schemeStack AlgSpace.ofScheme
attribute [local instance] _root_.Child1
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

set_option cleanup.letToHave false in
/-- A Cartesian comparison on the curve stacks, compatible with the
universal maps to a flat pullback of targets, identifies the relative theories. -/
theorem StableMapRelativePOTData.isBaseChangeCompatible_of_targetSquare
    {S S₂ : Scheme.{0}} (Y : Over S) (Y₂ : Over S₂)
    [hSmooth : Smooth Y.hom] [hSmooth₂ : Smooth Y₂.hom] (dim₁ dim₂ : ℤ)
    (moduli₁ : StackOver S) (moduli₂ : StackOver S₂)
    (sM : StackInGroupoids.Hom moduli₂.X (schemeStack (Spec (CommRingCat.of ℂ))))
    {B₁ B₂ C₁ C₂ U₁ U₂ : StackInGroupoids.{0}}
    (p₁ : StackInGroupoids.Hom moduli₁.X B₁) (q₁ : StackInGroupoids.Hom C₁ B₁)
    (π₁ : StackInGroupoids.Hom U₁ moduli₁.X) (ρ₁ : StackInGroupoids.Hom U₁ C₁)
    (e₁ : Cell(U₁, B₁; π₁ ≫ p₁, ρ₁ ≫ q₁))
    (p₂ : StackInGroupoids.Hom moduli₂.X B₂) (q₂ : StackInGroupoids.Hom C₂ B₂)
    (π₂ : StackInGroupoids.Hom U₂ moduli₂.X) (ρ₂ : StackInGroupoids.Hom U₂ C₂)
    (e₂ : Cell(U₂, B₂; π₂ ≫ p₂, ρ₂ ≫ q₂))
    {isTarget₁ : StackInGroupoids.Hom C₁ (schemeStack S) →
      StackInGroupoids.Hom U₁ (schemeStack Y.left) → Prop}
    {isTarget₂ : StackInGroupoids.Hom C₂ (schemeStack S₂) →
      StackInGroupoids.Hom U₂ (schemeStack Y₂.left) → Prop}
    (D₁ : StableMapRelativePOTData (U := U₁) Y.hom dim₁ moduli₁ p₁ q₁ π₁ ρ₁ e₁ isTarget₁)
    (D₂ : StableMapRelativePOTData (U := U₂) Y₂.hom dim₂ moduli₂ p₂ q₂ π₂ ρ₂ e₂ isTarget₂)
    (τ : StackInGroupoids.Hom moduli₂.X moduli₁.X)
    (θ : StackInGroupoids.Hom U₂ U₁)
    (i : StackInGroupoids.Hom B₂ B₁)
    (iC : StackInGroupoids.Hom C₂ C₁)
    (sq : TwoCartesianSquareAt (Y := St U₂) π₁ τ θ π₂)
    (c : Cell(moduli₂.X, B₁; τ ≫ p₁, p₂ ≫ i)) (eC : Cell(C₂, B₁; iC ≫ q₁, q₂ ≫ i))
    (eρ : Cell(U₂, C₁; θ ≫ ρ₁, ρ₂ ≫ iC))
    (hpt : ∀ T x,
      (p₁.app T).toFunctor.map (((cartesianSquareCell sq).hom.as.app T).toNatTrans.app x) ≫
          (c.hom.as.app T).toNatTrans.app ((π₂.app T).toFunctor.obj x) ≫
          (i.app T).toFunctor.map ((e₂.hom.as.app T).toNatTrans.app x) =
        (e₁.hom.as.app T).toNatTrans.app ((θ.app T).toFunctor.obj x) ≫
          (q₁.app T).toFunctor.map ((eρ.hom.as.app T).toNatTrans.app x) ≫
          (eC.hom.as.app T).toNatTrans.app ((ρ₂.app T).toFunctor.obj x))
    (hU₂compact : @CompactSpace _ (dmFiniteTypeProperStacks.pointsTopology U₂))
    (hMcompact : @CompactSpace _ (dmFiniteTypeProperStacks.pointsTopology moduli₂.X))
    (hU₂diagonal : dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal U₂)
    (hMdiagonal : dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal moduli₂.X)
    (hscheme₂ : ∀ (T : Scheme.{0}) (t : StackInGroupoids.Hom (schemeStack T) moduli₂.X),
      ∃ (R : SpaceRep π₂ t) (C : Scheme.{0}), Nonempty (R.space ≅ yoneda.obj C))
    (hfibres₂ : HasPrestableGeometricFibres π₂)
    (u : St (schemeStack Y₂.left) ⟶ St (schemeStack Y.left))
    (v : St (schemeStack S₂) ⟶ St (schemeStack S))
    (hv : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) v)
    (sqY : TwoCartesianSquareAt (schemeStackMap Y.hom) v u (schemeStackMap Y₂.hom))
    (hi : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) i)
    (hiC : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) iC)
    (sqP : TwoCartesianSquareAt (Y := St moduli₂.X) p₁ i τ p₂)
    (hc : cartesianSquareCell sqP = c)
    (sqR : TwoCartesianSquareAt (Y := St U₂) ρ₁ iC θ ρ₂)
    (hr : cartesianSquareCell sqR = eρ)
    (hh : iC ≫ D₁.h ≅ D₂.h ≫ v)
    (eTarget : θ ≫ D₁.F ≅ D₂.F ≫ u) :
    D₁.pot.IsBaseChangeCompatible D₂.pot τ i c := by
  refine StableMapRelativePOTData.isBaseChangeCompatible_of_differential Y Y₂ dim₁ dim₂
    moduli₁ moduli₂ sM p₁ q₁ π₁ ρ₁ e₁ p₂ q₂ π₂ ρ₂ e₂ D₁ D₂ τ θ i iC sq c eC eρ hpt
    hU₂compact hMcompact hU₂diagonal hMdiagonal hscheme₂ hfibres₂ ?_ ?_ ?_
  · exact isIso_cotangentDescent_of_cartesianSquareAt D₁.hM D₂.hM D₁.hB D₂.hB p₁ p₂ i τ
      hi sqP c hc _ _
  · exact isIso_cotangentDescent_of_cartesianSquareAt D₁.hU D₂.hU D₁.hC D₂.hC ρ₁ ρ₂ iC θ
      hiC sqR eρ hr _ _
  · exact smoothTargetRelativeDifferential_baseChange Y.hom Y₂.hom
      (schemeStack_isDeligneMumford _) (schemeStack_isDeligneMumford _)
      (schemeStack_isDeligneMumford _) (schemeStack_isDeligneMumford _)
      D₁.aS D₂.aS u v hv sqY D₁.hU D₂.hU D₁.hC D₂.hC ρ₁ D₁.hρ ρ₂ D₂.hρ D₁.a' D₂.a'
      D₁.h D₂.h D₁.F D₂.F D₁.eF D₂.eF θ iC eρ hh eTarget

end HodgeAtoms.Stack
