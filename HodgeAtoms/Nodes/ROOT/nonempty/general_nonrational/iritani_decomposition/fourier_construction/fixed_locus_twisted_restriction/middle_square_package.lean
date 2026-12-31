module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_gluing_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_structure_cell
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.middle_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_squares
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.square_middle

public section

set_option autoImplicit false
open CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
set_option quotPrecheck false
local notation "R*(" f "," hS "," hX ")" =>
  unboundedTotalDirectImage (inducedEtaleRingedToposMorphism f hS hX)

open CategoryTheory.Bicategory
local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "F(" f "," V ")" => ((f).app V).toFunctor
local notation "fst(" p "," q ")" => TauCeti.Stack.twoFiberProduct.fst.{1, 0} p q
local notation "snd(" p "," q ")" => TauCeti.Stack.twoFiberProduct.snd.{1, 0} p q
local notation "Square[" Y ";" k "," p ";" f "," a "]" =>
  @HodgeAtoms.Stack.TwoCartesianSquareAt _ _ _ _ _ Y f a k p



local notation "pr[" G "," M "]" => groupSchemeActionProjectionPseudofunctor G M

attribute [local irreducible] groupSchemeActionProjectionPseudofunctor
set_option cleanup.letToHave false in
/-- Use the specified family square in the section operator on the intermediate curve. -/
theorem bigJFixed_middle_square_package {S R : Scheme.{0}} {G : Over S} [GrpObj G] {M Q : StackOver S}
    {B C D : StackInGroupoids.{0}}
    {g p' : St M.X ⟶ St B} {q : St C ⟶ St B} {ψ : g ≅ p'}
    {a : DmStackGroupAction (G := G) M.X M.toBase}
    {hi : a.smul.vcomp p' = (pr[G,M]).vcomp p'}
    (K₀ : TwoFiberProductActionPackage (M := M) (B := B) (C := C) g p' q ψ a hi)
    (p : St Q.X ⟶ St D) (τ : St Q.X ⟶ St M.X) (γ : St D ⟶ St B)
    (c : τ ≫ g ≅ p ≫ γ) (η : p ≅ p)
    (j : St Q.X ⟶ St (groupSchemeActionProduct G M).X) (ep : j ≫ pr[G,M] ≅ τ) (ea : j ≫ a.smul ≅ τ) :
    let u := whiskerLeftIso pr[G,M] ψ ≪≫ eqToIso hi.symm ≪≫ whiskerLeftIso a.smul ψ.symm
    (∀ V y, F(g,V).map (cellAt ep.hom V y) ≫ cellAt c.hom V y ≫
      F(γ,V).map (cellAt η.hom V y) = cellAt u.hom V (F(j,V).obj y) ≫
      F(g,V).map (cellAt ea.hom V y) ≫ cellAt c.hom V y) →
    let X := twoFibreProductStack g q
    let f : StackInGroupoids.Hom X M.X := fst(g,q)
    let U : StackOver S := ⟨X, f.vcomp M.toBase⟩
    let Y := (groupSchemeActionProduct G U).X
    let T := (groupSchemeActionProduct G M).X
    let m : St Y ⟶ St T := K₀.projection.onProduct
    let k : St Y ⟶ St X := K₀.action.smul
    let l : St Y ⟶ St X := pr[G,U]
    let b : St T ⟶ St M.X := pr[G,M]
    ∀ (sq : DmActionCartesianSquares (C := U) (M := M) K₀.projection),
      let π := pulledCurves γ q
      let Z := twoFibreProductStack p π
      let r : StackInGroupoids.Hom Z Q.X := fst(p,π)
      let θ : StackInGroupoids.Hom Z X := pulledFamilyMap g q p τ γ c
      let ε := (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) p) ≪≫ η.symm
      let k₀ : StackInGroupoids.Hom Z Z := pulledCurveBaseMap π (𝟙 (St Q.X)) ε
      ∀ (hX : IsDeligneMumford X) (hM : IsDeligneMumford M.X)
        (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
        (hZ : IsDeligneMumford Z) (hQ : IsDeligneMumford Q.X)
        (hR : IsDeligneMumford (schemeStack R))
        (o : StackInGroupoids.Hom (schemeStack R) (schemeStack S)),
      let V : StackOver S := ⟨schemeStack R,o⟩
      let P := (groupSchemeActionProduct G V).X
      let pr : StackInGroupoids.Hom P (schemeStack R) := groupSchemeActionProjectionPseudofunctor G V
      ∀ (hP : IsDeligneMumford P) (act : StackInGroupoids.Hom P (schemeStack R))
        (E : StackInGroupoids.Hom X (schemeStack R)) (H : StackInGroupoids.Hom Y P)
        (v : Cell(Y,schemeStack R;l.vcomp E,H.vcomp pr)) (v' : Cell(Y,schemeStack R;k.vcomp E,H.vcomp act))
        (z : Over.mk (𝟙 S) ⟶ G)
        (_hj : j.vcomp (actFst (G := G) M.toBase) = Q.toBase.vcomp (schemeStackMap z.left))
        (_hH : H.vcomp (actFst (G := G) V.toBase) = m.vcomp (actFst (G := G) M.toBase))
        (K : D[schemeStack R])
        (β : (dmStackDerivedPullback act hR hP).obj K ⟶ (dmStackDerivedPullback pr hR hP).obj K),
      let α := (dmDerivedPullbackSquareOfTwoCell E k act H v' hR hX hP hY).hom.app K ≫
        (dmStackDerivedPullback H hP hY).map β ≫
        (dmDerivedPullbackSquareOfTwoCell E l pr H v hR hX hP hY).inv.app K
      let A := (dmStackDerivedPullback E hR hX).obj K
      let N := (R*(f,hM,hX)).obj A
      let δ := dmEtaleDerivedTriangleComparison a.smul j τ ea hT hM hQ
      let ν := dmEtaleDerivedTriangleComparison b j τ ep hT hM hQ
      ∀ (s : (dmStackDerivedPullback a.smul hM hT).obj N ⟶ (dmStackDerivedPullback b hM hT).obj N),
      s ≫ nodalCartesianDerivedComparison sq.projection hX hM hY hT A =
        nodalCartesianDerivedComparison sq.action hX hM hY hT A ≫ (R*(m,hT,hY)).map α →
      ∀ outer : TwoCartesianSquareAt (Y := St Z) f τ θ r,
      bigJFixed_coherent_square g q p τ γ c outer →
      bigJFixed_curve_at_square hX hM hZ hQ hR hP pr act (actFst (G := G) V.toBase)
        (Q.toBase.vcomp (schemeStackMap z.left)) K β f E θ r τ k₀
        ((Bicategory.rightUnitor (B := SchPseudofunctor.{0}) r).symm ≪≫ (pulledCurveBaseMap_over π (𝟙 (St Q.X)) ε).symm)
        ((dmStackDerivedPullback τ hM hQ).obj N) (Iso.refl _)
        (δ.inv.app N ≫ (dmStackDerivedPullback j hT hQ).map s ≫ ν.hom.app N) outer := by
  intro u hη X f U Y T m k l b sq
  have hc := bigJFixed_marked_gluing_cell g p τ γ c η j ep ea u hη
  exact bigJFixed_square_middle (M := M) (Q := Q) (G := G) (R := R)
    (Y := Y) (m := m) (a := a.smul) (b := b) g q p τ γ c η j ep ea u hc
    (l := l) (k := k) sq.projection sq.action (eqToIso K₀.smul_rho)
    (bigJFixed_marked_structure_cell (M := M.X) (B := B) (C := C) (Y := Y)
    (T := T) (q := q) ψ a.smul b hi m k l K₀.projection.smul_hom K₀.projection.onProduct_snd
    K₀.smul_rho (fun _ z => z.snd) (fun _ _ => by with_unfolding_all rfl) K₀.smul_fst_coord K₀.smul_snd_coord
    K₀.smul_iso _ _ sq.action_cell sq.projection_cell)

end HodgeAtoms.Stack
