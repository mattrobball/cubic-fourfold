module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.curve_action_of
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.curve_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.actual_coordinates
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_squares

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.square_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.prescribed_loop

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


attribute [local irreducible] groupSchemeActionProjectionPseudofunctor
set_option cleanup.letToHave false in
/-- The marked tangent action is realized on every square respecting the two family projections. -/
theorem bigJFixed_square_loop_action {S R : Scheme.{0}} {G : Over S} {M Q : StackOver S}
    {B C D Y : StackInGroupoids.{0}}
    (g : St M.X ⟶ St B) (q : St C ⟶ St B) (p : St Q.X ⟶ St D)
    (τ : St Q.X ⟶ St M.X) (γ : St D ⟶ St B) (c : τ ≫ g ≅ p ≫ γ) (η : p ≅ p)
    {m : St Y ⟶ St (groupSchemeActionProduct G M).X} {a b : St (groupSchemeActionProduct G M).X ⟶ St M.X}
    (j : St Q.X ⟶ St (groupSchemeActionProduct G M).X) (ep : j ≫ b ≅ τ) (ea : j ≫ a ≅ τ) (u : b ≫ g ≅ a ≫ g)
    (hc : ∀ V y, F(g,V).map (cellAt ea.hom V y) ≫ cellAt c.hom V y ≫
      F(γ,V).map (cellAt η.inv V y) = cellAt u.inv V (F(j,V).obj y) ≫
      F(g,V).map (cellAt ep.hom V y) ≫ cellAt c.hom V y) :
    let X := twoFibreProductStack g q
    let f : StackInGroupoids.Hom X M.X := fst(g,q)
    let ρ : St X ⟶ St C := snd(g,q)
    let t := twoFibreProductComm g q
    ∀ {l k : St Y ⟶ St X}
      (sp : Square[St Y; l, m; f, b]) (sa : Square[St Y; k, m; f, a])
      (d : k ≫ ρ ≅ l ≫ ρ),
      (∀ V z, F(g,V).map (cellAt (cartesianSquareCell sa).hom V z) ≫
        cellAt u.inv V (F(m,V).obj z) ≫ F(g,V).map (cellAt (cartesianSquareCell sp).inv V z) ≫
        cellAt t.hom V (F(l,V).obj z) =
        cellAt t.hom V (F(k,V).obj z) ≫ F(q,V).map (cellAt d.hom V z)) →
      let π := pulledCurves γ q
      let Z := twoFibreProductStack p π
      let r : StackInGroupoids.Hom Z Q.X := fst(p,π)
      let θ : StackInGroupoids.Hom Z X := pulledFamilyMap g q p τ γ c
      let ε := (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) p) ≪≫ η.symm
      let k₀ : StackInGroupoids.Hom Z Z := pulledCurveBaseMap π (𝟙 (St Q.X)) ε
      let T := (groupSchemeActionProduct G M).X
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
        (K : D[schemeStack R]) (_hK : IsBundleComplex K)
        (lin : (dmStackDerivedPullback pr hR hP).obj K ≅ (dmStackDerivedPullback act hR hP).obj K)
        (β : (dmStackDerivedPullback act hR hP).obj (complexDual K) ⟶
          (dmStackDerivedPullback pr hR hP).obj (complexDual K)),
      β ≫ dualPullback hR hP pr K = dualPullback hR hP act K ≫ complexDualMap lin.hom →
      let A := (dmStackDerivedPullback E hR hX).obj (complexDual K)
      let B₀ := (dmStackDerivedPullback E hR hX).obj K
      let L := dmStackDerivedPullback l hX hY
      let L' := dmStackDerivedPullback k hX hY
      let N := (R*(f,hM,hX)).obj A
      let δ := dmEtaleDerivedTriangleComparison a j τ ea hT hM hQ
      let ν := dmEtaleDerivedTriangleComparison b j τ ep hT hM hQ
      ∀ (α : L'.obj A ⟶ L.obj A)
        (s : (dmStackDerivedPullback a hM hT).obj N ⟶ (dmStackDerivedPullback b hM hT).obj N),
      α ≫ L.map (dualPullback hR hX E K) ≫ dualPullback hX hY l B₀ =
        L'.map (dualPullback hR hX E K) ≫ dualPullback hX hY k B₀ ≫
          complexDualMap (fixedObstructionDescentIso E H pr act l k v v' hR hX hP hY K lin).hom →
      s ≫ nodalCartesianDerivedComparison sp hX hM hY hT A =
        nodalCartesianDerivedComparison sa hX hM hY hT A ≫ (R*(m,hT,hY)).map α →
      ∀ outer : TwoCartesianSquareAt (Y := St Z) f τ θ r,
      bigJFixed_coherent_square g q p τ γ c outer →
      bigJFixed_curve_at_square hX hM hZ hQ hR hP pr act (actFst (G := G) V.toBase)
        (Q.toBase.vcomp (schemeStackMap z.left)) (complexDual K) β f E θ r τ k₀
        ((Bicategory.rightUnitor (B := SchPseudofunctor.{0}) r).symm ≪≫ (pulledCurveBaseMap_over π (𝟙 (St Q.X)) ε).symm)
        ((dmStackDerivedPullback τ hM hQ).obj N) (Iso.refl _)
        (δ.inv.app N ≫ (dmStackDerivedPullback j hT hQ).map s ≫ ν.hom.app N) outer := by
  intro X f ρ t l k sp sa d ht π Z r θ ε k₀ T hX hM hY hT hZ hQ hR o V P pr
    hP act E H v v' z hj hH K hK lin β hb A B₀ L L' N δ ν α s ha hs
  intro outer ho
  obtain ⟨i,sq₂,e,sq₀,outer₂,e₂,hsq,hp,hact,h₀⟩ :=
    bigJFixed_prescribed_loop g q p τ γ c η j ep ea u hc sp sa d ht outer ho
  obtain ⟨hi,⟨w⟩,⟨w'⟩⟩ := bigJFixed_actual_coordinates (Q := Q) (Y := V) (M := M)
    z m i H j r (cartesianSquareCell sq₂) hj hH l k θ (k₀.vcomp θ) E act e e₂ v v'
  have hχ := bigJFixed_curve_coefficient hX hY hZ hP hR l k i θ (k₀.vcomp θ) e e₂ E H pr act
    v v' w w' K hK lin α ha β hb
  have hx := bigJFixed_square_action sp sa outer ep ea sq₂ e sq₀ outer₂ e₂ hp hact h₀
    hX hM hY hT hZ hQ hR E (complexDual K) α s hs hP pr act _ _ _ w w' β hi hχ
  rw [hsq] at hx
  exact hx

end HodgeAtoms.Stack
