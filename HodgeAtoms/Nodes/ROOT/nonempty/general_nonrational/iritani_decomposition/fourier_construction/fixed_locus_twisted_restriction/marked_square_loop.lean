module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_gluing_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_structure_cell
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.square_loop_action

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
/-- Evaluate the gluing identity and the cartesian actions over a prescribed family square. -/
theorem bigJFixed_marked_square_loop {S R : Scheme.{0}} {G : Over S} {M Q : StackOver S}
    {B C D Y : StackInGroupoids.{0}}
    (g : St M.X ⟶ St B) (q : St C ⟶ St B) (p : St Q.X ⟶ St D)
    (τ : St Q.X ⟶ St M.X) (γ : St D ⟶ St B) (c : τ ≫ g ≅ p ≫ γ) (η : p ≅ p)
    {m : St Y ⟶ St (groupSchemeActionProduct G M).X} {a b : St (groupSchemeActionProduct G M).X ⟶ St M.X}
    (j : St Q.X ⟶ St (groupSchemeActionProduct G M).X) (ep : j ≫ b ≅ τ) (ea : j ≫ a ≅ τ)
    (p' : St M.X ⟶ St B) (ψ : g ≅ p') (hi : a.vcomp p' = b.vcomp p') :
    let u := whiskerLeftIso b ψ ≪≫ eqToIso hi.symm ≪≫ whiskerLeftIso a ψ.symm
    (∀ V y, F(g,V).map (cellAt ep.hom V y) ≫ cellAt c.hom V y ≫
      F(γ,V).map (cellAt η.hom V y) = cellAt u.hom V (F(j,V).obj y) ≫
      F(g,V).map (cellAt ea.hom V y) ≫ cellAt c.hom V y) →
    let X := twoFibreProductStack g q
    let f : StackInGroupoids.Hom X M.X := fst(g,q)
    let ρ : St X ⟶ St C := snd(g,q)
    ∀ {l k : St Y ⟶ St X}
      (ha : k.vcomp f = m.vcomp a) (hb : m.vcomp b = l.vcomp f) (_hd : k.vcomp ρ = l.vcomp ρ)
      (w : ∀ V, Y.toSchPseudofunctor.obj V → X.toSchPseudofunctor.obj V)
      (_ : ∀ V z, (l.app V).toFunctor.obj z = w V z)
      (h₁ : ∀ V z, ((k.app V).toFunctor.obj z).fst = (a.app V).toFunctor.obj ((m.app V).toFunctor.obj z))
      (h₂ : ∀ V z, ((k.app V).toFunctor.obj z).snd = (w V z).snd)
      (_h₃ : ∀ V z,
                  let x := (k.app V).toFunctor.obj z
                  let y := (m.app V).toFunctor.obj z
                  ∃ h₃ : (p'.app V).toFunctor.obj ((a.app V).toFunctor.obj y) = (p'.app V).toFunctor.obj (w V z).fst,
                    eqToHom (congrArg (fun a => (g.app V).toFunctor.obj a) (h₁ V z).symm) ≫ x.iso.hom ≫
                      eqToHom (congrArg (fun c => (q.app V).toFunctor.obj c) (h₂ V z)) =
                    (ψ.hom.as.app V).toNatTrans.app ((a.app V).toFunctor.obj y) ≫ eqToHom h₃ ≫
                      (ψ.inv.as.app V).toNatTrans.app (w V z).fst ≫ (w V z).iso.hom)
      (sp : Square[St Y; l, m; f, b]) (sa : Square[St Y; k, m; f, a]),
      cartesianSquareCell sa = @eqToIso _ (Pseudofunctor.StrongTrans.homCategory
        (F := St Y) (G := St M.X)) _ _ ha →
      cartesianSquareCell sp = @eqToIso _ (Pseudofunctor.StrongTrans.homCategory
        (F := St Y) (G := St M.X)) _ _ hb.symm →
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
  intro u hη X f ρ l k ha hb hd w hw h₁ h₂ h₃ sp sa hsa hsp
  have hc := bigJFixed_marked_gluing_cell g p τ γ c η j ep ea u hη
  exact bigJFixed_square_loop_action (M := M) (Q := Q) (G := G) (R := R) g q p τ γ c η
    j ep ea u hc sp sa (eqToIso hd)
    (bigJFixed_marked_structure_cell (M := M.X) (B := B) (C := C) (Y := Y)
      (T := (groupSchemeActionProduct G M).X) (q := q) ψ a b hi m k l ha hb hd w hw
      h₁ h₂ h₃ _ _ hsa hsp)
end HodgeAtoms.Stack
