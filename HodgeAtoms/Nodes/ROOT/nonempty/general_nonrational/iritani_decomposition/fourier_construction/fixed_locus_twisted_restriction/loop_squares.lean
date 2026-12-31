module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_pull
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.pulled_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.paste_curve
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_pasting
public section
open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option quotPrecheck false
local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "F(" f "," V ")" => ((f).app V).toFunctor
local notation "fst(" p "," q ")" => TauCeti.Stack.twoFiberProduct.fst.{1, 0} p q
local notation "snd(" p "," q ")" => TauCeti.Stack.twoFiberProduct.snd.{1, 0} p q
local notation "Square[" Y ";" k "," p ";" f "," a "]" =>
  @HodgeAtoms.Stack.TwoCartesianSquareAt _ _ _ _ _ Y f a k p

/-- The endomorphism in the two pasted universal curve squares can be
taken to be the base transport by the inverse of the given loop. -/
theorem bigJFixed_loop_squares {M B C D Q Y T : StackInGroupoids.{0}}
    (g : St M ⟶ St B) (q : St C ⟶ St B) (p : St Q ⟶ St D)
    (τ : St Q ⟶ St M) (γ : St D ⟶ St B) (c : τ ≫ g ≅ p ≫ γ) (η : p ≅ p)
    {m : St Y ⟶ St T} {a b : St T ⟶ St M}
    (j : St Q ⟶ St T) (ep : j ≫ b ≅ τ) (ea : j ≫ a ≅ τ) (u : b ≫ g ≅ a ≫ g)
    (hc : ∀ V y, F(g,V).map (cellAt ea.hom V y) ≫ cellAt c.hom V y ≫
      F(γ,V).map (cellAt η.inv V y) = cellAt u.inv V (F(j,V).obj y) ≫
      F(g,V).map (cellAt ep.hom V y) ≫ cellAt c.hom V y) :
    let X := twoFibreProductStack g q
    let f : St X ⟶ St M := fst(g,q)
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
      let r : St Z ⟶ St Q := fst(p,π)
      let θ := pulledFamilyMap g q p τ γ c
      let ε := (λ_ p) ≪≫ η.symm
      let k₀ := pulledCurveBaseMap π (𝟙 (St Q)) ε
      ∃ (outer : Square[St Z; θ, r; f, τ]) (i : St Z ⟶ St Y)
        (sq₂ : Square[St Z; i, r; m, j]) (e : i ≫ l ≅ θ)
        (sq₀ : Square[St Z; k₀, r; r, 𝟙 (St Q)])
        (outer₂ : Square[St Z; k₀ ≫ θ, r; f, τ]) (e₂ : i ≫ k ≅ k₀ ≫ θ),
        cartesianSquareCell sq₀ = pulledCurveBaseMap_over π (𝟙 (St Q)) ε ∧
        IsNodalSquarePaste sp sq₂ outer e ep ∧
        IsNodalSquarePaste sa sq₂ outer₂ e₂ ea ∧
        IsNodalSquarePaste outer sq₀ outer₂ (Iso.refl _) (λ_ τ) := by
  intro X f ρ t l k sp sa d ht π Z r θ ε k₀
  let L := twoFibreProductStack γ q
  let s : St Z ⟶ St L := snd(p,π)
  let v : St L ⟶ St C := snd(γ,q)
  let α := twoFibreProductComm p π
  let β := twoFibreProductComm γ q
  refine Exists.elim (pulledFamilyMap_cartesian g q p τ γ c) fun outer hR => ?_
  refine Exists.elim hR fun R h => ?_
  refine Exists.elim (bigJFixed_loop_pull π ε) fun sq₀ hu => ?_
  refine Exists.elim hu fun b₀ hb' => ?_
  have hsq := hb'.1
  have hb := hb'.2
  let A := pulledCurveBaseMap_over π (𝟙 (St Q)) ε
  have hk (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (x : (St Z).obj V) :
      F(p,V).map (cellAt A.hom V x) ≫ cellAt η.inv V (F(r,V).obj x) ≫
        cellAt α.hom V x = cellAt α.hom V (F(k₀,V).obj x) ≫ F(π,V).map (cellAt b₀.hom V x) := by
    have hbx := congrArg (fun m => cellAt m.hom V x) hb
    change F(p,V).map (cellAt A.hom V x) ≫ 𝟙 _ ≫ (𝟙 _ ≫ cellAt η.inv V (F(r,V).obj x)) ≫
      cellAt α.hom V x = 𝟙 _ ≫ cellAt α.hom V (F(k₀,V).obj x) ≫ 𝟙 _ ≫
        F(π,V).map (cellAt b₀.hom V x) at hbx
    erw [Category.id_comp, Category.id_comp, Category.id_comp, Category.id_comp] at hbx
    exact hbx
  have ht' := bigJFixed_loop_pasting g q p τ γ c η j ep ea u hc sp sa d ht
    π v r s α β θ outer R h k₀ sq₀ b₀ (by erw [hsq]; exact hk)
  refine Exists.elim ht' fun i hi => ?_
  refine Exists.elim hi fun sq₂ he => ?_
  refine Exists.elim he fun e he' => ?_
  refine Exists.elim he' fun outer₂ h₂ => ?_
  refine Exists.elim h₂ fun e₂ hp => ?_
  exact ⟨outer,i,sq₂,e,sq₀,outer₂,e₂,hsq,hp⟩
end HodgeAtoms
