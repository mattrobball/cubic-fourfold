module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_pull
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.pulled_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.paste_curve
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.invariant_trace.paste.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_compare
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_gluing
public section
open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option quotPrecheck false
local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "F(" f "," V ")" => ((f).app V).toFunctor
local notation "atV(" e "," V ")" => Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e V)
local notation "fst(" p "," q ")" => TauCeti.Stack.twoFiberProduct.fst.{1, 0} p q
local notation "snd(" p "," q ")" => TauCeti.Stack.twoFiberProduct.snd.{1, 0} p q
local notation "Square[" Y ";" k "," p ";" f "," a "]" =>
  @HodgeAtoms.Stack.TwoCartesianSquareAt _ _ _ _ _ Y f a k p

/-- The endomorphism in the two pasted universal curve squares can be
taken to be the base transport by the inverse of the given loop. -/
theorem bigJFixed_loop_pasting {M B C D Q Y T Z L : StackInGroupoids.{0}}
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
      ∀ (π : St L ⟶ St D) (v : St L ⟶ St C) (r : St Z ⟶ St Q) (s : St Z ⟶ St L)
        (α : r ≫ p ≅ s ≫ π) (β : π ≫ γ ≅ v ≫ q)
        (θ : St Z ⟶ St X) (outer : Square[St Z; θ, r; f, τ]) (R : θ ≫ ρ ≅ s ≫ v),
      (∀ V x, F(g,V).map (cellAt (cartesianSquareCell outer).hom V x) ≫ cellAt c.hom V (F(r,V).obj x) ≫
         F(γ,V).map (cellAt α.hom V x) = cellAt t.hom V (F(θ,V).obj x) ≫
         F(q,V).map (cellAt R.hom V x) ≫ cellAt β.inv V (F(s,V).obj x)) →
      ∀ (k₀ : St Z ⟶ St Z) (sq₀ : Square[St Z; k₀, r; r, 𝟙 (St Q)]) (b₀ : k₀ ≫ s ≅ s),
      let A := cartesianSquareCell sq₀
      (∀ V x, F(p,V).map (cellAt A.hom V x) ≫ cellAt η.inv V (F(r,V).obj x) ≫
        cellAt α.hom V x = cellAt α.hom V (F(k₀,V).obj x) ≫ F(π,V).map (cellAt b₀.hom V x)) →
      ∃ (i : St Z ⟶ St Y)
        (sq₂ : Square[St Z; i, r; m, j]) (e : i ≫ l ≅ θ)
        (outer₂ : Square[St Z; k₀ ≫ θ, r; f, τ]) (e₂ : i ≫ k ≅ k₀ ≫ θ),
        IsNodalSquarePaste sp sq₂ outer e ep ∧
        IsNodalSquarePaste sa sq₂ outer₂ e₂ ea ∧
        IsNodalSquarePaste outer sq₀ outer₂ (Iso.refl _) (λ_ τ) := by
  intro X f ρ t l k sp sa d ht π v r s α β θ outer R h k₀ sq₀ b₀ A hk
  obtain ⟨i,sq₂,e,hp⟩ := bigJFixed_paste_lift (Y := Y) (T := T) (X := X) (S₀ := M)
    (k := l) (q := m) sp outer ep
  obtain ⟨outer₂,h₀⟩ := bigJFixed_paste_curve (X := X) (S₀ := M) (Y := Z) (T := Q)
    (Z := Z) (W := Q) (kOuter := k₀.vcomp θ) (gOuter := τ) (i := k₀) (k := θ) (f := f)
    (q := r) (r := r) (g := τ) (j := 𝟙 (St Q)) outer sq₀ (Iso.refl (k₀ ≫ θ)) (λ_ τ)
  let O := cartesianSquareCell outer
  let O' := cartesianSquareCell outer₂
  have ho (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (x : (St Z).obj V) :
      cellAt O'.hom V x = cellAt O.hom V (F(k₀,V).obj x) ≫ F(τ,V).map (cellAt A.hom V x) := by
    have hh := (isNodalSquarePaste_iff_cellAt ..).mp h₀ V x
    change F(f,V).map (𝟙 _) ≫ cellAt O'.hom V x =
      cellAt O.hom V (F(k₀,V).obj x) ≫ F(τ,V).map (cellAt A.hom V x) ≫ 𝟙 _ at hh
    erw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id] at hh
    exact hh
  have hg := bigJFixed_loop_gluing g q p τ γ c η r s π v α β f ρ t θ O R h k₀ A b₀ O' hk ho
  let R' := (α_ k₀ θ ρ) ≪≫ whiskerLeftIso k₀ R ≪≫ (α_ k₀ s v).symm ≪≫ whiskerRightIso b₀ v
  obtain ⟨e₂,ha⟩ := bigJFixed_loop_compare g q p τ γ c η j ep ea u hc sp sa d ht
    sq₂ outer outer₂ e hp (s ≫ v) R R' (fun V x =>
      ⟨F(γ,V).map (cellAt α.hom V x) ≫ cellAt β.hom V (F(s,V).obj x), hg V x⟩)
  exact ⟨i,sq₂,e,outer₂,e₂,hp,ha,h₀⟩
end HodgeAtoms
