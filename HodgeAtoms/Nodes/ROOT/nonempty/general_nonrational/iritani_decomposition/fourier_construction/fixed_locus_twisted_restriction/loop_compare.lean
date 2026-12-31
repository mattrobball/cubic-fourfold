module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_pull
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.pulled_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.paste_curve
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.invariant_trace.paste.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.curve_pair
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_coordinates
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

/-- Lift compatible gluing paths to the required action square over
the given fixed-component identification. -/
theorem bigJFixed_loop_compare {M B C D Q Z Y T : StackInGroupoids.{0}}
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
      ∀ {i : St Z ⟶ St Y} {r : St Z ⟶ St Q} {θ θ' : St Z ⟶ St X}
      (sq : Square[St Z; i, r; m, j]) (outer : Square[St Z; θ, r; f, τ])
      (outer' : Square[St Z; θ', r; f, τ])
      (e : i ≫ l ≅ θ), IsNodalSquarePaste sp sq outer e ep →
      ∀ (v : St Z ⟶ St C) (R : θ ≫ ρ ≅ v) (R' : θ' ≫ ρ ≅ v),
      (∀ V x, ∃ P : F(γ,V).obj (F(p,V).obj (F(r,V).obj x)) ⟶ F(q,V).obj (F(v,V).obj x),
        (cellAt t.hom V (F(θ,V).obj x) ≫ F(q,V).map (cellAt R.hom V x) =
          F(g,V).map (cellAt (cartesianSquareCell outer).hom V x) ≫ cellAt c.hom V (F(r,V).obj x) ≫ P) ∧
        (cellAt t.hom V (F(θ',V).obj x) ≫ F(q,V).map (cellAt R'.hom V x) =
          F(g,V).map (cellAt (cartesianSquareCell outer').hom V x) ≫ cellAt c.hom V (F(r,V).obj x) ≫
          F(γ,V).map (cellAt η.inv V (F(r,V).obj x)) ≫ P)) →
      ∃ e₂ : i ≫ k ≅ θ', IsNodalSquarePaste sa sq outer' e₂ ea := by
  intro X f ρ t l k sp sa d ht i r θ θ' sq outer outer' e hp v R R' hg
  obtain ⟨middle,hm⟩ := bigJFixed_paste_curve (X := X) (S₀ := M) (Y := Y) (T := T)
    (Z := Z) (W := Q) (kOuter := i ≫ k) sa sq (Iso.refl _) ea
  let E := cartesianSquareCell middle ≪≫ (cartesianSquareCell outer').symm
  let J := (α_ i k ρ) ≪≫ whiskerLeftIso i d ≪≫ (α_ i l ρ).symm ≪≫
    whiskerRightIso e ρ ≪≫ R ≪≫ R'.symm
  have hE (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (x : (St Z).obj V) :
      cellAt E.hom V x ≫ cellAt (cartesianSquareCell outer').hom V x =
        cellAt (cartesianSquareCell sa).hom V (F(i,V).obj x) ≫
          F(a,V).map (cellAt (cartesianSquareCell sq).hom V x) ≫ cellAt ea.hom V (F(r,V).obj x) := by
    refine Eq.trans ?_ ((isNodalSquarePaste_iff_cellAt ..).mp hm V x)
    change (cellAt (cartesianSquareCell middle).hom V x ≫ cellAt (cartesianSquareCell outer').inv V x) ≫ _ =
      F(f,V).map (𝟙 _) ≫ _
    have hid := congrArg (fun m => cellAt m V x) (cartesianSquareCell outer').inv_hom_id
    change cellAt (cartesianSquareCell outer').inv V x ≫ cellAt (cartesianSquareCell outer').hom V x = 𝟙 _ at hid
    erw [Category.assoc, hid, Category.comp_id, CategoryTheory.Functor.map_id, Category.id_comp]
  suffices H : ∀ V x, F(g,V).map (cellAt E.hom V x) ≫ cellAt t.hom V (F(θ',V).obj x) =
      cellAt t.hom V (F(k,V).obj (F(i,V).obj x)) ≫ F(q,V).map (cellAt J.hom V x) by
    obtain ⟨e₂,h₂,_⟩ := bigJFixed_curve_pair (Z := Z) g q (i ≫ k) θ' E J H
    refine ⟨e₂,(isNodalSquarePaste_iff_cellAt ..).mpr fun V x => ?_⟩
    exact (congrArg (fun m => cellAt m V x ≫ cellAt (cartesianSquareCell outer').hom V x) h₂).trans (hE V x)
  intro V x
  obtain ⟨P,h,h'⟩ := hg V x
  let z := F(i,V).obj x
  let y := F(r,V).obj x
  have hn := (t.hom.as.app V).toNatTrans.naturality (cellAt e.hom V x)
  have hj : cellAt J.hom V x = cellAt d.hom V z ≫ F(ρ,V).map (cellAt e.hom V x) ≫
      cellAt R.hom V x ≫ cellAt R'.inv V x := by
    change 𝟙 _ ≫ cellAt d.hom V z ≫ 𝟙 _ ≫ _ = _
    erw [Category.id_comp, Category.id_comp]
    rfl
  rw [hj]
  let U : F(b,V) ⋙ F(g,V) ≅ F(a,V) ⋙ F(g,V) :=
    ⟨(u.hom.as.app V).toNatTrans, (u.inv.as.app V).toNatTrans,
      congrArg (fun m => (m.as.app V).toNatTrans) u.hom_inv_id,
      congrArg (fun m => (m.as.app V).toNatTrans) u.inv_hom_id⟩
  let B₀ := cartesianSquareCell sp
  let β : F(f,V).obj (F(l,V).obj z) ≅ F(b,V).obj (F(m,V).obj z) :=
    ⟨cellAt B₀.hom V z, cellAt B₀.inv V z, congrArg (fun m => cellAt m V z) B₀.hom_inv_id,
      congrArg (fun m => cellAt m V z) B₀.inv_hom_id⟩
  let R₀ : F(ρ,V).obj (F(θ',V).obj x) ≅ F(v,V).obj x :=
    ⟨cellAt R'.hom V x, cellAt R'.inv V x, congrArg (fun m => cellAt m V x) R'.hom_inv_id,
      congrArg (fun m => cellAt m V x) R'.inv_hom_id⟩
  exact bigJFixed_loop_coordinates F(g,V) F(q,V) F(a,V) F(b,V) U
    (cellAt (cartesianSquareCell sq).hom V x) (cellAt (cartesianSquareCell sa).hom V z)
    β (cellAt ep.hom V y) (cellAt ea.hom V y)
    (cellAt c.hom V y) (F(γ,V).map (cellAt η.inv V y)) (hc V y) _ _ _ (ht V z)
    (cellAt (cartesianSquareCell outer).hom V x) (cellAt (cartesianSquareCell outer').hom V x)
    (cellAt R.hom V x) R₀ _ _ P h h'
    (F(f,V).map (cellAt e.hom V x)) (F(ρ,V).map (cellAt e.hom V x)) (cellAt E.hom V x)
    hn ((isNodalSquarePaste_iff_cellAt ..).mp hp V x) (hE V x)
end HodgeAtoms
