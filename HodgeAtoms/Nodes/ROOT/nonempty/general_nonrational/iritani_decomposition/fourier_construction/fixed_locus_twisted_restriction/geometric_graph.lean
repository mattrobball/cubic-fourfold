module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.artin_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_surjective
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_fibre_product_atlas_comparison
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composition_representable_etale

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open CategoryTheory.Bicategory
namespace HodgeAtoms.Stack


local notation "St " X:max => StackInGroupoids.toSchPseudofunctor X
local notation "Cell(" X "," Y ";" f "," g ")" =>
  @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := St X) (G := St Y)) f g

/-- A pair of compatible projection cells determines a cell into the
two-fibre product with the prescribed composites on both projections. -/
theorem bigJFixed_graph_cell {X B Q : StackInGroupoids.{0}} (g : St X ⟶ St B)
    (i : St Q ⟶ St X) :
  let W := twoFibreProductStack g g
  let p : St W ⟶ St X := TauCeti.Stack.twoFiberProduct.fst g g
  let q : St W ⟶ St X := TauCeti.Stack.twoFiberProduct.snd g g
  ∀ (φ ψ : St Q ⟶ St W) (l : Cell(Q,X; φ.vcomp p,i)) (l' : Cell(Q,X; φ.vcomp q,i))
    (k : Cell(Q,X; ψ.vcomp p,i)) (k' : Cell(Q,X; ψ.vcomp q,i)),
    let e := l ≪≫ k.symm
    let f := l' ≪≫ k'.symm
    e.hom ▷ g ≫ (associator (B := SchPseudofunctor.{0}) (ψ) p g).hom ≫ (ψ) ◁ (TauCeti.Stack.twoFiberProduct.iso g g).hom ≫
      (associator (B := SchPseudofunctor.{0}) (ψ) q g).inv = (associator (B := SchPseudofunctor.{0}) (φ) p g).hom ≫ (φ) ◁ (TauCeti.Stack.twoFiberProduct.iso g g).hom ≫
        (associator (B := SchPseudofunctor.{0}) (φ) q g).inv ≫ f.hom ▷ g →
    ∃ t : Cell(Q,W; φ,ψ), l.hom = t.hom ▷ p ≫ k.hom ∧ l'.hom = t.hom ▷ q ≫ k'.hom := by
  intro W p q φ ψ l l' k k' e f he
  refine ⟨TauCeti.Stack.twoFiberProduct.isoMk g g (φ := φ) (ψ := ψ) e f he,?_,?_⟩
  · change l.hom = TauCeti.Stack.twoFiberProduct.homMk g g (φ := φ) (ψ := ψ) e.hom f.hom he ▷ TauCeti.Stack.twoFiberProduct.fst g g ≫ k.hom
    erw [TauCeti.Stack.twoFiberProduct.homMk_whiskerRight_fst]
    exact (by rw [show e.hom = l.hom ≫ k.inv from rfl, Category.assoc, k.inv_hom_id, Category.comp_id])
  · change l'.hom = TauCeti.Stack.twoFiberProduct.homMk g g (φ := φ) (ψ := ψ) e.hom f.hom he ▷ TauCeti.Stack.twoFiberProduct.snd g g ≫ k'.hom
    erw [TauCeti.Stack.twoFiberProduct.homMk_whiskerRight_snd]
    rw [show f.hom = l'.hom ≫ k'.inv from rfl, Category.assoc, k'.inv_hom_id, Category.comp_id]

/-- The diagonal and graph of two maps over an algebraic base agree on
the marked locus, with the two prescribed projection cells. The common
target has an étale atlas even when the base is only algebraic. -/
theorem bigJFixed_geometric_graph {X B Z Q : StackInGroupoids.{0}}
    (g : St X ⟶ St B)
    (hX : IsDeligneMumford X) (hB : IsAlgebraicStack B)
    (pr act : St Z ⟶ St X) (τ : St Q ⟶ St Z)
    (i : St Q ⟶ St X) (ep : Cell(Q,X; τ.vcomp pr,i)) (ea : Cell(Q,X; τ.vcomp act,i))
    (c : Cell(Z,B; pr.vcomp g,act.vcomp g))
    (hc : (associator (B := SchPseudofunctor.{0}) τ pr g).inv ≫ ep.hom ▷ g = τ ◁ c.hom ≫ (associator (B := SchPseudofunctor.{0}) τ act g).inv ≫ ea.hom ▷ g) :
    ∃ (W : StackInGroupoids.{0}) (_ : IsDeligneMumford W) (p q : St W ⟶ St X)
      (_ : Cell(W,B; p.vcomp g,q.vcomp g))
      (s : St X ⟶ St W) (w : St Z ⟶ St W)
      (σ : Cell(X,X; s.vcomp p,𝟙 (St X))) (ρ : Cell(X,X; s.vcomp q,𝟙 (St X)))
      (u : Cell(Z,X; w.vcomp p,pr)) (v : Cell(Z,X; w.vcomp q,act))
      (t : Cell(Q,W; τ.vcomp w,i.vcomp s)),
      (associator (B := SchPseudofunctor.{0}) τ w p).hom ≫ τ ◁ u.hom ≫ ep.hom =
        t.hom ▷ p ≫ (associator (B := SchPseudofunctor.{0}) i s p).hom ≫ i ◁ σ.hom ≫ (rightUnitor (B := SchPseudofunctor.{0}) i).hom ∧
      (associator (B := SchPseudofunctor.{0}) τ w q).hom ≫ τ ◁ v.hom ≫ ea.hom =
        t.hom ▷ q ≫ (associator (B := SchPseudofunctor.{0}) i s q).hom ≫ i ◁ ρ.hom ≫ (rightUnitor (B := SchPseudofunctor.{0}) i).hom := by
  let W := twoFibreProductStack g g
  have hW : IsDeligneMumford W := by
    refine ⟨twoFibreProduct_isAlgebraicStack g g hX.isAlgebraicStack hB
      hX.isAlgebraicStack, ?_⟩
    obtain ⟨U, u, huE, huS⟩ := hX.exists_etale_atlas
    obtain ⟨V, v, hvE, hvS⟩ := hX.exists_etale_atlas
    obtain ⟨R, -⟩ := (hB.diagonal U (u.vcomp g)).2.2 V (v.vcomp g)
    obtain ⟨W, w, hwE, hwS⟩ := algebraicSpace_hasEtaleAtlas ⟨R.space, R.isAlgebraicSpace⟩
    obtain ⟨c, -, -, hcE, hcS⟩ := twoFibreProduct_atlasComparison g g u v huE huS hvE hvS R
    exact ⟨W, w.vcomp c, compositionRepresentableEtale w c hwE hcE,
      compositionRepresentableSurjective w c hwE hwS hcS⟩

  let p : St W ⟶ St X := TauCeti.Stack.twoFiberProduct.fst g g
  let q : St W ⟶ St X := TauCeti.Stack.twoFiberProduct.snd g g
  let a : St X ⟶ St X := 𝟙 (St X)
  let r : Cell(X,B; a.vcomp g,a.vcomp g) := Iso.refl _
  let s : St X ⟶ St W := TauCeti.Stack.twoFiberProduct.lift g g a a r
  let w : St Z ⟶ St W := TauCeti.Stack.twoFiberProduct.lift g g pr act c
  let σ : Cell(X,X; s.vcomp p,a) := TauCeti.Stack.twoFiberProduct.liftCompFst g g a a r
  let ρ : Cell(X,X; s.vcomp q,a) := TauCeti.Stack.twoFiberProduct.liftCompSnd g g a a r
  let u : Cell(Z,X; w.vcomp p,pr) := TauCeti.Stack.twoFiberProduct.liftCompFst g g pr act c
  let v : Cell(Z,X; w.vcomp q,act) := TauCeti.Stack.twoFiberProduct.liftCompSnd g g pr act c
  let l := (associator (B := SchPseudofunctor.{0}) τ w p) ≪≫ whiskerLeftIso τ u ≪≫ ep
  let l' := (associator (B := SchPseudofunctor.{0}) τ w q) ≪≫ whiskerLeftIso τ v ≪≫ ea
  let k := (associator (B := SchPseudofunctor.{0}) i s p) ≪≫ whiskerLeftIso i σ ≪≫ (rightUnitor (B := SchPseudofunctor.{0}) i)
  let k' := (associator (B := SchPseudofunctor.{0}) i s q) ≪≫ whiskerLeftIso i ρ ≪≫ (rightUnitor (B := SchPseudofunctor.{0}) i)
  let e := l ≪≫ k.symm
  let f := l' ≪≫ k'.symm
  refine ⟨W,hW,p,q,TauCeti.Stack.twoFiberProduct.iso g g,s,w,σ,ρ,u,v,?_⟩
  refine bigJFixed_graph_cell g i (τ.vcomp w) (i.vcomp s) l l' k k' ?_
  ext T x
  have hx := congrArg (fun m => (m.as.app T).toNatTrans.app x) hc
  change 𝟙 _ ≫ (g.app T).toFunctor.map ((ep.hom.as.app T).toNatTrans.app x) =
    (c.hom.as.app T).toNatTrans.app ((τ.app T).toFunctor.obj x) ≫ 𝟙 _ ≫
      (g.app T).toFunctor.map ((ea.hom.as.app T).toNatTrans.app x) at hx
  change (g.app T).toFunctor.map ((𝟙 _ ≫ 𝟙 _ ≫ (ep.hom.as.app T).toNatTrans.app x) ≫
      (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ =
    𝟙 _ ≫ (c.hom.as.app T).toNatTrans.app ((τ.app T).toFunctor.obj x) ≫ 𝟙 _ ≫
      (g.app T).toFunctor.map ((𝟙 _ ≫ 𝟙 _ ≫ (ea.hom.as.app T).toNatTrans.app x) ≫
        (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _)
  simp only [Category.id_comp, Category.comp_id] at hx ⊢
  erw [Category.id_comp ((ea.hom.as.app T).toNatTrans.app x)]
  exact hx

end HodgeAtoms.Stack
