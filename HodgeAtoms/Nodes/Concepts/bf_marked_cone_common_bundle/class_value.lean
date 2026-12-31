module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.roof_section
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.roof_homology.api
public section
open CategoryTheory CategoryTheory.Limits Opposite
namespace HodgeAtoms.Stack
universe w

set_option backward.isDefEq.respectTransparency false in
/-- A chart value in additive homology computed by a roof gives the
underlying module section after applying a global derived morphism. -/
theorem markedChartClassValue {D : Type w} [SmallCategory D] {K : GrothendieckTopology D}
    (V : D) (T : Sheaf K RingCat.{w})
    [HasSheafify K AddCommGrpCat.{w}] [HasSheafify (K.over V) AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [(K.over V).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasDerivedCategory.{w} (SheafOfModules.{w} T)]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (T.over V))]
    [HasDerivedCategory.{w} (Sheaf K AddCommGrpCat.{w})]
    [PreservesFiniteLimits (SheafOfModules.overFunctor.{w} T V)]
    [PreservesFiniteColimits (SheafOfModules.overFunctor.{w} T V)]
    [(SheafOfModules.overFunctor.{w} T V).Additive]
    {P P' Q : DerivedCategory (SheafOfModules.{w} T)} (c : P ≅ P') (d : P ⟶ Q) :
    let S := SheafOfModules.overFunctor.{w} T V
    let F := SheafOfModules.toSheaf.{w} (T.over V)
    let G := SheafOfModules.toSheaf.{w} T
    let R := K.overPullback AddCommGrpCat.{w} V
    let H := DerivedCategory.homologyFunctor (SheafOfModules.{w} T) 1
    let H' := DerivedCategory.homologyFunctor (Sheaf K AddCommGrpCat.{w}) 1
    let H₁ := DerivedCategory.homologyFunctor (SheafOfModules.{w} (T.over V)) 1
    ∀ (σ : S ⋙ F ≅ G ⋙ R), (∀ M, σ.hom.app M = 𝟙 _) →
    ∀ {M : SheafOfModules.{w} (T.over V)}
      (y : M ⟶ H₁.obj (S.mapDerivedCategory.obj P')) (W : Over V)
      (m : M.val.obj (op W)) (x : (H'.obj (G.mapDerivedCategory.obj P)).obj.obj (op W.left)),
      (H'.map (G.mapDerivedCategory.map c.hom)).hom.app (op W.left) x =
        (F.map y ≫ homologySquare S F G R σ P').hom.app (op W) m →
      (H.map d).val.app (op W.left)
        (((G.mapDerivedCategoryCompHomologyFunctorIso 1).hom.app P).hom.app (op W.left) x) =
      (y ≫ H₁.map (S.mapDerivedCategory.map (c.inv ≫ d)) ≫
        (S.mapDerivedCategoryCompHomologyFunctorIso 1).hom.app Q).val.app (op W) m := by
  intro S F G R H H' H₁ σ hσ M y W m x hx
  let l := (G.mapDerivedCategoryCompHomologyFunctorIso 1).hom.app P ≫ G.map (H.map d)
  let k := H'.map (G.mapDerivedCategory.map c.inv) ≫ l
  have e := markedRoofHomology S F G R σ c d y
  dsimp only at e
  rw [hσ] at e
  have ep := ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (fun f => InducedCategory.Hom.hom f) e) (op W)) m
  change l.hom.app (op W.left) x = _
  refine Eq.trans ?_ ep
  change l.hom.app (op W.left) x = k.hom.app (op W.left)
    ((F.map y ≫ homologySquare S F G R σ P').hom.app (op W) m)
  rw [← hx]
  have hl : H'.map (G.mapDerivedCategory.map c.hom) ≫ k = l := by
    unfold k
    rw [← Category.assoc, ← H'.map_comp, ← G.mapDerivedCategory.map_comp, c.hom_inv_id,
      G.mapDerivedCategory.map_id, H'.map_id, Category.id_comp]
  exact ConcreteCategory.congr_hom
    (NatTrans.congr_app (congrArg (fun f => InducedCategory.Hom.hom f) hl.symm) (op W.left)) x

end HodgeAtoms.Stack
