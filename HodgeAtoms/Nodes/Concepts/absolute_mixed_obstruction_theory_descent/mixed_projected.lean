module

public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.trip_product
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.label_composition
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence

public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit_square
public section
open Opposite AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)
attribute [local irreducible] sliceExtension sliceExtensionTotalComparison
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Marked action arrows compose on the classifying stack, because their three labels obey the group law. -/
theorem mixedAtlasProjected {k : Type} [Field k] (G : Grp (Over (Spec (CommRingCat.of k))))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (M : StackOver (Spec (CommRingCat.of k))) (act : DmStackGroupAction (G := G.X) M.X M.toBase)
    {Q : StackInGroupoids.{0}} (A : StackInGroupoids.Hom M.X Q) :
    let S := Spec (CommRingCat.of k)
    let F := quotientSlice G.X (Over.mk (𝟙 S))
    let J := sliceExtensionTotalComparison F
    let L := trivialTorsorFunctor G
    let proj := groupSchemeActionProjectionPseudofunctor G.X M
    ∀ (q : Q.toSchPseudofunctor ⟶ sliceExtension F)
      (n : (schemeStack S).toSchPseudofunctor ⟶ sliceExtension F)
      (E : map n ⋙ J ≅ schemeStackTotalFunctor S ⋙ L)
      (β : A ≫ q ≅ M.toBase ≫ n)
      (c : (act.smul ≫ A : (groupSchemeActionProduct G.X M).X.toSchPseudofunctor ⟶
        Q.toSchPseudofunctor) ≅ proj ≫ A),
    (∀ (V : Scheme.{0}) (y : (groupSchemeActionProduct G.X M).X.toSchPseudofunctor.obj ⟨op V⟩),
    let W := LocallyDiscrete.mk (op V)
    let a := (act.smul.app W).toFunctor.obj y
    let b := (proj.app W).toFunctor.obj y
    let u : (schemeStack S).toSchPseudofunctor.CoGrothendieck :=
      ⟨V, (M.toBase.app W).toFunctor.obj a⟩
    let v : (schemeStack S).toSchPseudofunctor.CoGrothendieck :=
      ⟨V, (M.toBase.app W).toFunctor.obj b⟩
    let R := schemeStackTotalFunctor S
    let f := cellAt β.inv W a ≫ (q.app W).toFunctor.map (cellAt c.hom W y) ≫ cellAt β.hom W b
    ∃ (h : (R.obj u).left = V) (d : R.obj u = R.obj v) (g : R.obj u ⟶ G.X),
      g.left = eqToHom h ≫ ((actFst (G := G.X) M.toBase).app W |>.toFunctor.obj y).down.as ∧
      E.inv.app u ≫ J.map ((Pseudofunctor.CoGrothendieck.ι (sliceExtension F) V).map f) ≫ E.hom.app v =
        trivialTorsorRightTranslation G g ≫ L.map (eqToHom d)) →
    ∀ (W : LocallyDiscrete Scheme.{0}ᵒᵖ) (y : (tripDom (G := G.X) M.toBase).toSchPseudofunctor.obj W),
    let m := (act.mulWhisker.app W).toFunctor.obj y
    let t := ((act.assoc.vcomp act.actWhisker).app W).toFunctor.obj y
    let r := (act.faceDrop.app W).toFunctor.obj y
    let s := (act.smul.app W).toFunctor
    let P := (proj.app W).toFunctor
    let B := (A.app W).toFunctor
    let H := (q.app W).toFunctor
    ∀ (hx : s.obj t = s.obj m) (hy : P.obj t = s.obj r) (hz : P.obj r = P.obj m),
    H.map (cellAt c.hom W t ≫ B.map (eqToHom hy) ≫ cellAt c.hom W r) =
      H.map (B.map (eqToHom hx) ≫ cellAt c.hom W m ≫ B.map (eqToHom hz.symm)) := by
  intro S F J L proj q n E β c lab W y m t r s P B H hx hy hz
  let incl := Pseudofunctor.CoGrothendieck.ι (sliceExtension F) W.as.unop
  have : incl.Faithful := Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.ι_faithful _
  have : J.IsEquivalence := sliceExtensionTotalComparison_isEquivalence F
  let D := incl ⋙ J
  let I := M.X.toSchPseudofunctor.obj W
  let base (x : I) : (schemeStack S).toSchPseudofunctor.CoGrothendieck :=
    ⟨W.as.unop, (M.toBase.app W).toFunctor.obj x⟩
  let R (x : I) := (schemeStackTotalFunctor S).obj (base x)
  let obj (x : I) := H.obj (B.obj x)
  let part (x : I) : obj x ≅ (n.app W).toFunctor.obj ((M.toBase.app W).toFunctor.obj x) :=
    ⟨cellAt β.hom W x, cellAt β.inv W x,
      congrArg (fun m => (m.as.app W).toNatTrans.app x) β.hom_inv_id,
      congrArg (fun m => (m.as.app W).toNatTrans.app x) β.inv_hom_id⟩
  let e (x : I) : D.obj (obj x) ≅ L.obj (R x) :=
    D.mapIso (part x) ≪≫ E.app (base x)
  have leg (z : (groupSchemeActionProduct G.X M).X.toSchPseudofunctor.obj W) :
      ∃ (p : (R (s.obj z)).left = W.as.unop) (d : R (s.obj z) = R (P.obj z))
        (u : R (s.obj z) ⟶ G.X),
        u.left = eqToHom p ≫ z.fst.down.as ∧
        (e (s.obj z)).inv ≫ D.map (H.map (cellAt c.hom W z)) ≫ (e (P.obj z)).hom =
          trivialTorsorRightTranslation G u ≫ L.map (eqToHom d) := by
    obtain ⟨p,d,u,hu,he⟩ := lab W.as.unop z
    refine ⟨p,d,u,hu,?_⟩
    change (E.inv.app (base (s.obj z)) ≫ D.map (cellAt β.inv W (s.obj z))) ≫
      D.map (H.map (cellAt c.hom W z)) ≫
      D.map (cellAt β.hom W (P.obj z)) ≫ E.hom.app (base (P.obj z)) = _
    rw [Category.assoc, ← Category.assoc (D.map (H.map _)), ← D.map_comp,
      ← Category.assoc (D.map _), ← D.map_comp]
    exact he
  simp only [Functor.map_comp, eqToHom_map]
  exact mixedLabelComposition G obj R D e (s.obj t) (P.obj t) (P.obj r) (s.obj m) (s.obj r)
    (P.obj m) hx hy hz _ _ _ t.fst.down.as r.fst.down.as m.fst.down.as
    (mixedTripProduct act W y) (leg t) (leg r) (leg m)

end HodgeAtoms
