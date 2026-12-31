module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordered_cone.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.projection_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.order_chart_atlas
import HodgeAtoms.Nodes.Concepts.marked_map_total_curve_map.fiber.api
import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api
public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (map ι)
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
local notation "S" => Spec (CommRingCat.of ℂ)

/-- The two tests for an ordering cover can be made directly on projected
marked maps, without choosing objects of the chart pullback. -/
theorem bigJFixed_slice_order_chart {B Z : StackOver S} (hB : IsSeparatedDMFiniteType B)
    (hZ : IsSeparatedDMFiniteType Z) (q : StackOver.Hom B Z)
    {U Y : Scheme.{0}} (p : StackInGroupoids.Hom (schemeStack U) Z.X)
    (hp : IsRepresentableWith (HoldsViaSome @Etale) p)
    {f : Y ⟶ S} {k m : ℕ}
    (P : (markedMapSlicePseudofunctor f k).ObjectProperty) [P.IsClosedUnderMapObj]
    {X : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}} (α : X ⟶ P.fullsubcategory)
    (j : B.X.toSchPseudofunctor ⟶ sliceExtension X)
    (i : Z.X.toSchPseudofunctor ⟶ sliceExtension P.fullsubcategory)
    [∀ V, (j.app V).toFunctor.Full] [∀ V, (j.app V).toFunctor.Faithful]
    [∀ V, (i.app V).toFunctor.Full] [∀ V, (i.app V).toFunctor.Faithful]
    (e : j ≫ sliceExtensionMap α ≅ q.left ≫ i)
    {I : Type} [Fintype I] [Nonempty I] (ρ : I ↪ Equiv.Perm (Fin m)) :
    let G := map α
    let C := fun x => (G.obj x).fiber.obj.of.obj.curve
    ∀ w : ∀ x, Fin m → (x.base.left ⟶ (C x).total),
    (∀ x b, w x b ≫ (C x).toBase = 𝟙 _) →
    (∀ {x y} (r : x ⟶ y) b, w x b ≫ markedMapTotalCurveMap P (G.map r) =
      r.base.left ≫ w y b) →
    (∀ (V : Over S) (x y : X.obj ⟨op V⟩),
      let F := (α.app ⟨op V⟩).toFunctor
      ∀ l : F.obj x ⟶ F.obj y,
      (∀ b (z : V.left), (w ((ι X V).obj x) b ≫ l.hom.iso.hom.hom.curve.hom) z =
        w ((ι X V).obj y) b z) → ∃! h : x ⟶ y, F.map h = l) →
    let o : (schemeStack U).toSchPseudofunctor.CoGrothendieck := ⟨U,⟨⟨𝟙 U⟩⟩⟩
    let T := (map (p ≫ i)).obj o
    let A := T.fiber.1.fiber.obj.of.obj.curve
    ∀ s : Fin m → (U ⟶ A.total),
    (∀ b, s b ≫ A.toBase ≫ eqToHom T.fiber.2 = 𝟙 U) →
    (∀ b, IsClosedImmersion (s b)) →
    (∀ z : U, Function.Injective fun b => s b z) →
    let J := fun (V : Scheme.{0}) => (j.app ⟨op V⟩).toFunctor
    (∀ (x : B.X.toSchPseudofunctor.obj ⟨op S⟩), B.str x = 𝟙 S →
      let y := (J S).obj x
      ∀ l : G.obj y.1 ⟶ T.fiber.1, ∃ r, ∀ b,
        ((eqToHom y.2.symm ≫ w y.1 b) ≫ markedMapTotalCurveMap P l) (IsLocalRing.closedPoint ℂ) =
        s (ρ r b) ((eqToHom y.2.symm ≫ l.base.left ≫ eqToHom T.fiber.2) (IsLocalRing.closedPoint ℂ))) →
    (∀ r, ∃ x : B.X.toSchPseudofunctor.obj ⟨op U⟩,
      let y := (J U).obj x
      ∃ l : G.obj y.1 ⟶ T.fiber.1,
        eqToHom y.2.symm ≫ l.base.left ≫ eqToHom T.fiber.2 = 𝟙 U ∧
        ∀ z b, ((eqToHom y.2.symm ≫ w y.1 b) ≫ markedMapTotalCurveMap P l) z = s (ρ r b) z) →
    ∃ R : SpaceRep q.left p,
      Nonempty (Over.mk (yoneda.map (Sigma.desc fun _ : I => 𝟙 U)) ≅ Over.mk R.toBase) := by
  intro G C w hw hn lift o T A s hs hc hd J test const
  let H := fun x y (l : G.obj x ⟶ G.obj y) =>
    ∀ b (z : x.base.left), (w x b ≫ markedMapTotalCurveMap P l) z = (l.base.left ≫ w y b) z
  have hh : ∀ (V : Over S) (x y : X.obj ⟨op V⟩),
      let F := (α.app ⟨op V⟩).toFunctor
      ∀ l : F.obj x ⟶ F.obj y, H ((ι X V).obj x) ((ι X V).obj y)
        ((ι P.fullsubcategory V).map l) → ∃! h : x ⟶ y, F.map h = l := by
    intro V x y F l h
    apply lift V x y l
    intro b z
    specialize h b z
    rw [markedMapTotalCurveMap_ι] at h
    exact h.trans (congrArg (fun u : V.left ⟶ (C ((ι X V).obj y)).total => u z)
      (Category.id_comp _))
  obtain ⟨a,ha,hm,realize,hv⟩ := bigJFixed_ordered_cone α q.left p j i e H hh
  obtain ⟨D,hD⟩ := bigJFixed_order_chart_atlas hB hZ q p hp
  let K := TauCeti.Stack.twoFiberProduct.fst q.left p ≫ j
  let R := map K ⋙ sliceExtensionTotalComparison X
  refine bigJFixed_projection_chart q.left p P T.fiber.1 T.fiber.2 s hs hc hd ρ
    ((TauCeti.Stack.twoFiberProduct.fst q.left p).vcomp B.toBase) D
    (R ⋙ G) (fun x => ((map K).obj x).fiber.2) a
    (fun r => sliceExtensionTotalComparison_map_base_left_map K r) hm ha
    (fun x => w (R.obj x)) (fun x => hw _) (fun r => hn (R.map r)) hv ?_ ?_
  · intro x hx
    obtain ⟨r,hr⟩ := test x.fst hx (a ⟨S,x⟩)
    refine ⟨r,fun b => ?_⟩
    have hb := hr b
    exact hb.trans (congrArg (fun u : S ⟶ U => s (ρ r b) (u (IsLocalRing.closedPoint ℂ))) (ha ⟨S,x⟩))
  · intro r
    obtain ⟨x,l,hl,hr⟩ := const r
    obtain ⟨u,hu⟩ := realize (fun V => inferInstance) Z.X.isGroupoid x l hl
    refine ⟨⟨x,o.fiber,u⟩,rfl,?_⟩
    intro z b
    dsimp only
    rw [hu]
    exact hr z b
end HodgeAtoms
