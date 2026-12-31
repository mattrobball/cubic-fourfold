module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.lift_scalar_pull
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.lift_scalar_base
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck (ι forget map)
open HodgeAtoms.Cones
open scoped Pseudofunctor.StrongTrans Bicategory
namespace HodgeAtoms.Stack

/-- Pull back a square through a fully faithful functor, then project
it along a second functor. -/
theorem chartScalarPreimageSquare {E D G : Type*} [Category* E] [Category* D] [Category* G]
    (L : E ⥤ D) [L.Full] [L.Faithful] (P : E ⥤ G)
    {x y z w : E} (f : x ⟶ y) (g : z ⟶ w)
    (i : L.obj x ≅ L.obj z) (j : L.obj y ≅ L.obj w)
    (h : i.hom ≫ L.map g = L.map f ≫ j.hom) :
    P.map f ≫ P.map (L.preimage j.hom) = P.map (L.preimage i.hom) ≫ P.map g := by
  rw [← P.map_comp, ← P.map_comp]
  apply congrArg P.map
  apply L.map_injective
  rw [L.map_comp, L.map_comp, L.map_preimage, L.map_preimage, h]

set_option quotPrecheck false
local notation "F(" q ", " T ")" => ((q).app ⟨op T⟩).toFunctor
local notation "act(" A ", " x ", " s ")" =>
  (⟨(x).base, ((A).m (x).base s).obj (x).fiber⟩)

/-- The scaled total arrow has the same underlying scheme map. -/
theorem chartScalarArrowBase {S : Scheme.{0}} {V U : StackInGroupoids.{0}}
    {p : V.toSchPseudofunctor ⟶ U.toSchPseudofunctor}
    {d : U.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (A : PointedContractingA1Action U V p d)
    {x y : V.toSchPseudofunctor.CoGrothendieck} (k : x ⟶ y) (s : Γ(y.base, ⊤)) :
    (normalActionScaledArrow A k s).base = k.base :=
  congrArg (fun a => a.base) (normalActionScaledArrow_apply A k s)

/-- A family of isomorphisms in a fully faithful model whose projected
preimages commute with scalar restriction lifts to fibre maps. -/
theorem chartScalarVerticalLift {S : Scheme.{0}} {V U Z : StackInGroupoids.{0}}
    {p : V.toSchPseudofunctor ⟶ U.toSchPseudofunctor}
    {d : U.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (A : PointedContractingA1Action U V p d)
    {D : Type*} [Category* D] (L : Z.toSchPseudofunctor.CoGrothendieck ⥤ D)
    [L.Full] [L.Faithful]
    (u v : ∀ (x : V.toSchPseudofunctor.CoGrothendieck) (_ : Γ(x.base, ⊤)),
      Z.toSchPseudofunctor.obj ⟨op x.base⟩)
    (e : ∀ (x : V.toSchPseudofunctor.CoGrothendieck) (s : Γ(x.base, ⊤)),
      L.obj ⟨x.base, u x s⟩ ≅ L.obj ⟨x.base, v x s⟩)
    (hn : ∀ {x y : V.toSchPseudofunctor.CoGrothendieck} (k : x ⟶ y) (s : Γ(y.base, ⊤)),
      k.base ≫ (L.preimage (e y s).hom).base =
        (L.preimage (e x (k.base.appTop s)).hom).base ≫ k.base)
    (x : V.toSchPseudofunctor.CoGrothendieck) (s : Γ(x.base, ⊤)) :
    ∃ m : u x s ⟶ v x s, L.map ((ι Z.toSchPseudofunctor x.base).map m) = (e x s).hom := by
  let j (y : V.toSchPseudofunctor.CoGrothendieck) (t : Γ(y.base, ⊤)) : y.base ≅ y.base :=
    (forget Z.toSchPseudofunctor).mapIso (L.preimageIso (e y t))
  have h : (L.preimage (e x s).hom).base = 𝟙 x.base := chartLiftScalarBase A j hn x s
  obtain ⟨m, hm⟩ := exists_ι_map_of_base_eq_id (X := Z.toSchPseudofunctor)
    (L.preimage (e x s).hom) h
  exact ⟨m, (congrArg L.map hm).trans (L.map_preimage _)⟩

set_option backward.isDefEq.respectTransparency false in
/-- A natural family of scalar comparisons in a fully faithful total
model has a preimage in each fibre over its original test scheme. -/
theorem chartLiftScalarPreimage {S : Scheme.{0}} {V X U Z : StackInGroupoids.{0}}
    {π : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p : V.toSchPseudofunctor ⟶ U.toSchPseudofunctor}
    {b : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    {d : U.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (A : PointedContractingA1Action U V p d)
    (B : PointedContractingA1Action X Z π b)
    (φ : V.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    {D : Type*} [Category* D] (L : Z.toSchPseudofunctor.CoGrothendieck ⥤ D)
    [L.Full] [L.Faithful]
    (e : ∀ (x : V.toSchPseudofunctor.CoGrothendieck) (s : Γ(x.base, ⊤)),
      L.obj ((map φ).obj act(A, x, s)) ≅ L.obj act(B, (map φ).obj x, s))
    (hn : ∀ {x y : V.toSchPseudofunctor.CoGrothendieck}
      (k : x ⟶ y) (s : Γ(y.base, ⊤)),
      (e x (k.base.appTop s)).hom ≫ L.map (normalActionScaledArrow B ((map φ).map k) s) =
        L.map ((map φ).map (normalActionScaledArrow A k s)) ≫ (e y s).hom) :
    ∀ (T : Scheme.{0}) (s : Γ(T, ⊤)) (x : V.toSchPseudofunctor.obj ⟨op T⟩),
      ∃ m : F(φ, T).obj ((A.m T s).obj x) ⟶ (B.m T s).obj (F(φ, T).obj x),
        L.map ((ι Z.toSchPseudofunctor T).map m) = (e ⟨T, x⟩ s).hom := by
  intro T t w
  refine chartScalarVerticalLift (Z := Z) A L
    (fun x s => F(φ, x.base).obj ((A.m x.base s).obj x.fiber))
    (fun x s => (B.m x.base s).obj (F(φ, x.base).obj x.fiber)) e ?_ ⟨T, w⟩ t
  intro x y k s
  have h := chartScalarPreimageSquare L (forget Z.toSchPseudofunctor)
    ((map φ).map (normalActionScaledArrow A k s))
    (normalActionScaledArrow B ((map φ).map k) s)
    (e x (k.base.appTop s)) (e y s) (hn k s)
  exact (congrArg (fun a => a ≫ (L.preimage (e y s).hom).base)
    (chartScalarArrowBase A k s).symm).trans (h.trans
      (congrArg (fun a => (L.preimage (e x (k.base.appTop s)).hom).base ≫ a)
        (chartScalarArrowBase B ((map φ).map k) s)))

set_option backward.isDefEq.respectTransparency false in
/-- Scalar comparisons on a represented chart lift from a fully faithful
model of the target total category, with the prescribed components.
Naturality of total arrows supplies both verticality and restriction. -/
theorem chartLiftScalarComparisons {S C : Scheme.{0}} {X U Z : StackInGroupoids.{0}}
    {π : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p : (schemeStack C).toSchPseudofunctor ⟶ U.toSchPseudofunctor}
    {b : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    {d : U.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (A : PointedContractingA1Action U (schemeStack C) p d)
    (B : PointedContractingA1Action X Z π b)
    (φ : (schemeStack C).toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    {D : Type*} [Category* D] (L : Z.toSchPseudofunctor.CoGrothendieck ⥤ D)
    [L.Full] [L.Faithful]
    (e : ∀ (x : (schemeStack C).toSchPseudofunctor.CoGrothendieck) (s : Γ(x.base, ⊤)),
      L.obj ((map φ).obj act(A, x, s)) ≅ L.obj act(B, (map φ).obj x, s))
    (hn : ∀ {x y : (schemeStack C).toSchPseudofunctor.CoGrothendieck}
      (k : x ⟶ y) (s : Γ(y.base, ⊤)),
      (e x (k.base.appTop s)).hom ≫ L.map (normalActionScaledArrow B ((map φ).map k) s) =
        L.map ((map φ).map (normalActionScaledArrow A k s)) ≫ (e y s).hom) :
    ∃ α : ∀ (T : Scheme.{0}) (s : Γ(T, ⊤)), A.m T s ⋙ F(φ, T) ≅ F(φ, T) ⋙ B.m T s,
      (∀ (x : (schemeStack C).toSchPseudofunctor.CoGrothendieck) (s : Γ(x.base, ⊤)),
        L.map ((ι Z.toSchPseudofunctor x.base).map ((α x.base s).hom.app x.fiber)) =
          (e x s).hom) ∧
      ∀ {T T' : Scheme.{0}} (f : T' ⟶ T) (s : Γ(T, ⊤))
        (x : (schemeStack C).toSchPseudofunctor.obj ⟨op T⟩),
        let u := ((schemeStack C).toSchPseudofunctor.map f.op.toLoc).toFunctor
        let r := (Z.toSchPseudofunctor.map f.op.toLoc).toFunctor
        let a := (φ.naturality f.op.toLoc).hom.toNatTrans
        (α T' (f.appTop s)).hom.app (u.obj x) ≫
            (B.m T' (f.appTop s)).map (a.app x) ≫
            scalarActionPullbackAt π b B.action f s (B.restrictSection f s)
              ((φ.app ⟨op T⟩).toFunctor.obj x) =
          (φ.app ⟨op T'⟩).toFunctor.map
            (scalarActionPullbackAt p d A.action f s (A.restrictSection f s) x) ≫
            a.app ((A.m T s).obj x) ≫ r.map ((α T s).hom.app x) := by
  let Y := (schemeStack C).toSchPseudofunctor
  choose m hm using chartLiftScalarPreimage A B φ L e hn
  have nat (T : Scheme.{0}) (s : Γ(T, ⊤)) {x y : Y.obj ⟨op T⟩} (f : x ⟶ y) :
      (A.m T s ⋙ F(φ, T)).map f ≫ m T s y = m T s x ≫ (F(φ, T) ⋙ B.m T s).map f := by
    have h : x = y := ULift.ext (Discrete.ext (Discrete.eq_of_hom (X := x.down) (Y := y.down) f))
    subst y
    have h' : f = 𝟙 x := Discrete.hom_eq (X := x.down) (Y := x.down)
    erw [h', CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  let α (T : Scheme.{0}) (s : Γ(T, ⊤)) : A.m T s ⋙ F(φ, T) ≅ F(φ, T) ⋙ B.m T s :=
    NatIso.ofComponents (fun x => @asIso _ _ _ _ (m T s x) ((Z.isGroupoid T).all_isIso _)) (nat T s)
  refine ⟨α, fun x s => hm x.base s x.fiber, chartLiftScalarPull A B φ α ?_⟩
  intro x y k s
  apply L.map_injective
  rw [L.map_comp, L.map_comp]
  change L.map ((ι Z.toSchPseudofunctor x.base).map (m x.base (k.base.appTop s) x.fiber)) ≫ _ =
    _ ≫ L.map ((ι Z.toSchPseudofunctor y.base).map (m y.base s y.fiber))
  rw [hm, hm]
  exact hn k s

end HodgeAtoms.Stack
