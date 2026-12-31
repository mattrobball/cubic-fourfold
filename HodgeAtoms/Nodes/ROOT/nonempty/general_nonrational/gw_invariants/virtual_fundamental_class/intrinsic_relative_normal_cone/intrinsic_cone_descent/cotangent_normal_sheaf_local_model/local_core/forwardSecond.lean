module

public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows
import HodgeAtoms.Nodes.Concepts.stable_map_quotient_marked_line_public.strongTransIsoOfCoGrothendieckMapIsoPublic

public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck (map ι forget)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.CotangentLocal

theorem chartForwardBaseTriangle {C D S : Type*} [Category* C] [Category* D] [Category* S]
    {b : C ⥤ D} {B : D ⥤ S} {p : C ⥤ S} (θ : b ⋙ B ≅ p)
    {x w : C} {g q : D} (f : x ⟶ w) (i : b.obj w ≅ q) (m : g ⟶ q)
    (v : g ⟶ b.obj x) (z : B.obj g ≅ p.obj x)
    (hm : m = v ≫ b.map f ≫ i.hom)
    (hv : B.map v ≫ θ.hom.app x = z.hom) :
    z.inv ≫ B.map m ≫ B.map i.inv ≫ θ.hom.app w = p.map f := by
  have hn : B.map (b.map f) ≫ θ.hom.app w = θ.hom.app x ≫ p.map f :=
    θ.hom.naturality f
  rw [hm, Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc,
    ← B.map_comp_assoc i.hom i.inv, i.hom_inv_id, B.map_id, Category.id_comp, hn,
    ← Category.assoc (B.map v), hv, z.inv_hom_id_assoc]

set_option backward.isDefEq.respectTransparency false in
theorem chartForwardSecondProjection {N X Z : StackInGroupoids.{0}} {U : Scheme.{0}}
    (p : StackInGroupoids.Hom N X) (u : StackInGroupoids.Hom (schemeStack U) X)
    (q : StackInGroupoids.Hom Z (schemeStack U))
    (φ : StackInGroupoids.Hom Z (twoFibreProductStack p u))
    {D : Type*} [Category* D] (b : X.toSchPseudofunctor.CoGrothendieck ⥤ D)
    (B : D ⥤ Scheme.{0}) (θ : b ⋙ B ≅ forget X.toSchPseudofunctor) :
    let t : (schemeStack U).toSchPseudofunctor.CoGrothendieck := ⟨U, ⟨⟨𝟙 U⟩⟩⟩
    let L := map (TauCeti.Stack.twoFiberProduct.fst.{1,0} p u)
    let R := map (TauCeti.Stack.twoFiberProduct.snd.{1,0} p u)
    let w := (map u).obj t
    ∀ {Q : D} (i : b.obj w ≅ Q)
      (G : Z.toSchPseudofunctor.CoGrothendieck → D)
      (m : ∀ x, G x ⟶ Q) (z : ∀ x, B.obj (G x) ≅ x.base),
    (∀ x, (z x).inv ≫ B.map (m x) ≫ B.map i.inv ≫ θ.hom.app w =
      ((map q).obj x).fiber.down.as) →
    (∀ x, let y := (map φ).obj x
          ∃ v : G x ⟶ b.obj ((map p).obj (L.obj y)),
            (∀ f : R.obj y ⟶ t, m x = v ≫ b.map
              ((ι X.toSchPseudofunctor y.base).map y.fiber.iso.hom ≫ (map u).map f) ≫ i.hom) ∧
            B.map v ≫ θ.hom.app ((map p).obj (L.obj y)) = (z x).hom) →
    Nonempty (φ ≫ TauCeti.Stack.twoFiberProduct.snd.{1,0} p u ≅ q) := by
  intro t L R w Q i G m z hG hv
  let a := φ ≫ TauCeti.Stack.twoFiberProduct.snd.{1,0} p u
  have fib (x : Z.toSchPseudofunctor.CoGrothendieck) :
      ((map a).obj x).fiber = ((map q).obj x).fiber := by
    let y := (map φ).obj x
    let g : x.base ⟶ U := (R.obj y).fiber.down.as
    obtain ⟨f, hf⟩ := exists_schemeStack_arrow g (𝟙 U) g (Category.comp_id g)
    obtain ⟨v, hm, hz⟩ := hv x
    let l : (map p).obj (L.obj y) ⟶ w :=
      (ι X.toSchPseudofunctor y.base).map y.fiber.iso.hom ≫ (map u).map f
    have e := chartForwardBaseTriangle θ l i (m x) v (z x) (hm f) hz
    rw [hG x] at e
    change ((map q).obj x).fiber.down.as = 𝟙 x.base ≫ f.base at e
    rw [Category.id_comp, hf] at e
    exact congrArg (fun k : x.base ⟶ U => ULift.up (Discrete.mk k)) e.symm
  let e : map a ≅ map q := NatIso.ofComponents (fun x =>
    (ι (schemeStack U).toSchPseudofunctor x.base).mapIso (eqToIso (fib x))) (by
      intro x y f
      apply schemeStack_arrow_ext
      exact (Category.comp_id f.base).trans (Category.id_comp _).symm)
  exact ⟨strongTransIsoOfCoGrothendieckMapIsoPublic (d₁ := a) (d₂ := q) e (fun _ => rfl)⟩

end HodgeAtoms.Stack.CotangentLocal
