module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.family_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordered_curves
public section
open CategoryTheory Limits AlgebraicGeometry Opposite
open TauCeti TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
local notation "S" => Spec (CommRingCat.of ℂ)
open Pseudofunctor.CoGrothendieck (ι cartesianLift)
/-- Splitting of a projected family on the chart from the two geometric
order tests and unique lifting of order-preserving comparisons. -/
theorem bigJFixed_projection_chart {B Z : StackInGroupoids.{0}}
    (q : StackInGroupoids.Hom B Z) {U Y : Scheme.{0}}
    (p : StackInGroupoids.Hom (schemeStack U) Z)
    {f : Y ⟶ S} {k m : ℕ}
    (P : (markedMapSlicePseudofunctor f k).ObjectProperty) [P.IsClosedUnderMapObj]
    (T : P.fullsubcategory.CoGrothendieck) (hT : T.base.left = U)
    (s : Fin m → (U ⟶ T.fiber.obj.of.obj.curve.total))
    (hs : ∀ i, s i ≫ T.fiber.obj.of.obj.curve.toBase ≫ eqToHom hT = 𝟙 U)
    (hc : ∀ i, IsClosedImmersion (s i))
    (hd : ∀ x : U, Function.Injective fun i => s i x)
    {I : Type} [Fintype I] [Nonempty I] (ρ : I ↪ Equiv.Perm (Fin m)) :
    let W := StackInGroupoids.twoFiberProduct q p
    ∀ (str : StackInGroupoids.Hom W (schemeStack S)),
    let D : StackOver S := ⟨W,str⟩
    ∀ (A : SmoothAtlas W.toSchPseudofunctor) [LocallyOfFiniteType (D.atlasStr A)],
    let H := W.toSchPseudofunctor
    ∀ (L : H.CoGrothendieck ⥤ P.fullsubcategory.CoGrothendieck)
      (e : ∀ x, (L.obj x).base.left = x.base)
      (a : ∀ x, L.obj x ⟶ T),
    (∀ {x y : H.CoGrothendieck} (r : x ⟶ y), (L.map r).base.left =
      eqToHom (e x) ≫ r.base ≫ eqToHom (e y).symm) →
    (∀ {x y} (r : x ⟶ y), L.map r ≫ a y = a x) →
    (∀ x, eqToHom (e x).symm ≫ (a x).base.left ≫ eqToHom hT = x.fiber.snd.down.as) →
    let C := fun x => (L.obj x).fiber.obj.of.obj.curve
    ∀ w : ∀ x, Fin m → ((L.obj x).base.left ⟶ (C x).total),
    (∀ x i, w x i ≫ (C x).toBase = 𝟙 _) →
    (∀ {x y} (r : x ⟶ y) i, w x i ≫ markedMapTotalCurveMap P (L.map r) =
      (L.map r).base.left ≫ w y i) →
    (∀ (V : Scheme.{0}) (x y : H.obj ⟨op V⟩) (_ : x.snd ⟶ y.snd),
      let u : H.CoGrothendieck := ⟨V,x⟩
      let v : H.CoGrothendieck := ⟨V,y⟩
      ∃ l : L.obj u ⟶ L.obj v, l ≫ a v = a u ∧
        eqToHom (e u).symm ≫ l.base.left ≫ eqToHom (e v) = 𝟙 V ∧
        ((∀ i (z : (L.obj u).base.left), (w u i ≫ markedMapTotalCurveMap P l) z =
          (l.base.left ≫ w v i) z) → Nonempty (x ⟶ y) ∧ Subsingleton (x ⟶ y))) →
    let t := fun x i => (eqToHom (e x).symm ≫ w x i) ≫ markedMapTotalCurveMap P (a x)
    (∀ x : H.obj ⟨op S⟩, D.str x = 𝟙 S → ∃ j, ∀ i,
      t ⟨S,x⟩ i (IsLocalRing.closedPoint ℂ) =
        s (ρ j i) ((show S ⟶ U from x.snd.down.as) (IsLocalRing.closedPoint ℂ))) →
    (∀ j, ∃ x : H.obj ⟨op U⟩, x.snd.down.as = 𝟙 U ∧ ∀ z i, t ⟨U,x⟩ i z = s (ρ j i) z) →
    ∃ R : SpaceRep q p,
      Nonempty (Over.mk (yoneda.map (Sigma.desc fun _ : I => 𝟙 U)) ≅ Over.mk R.toBase) := by
  intro W str D A _ H L e a he ha hb C w hw hn hv t test const
  obtain ⟨pb,sec,nat,cmp⟩ := bigJFixed_ordered_curves P L e he T hT a ha w hw hn
  refine bigJFixed_family_chart q p _ s hs hc hd ρ str A
    (fun b x => (C ⟨b.unop,x⟩).total)
    (fun b x => (C ⟨b.unop,x⟩).toBase ≫ eqToHom (e ⟨b.unop,x⟩))
    (fun b x => markedMapTotalCurveMap P (a ⟨b.unop,x⟩))
    (fun b x i => eqToHom (e ⟨b.unop,x⟩).symm ≫ w ⟨b.unop,x⟩ i)
    ?_ (fun b x => sec ⟨b.unop,x⟩) test const ?_ ?_ ?_
  · intro b x
    have h := pb ⟨b.unop,x⟩
    rw [hb] at h
    exact h
  · rintro b x y ⟨r⟩ z i
    have h : t ⟨b.unop,x⟩ i = 𝟙 b.unop ≫ t ⟨b.unop,y⟩ i :=
      nat ((ι H b.unop).map r) i
    rw [Category.id_comp] at h
    exact congrArg (fun g : b.unop ⟶ T.fiber.obj.of.obj.curve.total => g z) h
  · intro b x y eq
    have r : x.snd ⟶ y.snd := eqToHom
      ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) b).injective eq)
    obtain ⟨l,hl,hb',hu⟩ := hv b.unop x y r
    obtain ⟨h₁,h₂,h₃⟩ := cmp b.unop x y l hl hb'
    exact ⟨_,h₁,h₂,fun h => hu (h₃ h)⟩
  · intro b b' v x z i
    have h := nat (cartesianLift (F := H) x v.unop) i
    exact congrArg (fun g : b'.unop ⟶ T.fiber.obj.of.obj.curve.total => g z) h
end HodgeAtoms
