module
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.triple
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.triangle.span
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.span_intro.api

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans MonObj
namespace HodgeAtoms

universe u
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

open Bicategory
/-- Stack-map form of the span law, with an explicit formula for the paths. -/
theorem stackSpanTransport_intro {P Z R D : StackInGroupoids.{u}} {E : Type*} [Category* E]
    (c : StackInGroupoids.Hom P Z) (a b : StackInGroupoids.Hom R P)
    (χ : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := R.toSchPseudofunctor)
      (G := Z.toSchPseudofunctor)) (a.vcomp c) (b.vcomp c))
    (V : StackInGroupoids.Hom D P → E)
    (path path' : ∀ l : StackInGroupoids.Hom D R, V (l.vcomp b) ⟶ V (l.vcomp a))
    (hp : ∀ l, path l = path' l) :
    (∀ (i j k : StackInGroupoids.Hom D R)
      (h₀ : i.vcomp a = k.vcomp a) (h₁ : i.vcomp b = j.vcomp a) (h₂ : j.vcomp b = k.vcomp b),
      let cell (l : StackInGroupoids.Hom D R) :=
        (associator (B := SchPseudofunctor.{u}) l a c) ≪≫
        whiskerLeftIso (B := SchPseudofunctor.{u}) l χ ≪≫
        (associator (B := SchPseudofunctor.{u}) l b c).symm
      cell i ≪≫ whiskerRightIso (B := SchPseudofunctor.{u}) (eqToIso h₁) c ≪≫ cell j ≪≫
          whiskerRightIso (B := SchPseudofunctor.{u}) (eqToIso h₂) c =
        whiskerRightIso (B := SchPseudofunctor.{u}) (eqToIso h₀) c ≪≫ cell k →
      path' j ≫ eqToHom (congrArg V h₁.symm) ≫ path' i ≫ eqToHom (congrArg V h₀) =
        eqToHom (congrArg V h₂) ≫ path' k) →
    SpanTransportCocycle (S := SchPseudofunctor.{u}) (P := P.toSchPseudofunctor)
      (Z := Z.toSchPseudofunctor) (R := R.toSchPseudofunctor) (D := D.toSchPseudofunctor)
      (E := E) c a b χ V path :=
  spanTransportCocycle_intro (S := SchPseudofunctor.{u}) (P := P.toSchPseudofunctor)
    (Z := Z.toSchPseudofunctor) (R := R.toSchPseudofunctor) (D := D.toSchPseudofunctor)
    (E := E) c a b χ V path path' hp
end HodgeAtoms
