module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.kernel
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.kernel.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.triangle.path.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.functor_span
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
open Bicategory
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

universe u

/-- Convert explicit inverse transport equations on a span of stacks into the
span cocycle without fixing the overlap stack to a particular model. -/
theorem moduleSpanTransport_intro {P Z R D : StackInGroupoids.{u}}
    (c : StackInGroupoids.Hom P Z) (a b : StackInGroupoids.Hom R P)
    (χ : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := R.toSchPseudofunctor)
      (G := Z.toSchPseudofunctor)) (a.vcomp c) (b.vcomp c))
    (hP : IsDeligneMumford P) (hR : IsDeligneMumford R) (hD : IsDeligneMumford D)
    (M : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing P.toSchPseudofunctor)))
    (e : (dmModulePullback a hP hR).obj M ≅ (dmModulePullback b hP hR).obj M)
    (path : ∀ l : StackInGroupoids.Hom D R, (dmModulePullback (l.vcomp b) hP hD).obj M ⟶
      (dmModulePullback (l.vcomp a) hP hD).obj M)
    (hp : ∀ l : StackInGroupoids.Hom D R, path l =
      (dmModulePullbackComp l b hD hR hP).inv.app M ≫ (dmModulePullback l hR hD).map e.inv ≫
      (dmModulePullbackComp l a hD hR hP).hom.app M)
    (law : ∀
      (i j k : StackInGroupoids.Hom D R)
      (h₀ : i.vcomp a =
        k.vcomp a)
      (h₁ : i.vcomp b =
        j.vcomp a)
      (h₂ : j.vcomp b =
        k.vcomp b),
      let cell (l : StackInGroupoids.Hom D R) :=
        (associator (B := SchPseudofunctor.{u}) l a c) ≪≫
        whiskerLeftIso (B := SchPseudofunctor.{u}) l χ ≪≫
        (associator (B := SchPseudofunctor.{u}) l b c).symm
      cell i ≪≫ whiskerRightIso (B := SchPseudofunctor.{u}) (eqToIso h₁) c ≪≫ cell j ≪≫
          whiskerRightIso (B := SchPseudofunctor.{u}) (eqToIso h₂) c =
        whiskerRightIso (B := SchPseudofunctor.{u}) (eqToIso h₀) c ≪≫ cell k →
      ((dmModulePullbackComp j b hD
            hR hP).inv.app M ≫
          (dmModulePullback j hR hD).map e.inv ≫
          (dmModulePullbackComp j a hD
            hR hP).hom.app M) ≫ eqToHom (congrArg (fun f : StackInGroupoids.Hom D P => (dmModulePullback f hP hD).obj M) h₁.symm) ≫
      ((dmModulePullbackComp i b hD
            hR hP).inv.app M ≫
          (dmModulePullback i hR hD).map e.inv ≫
          (dmModulePullbackComp i a hD
            hR hP).hom.app M) ≫ eqToHom (congrArg (fun f : StackInGroupoids.Hom D P => (dmModulePullback f hP hD).obj M) h₀) =
      eqToHom (congrArg (fun f : StackInGroupoids.Hom D P => (dmModulePullback f hP hD).obj M) h₂) ≫
      ((dmModulePullbackComp k b hD
            hR hP).inv.app M ≫
          (dmModulePullback k hR hD).map e.inv ≫
          (dmModulePullbackComp k a hD
            hR hP).hom.app M)) :
    SpanTransportCocycle (S := SchPseudofunctor.{u}) (P := P.toSchPseudofunctor)
      (Z := Z.toSchPseudofunctor) (R := R.toSchPseudofunctor) (D := D.toSchPseudofunctor)
      (E := SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing D.toSchPseudofunctor))) c a b χ
      (fun f : StackInGroupoids.Hom D P => (dmModulePullback f hP hD).obj M) path :=
  by
  with_reducible
    exact functorSpanTransport_intro (P := P) (Z := Z) (R := R) (D := D) c a b χ
      (@dmModulePullback D P) (@dmModulePullback D R) (@dmModulePullback R P)
      (@dmModulePullbackComp D R P) hP hR hD M e path hp law
end HodgeAtoms
