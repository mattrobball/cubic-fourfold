module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.stack_span
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_fibre_product_is_dm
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
theorem functorSpanTransport_intro {P Z R D : StackInGroupoids.{u}}
    (c : StackInGroupoids.Hom P Z) (a b : StackInGroupoids.Hom R P)
    (χ : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := R.toSchPseudofunctor)
      (G := Z.toSchPseudofunctor)) (a.vcomp c) (b.vcomp c))
    {A B E : Type*} [Category* A] [Category* B] [Category* E]
    (F : StackInGroupoids.Hom D P → IsDeligneMumford P → IsDeligneMumford D → A ⥤ E)
    (G : StackInGroupoids.Hom D R → IsDeligneMumford R → IsDeligneMumford D → B ⥤ E)
    (H : StackInGroupoids.Hom R P → IsDeligneMumford P → IsDeligneMumford R → A ⥤ B)
    (J : ∀ (l : StackInGroupoids.Hom D R) (r : StackInGroupoids.Hom R P)
      (hd : IsDeligneMumford D) (hr : IsDeligneMumford R) (hp : IsDeligneMumford P),
      H r hp hr ⋙ G l hr hd ≅ F (l.vcomp r) hp hd)
    (hP : IsDeligneMumford P) (hR : IsDeligneMumford R) (hD : IsDeligneMumford D)
    (M : A) (e : (H a hP hR).obj M ≅ (H b hP hR).obj M)
    (path : ∀ l : StackInGroupoids.Hom D R, (F (l.vcomp b) hP hD).obj M ⟶
      (F (l.vcomp a) hP hD).obj M)
    (hp : ∀ l : StackInGroupoids.Hom D R, path l =
      (J l b hD hR hP).inv.app M ≫ (G l hR hD).map e.inv ≫
      (J l a hD hR hP).hom.app M)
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
      ((J j b hD hR hP).inv.app M ≫
          (G j hR hD).map e.inv ≫
          (J j a hD hR hP).hom.app M) ≫ eqToHom (congrArg (fun f : StackInGroupoids.Hom D P => (F f hP hD).obj M) h₁.symm) ≫
      ((J i b hD hR hP).inv.app M ≫
          (G i hR hD).map e.inv ≫
          (J i a hD hR hP).hom.app M) ≫ eqToHom (congrArg (fun f : StackInGroupoids.Hom D P => (F f hP hD).obj M) h₀) =
      eqToHom (congrArg (fun f : StackInGroupoids.Hom D P => (F f hP hD).obj M) h₂) ≫
      ((J k b hD hR hP).inv.app M ≫
          (G k hR hD).map e.inv ≫
          (J k a hD hR hP).hom.app M)) :
    SpanTransportCocycle (S := SchPseudofunctor.{u}) (P := P.toSchPseudofunctor)
      (Z := Z.toSchPseudofunctor) (R := R.toSchPseudofunctor) (D := D.toSchPseudofunctor)
      (E := E) c a b χ
      (fun f : StackInGroupoids.Hom D P => (F f hP hD).obj M) path :=
  stackSpanTransport_intro (P := P) (Z := Z) (R := R) (D := D)
    (E := E) c a b χ
    (fun f : StackInGroupoids.Hom D P => (F f hP hD).obj M) path
    (fun l : StackInGroupoids.Hom D R => (J l b hD hR hP).inv.app M ≫
          (G l hR hD).map e.inv ≫
          (J l a hD hR hP).hom.app M)
    hp law
end HodgeAtoms
