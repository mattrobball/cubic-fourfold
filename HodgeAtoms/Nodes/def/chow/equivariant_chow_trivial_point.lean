module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.AffineEquivariantDMStack
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.discreteCat
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total
import HodgeAtoms.Nodes.«def».chow.scheme_action_equivariant_chow_stack
import StacksFrontier.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
import TauCeti.CategoryTheory.Discrete.Basic

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}

local notation "S" => Spec (CommRingCat.of k)
local notation "Point" => Over.mk (𝟙 S)
local notation "Tgrp" => SplitTorus.groupScheme k (ULift (Fin r))

local instance trivialPointAction : ModObj (Grp.X Tgrp) Point :=
  ModObj.trivialAction (Grp.X Tgrp) Point

universe a b c d

/-- A category-valued pseudofunctor with uniquely determined objects and arrows in each
fibre admits a strong transformation from any pseudofunctor, unique up to isomorphism. -/
private theorem terminalActionHom {C : Type a} [Category.{b} C]
    (F H : Pseudofunctor (LocallyDiscrete C) Cat.{c, d})
    (e : ∀ a, H.obj a)
    (hobj : ∀ a (x y : H.obj a), x = y)
    (hhom : ∀ a (x y : H.obj a), Subsingleton (x ⟶ y)) :
    ∃ f : F ⟶ H, ∀ g : F ⟶ H, Nonempty (f ≅ g) := by
  let app : ∀ a, F.obj a ⥤ H.obj a := fun a => (CategoryTheory.Functor.const _).obj (e a)
  have nat : ∀ {a b} (f : a ⟶ b),
      (F.map f).toFunctor ⋙ app b ≅ app a ⋙ (H.map f).toFunctor := by
    intro a b f
    apply eqToIso
    exact CategoryTheory.Functor.ext (fun x => hobj b _ _) (fun x y f => (hhom b _ _).elim _ _)
  let f : F ⟶ H :=
    Stacks.CategoryTheory.Pseudofunctor.catStrongTransOfIsLocallyDiscrete F H app nat
      (by intros; apply (hhom _ _ _).elim)
      (by intros; apply (hhom _ _ _).elim)
  refine ⟨f, ?_⟩
  intro g
  refine ⟨Pseudofunctor.StrongTrans.isoMk (fun a => ?_) ?_⟩
  · apply Cat.Hom.isoMk
    apply eqToIso
    exact CategoryTheory.Functor.ext (fun x => hobj a _ _) (fun x y f => (hhom a _ _).elim _ _)
  · intro a b φ
    apply Cat.Hom₂.ext
    ext x
    exact (hhom b _ _).elim _ _

/-- The spectrum of the base field with trivial action, with an equivariant structure map
from each equivariant test stack. -/
@[blueprint "equivariant_chow_trivial_point"]
theorem equivariantChowPoint_exists (r : ℕ) :
    ∃ P : AffineEquivariantDMStack k r,
      P.stack.val = CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj Point) ∧
      P.action.action = (schemeActionPoints (SplitTorus.groupScheme k (ULift (Fin r))) Point ⋙ discreteCat.{u, u + 1}).toPseudofunctor' ∧
      ∀ Z : AffineEquivariantDMStack k r, ∃ f : Z.action.action ⟶ P.action.action,
        ∀ g : Z.action.action ⟶ P.action.action, Nonempty (f ≅ g) := by
  let G := SplitTorus.groupScheme k (ULift (Fin r))
  letI : ModObj G.X Point := ModObj.trivialAction G.X Point
  have ha : IsAffineHom G.X.hom := by infer_instance
  have hf : Flat G.X.hom := by infer_instance
  have hp : LocallyOfFinitePresentation G.X.hom := by infer_instance
  obtain ⟨X, A, hX, hA, _⟩ := stackActionQuotient_ofScheme G Point
  letI : IsSeparated (Point).hom := by
    change IsSeparated (𝟙 S)
    infer_instance
  letI : LocallyOfFiniteType (Point).hom := by
    change LocallyOfFiniteType (𝟙 S)
    infer_instance
  letI : QuasiCompact (Point).hom := by
    change QuasiCompact (𝟙 S)
    infer_instance
  have hDM : IsSeparatedDMFiniteType (StackOver.ofSlice X.val X.property.1 X.property.2) := by
    exact representedSliceDMFiniteType Point X hX
  let P : AffineEquivariantDMStack k r := ⟨X, A, hDM⟩
  refine ⟨P, hX, hA, ?_⟩
  intro Z
  rw [hA]
  let H := (schemeActionPoints G Point ⋙ discreteCat.{u, u + 1}).toPseudofunctor'
  have hobj : ∀ a (x y : H.obj a), x = y := by
    intro a x y
    apply ULift.ext
    apply Discrete.ext
    exact Over.mkIdTerminal.hom_ext _ _
  have hhom : ∀ a (x y : H.obj a), Subsingleton (x ⟶ y) := by
    intro a x y
    change Subsingleton ((x : ULift.{u + 1} (Discrete (a.as.base.unop ⟶ Point))) ⟶ y)
    exact @IsDiscrete.subsingleton (ULift.{u + 1} (Discrete (a.as.base.unop ⟶ Point))) _
      (CategoryTheory.isDiscrete_ulift _) x y
  exact terminalActionHom Z.action.action H
    (fun a => ⟨⟨Over.mkIdTerminal.from a.as.base.unop⟩⟩) hobj hhom

/-- Choose the trivially acted-on equivariant base point. -/
def equivariantChowPoint (r : ℕ) : AffineEquivariantDMStack k r :=
  Classical.choose (equivariantChowPoint_exists (k := k) r)

/-- A chosen equivariant structure map from `X` to the trivially acted-on base point,
  unique up to isomorphism. -/
def equivariantChowToPoint (X : AffineEquivariantDMStack k r) :
    X.action.action ⟶ (equivariantChowPoint (k := k) r).action.action :=
  Classical.choose ((Classical.choose_spec (equivariantChowPoint_exists (k := k) r)).2.2 X)

end HodgeAtoms.Stack
