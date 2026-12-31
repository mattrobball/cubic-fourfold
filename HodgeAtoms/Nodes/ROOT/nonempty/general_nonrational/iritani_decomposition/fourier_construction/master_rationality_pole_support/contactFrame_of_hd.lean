module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_family_over_test

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contactFrame_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contactFrame_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contactFrame_chart.api
import HodgeAtoms.Nodes.Concepts.stable_map_labelled_evaluation_mark.api
public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory Opposite TopologicalSpace
open HodgeAtoms.Stack TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Scheme.Modules
open scoped Bicategory Pseudofunctor.StrongTrans MonObj MonoidalCategory

namespace HodgeAtoms

universe u

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "T₀" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

/-- Transport a target-chart frame transition, given for a restricted
linearization, to the same transition for any other linearization iso equal
to it, on overlaps arising from aligned torsor sections. -/
theorem contactFrame_of_hd {Q : StackInGroupoids.{0}}
    (X : Over S) [act : ModObj (T).X X] (L : InvertibleSheaf X.left)
    (lin' : @CoherentLinearizationGeneral S (T).X inferInstance X.left X.hom act L.obj)
    (R₀ : Q.toSchPseudofunctor.CoGrothendieck ⥤
      (quotientSlice (T).X (Over.mk (𝟙 S))).CoGrothendieck)
    (χ₀ : R₀ ⋙ totalProj _ ≅ Pseudofunctor.CoGrothendieck.forget Q.toSchPseudofunctor)
    (N : StackFiniteLocallyFreeModule Q)
    (y : Q.toSchPseudofunctor.CoGrothendieck)
    (r : (R₀.obj y).base ⟶ ((torsorTotalSpace T).obj (R₀.obj y)).X)
    {C : Scheme.{0}} (s : y.base ⟶ C) (f : C ⟶ X.left)
    (d : (pullback s).obj ((pullback f).obj L.obj) ≅ (N.pullback y).obj) :
    letI : ModObj (T).X (Over.mk X.hom) := act
    ∀ (_hd : ∀ (w : Q.toSchPseudofunctor.CoGrothendieck) (a b : w ⟶ y),
      ∀ (V : Scheme.{0}) (t : w.base ⟶ V) (p q : V ⟶ C)
        (ha : t ≫ p = a.base ≫ s) (hb : t ≫ q = b.base ≫ s),
        (∃ (l m : (R₀.obj w).base ⟶ ((torsorTotalSpace T).obj (R₀.obj w)).X)
           (g : (R₀.obj w).base ⟶ (T).X),
          l ≫ (R₀.obj w).fiber.π = 𝟙 _ ∧ m ≫ (R₀.obj w).fiber.π = 𝟙 _ ∧
          l ≫ ((torsorTotalSpace T).map (R₀.map a)).hom = (R₀.map a).base ≫ r ∧
          m ≫ ((torsorTotalSpace T).map (R₀.map b)).hom = (R₀.map b).base ≫ r ∧
          g • m = l ∧
          ∃ (π : V ⟶ w.base) (u : V ⟶ ((T).X ⊗ X).left), t ≫ π = 𝟙 _ ∧
            u ≫ (CartesianMonoidalCategory.fst (T).X X).left =
              π ≫ χ₀.inv.app w ≫ g.left ∧
            u ≫ (ModObj.smul (M := (T).X) (X := X)).left = p ≫ f ∧
            u ≫ (CartesianMonoidalCategory.snd (T).X X).left = q ≫ f) →
        ∃ (u : V ⟶ ((T).X ⊗ X).left)
          (hp : u ≫ (ModObj.smul (M := (T).X) (X := X)).left = p ≫ f)
          (hq : u ≫ (CartesianMonoidalCategory.snd (T).X X).left = q ≫ f),
          (pullback a.base).map d.hom ≫ (contactTransIso N a).hom =
            (contactAlongMark s t ha hb
              (contactAlongMark f u hp hq lin'.pullbackIso)).hom ≫
              (pullback b.base).map d.hom ≫ (contactTransIso N b).hom)
    (j : (pullback (ModObj.smul (M := (T).X) (X := X)).left).obj L.obj ≅
      (pullback (CartesianMonoidalCategory.snd (T).X X).left).obj L.obj)
    (_hiso : lin'.pullbackIso = j),
    ∀ (w : Q.toSchPseudofunctor.CoGrothendieck) (a b : w ⟶ y),
      ∀ (V : Scheme.{0}) (t : w.base ⟶ V) (p q : V ⟶ C)
        (ha : t ≫ p = a.base ≫ s) (hb : t ≫ q = b.base ≫ s),
        (∃ (l m : (R₀.obj w).base ⟶ ((torsorTotalSpace T).obj (R₀.obj w)).X)
           (g : (R₀.obj w).base ⟶ (T).X),
          l ≫ (R₀.obj w).fiber.π = 𝟙 _ ∧ m ≫ (R₀.obj w).fiber.π = 𝟙 _ ∧
          l ≫ ((torsorTotalSpace T).map (R₀.map a)).hom = (R₀.map a).base ≫ r ∧
          m ≫ ((torsorTotalSpace T).map (R₀.map b)).hom = (R₀.map b).base ≫ r ∧
          g • m = l ∧
          ∃ (π : V ⟶ w.base) (u : V ⟶ ((T).X ⊗ X).left), t ≫ π = 𝟙 _ ∧
            u ≫ (CartesianMonoidalCategory.fst (T).X X).left =
              π ≫ χ₀.inv.app w ≫ g.left ∧
            u ≫ (ModObj.smul (M := (T).X) (X := X)).left = p ≫ f ∧
            u ≫ (CartesianMonoidalCategory.snd (T).X X).left = q ≫ f) →
        ∃ (u : V ⟶ ((T).X ⊗ X).left)
          (hp : u ≫ (ModObj.smul (M := (T).X) (X := X)).left = p ≫ f)
          (hq : u ≫ (CartesianMonoidalCategory.snd (T).X X).left = q ≫ f),
          (pullback a.base).map d.hom ≫ (contactTransIso N a).hom =
            (contactAlongMark s t ha hb (contactAlongMark f u hp hq j)).hom ≫
              (pullback b.base).map d.hom ≫ (contactTransIso N b).hom := by
  intro hd j hiso w a b V t p q ha hb hc
  obtain ⟨u, hp, hq, heq⟩ := hd w a b V t p q ha hb hc
  refine ⟨u, hp, hq, ?_⟩
  rw [hiso] at heq
  exact heq

end HodgeAtoms
