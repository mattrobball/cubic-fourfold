module

public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_tensor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.integral_test_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.quotient_preimage_irreducible
public import HodgeAtoms.Nodes.«def».chow.torus_character_line
public import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_spec_iso

public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.orbit_overlap
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.orbit_weight
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_frame_alternative_of_markings

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
local notation "pt" K:max => Spec (CommRingCat.of K)

local notation "M" => Pseudofunctor.CoGrothendieck.map

theorem contact_frame_alternative
    (Y Q : StackOver S) (k : StackInGroupoids.Hom Y.X Q.X)
    (q : StackInGroupoids.Hom Q.X (quotientStackOver (T).X (Over.mk (𝟙 S))).X)
    (t : StackInGroupoids.Hom (schemeStack S) (quotientStackOver (T).X (Over.mk (𝟙 S))).X)
    (sq : IsTwoCartesian k Y.toBase q t)
    (ht : ∀ (U : Scheme.{0}) (x : U ⟶ S),
      ∃ e : (sliceExtensionTotalComparison (quotientSlice (T).X (Over.mk (𝟙 S)))).obj
          ⟨U, (t.app ⟨op U⟩).toFunctor.obj ⟨⟨x⟩⟩⟩ ≅ (trivialTorsorFunctor T).obj (Over.mk x),
        ∃ h, (totalProj (quotientSlice (T).X (Over.mk (𝟙 S)))).map e.hom = eqToHom h)
    (hY : IsSeparatedDMFiniteType Y)
    (K : Type) [Field K] (x : Y.X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of K))⟩) :
    let split := (splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))).symm
    let L := stackFiniteLocallyFree_pullback q (torusCharacterLine split (Finsupp.single ⟨0⟩ 1))
    let y₀ := (Pseudofunctor.CoGrothendieck.map k).obj ⟨Spec (CommRingCat.of K), x⟩
    ∀ (hL : ∀ x t, (L.pullback x).rank t = 1) (v : L.carrier.val.obj (op y₀)), v ≠ 0 →
    (∃ (F : Type) (iF : Field F),
      letI : Field F := iF
      ∃ (_ : IsAlgClosed F) (z : Q.X.toSchPseudofunctor.obj ⟨op (pt F)⟩) (f g : (⟨pt F,z⟩ : Q.X.toSchPseudofunctor.CoGrothendieck) ⟶ y₀) (t : Fˣ),
        f.base = g.base ∧ (∀ j : ℤ, t ^ j = 1 → j = 0) ∧
        L.carrier.val.map g.op v = specSectionScalar (Q := Q.X) z t.val • L.carrier.val.map f.op v) ∨
      (∃ (y : Q.X.toSchPseudofunctor.obj ⟨op (pt (RatFunc K))⟩) (δ : (⟨pt (RatFunc K),y⟩ : Q.X.toSchPseudofunctor.CoGrothendieck) ⟶ y₀)
        (d : RatFunc K),
        δ.base = Spec.map (CommRingCat.ofHom (RatFunc.C : K →+* RatFunc K)) ∧
        (∀ c, d ≠ RatFunc.C c) ∧
        let v' := specSectionScalar (Q := Q.X) y RatFunc.X • L.carrier.val.map δ.op v
        ∀ (F : Type) [Field F] (z : Q.X.toSchPseudofunctor.obj ⟨op (pt F)⟩)
          (p q : (⟨pt F,z⟩ : Q.X.toSchPseudofunctor.CoGrothendieck) ⟶ ⟨pt (RatFunc K),y⟩),
          L.carrier.val.map p.op v' = L.carrier.val.map q.op v' →
          (TauCeti.SheafOfModules.ringCatSheaf (StackBigFlatSite.structureSheaf Q.X.toSchPseudofunctor Q.X.isGroupoid)).obj.map p.op (specSectionScalar (Q := Q.X) y d) =
            (TauCeti.SheafOfModules.ringCatSheaf (StackBigFlatSite.structureSheaf Q.X.toSchPseudofunctor Q.X.isGroupoid)).obj.map q.op (specSectionScalar (Q := Q.X) y d)) := by
  intro split L y₀ hL v hv
  obtain ⟨τ,hn,shift,sep,_⟩ := BT_character_coordinates t ht
  exact contact_frame_alternative_of_markings Y Q k q t sq
    (torusCharacterLine split (Finsupp.single ⟨0⟩ 1)) (τ 1) shift sep
    (fun F _ z α => hn F z α 1) hY K x hL v hv

end HodgeAtoms.Stack
