module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_mixed_quotient_public.torsorObject
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.quotient_stack_over
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import HodgeAtoms.Nodes.«def».stack_layer.torsor_classifying_map
import HodgeAtoms.Nodes.«def».chow.edidin_graham_standard_pair_geometry.standard_pair

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped MonObj

namespace HodgeAtoms.Stack

open HodgeAtoms.Nodes.def.stack_layer.slice_extension

universe u

variable {K : Type u} [Field K]

local notation "S" => Spec (CommRingCat.of K)
local notation "Point" => Over.mk (𝟙 S)
local notation "T" t => Grp.X (TauCeti.SplitTorus.groupScheme K (ULift (Fin t)))
local notation "BT" t => quotientStackOver (T t) Point
local notation "hB" q => StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map q))

/-- Existence of an Edidin–Graham good pair with arbitrarily large complement
codimension and prescribed ambient dimension, together with a classifying morphism to `BT`. -/
@[blueprint "edidin_graham_standard_good_pair"]
theorem edidinGrahamStandardGoodPair_exists (t c : ℕ) :
    ∃ (a : EdidinGrahamGoodPair (T t) c)
      (classifying : StackOver.Hom (hB a.quotient.hom) (BT t)),
      a.dimension = t * max c 1 ∧
      Nonempty
        ((classifying.left.app ⟨op a.quotient.left⟩).toFunctor.obj ⟨⟨𝟙 a.quotient.left⟩⟩ ≅
          (show (BT t).X.toSchPseudofunctor.obj ⟨op a.quotient.left⟩ from
            SliceExtension.mk a.quotient.hom a.torsorObject)) := by
  obtain ⟨a, ha⟩ : ∃ a : EdidinGrahamGoodPair (T t) c,
      a.dimension = t * max c 1 := by
    obtain ⟨a, -, -, hdim, -⟩ := exists_edidinGrahamStandardPair K t (max c 1)
    have hc : (c : WithBot ℕ∞) ≤ ((max c 1 : ℕ) : WithBot ℕ∞) := by
      exact_mod_cast le_max_left c 1
    exact ⟨{ a with codimension := (add_le_add le_rfl hc).trans a.codimension }, hdim⟩
  obtain ⟨classifying, hclassifying⟩ :=
    torsor_classifyingMap_exists (T t) a.quotient a.torsorObject
  exact ⟨a, classifying, ha, hclassifying⟩

end HodgeAtoms.Stack
