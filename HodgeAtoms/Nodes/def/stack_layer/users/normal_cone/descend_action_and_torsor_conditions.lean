module

public meta import HodgeAtoms.Blueprint.Attr

public import Mathlib.CategoryTheory.Sites.Descent.DescentData

import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.descend_action_and_torsor_conditions.descendActionAndTorsorConditions_existsUniqueAction
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.descend_action_and_torsor_conditions.descendActionAndTorsorConditions_torsorProperties
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor_public.abelianQuotientStack

/-!
# Descending the action of local torsors to a glued carrier

For a site `(C, J)`, a sheaf of abelian groups `A`, a covering sieve `R` of `U` and a sheaf of sets
`P` on the slice site `J.over U` whose restrictions to the members `V ⟶ U` of `R` are identified
with the underlying sheaves of `A_V`-torsors (TauCeti `Sheaf.Torsor`), compatibly with equivariant
comparisons on overlaps, the actions descend to a unique action of `A_U` on `P`, and that action
makes `P` a torsor (free, locally transitive, locally nonempty).

This restates, on TauCeti's torsors, the project's old `descend_action_and_torsor_conditions` and
its structure `CoherentCarrierTorsorDescentData` (there on the project's own `SheafTorsor`).
-/

public section

universe w v u

open CategoryTheory CategoryTheory.Limits Opposite

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C]

/-- A carrier-identified descent datum: a descent datum of the torsor stack (the quotient stack
`[B/A]` for a terminal sheaf `B`) along a covering sieve `R` of `U`, together with a sheaf of sets
on the slice site over `U` whose restrictions to the members of `R` are identified with the
underlying sheaves of the local torsors, the identifications commuting with the descent
comparisons. -/
@[blueprint "def.stack_layer.users.normal_cone.descend_action_and_torsor_conditions.coherent_carrier_torsor_descent_data"]
structure CoherentCarrierTorsorDescentData
    (J : GrothendieckTopology C)
    (A B : Sheaf J AddCommGrpCat.{w})
    (hB : IsTerminal B) {U : C} (R : Sieve U) (hR : R ∈ J U) where
  /-- The sheaf of sets on the slice site over `U`. -/
  carrier : Sheaf (J.over U) (Type w)
  /-- The descent datum of local torsors. -/
  torsorData :
    (abelianQuotientStack J A B (hB.from A)).DescentData
      (fun f : R.arrows.category => f.obj.hom)
  /-- The identification of the restriction of `carrier` with the underlying sheaf of the local
  torsor. -/
  carrierIso (f : R.arrows.category) :
    (J.overMapPullback (Type w) f.obj.hom).obj carrier ≅
      (torsorData.obj f).torsor.sheaf
  /-- The identifications commute with the descent comparisons. -/
  carrierIso_compatible :
    ∀ {Y : C} (q : Y ⟶ U) {i₁ i₂ : R.arrows.category}
      (f₁ : Y ⟶ i₁.obj.left) (f₂ : Y ⟶ i₂.obj.left)
      (hf₁ : f₁ ≫ i₁.obj.hom = q) (hf₂ : f₂ ≫ i₂.obj.hom = q),
      ((J.overMapPullbackComp (Type w) f₁ i₁.obj.hom).app carrier).inv ≫
          (J.overMapPullback (Type w) f₁).map (carrierIso i₁).hom ≫
          (torsorData.hom q f₁ f₂ hf₁ hf₂).toIso.hom.hom ≫
          (J.overMapPullback (Type w) f₂).map (carrierIso i₂).inv ≫
          ((J.overMapPullbackComp (Type w) f₂ i₂.obj.hom).app carrier).hom =
        ((J.overMapPullbackCongr (A := Type w) (hf₁.trans hf₂.symm)).hom.app carrier)





/-- Compatible local torsors on a covering sieve determine a unique unital associative action on
their common carrier, natural in the slice object, for which the carrier identifications are
equivariant. Every action satisfying these conditions is free, locally transitive, and locally
nonempty. -/
@[blueprint "def.stack_layer.users.normal_cone.descend_action_and_torsor_conditions"]
theorem descendActionAndTorsorConditions
    (J : GrothendieckTopology C)
    (A : Sheaf J AddCommGrpCat.{w})
    {U : C} (R : Sieve U) (hR : R ∈ J U)
    (carrier : Sheaf (J.over U) (Type w))
    (localTorsor : ∀ (f : R.arrows.category),
      Sheaf.Torsor ((abelianSheafToGrpSheaf (J.over f.obj.left)).obj (A.over f.obj.left)))
    (carrierIso : ∀ (f : R.arrows.category),
      (J.overMapPullback (Type w) f.obj.hom).obj carrier ≅ (localTorsor f).sheaf)
    (comparison : ∀ {Y : C} (q : Y ⟶ U) {i₁ i₂ : R.arrows.category}
        (f₁ : Y ⟶ i₁.obj.left) (f₂ : Y ⟶ i₂.obj.left)
        (hf₁ : f₁ ≫ i₁.obj.hom = q) (hf₂ : f₂ ≫ i₂.obj.hom = q),
        (J.overMapPullback (Type w) f₁).obj (localTorsor i₁).sheaf ≅
          (J.overMapPullback (Type w) f₂).obj (localTorsor i₂).sheaf)
    (comparison_equivariant :
      ∀ {Y : C} (q : Y ⟶ U) {i₁ i₂ : R.arrows.category}
        (f₁ : Y ⟶ i₁.obj.left) (f₂ : Y ⟶ i₂.obj.left)
        (hf₁ : f₁ ≫ i₁.obj.hom = q) (hf₂ : f₂ ≫ i₂.obj.hom = q)
        (W : Over Y) (a : (A.over Y).obj.obj (op W))
        (p : (localTorsor i₁).sheaf.obj.obj (op ((Over.map f₁).obj W))),
        (comparison q f₁ f₂ hf₁ hf₂).hom.hom.app (op W)
            (abelianSheafToGrpSheafObjEquiv (A.over i₁.obj.left) (op ((Over.map f₁).obj W))
              (Multiplicative.ofAdd a) • p) =
          @HSMul.hSMul _ ((localTorsor i₂).sheaf.obj.obj (op ((Over.map f₂).obj W))) _ instHSMul
            (abelianSheafToGrpSheafObjEquiv (A.over i₂.obj.left) (op ((Over.map f₂).obj W))
              (Multiplicative.ofAdd a))
            ((comparison q f₁ f₂ hf₁ hf₂).hom.hom.app (op W) p))
    (carrierIso_compatible :
      ∀ {Y : C} (q : Y ⟶ U) {i₁ i₂ : R.arrows.category}
        (f₁ : Y ⟶ i₁.obj.left) (f₂ : Y ⟶ i₂.obj.left)
        (hf₁ : f₁ ≫ i₁.obj.hom = q) (hf₂ : f₂ ≫ i₂.obj.hom = q),
        ((J.overMapPullbackComp (Type w) f₁ i₁.obj.hom).app carrier).inv ≫
            (J.overMapPullback (Type w) f₁).map (carrierIso i₁).hom ≫
            (comparison q f₁ f₂ hf₁ hf₂).hom ≫
            (J.overMapPullback (Type w) f₂).map (carrierIso i₂).inv ≫
            ((J.overMapPullbackComp (Type w) f₂ i₂.obj.hom).app carrier).hom =
          ((J.overMapPullbackCongr (A := Type w) (hf₁.trans hf₂.symm)).hom.app carrier)) :
    ∃! act : ∀ W : Over U,
        (A.over U).obj.obj (op W) → carrier.obj.obj (op W) → carrier.obj.obj (op W),
      (∀ {W W' : Over U} (g : W ⟶ W')
          (a : (A.over U).obj.obj (op W')) (p : carrier.obj.obj (op W')),
        carrier.obj.map g.op (act W' a p) =
          act W ((A.over U).obj.map g.op a) (carrier.obj.map g.op p)) ∧
      (∀ (W : Over U) (p : carrier.obj.obj (op W)), act W 0 p = p) ∧
      (∀ (W : Over U) (a b : (A.over U).obj.obj (op W)) (p : carrier.obj.obj (op W)),
        act W (a + b) p = act W a (act W b p)) ∧
      (∀ (f : R.arrows.category) (W : Over f.obj.left)
          (a : (A.over f.obj.left).obj.obj (op W))
          (p : ((J.overMapPullback (Type w) f.obj.hom).obj carrier).obj.obj (op W)),
        (carrierIso f).hom.hom.app (op W) (act ((Over.map f.obj.hom).obj W) a p) =
          abelianSheafToGrpSheafObjEquiv (A.over f.obj.left) (op W) (Multiplicative.ofAdd a) •
            (carrierIso f).hom.hom.app (op W) p) ∧
    ∀ act : ∀ W : Over U,
        (A.over U).obj.obj (op W) → carrier.obj.obj (op W) → carrier.obj.obj (op W),
      ((∀ {W W' : Over U} (g : W ⟶ W')
          (a : (A.over U).obj.obj (op W')) (p : carrier.obj.obj (op W')),
        carrier.obj.map g.op (act W' a p) =
          act W ((A.over U).obj.map g.op a) (carrier.obj.map g.op p)) ∧
       (∀ (W : Over U) (p : carrier.obj.obj (op W)), act W 0 p = p) ∧
       (∀ (W : Over U) (a b : (A.over U).obj.obj (op W)) (p : carrier.obj.obj (op W)),
        act W (a + b) p = act W a (act W b p)) ∧
       (∀ (f : R.arrows.category) (W : Over f.obj.left)
          (a : (A.over f.obj.left).obj.obj (op W))
          (p : ((J.overMapPullback (Type w) f.obj.hom).obj carrier).obj.obj (op W)),
        (carrierIso f).hom.hom.app (op W) (act ((Over.map f.obj.hom).obj W) a p) =
          abelianSheafToGrpSheafObjEquiv (A.over f.obj.left) (op W) (Multiplicative.ofAdd a) •
            (carrierIso f).hom.hom.app (op W) p)) →
      (∀ (W : Over U) (a : (A.over U).obj.obj (op W))
          (p : carrier.obj.obj (op W)), act W a p = p → a = 0) ∧
      (∀ (W : Over U) (p q : carrier.obj.obj (op W)),
        ∃ S : Sieve W, S ∈ (J.over U) W ∧
          ∀ ⦃W' : Over U⦄ (g : W' ⟶ W), S g →
            ∃ a : (A.over U).obj.obj (op W'),
              act W' a (carrier.obj.map g.op p) = carrier.obj.map g.op q) ∧
      (∀ W : Over U,
        ∃ S : Sieve W, S ∈ (J.over U) W ∧
          ∀ ⦃W' : Over U⦄ (g : W' ⟶ W), S g →
            Nonempty (carrier.obj.obj (op W'))) := by
  rcases descendActionAndTorsorConditions_existsUniqueAction J A (U := U) R hR carrier
      localTorsor carrierIso comparison comparison_equivariant carrierIso_compatible with
    ⟨act, hact, huniq⟩
  have hprops := descendActionAndTorsorConditions_torsorProperties J A (U := U) R hR carrier
      localTorsor carrierIso comparison comparison_equivariant carrierIso_compatible
  rcases hact with ⟨hmap, hzero, hadd, hequiv⟩
  refine ⟨act, ?_, ?_⟩
  · exact ⟨hmap, ⟨hzero, ⟨hadd, ⟨hequiv, hprops⟩⟩⟩⟩
  · intro act' hact'
    exact huniq act' ⟨hact'.1, hact'.2.1, hact'.2.2.1, hact'.2.2.2.1⟩

end HodgeAtoms.Stack
