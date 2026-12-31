module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_presheaf_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_product
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_chosen_natural
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_natural_data_unique

public noncomputable section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- If the projection pair square of a section pair `s` is cartesian on scheme
fibres (unique pointwise pair `(q, α)` for every section pair `τ`, scheme `B`
and point `x`), then restriction along `s` gives the bijection hypothesised
in `sectionPair_cartesian_homEquiv`. -/
@[blueprint "section_pair_cartesian_of_pointwise"]
theorem sectionPair_cartesian_of_pointwise {X Y : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom Y X) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (s : (sectionPairPresheaf f V hX hY).obj (op U))
    (hpt : ∀ (W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
        (τ : (sectionPairPresheaf f V hX hY).obj (op W)) (B : AlgebraicGeometry.Scheme.{u}ᵒᵖ)
        (x : W.V.obj.obj B),
      ∃! p : Σ q : U.V.obj.obj B,
          (W.v.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk x)) ≅
            (U.v.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk q)),
        ∃ h1 : s.1.hom.app B p.1 = τ.1.hom.app B x,
          (V.v.app ⟨B⟩).toFunctor.map
              (eqToHom (congrArg
                (fun t : V.V.obj.obj B =>
                  (ULift.up (Discrete.mk t) :
                    (ofAlgSpace V.V).toSchPseudofunctor.obj ⟨B⟩)) h1)) ≫
            (τ.2.hom.as.app ⟨B⟩).toNatTrans.app (ULift.up (Discrete.mk x)) =
          (s.2.hom.as.app ⟨B⟩).toNatTrans.app (ULift.up (Discrete.mk p.1)) ≫
            (f.app ⟨B⟩).toFunctor.map p.2.inv) :
    ∀ W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor,
      Function.Bijective
        (fun a : W ⟶ U => (sectionPairPresheaf f V hX hY).map a.op s) := by
  classical
  intro W
  have key : ∀ τ : (sectionPairPresheaf f V hX hY).obj (op W),
      ∃ a : W ⟶ U, (sectionPairPresheaf f V hX hY).map a.op s = τ ∧
        ∀ a' : W ⟶ U, (sectionPairPresheaf f V hX hY).map a'.op s = τ → a' = a := by
    intro τ
    obtain ⟨hqnat, hαhex⟩ := sectionPair_chosen_natural f hX hY V U s hpt W τ
    refine sectionPair_natural_data_unique f hX hY V U s W τ
      (fun B x => (Classical.choose (hpt W τ B x).exists).1)
      (fun B x => (Classical.choose (hpt W τ B x).exists).2) ?_ ?_ hqnat ?_
    · intro B x
      exact Classical.choose_spec (hpt W τ B x).exists
    · intro B x p hp
      exact (hpt W τ B x).unique hp (Classical.choose_spec (hpt W τ B x).exists)
    · intro B B' u x
      obtain ⟨hq, hα⟩ := hαhex u x
      exact hα
  constructor
  · intro a₁ a₂ h
    obtain ⟨a, -, hua⟩ := key ((sectionPairPresheaf f V hX hY).map a₁.op s)
    rw [hua a₁ rfl, hua a₂ h.symm]
  · intro τ
    obtain ⟨a, ha, -⟩ := key τ
    exact ⟨a, ha⟩

end HodgeAtoms.Stack
