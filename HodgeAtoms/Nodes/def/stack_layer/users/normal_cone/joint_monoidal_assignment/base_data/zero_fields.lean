module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.fiber_compatibility
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.sum_unit
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.joint_monoidal_assignment.base_data.zero_target_comparison_exists
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.joint_monoidal_assignment.base_data.zero_comparison_fiber_exists

public noncomputable section

universe w v u

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]

/-- A fibre-compatible monoidal stack morphism admits zero data with the selected slice unit
components, while its transformation and sum fields are retained. -/
@[blueprint "def.stack_layer.users.normal_cone.joint_monoidal_assignment.base_data.zero_fields"]
theorem QuotientObject.MonoidalStackMorphism.zero_fields_for_fiber_compatible
    {A B A' B' : Sheaf J AddCommGrpCat.{w}} (d : A ⟶ B) (d' : A' ⟶ B')
    (F : QuotientObject.MonoidalStackMorphism J A B A' B' d d'
      (Classical.choose (abelianQuotientStack_picardStructure J A B d))
      (Classical.choose (abelianQuotientStack_picardStructure J A' B' d'))
      (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d)))
      (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A' B' d'))))
    (_hF : QuotientObject.MonoidalStackMorphism.fiberCompatible d d' F) :
    ∃ (G : Pseudofunctor.StrongTrans (abelianQuotientStack J A B d)
        (abelianQuotientStack J A' B' d'))
      (hGapp : ∀ U : C, letI := (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) U
        G.app ⟨op U⟩ =
          ((Functor.const (sliceQuotientObjects J A B d U)).obj
            (𝟙_ (sliceQuotientObjects J A' B' d' U))).toCatHom)
      (hGfiber : ∀ U : C,
        let M := Classical.choose (abelianQuotientStack_picardStructure J A B d)
        let M' := Classical.choose (abelianQuotientStack_picardStructure J A' B' d')
        letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) := M U
        letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) := M' U
        (G.app ⟨op U⟩).toFunctor.Monoidal),
      ∃ (γ : Pseudofunctor.StrongTrans.Modification (F.trans 0 0 (by simp)) G),
        (∀ U : C,
          let M := Classical.choose (abelianQuotientStack_picardStructure J A B d)
          let M' := Classical.choose (abelianQuotientStack_picardStructure J A' B' d')
          let S := Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d))
          let S' := Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A' B' d'))
          letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) := M U
          letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) := M' U
          letI : SymmetricCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) := S U
          letI : SymmetricCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) := S' U
          letI := (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d))) U
          letI := (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A' B' d'))) U
          letI : ((F.trans 0 0 (by simp)).app ⟨op U⟩).toFunctor.Braided :=
            F.fiber 0 0 (by simp) U
          letI : (G.app ⟨op U⟩).toFunctor.Monoidal :=
            hGfiber U
          NatTrans.IsMonoidal (γ.app ⟨op U⟩).toNatTrans) ∧
        (∀ U : C, IsIso (γ.app ⟨op U⟩)) ∧
        (∀ U : C,
          letI := (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) U
          let z := Classical.choose (QuotientObject.pushforward_sum_unit (J := J) (d := d) (d' := d') U)
          ∃ (hl : (F.trans 0 0 (by simp)).app ⟨op U⟩ =
              ((let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map (0 : A ⟶ A')) (restrict.map (0 : B ⟶ B')) (restrict.map_commSq (CommSq.mk (f := d) (g := (0 : A ⟶ A')) (h := (0 : B ⟶ B')) (i := d') (by simp))).w)).toCatHom)
            (hr : G.app ⟨op U⟩ =
              ((Functor.const (sliceQuotientObjects J A B d U)).obj
                (𝟙_ (sliceQuotientObjects J A' B' d' U))).toCatHom),
            γ.app ⟨op U⟩ = eqToHom hl ≫ (Cat.Hom.isoMk z).hom ≫ eqToHom hr.symm) := by
  classical
  obtain ⟨G, hGapp, γ, hComp⟩ := QuotientObject.MonoidalStackMorphism.zero_target_comparison_exists (d := d) (d' := d') F _hF
  obtain ⟨hGfiber, hMon, hIso⟩ := QuotientObject.MonoidalStackMorphism.zero_comparison_fiber_exists (d := d) (d' := d') F G γ hComp
  exact ⟨G, hGapp, hGfiber, γ, hMon, hIso, hComp⟩


end HodgeAtoms.Stack
