module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.fiber_compatibility
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.coherence
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.joint_monoidal_assignment.identity_modification_modification
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.joint_monoidal_assignment.identity_modification_isMonoidal

/-!
# Step of the joint monoidal assignment: the identity modification

For fibre-compatible monoidal stack-morphism data from `[B/A]` to itself, the transformation of the
identity chain map has an invertible monoidal modification to the identity transformation, with the
canonical slice components `ι`.
-/
@[expose] public noncomputable section

universe w v u

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]

/-- For fibre-compatible data `F` from `[B/A]` to itself, there is a modification from `η(id)` to
the identity strong transformation, invertible and monoidal at every `U`, whose component at `U` is
the unit isomorphism `ι` of `QuotientObject.pushforward_coherence` on the slice site. -/
@[blueprint "def.stack_layer.users.normal_cone.joint_monoidal_assignment.identity_modification"]
theorem QuotientObject.MonoidalStackMorphism.exists_identity_modification
    {A B : Sheaf J AddCommGrpCat.{w}} (d : A ⟶ B)
    (F : QuotientObject.MonoidalStackMorphism J A B A B d d
      (Classical.choose (abelianQuotientStack_picardStructure J A B d))
      (Classical.choose (abelianQuotientStack_picardStructure J A B d))
      (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d)))
      (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d))))
    (hF : QuotientObject.MonoidalStackMorphism.fiberCompatible d d F) :
      ∃ Γ : Pseudofunctor.StrongTrans.Modification (F.trans (𝟙 _) (𝟙 _) (by simp))
        (Pseudofunctor.StrongTrans.id (abelianQuotientStack J A B d)),
      (∀ U : C, IsIso (Γ.app ⟨op U⟩)) ∧
      (∀ U : C,
        letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
          (Classical.choose (abelianQuotientStack_picardStructure J A B d)) U
        letI : SymmetricCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
          (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d))) U
        letI : ((F.trans (𝟙 _) (𝟙 _) (by simp)).app ⟨op U⟩).toFunctor.Braided :=
          F.fiber (𝟙 _) (𝟙 _) (by simp) U
        letI : ((Pseudofunctor.StrongTrans.id (abelianQuotientStack J A B d)).app ⟨op U⟩).toFunctor.Monoidal :=
          inferInstanceAs (𝟭 ((abelianQuotientStack J A B d).obj ⟨op U⟩)).Monoidal
        NatTrans.IsMonoidal (Γ.app ⟨op U⟩).toNatTrans) ∧
      ∀ U : C,
        let ι := @Classical.choose _ _ (QuotientObject.pushforward_coherence (J := J.over U))
        let e := ι ((J.overPullback AddCommGrpCat U).map d)
        ∃ (hl : (F.trans (𝟙 _) (𝟙 _) (by simp)).app ⟨op U⟩ =
            (QuotientObject.pushforward (𝟙 (A.over U)) (𝟙 (B.over U)) (by simp)).toCatHom)
          (hr : (Pseudofunctor.StrongTrans.id (abelianQuotientStack J A B d)).app ⟨op U⟩ =
            (𝟭 (sliceQuotientObjects J A B d U)).toCatHom),
          Γ.app ⟨op U⟩ = eqToHom hl ≫ (Cat.Hom.isoMk e).hom ≫ eqToHom hr.symm := by
  obtain ⟨Γ, hΓ⟩ :=
    QuotientObject.MonoidalStackMorphism.exists_identity_modification_modification d F hF
  refine ⟨Γ, ?_, ?_, hΓ⟩
  · intro U
    obtain ⟨hl, hr, h⟩ := hΓ U
    rw [h]
    exact (Iso.trans (Iso.trans (eqToIso hl) (Cat.Hom.isoMk ((@Classical.choose _ _
      (QuotientObject.pushforward_coherence (J := J.over U))) ((J.overPullback AddCommGrpCat U).map d))))
      (eqToIso hr.symm)).isIso_hom
  · intro U
    exact QuotientObject.MonoidalStackMorphism.identity_modification_isMonoidal d F hF Γ hΓ U

end HodgeAtoms.Stack
