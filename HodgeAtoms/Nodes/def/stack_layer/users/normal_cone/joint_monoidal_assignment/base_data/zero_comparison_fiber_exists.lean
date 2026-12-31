module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.sum_unit
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.monoidal_stack_morphism

public noncomputable section

universe w v u

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]

/-- Given a strong transformation `G` with constant unit fibre components and a
modification `γ` from the zero transformation whose slice components are transports of
the isomorphism `z` selected by `QuotientObject.pushforward_sum_unit` — a natural
isomorphism from the zero chain-map pushforward to the constant unit functor on each
slice site, not an equality of functors — a monoidal structure on each fibre functor
of `G` exists making `γ` monoidal and invertible at each slice. -/
@[blueprint "zero_comparison_fiber_exists"]
theorem QuotientObject.MonoidalStackMorphism.zero_comparison_fiber_exists
    {A B A' B' : Sheaf J AddCommGrpCat.{w}} (d : A ⟶ B) (d' : A' ⟶ B')
    (F : QuotientObject.MonoidalStackMorphism J A B A' B' d d'
      (Classical.choose (abelianQuotientStack_picardStructure J A B d))
      (Classical.choose (abelianQuotientStack_picardStructure J A' B' d'))
      (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d)))
      (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A' B' d'))))
    (G : Pseudofunctor.StrongTrans (abelianQuotientStack J A B d)
      (abelianQuotientStack J A' B' d'))
    (γ : Pseudofunctor.StrongTrans.Modification (F.trans 0 0 (by simp)) G)
    (_hComp : ∀ U : C,
      letI := (Classical.choose (abelianQuotientStack_picardStructure J A' B' d')) U
      let z := Classical.choose (QuotientObject.pushforward_sum_unit (J := J) (d := d) (d' := d') U)
      ∃ (hl : (F.trans 0 0 (by simp)).app ⟨op U⟩ =
          ((let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map (0 : A ⟶ A')) (restrict.map (0 : B ⟶ B')) (restrict.map_commSq (CommSq.mk (f := d) (g := (0 : A ⟶ A')) (h := (0 : B ⟶ B')) (i := d') (by simp))).w)).toCatHom)
        (hr : G.app ⟨op U⟩ =
          ((Functor.const (sliceQuotientObjects J A B d U)).obj
            (𝟙_ (sliceQuotientObjects J A' B' d' U))).toCatHom),
        γ.app ⟨op U⟩ = eqToHom hl ≫ (Cat.Hom.isoMk z).hom ≫ eqToHom hr.symm) :
    ∃ (hGfiber : ∀ U : C,
        let M := Classical.choose (abelianQuotientStack_picardStructure J A B d)
        let M' := Classical.choose (abelianQuotientStack_picardStructure J A' B' d')
        letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) := M U
        letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) := M' U
        (G.app ⟨op U⟩).toFunctor.Monoidal),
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
      (∀ U : C, IsIso (γ.app ⟨op U⟩)) := by
  have hIso (U : C) : IsIso (γ.app ⟨op U⟩) := by
    obtain ⟨hl, hr, hγ⟩ := _hComp U
    rw [hγ]
    apply IsIso.comp_isIso'
    · exact Iso.isIso_hom (eqToIso hl)
    apply IsIso.comp_isIso'
    · apply Iso.isIso_hom
    · exact Iso.isIso_hom (eqToIso hr.symm)
  let e (U : C) := Cat.Hom.toNatIso (asIso (γ.app ⟨op U⟩))
  refine ⟨?_, ?_, hIso⟩
  · intro U M M'
    letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) := M U
    letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) := M' U
    letI : ((F.trans 0 0 (by simp)).app ⟨op U⟩).toFunctor.Monoidal :=
      Functor.Braided.toMonoidal (self := F.fiber 0 0 (by simp) U)
    exact Functor.Monoidal.transport (e U)
  · intro U M M' S S'
    let : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) := M U
    let : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) := M' U
    let : SymmetricCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) := S U
    let : SymmetricCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) := S' U
    let : ((F.trans 0 0 (by simp)).app ⟨op U⟩).toFunctor.Braided := F.fiber 0 0 (by simp) U
    exact Functor.Monoidal.natTransIsMonoidal_of_transport (e U)


end HodgeAtoms.Stack
