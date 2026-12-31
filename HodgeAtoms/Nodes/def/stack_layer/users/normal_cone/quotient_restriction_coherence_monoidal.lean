module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor.api.pullback_id_iso_hom
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor.api.pullback_comp_iso_hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.abelianQuotientStack_picardStructure
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor_public.abelianQuotientStack

import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_restriction_coherence_slice

@[expose] public noncomputable section

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

universe u v w

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]

/-- The identity and composition comparisons of the quotient stack are monoidal for the chosen
Picard structures on its fibres and the chosen monoidal structures of its restriction functors. -/
@[blueprint "quotient_restriction_coherence_monoidal"]
theorem quotientRestriction_coherence_monoidal {A B : Sheaf J AddCommGrpCat.{w}} (d : A ⟶ B) :
    letI : ∀ c : C, MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op c⟩) :=
      Classical.choose (abelianQuotientStack_picardStructure J A B d)
    letI : ∀ {c e : LocallyDiscrete Cᵒᵖ} (f : c ⟶ e),
        ((abelianQuotientStack J A B d).map f).toFunctor.Monoidal := fun f =>
      Classical.choose ((Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
        (abelianQuotientStack_picardStructure J A B d)))).2 f.as.unop)
    (∀ c : C, NatTrans.IsMonoidal
      (show ((abelianQuotientStack J A B d).map (𝟙 (LocallyDiscrete.mk (op c)))).toFunctor ⟶
          𝟭 ((abelianQuotientStack J A B d).obj ⟨op c⟩)
        from ((abelianQuotientStack J A B d).mapId ⟨op c⟩).hom.toNatTrans)) ∧
    (∀ {c e k : C} (f : e ⟶ c) (g : k ⟶ e), NatTrans.IsMonoidal
      (show ((abelianQuotientStack J A B d).map (f.op.toLoc ≫ g.op.toLoc)).toFunctor ⟶
          ((abelianQuotientStack J A B d).map f.op.toLoc).toFunctor ⋙
            ((abelianQuotientStack J A B d).map g.op.toLoc).toFunctor
        from ((abelianQuotientStack J A B d).mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans)) := by
  let hP := abelianQuotientStack_picardStructure J A B d
  let M : ∀ c : C, MonoidalCategory (sliceQuotientObjects J A B d c) := Classical.choose hP
  let μ : ∀ c : C, letI := M c; ∀ (x y : sliceQuotientObjects J A B d c) (W : Over c),
      x.torsor.sheaf.obj.obj (op W) → y.torsor.sheaf.obj.obj (op W) →
        (x ⊗ y).torsor.sheaf.obj.obj (op W) :=
    Classical.choose (Classical.choose_spec (Classical.choose_spec hP))
  have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hP))
  let Fmon : ∀ {c e : C} (f : e ⟶ c),
      letI := M c; letI := M e;
      (QuotientObject.pullbackFunctor J A B d f).Monoidal :=
    fun f => Classical.choose (hspec.2 f)
  have hFmon : ∀ {c e : C} (f : e ⟶ c),
      letI := M c; letI := M e; letI := Fmon f;
      ∀ (x y : sliceQuotientObjects J A B d c) (W : Over e)
        (p : x.torsor.sheaf.obj.obj (op ((Over.map f).obj W)))
        (q : y.torsor.sheaf.obj.obj (op ((Over.map f).obj W))),
        (Functor.LaxMonoidal.μ (QuotientObject.pullbackFunctor J A B d f) x y).toIso.hom.hom.hom.app
            (op W) (μ e _ _ W p q) =
          μ c x y ((Over.map f).obj W) p q :=
    fun f => Classical.choose_spec (hspec.2 f)
  exact quotientRestriction_coherence_monoidal_gen J d M μ Fmon hFmon

end HodgeAtoms.Stack
