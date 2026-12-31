module
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.factor_proper_finite_type.api
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.point_chow.closed_quotient
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.closed_immersion_fibrewise_fully_faithful

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Identify the smooth fibres using full faithfulness of the closed immersion. -/
theorem regularSpecialization_fibreEquivalence {C U S : Scheme.{0}}
    {G₁ G₂ : StackInGroupoids.{0}} (c : C ⟶ U) [Mono c]
    (m : (schemeStack C).toSchPseudofunctor ⟶ G₁.toSchPseudofunctor)
    (a : (schemeStack U).toSchPseudofunctor ⟶ G₂.toSchPseudofunctor)
    (j : G₁.toSchPseudofunctor ⟶ G₂.toSchPseudofunctor) (hj : IsClosedImmersion j)
    (sq : IsTwoCartesian (C := schemeStack U) m (ofPresheafHom (yoneda.map c)) j a)
    (e : m ≫ j ≅ ofPresheafHom (yoneda.map c) ≫ a)
    (s : (schemeStack S).toSchPseudofunctor ⟶ G₁.toSchPseudofunctor) (b : Scheme.{0}ᵒᵖ) :
    (pullbackCommFunctor c m a j e s b).IsEquivalence := by
  obtain ⟨hf, hu⟩ := isClosedImmersion_fibrewise_fullyFaithful j hj b.unop
  have : (j.app ⟨b⟩).toFunctor.Full := hu
  have : (j.app ⟨b⟩).toFunctor.Faithful := hf
  refine { faithful := pullbackCommFunctor_faithful c m a j e s b
           full := pullbackCommFunctor_full c m a j e s b ⟨hu, hf⟩
           essSurj := ⟨?_⟩ }
  intro y
  obtain ⟨z, ⟨θ⟩⟩ := (IsTwoCartesian_essImage_iff sq b.unop y.fst).mp
    ⟨(s.app ⟨b⟩).toFunctor.obj y.snd, ⟨y.iso.symm⟩⟩
  let F := (j.app ⟨b⟩).toFunctor
  let u : F.obj ((m.app ⟨b⟩).toFunctor.obj z) ≅ F.obj ((s.app ⟨b⟩).toFunctor.obj y.snd) :=
    (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e ⟨b⟩)).app z ≪≫
      (a.app ⟨b⟩).toFunctor.mapIso θ ≪≫ y.iso
  let x : Limits.CategoricalPullback (m.app ⟨b⟩).toFunctor (s.app ⟨b⟩).toFunctor :=
    ⟨z, y.snd, F.preimageIso u⟩
  refine ⟨x, pullbackCommFunctor_objIso c m a j e s b x y.fst θ y.iso ?_⟩
  rw [← Pseudofunctor.StrongTrans.isoApp_hom]
  exact (F.map_preimage u.hom).symm

end HodgeAtoms.Stack
