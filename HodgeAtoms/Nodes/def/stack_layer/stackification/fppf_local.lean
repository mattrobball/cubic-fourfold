module

public import HodgeAtoms.Nodes.«def».stack_layer.stackification
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import TauCeti.CategoryTheory.Sites.Descent.LocallyEssSurj
import HodgeAtoms.Nodes.«def».stack_layer.pointwise_stack_bicolimit_exists.fppf_stackification
import TauCeti.CategoryTheory.Bicategory.FunctorBicategory.Evaluation

/-!
# Local properties of any stackification on the big fppf site

Any two stackifications are equivalent compatibly with their units, so the local properties of the
constructed one hold for every stackification.
-/

public section

open AlgebraicGeometry CategoryTheory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

universe u v w z

namespace HodgeAtoms

private theorem Stackification.exists_comparison {C : Type u} [Category.{v} C]
    {J : GrothendieckTopology C} {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}}
    {hF : ∀ U : Cᵒᵖ, IsGroupoid (F.obj ⟨U⟩)} (St St₀ : Stackification J F hF) :
    ∃ e : St.stack.val ⟶ St₀.stack.val,
      (∀ a, (e.app a).toFunctor.IsEquivalence) ∧
      (∀ a, Nonempty (St.η.app a ≫ e.app a ≅ St₀.η.app a)) := by
  have := St.universal St₀.stack
  have := St₀.universal St.stack
  have := St.universal St.stack
  have := St₀.universal St₀.stack
  let e := (Bicategory.precomp St₀.stack.val St.η).objPreimage St₀.η
  let f := (Bicategory.precomp St.stack.val St₀.η).objPreimage St.η
  let ε : St.η ≫ e ≅ St₀.η := (Bicategory.precomp St₀.stack.val St.η).objObjPreimageIso St₀.η
  let δ : St₀.η ≫ f ≅ St.η := (Bicategory.precomp St.stack.val St₀.η).objObjPreimageIso St.η
  let θ : e ≫ f ≅ 𝟙 St.stack.val :=
    (Bicategory.precomp St.stack.val St.η).preimageIso
      (show St.η ≫ (e ≫ f) ≅ St.η ≫ 𝟙 St.stack.val from
        (α_ _ _ _).symm ≪≫ Bicategory.whiskerRightIso ε f ≪≫ δ ≪≫ (ρ_ _).symm)
  let θ' : f ≫ e ≅ 𝟙 St₀.stack.val :=
    (Bicategory.precomp St₀.stack.val St₀.η).preimageIso
      (show St₀.η ≫ (f ≫ e) ≅ St₀.η ≫ 𝟙 St₀.stack.val from
        (α_ _ _ _).symm ≪≫ Bicategory.whiskerRightIso δ e ≪≫ ε ≪≫ (ρ_ _).symm)
  refine ⟨e, fun a => ?_, fun a =>
    ⟨(TauCeti.CategoryTheory.Pseudofunctor.eval Cat.{w, z} a).toPrelaxFunctor.map₂Iso ε⟩⟩
  let t : e.app a ≫ f.app a ≅ 𝟙 (St.stack.val.obj a) :=
    (TauCeti.CategoryTheory.Pseudofunctor.eval Cat.{w, z} a).toPrelaxFunctor.map₂Iso θ
  let t' : f.app a ≫ e.app a ≅ 𝟙 (St₀.stack.val.obj a) :=
    (TauCeti.CategoryTheory.Pseudofunctor.eval Cat.{w, z} a).toPrelaxFunctor.map₂Iso θ'
  exact (CategoryTheory.Equivalence.mk (e.app a).toFunctor (f.app a).toFunctor
    (Cat.Hom.toNatIso t).symm (Cat.Hom.toNatIso t')).isEquivalence_functor

/-- The unit of any stackification on the big fppf site is locally essentially surjective. -/
theorem Stackification.fppf_isLocallyEssSurj {S : Scheme.{u}}
    {Q : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {hQ : ∀ U : (Over S)ᵒᵖ, IsGroupoid (Q.obj ⟨U⟩)}
    (St : Stackification (Scheme.fppfTopology.over S) Q hQ) :
    St.η.IsLocallyEssSurj (Scheme.fppfTopology.over S) := by
  obtain ⟨St₀, _, _, hess⟩ := fppfStackification_exists_locally S Q hQ
  obtain ⟨e, he, hη⟩ := Stackification.exists_comparison St St₀
  refine St.η.isLocallyEssSurj_iff_localImageSieve_mem.2 fun {V} y => ?_
  refine (Scheme.fppfTopology.over S).superset_covering ?_
    (St₀.η.localImageSieve_mem (J := Scheme.fppfTopology.over S)
      ((e.app ⟨op V⟩).toFunctor.obj y))
  intro W f hf
  obtain ⟨x, ⟨i⟩⟩ := (St₀.η.mem_localImageSieve_iff _ f).1 hf
  obtain ⟨ε⟩ := hη ⟨op W⟩
  have := he ⟨op W⟩
  refine (St.η.mem_localImageSieve_iff y f).2 ⟨x, ⟨?_⟩⟩
  refine (e.app ⟨op W⟩).toFunctor.preimageIso ?_
  exact (Cat.Hom.toNatIso ε).app x ≪≫ i ≪≫
    ((Cat.Hom.toNatIso (e.naturality f.op.toLoc)).app y).symm

/-- A fibrewise fully faithful map from a stack into a groupoid-valued pseudofunctor stays fibrewise
fully faithful after composing with the unit of any stackification on the big fppf site. -/
theorem Stackification.fppf_comp_fullyFaithful {S : Scheme.{u}}
    {Y Q : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {hQ : ∀ U : (Over S)ᵒᵖ, IsGroupoid (Q.obj ⟨U⟩)}
    [Y.IsStack (Scheme.fppfTopology.over S)]
    (l : Y ⟶ Q) (hfull : ∀ a, (l.app a).toFunctor.Full)
    (hfaith : ∀ a, (l.app a).toFunctor.Faithful)
    (St : Stackification (Scheme.fppfTopology.over S) Q hQ) (V : Over S) :
    ((l ≫ St.η).app ⟨op V⟩).toFunctor.Full ∧ ((l ≫ St.η).app ⟨op V⟩).toFunctor.Faithful := by
  obtain ⟨St₀, hf₀, hff₀, _⟩ := fppfStackification_exists_locally S Q hQ
  obtain ⟨e, he, hη⟩ := Stackification.exists_comparison St St₀
  have : St₀.stack.val.IsStack (Scheme.fppfTopology.over S) := St₀.stack.property.2
  have := hfull
  have := hfaith
  have : ∀ a, (((𝟙 Y : Y ⟶ Y)).app a).toFunctor.Full := fun a => by
    change (𝟭 (Y.obj a)).Full
    infer_instance
  have : ∀ a, (((𝟙 Y : Y ⟶ Y)).app a).toFunctor.Faithful := fun a => by
    change (𝟭 (Y.obj a)).Faithful
    infer_instance
  have h₀ : ((l ≫ St₀.η).app ⟨op V⟩).toFunctor.FullyFaithful :=
    { preimage := fun {M N} z =>
        (l ≫ St₀.η).liftHomEquiv (Scheme.fppfTopology.over S) (𝟙 Y) M N z
      map_preimage := fun {M N} z => by
        have h := ((l ≫ St₀.η).liftHomEquiv (Scheme.fppfTopology.over S) (𝟙 Y)
          M N).symm_apply_apply z
        rw [CategoryTheory.Pseudofunctor.StrongTrans.liftHomEquiv_symm_apply] at h
        exact (CategoryTheory.Pseudofunctor.StrongTrans.liftHom_map (𝟙 Y)
          (Scheme.fppfTopology.over S) (l ≫ St₀.η) _).symm.trans h
      preimage_map := fun {M N} t => by
        rw [CategoryTheory.Pseudofunctor.StrongTrans.liftHomEquiv_apply]
        exact CategoryTheory.Pseudofunctor.StrongTrans.liftHom_map (l ≫ St₀.η)
          (Scheme.fppfTopology.over S) (𝟙 Y) t }
  have := h₀.full
  have := h₀.faithful
  have := he ⟨op V⟩
  obtain ⟨ε⟩ := hη ⟨op V⟩
  have i : ((l ≫ St.η).app ⟨op V⟩).toFunctor ⋙ (e.app ⟨op V⟩).toFunctor ≅
      ((l ≫ St₀.η).app ⟨op V⟩).toFunctor :=
    Functor.isoWhiskerLeft (l.app ⟨op V⟩).toFunctor (Cat.Hom.toNatIso ε)
  exact ⟨Functor.Full.of_comp_faithful_iso i, Functor.Faithful.of_comp_iso i⟩

end HodgeAtoms
