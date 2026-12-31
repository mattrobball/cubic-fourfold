module

public import HodgeAtoms.Nodes.«def».stack_layer.stackification
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import TauCeti.CategoryTheory.Sites.Descent.LocallyFullyFaithful
public import TauCeti.CategoryTheory.Sites.Descent.LocallyEssSurj
import HodgeAtoms.Nodes.«def».stack_layer.pointwise_stack_bicolimit_exists.prestackification_groupoid
import TauCeti.CategoryTheory.Sites.Descent.Stackification.OfPseudofunctor.Universal
import TauCeti.CategoryTheory.Sites.CofinalSmallCovers
import TauCeti.AlgebraicGeometry.Sites.Big.Sheafify

/-!
# Stackification on the big fppf site of a scheme

Every groupoid-valued pseudofunctor on the big fppf site of a scheme `S` has a stackification:
the associated stack of Tau Ceti (`TauCeti.Stack.stackificationOfPseudofunctor`), with its unit.
-/

public section

open AlgebraicGeometry CategoryTheory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms

/-- Every groupoid-valued pseudofunctor on the big fppf site of a scheme has a stackification
whose unit is locally fully faithful and locally essentially surjective. -/
theorem fppfStackification_exists_locally (S : Scheme.{u})
    (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩)) :
    ∃ St : Stackification (Scheme.fppfTopology.over S) F hF,
      St.η.IsLocallyFull (Scheme.fppfTopology.over S) ∧
      St.η.IsLocallyFaithful (Scheme.fppfTopology.over S) ∧
      St.η.IsLocallyEssSurj (Scheme.fppfTopology.over S) := by
  let J := Scheme.fppfTopology.over S
  haveI : J.HasCofinalSmallCovers.{u} := inferInstance
  haveI : ∀ T : Over S, HasSheafify (J.over T) (Type u) := fun T =>
    GrothendieckTopology.HasCofinalSmallCovers.hasSheafify (J := J.over T)
  haveI : ∀ T : Over S, (J.over T).WEqualsLocallyBijective (Type u) := fun T =>
    GrothendieckTopology.HasCofinalSmallCovers.wEqualsLocallyBijective (J := J.over T)
  have hJ : ∀ ⦃U : Over S⦄, ∀ R ∈ J U, ∃ (ι : Type u) (X : ι → Over S) (f : ∀ i, X i ⟶ U),
      Sieve.ofArrows X f ∈ J U ∧ Sieve.ofArrows X f ≤ R := by
    intro U R hR
    obtain ⟨ι, Y, f, hf⟩ :=
      GrothendieckTopology.HasCofinalSmallCovers.exists_ofArrows_mem.{u} (J := J) U
    refine ⟨{i // R (f i)}, fun i => Y i, fun i => f i, hf R hR, ?_⟩
    intro W g hg
    obtain ⟨i, s, rfl⟩ := (Sieve.mem_ofArrows_iff _ _ g).mp hg
    exact R.downward_closed i.2 s
  haveI hpre : ∀ T : Over S,
      IsGroupoid ((TauCeti.Stack.Prestackification.prestackification J F).obj (.mk (op T))) := by
    intro T
    rw [TauCeti.Stack.Prestackification.prestackification_obj]
    exact isGroupoid_prestackificationFiber J F (fun V => hF (op V)) T
  let G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1} :=
    TauCeti.Stack.stackificationOfPseudofunctor.{u, u, u + 1, u, u + 1} J F
  have hG : (∀ U : (Over S)ᵒᵖ, IsGroupoid (G.obj ⟨U⟩)) ∧ G.IsStack J :=
    ⟨fun U => TauCeti.Stack.isGroupoid_stackification_obj.{u} (J := J)
        (F := TauCeti.Stack.Prestackification.prestackification J F) ⟨U⟩,
      TauCeti.Stack.isStack_stackificationOfPseudofunctor.{u, u, u + 1, u, u + 1} J F hJ⟩
  let st : StackInGroupoidsOn.{u + 1, u, u, u + 1} (C := Over S) J := ⟨G, hG⟩
  have hess : (TauCeti.Stack.toStackificationOfPseudofunctor.{u, u, u + 1, u, u + 1} J F).IsLocallyEssSurj
      J := by
    unfold TauCeti.Stack.toStackificationOfPseudofunctor
    infer_instance
  refine ⟨{
    stack := st
    η := TauCeti.Stack.toStackificationOfPseudofunctor.{u, u, u + 1, u, u + 1} J F
    universal := fun H =>
      haveI : H.val.IsStack J := H.2.2
      TauCeti.Stack.isEquivalence_precomp_toStackificationOfPseudofunctor.{u, u, u + 1, u, u + 1} J F H.val },
    ?_, ?_, hess⟩
  · exact TauCeti.Stack.isLocallyFull_toStackificationOfPseudofunctor.{u, u, u + 1, u, u + 1} J F
  · exact TauCeti.Stack.isLocallyFaithful_toStackificationOfPseudofunctor.{u, u, u + 1, u, u + 1} J F

/-- Every groupoid-valued pseudofunctor on the big fppf site of a scheme has a stackification. -/
theorem fppfStackification_exists (S : Scheme.{u})
    (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩)) :
    Nonempty (Stackification (Scheme.fppfTopology.over S) F hF) :=
  let ⟨St, _⟩ := fppfStackification_exists_locally S F hF
  ⟨St⟩

end HodgeAtoms
