module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.strict_double
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.equiv_lift
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chain_transport
import TauCeti.Algebra.Homology.DerivedCategory.Equivalence
public import StacksFrontier.CategoryTheory.Sites.Cohomology.StrictlyPerfect.LocalRepresentationOfADerivedMapGeneral

public section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u w

open DerivedCategory (Q)

/-- A map from the image of a strictly perfect complex under a chart equivalence
has a cochain representative after any pullback factoring through a sufficiently
fine restriction and an exact functor. -/
theorem exists_localChainMapAfterPullback
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    {R : Sheaf J CommRingCat.{u}} [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [∀ V : C, HasSheafify (J.over V) AddCommGrpCat.{u}]
    [∀ V : C, (J.over V).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (U : C)
    [loc : HasDerivedCategory.{w} (SheafOfModules.{u} ((ringCatSheaf R).over U))]
    {B : Type*} [Category* B] [Abelian B] [HasDerivedCategory B]
    (E : SheafOfModules.{u} ((ringCatSheaf R).over U) ⥤ B)
    [E.IsEquivalence] [E.Additive] [PreservesFiniteLimits E] [PreservesFiniteColimits E]
    {K L : CochainComplex (SheafOfModules.{u} ((ringCatSheaf R).over U)) ℤ}
    (hk : Stacks.IsStrictlyPerfect ((ringCatSheaf R).over U) K)
    {P T : CochainComplex B ℤ}
    (i : (E.mapHomologicalComplex (.up ℤ)).obj K ≅ P)
    (j : (E.mapHomologicalComplex (.up ℤ)).obj L ≅ T)
    (χ : Q.obj P ⟶ Q.obj T) :
    ∃ S : Sieve U, S ∈ J U ∧ ∀ {V : C} (f : V ⟶ U), S f →
      ∀ {D : Type*} [Category* D] [Abelian D] [HasDerivedCategory D]
        (G : B ⥤ D) [G.Additive] {LG : DerivedCategory B ⥤ DerivedCategory D}
        (b : Q ⋙ LG ⟶ G.mapHomologicalComplex (.up ℤ) ⋙ Q)
        (H : SheafOfModules.{u} ((ringCatSheaf R).over V) ⥤ D)
        [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H],
        ((E ⋙ G) ≅ (SheafOfModules.overMap (ringCatSheaf R) f ⋙ H)) →
        ∃ v : (G.mapHomologicalComplex (.up ℤ)).obj P ⟶ (G.mapHomologicalComplex (.up ℤ)).obj T,
          LG.map χ ≫ b.app T = b.app P ≫ Q.map v := by
  have hadd : E.asEquivalence.functor.Additive := ‹E.Additive›
  have h : E.asEquivalence.functor.mapDerivedCategory.IsEquivalence := by
    rw [← Equivalence.mapDerivedCategory_functor]
    infer_instance
  have h' : E.mapDerivedCategory.IsEquivalence := h
  obtain ⟨ξ, hξ⟩ := exists_chainMap_via_equivalence E.mapDerivedCategoryFactors i j χ
  let X : Stacks.AlgebraicGeometry.RingedSite.{u,u,u} := ⟨C, J, R⟩
  let : HasDerivedCategory.{w} (SheafOfModules.{u} ((Stacks.SheafOfModules.Tensor.ringSheaf X.O).over U)) := loc
  obtain ⟨S, hs, hS⟩ := Stacks.AlgebraicGeometry.RingedSite.exists_coveringSieve_complexMap_general
    X U hk ξ
  refine ⟨S, hs, ?_⟩
  intro V f hf D _ _ _ G _ LG b H _ _ _ e
  obtain ⟨_, _, ha, hl, hc, u, hu⟩ := hS f hf
  let F := SheafOfModules.overMap (ringCatSheaf R) f
  let : HasDerivedCategory (SheafOfModules.{u} ((ringCatSheaf R).over V)) :=
    HasDerivedCategory.standard _
  let : F.Additive := ha
  let : PreservesFiniteLimits F := hl
  let : PreservesFiniteColimits F := hc
  let η : Q ⋙ (E.mapDerivedCategory ⋙ LG) ⟶ (E ⋙ G).mapHomologicalComplex (.up ℤ) ⋙ Q :=
    Functor.whiskerRight E.mapDerivedCategoryFactors.hom LG ≫
      Functor.whiskerLeft (E.mapHomologicalComplex (.up ℤ)) b
  obtain ⟨v, hv⟩ := exists_chainMap_transport F.mapDerivedCategoryFactors
    H.mapDerivedCategoryFactors η (NatIso.mapHomologicalComplex e (.up ℤ)) ξ u hu
  exact hξ b v hv

end HodgeAtoms.Stack
