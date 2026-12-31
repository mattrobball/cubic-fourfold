module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.strict_components
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.delta_closed_substack.scheme_components
public import StacksFrontier.AlgebraicGeometry.Chow.ZeroSchemePullback.Basic
public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeRegular

public section

open CategoryTheory Opposite AlgebraicGeometry
open SchemeFundamentalCyclePreparation

namespace HodgeAtoms.Stack

local notation "Zp[" A ", " f ", " g "]" =>
  Stacks.Chow.pullbackZeroScheme f (Stacks.AlgebraicGeometry.Scheme.unitModule A) g

/-- The zero scheme of a function `g` on `A`. -/
local notation "Zs[" A ", " g "]" =>
  Stacks.Divisors.zeroScheme A (Stacks.AlgebraicGeometry.Scheme.unitModule A) g

/-- The dimension of a point of a scheme over a field. -/
local notation "dimAt[" p "]" =>
  Stacks.Chow.relativeDimension
    (Stacks.Chow.ChowSituation.dimensionFunction (Stacks.Chow.fieldChowSituation _)) p

/-- Compute a zero-scheme length on a strict axis using the reduced
ambient component closures. Components missing the fibre have weight zero. -/
theorem regularSpecialization_strictZero {K : Type} [Field K] {A Y : Scheme.{0}}
    (i : A ⟶ Y) [AlgebraicGeometry.IsClosedImmersion i] [Fintype (genericPoints A)]
    (pA : A ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType pA] [IsLocallyNoetherian A]
    (g : A.presheaf.obj (op ⊤)) (k : ℤ)
    (hdim : ∀ x : A, dimAt[pA] x ≤ k + 1)
    (hreg : Stacks.AlgebraicGeometry.IsRegularSection A.sheaf.obj A.ringCatSheaf.property
      (Stacks.PresheafOfModules.sectionOfTop
        (Stacks.AlgebraicGeometry.Scheme.unitModule A).val ((𝟙 A : A ⟶ A).appTop g)))
    (hA : ∀ η : A, η ∈ genericPoints A → η ∉ Set.range Zs[A, g].subschemeι.base)
    [IsLocallyNoetherian Zp[A, 𝟙 A, g].subscheme]
    (ζ : Zp[A, 𝟙 A, g].subscheme)
    (hζ : dimAt[pA] (Zp[A, 𝟙 A, g].subschemeι.base ζ) = k) :
    let B := fun j : genericPoints A => cycleComponent Y (i j.val)
    ∃ (e : ∀ j, B j ⟶ A) (_ : ∀ j, AlgebraicGeometry.IsClosedImmersion (e j)),
      (∀ j, e j ≫ i = cycleComponentι Y (i j.val)) ∧
      ∃ (_ : ∀ j, IsLocallyNoetherian Zp[A, e j, g].subscheme) (c : genericPoints A → ℤ),
        genericComponentLengthCycle Zp[A, 𝟙 A, g].subscheme ζ =
          ∑ j, genericComponentLengthCycle A j.val * c j ∧
        ∀ j,
          let P := fun z : Zp[A, e j, g].subscheme =>
            e j (Zp[A, e j, g].subschemeι z) = Zp[A, 𝟙 A, g].subschemeι ζ
          (∀ z, P z → c j = genericComponentLengthCycle Zp[A, e j, g].subscheme z) ∧
          (¬ (∃ z, P z) → c j = 0) := by
  classical
  intro B
  obtain ⟨e, he, hcomp, hgen, hm⟩ := regularSpecialization_strictComponents i
  have noeth (j : genericPoints A) : IsLocallyNoetherian Zp[A, e j, g].subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian (Zp[A, e j, g].subschemeι ≫ e j)
  let P := fun j (z : Zp[A, e j, g].subscheme) =>
    e j (Zp[A, e j, g].subschemeι z) = Zp[A, 𝟙 A, g].subschemeι ζ
  have coeff (j : genericPoints A) : ∃ c : ℤ,
      (∀ z, P j z → c = genericComponentLengthCycle Zp[A, e j, g].subscheme z) ∧
      (¬ (∃ z, P j z) → c = 0) := by
    by_cases h : ∃ z, P j z
    · obtain ⟨z, hz⟩ := h
      refine ⟨_, fun w hw => congrArg (genericComponentLengthCycle _)
        (Zp[A, e j, g].subschemeι.isClosedEmbedding.injective
          ((e j).isClosedEmbedding.injective (hz.trans hw.symm))), ?_⟩
      exact fun hn => (hn ⟨z, hz⟩).elim
    · exact ⟨0, fun z hz => (h ⟨z, hz⟩).elim, fun _ => rfl⟩
  choose c hc using coeff
  refine ⟨e, he, hcomp, noeth, c, ?_, hc⟩
  refine zeroScheme_length_eq_sum_components pA g k hdim hreg hA B e ?_
    (fun j => genericComponentLengthCycle A j.val) ?_ ζ hζ c
    (fun j => (hc j).1) (fun j hj => (hc j).2 (fun ⟨z, hz⟩ => hj z hz))
  · intro j η hη
    rw [genericPoints_eq_singleton, Set.mem_singleton_iff] at hη
    subst η
    change e j _ ∉ _
    rw [hgen]
    exact hA _ j.property
  · intro x hx
    exact hm x (mem_genericPoints_of_relativeDimension_le pA x (fun y _ => hx.symm ▸ hdim y))

end HodgeAtoms.Stack
