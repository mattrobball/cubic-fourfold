module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
public import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.ContainingSet
public import StacksFrontier.Topology.Dimension.Krull
public import Mathlib.AlgebraicGeometry.Fiber
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.PurityRamification.ResolutionSpreadOutProjective
import StacksFrontier.AlgebraicGeometry.Quot.CurveFamiliesEtaleLocallyHProjective
import StacksFrontier.AlgebraicGeometry.Quot.CurvesSmoothingFamily
import StacksFrontier.AlgebraicGeometry.Spaces.SchemeAsSpaceYoneda
import StacksFrontier.AlgebraicGeometry.Quot.PolarizedFamiliesForget
import StacksFrontier.AlgebraicGeometry.Spaces.SchemeAsSpace

public section

open CategoryTheory Limits AlgebraicGeometry
open scoped AlgebraicGeometry
namespace HodgeAtoms

universe u

/-- Étale-local H-projectivity for a flat proper morphism of schemes with fibres of
dimension at most one, read off Stacks 0E6F in the big fppf site: through every point of
the base there is an étale neighbourhood over which the pulled-back family is
H-projective. -/
theorem nodalEtaleSite {S C : Scheme.{u}} (f : C ⟶ S) [CompactSpace C] [QuasiSeparatedSpace C]
    [IsProper f] [Flat f] [LocallyOfFinitePresentation f]
    (hfib : ∀ x : C, Stacks.topologicalKrullDimAt (f.fiber (f x)) (f.asFiber x) ≤ 1)
    (s : S) :
    ∃ (U : Scheme.{u}) (a : U ⟶ S) (u : U), Etale a ∧ a u = s ∧
      Stacks.AlgebraicGeometry.IsProjectiveMorphism (Limits.pullback.snd f a) := by
  obtain ⟨B, hB⟩ := Stacks.AlgebraicGeometry.BigFppfSite.exists_containing
    ({S, C, Stacks.AlgebraicGeometry.integerBase} : Set Scheme.{u})
  have hS : B.Contains S := hB S (by simp)
  have hC : B.Contains C := hB C (by simp)
  let T := (Stacks.AlgebraicGeometry.schemeOverIntegers B).obj (B.obj hC)
  let U₀ := (Stacks.AlgebraicGeometry.schemeOverIntegers B).obj (B.obj hS)
  let g : T ⟶ U₀ := (Stacks.AlgebraicGeometry.schemeOverIntegers B).map (ObjectProperty.homMk f)
  let 𝒯 := Stacks.AlgebraicGeometry.BigFppfOver.toScheme B
    Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
  have hf : Flat (𝒯.map g) := inferInstanceAs (Flat f)
  have hp : IsProper (𝒯.map g) := inferInstanceAs (IsProper f)
  have hl : LocallyOfFinitePresentation (𝒯.map g) :=
    inferInstanceAs (LocallyOfFinitePresentation f)
  have hd : ∀ x, Stacks.topologicalKrullDimAt ((𝒯.map g).fiber ((𝒯.map g) x))
      ((𝒯.map g).asFiber x) ≤ 1 := hfib
  let Xfam : Unit → Stacks.AlgebraicGeometry.CurveFamily B B.contains_integerBase :=
    fun _ => Stacks.AlgebraicGeometry.curveFamilyOfFiberDimensionLE B
      B.contains_integerBase g hf hp hl hd
  have hX : ∀ i : Unit, (Xfam i).base = U₀ := fun _ => rfl
  obtain ⟨U₁, φ, u, hφet, hu, hZ⟩ :=
    Stacks.AlgebraicGeometry.CurveFamily.exists_etale_isPullback_isProjectiveMorphism
      Xfam hX s
  obtain ⟨Z, p, q, hpb, hproj⟩ := hZ ()
  obtain ⟨p', hp'⟩ : ∃ p' : Z ⟶ T, Stacks.AlgebraicGeometry.schemeSpaceMap p' = p :=
    ⟨yonedaEquiv (F := yoneda.obj T) (X := Z) p.hom, by
      apply ObjectProperty.hom_ext
      rw [Stacks.AlgebraicGeometry.schemeSpaceMap_hom]
      apply yonedaEquiv.injective
      rw [CategoryTheory.yonedaEquiv_yoneda_map]⟩
  rw [← hp'] at hpb
  have hpb2 : IsPullback (Stacks.AlgebraicGeometry.schemeSpaceMap p')
      (Stacks.AlgebraicGeometry.schemeSpaceMap q) (Stacks.AlgebraicGeometry.schemeSpaceMap g)
      (Stacks.AlgebraicGeometry.schemeSpaceMap φ) := hpb
  have hpb' : IsPullback p' q g φ :=
    Stacks.AlgebraicGeometry.isPullback_schemeSpaceMap_iff.mp hpb2
  haveI : ObjectProperty.IsClosedUnderIsomorphisms
      (fun T : Scheme.{u} => Stacks.AlgebraicGeometry.Scheme.size T < B.cutoff) := by
    refine ⟨?_⟩
    intro T T' e h
    change Stacks.AlgebraicGeometry.Scheme.size T < B.cutoff at h
    rwa [← Stacks.AlgebraicGeometry.Scheme.size_congr e]
  haveI : ObjectProperty.IsClosedUnderLimitsOfShape
      (fun T : Scheme.{u} => Stacks.AlgebraicGeometry.Scheme.size T < B.cutoff) WalkingCospan :=
    .mk' (by
      rintro _ ⟨F, hF⟩
      rw [Stacks.AlgebraicGeometry.Scheme.size_congr (HasLimit.isoOfNatIso (diagramIsoCospan F))]
      exact Stacks.AlgebraicGeometry.Scheme.size_pullback_lt _ _ (hF .left) (hF .right))
  have hpb𝒯 := hpb'.map (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B
    Stacks.AlgebraicGeometry.integerBase B.contains_integerBase)
  refine ⟨(Stacks.AlgebraicGeometry.BigFppfOver.toScheme B
      Stacks.AlgebraicGeometry.integerBase B.contains_integerBase).obj U₁,
    (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B
      Stacks.AlgebraicGeometry.integerBase B.contains_integerBase).map φ, u, hφet, hu, ?_⟩
  have hsnd := IsPullback.isoPullback_hom_snd hpb𝒯
  have he : hpb𝒯.isoPullback.inv ≫
        (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B
          Stacks.AlgebraicGeometry.integerBase B.contains_integerBase).map q =
      Limits.pullback.snd f ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B
        Stacks.AlgebraicGeometry.integerBase B.contains_integerBase).map φ) := by
    have h2 := congrArg (fun t => hpb𝒯.isoPullback.inv ≫ t) hsnd
    rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp] at h2
    exact h2.symm
  change Stacks.AlgebraicGeometry.IsProjectiveMorphism
    (Limits.pullback.snd (𝒯.map g) (𝒯.map φ))
  have he2 : hpb𝒯.isoPullback.inv ≫ (𝒯).map q =
      Limits.pullback.snd (𝒯.map g) (𝒯.map φ) := by
    have h := congrArg (fun t => hpb𝒯.isoPullback.inv ≫ t) hsnd
    rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp] at h
    exact h.symm
  rw [← he2]
  exact Stacks.AlgebraicGeometry.IsProjectiveMorphism.iso_comp hpb𝒯.isoPullback.symm hproj

end HodgeAtoms
