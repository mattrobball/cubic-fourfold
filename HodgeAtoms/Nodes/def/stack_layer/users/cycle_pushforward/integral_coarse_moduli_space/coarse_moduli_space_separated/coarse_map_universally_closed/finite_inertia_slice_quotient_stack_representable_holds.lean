module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families.is_stack.fppf_recognition.alg_space_fppf_descent
import StacksFrontier.AlgebraicGeometry.Descent.FppfLocalOnBase.Finiteness
import StacksFrontier.AlgebraicGeometry.Descent.FppfLocalOnBase.Smoothness
import StacksFrontier.AlgebraicGeometry.Spaces.QuotientPresentationKernelPair
import StacksFrontier.AlgebraicGeometry.Spaces.Representable.FpqcLocal
import TauCeti.AlgebraicGeometry.Sites.Fpqc

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- Step of `finite_inertia_slice_quotient_stack_representable`: a presheaf `S` over a scheme
`T` which is an fppf sheaf and whose pullbacks along an fppf covering family are represented by
schemes mapping flatly and locally finitely presented to the members of the cover, each with a
section, is an algebraic space, and its structure morphism to `T` is flat and locally of finite
presentation on some etale presentation and surjective on some etale presentation. -/
@[blueprint "finite_inertia_slice_quotient_stack_representable_holds"]
theorem finiteInertia_sliceQuotientStackRepresentableHolds {T : Scheme.{u}}
    {S : SchemePresheaf.{u}} (q : S ⟶ yoneda.obj T)
    (hS : Presheaf.IsSheaf Scheme.fppfTopology S)
    {ι : Type u} {Xι : ι → Scheme.{u}} {fι : ∀ i, Xι i ⟶ T}
    (hcover : Sieve.ofArrows Xι fι ∈ Scheme.fppfTopology T)
    (Qι : ∀ i, Scheme.{u}) (rι : ∀ i, Qι i ⟶ Xι i)
    (aι : ∀ i, yoneda.obj (Qι i) ⟶ S)
    (hpb : ∀ i, IsPullback (aι i) (yoneda.map (rι i)) q (yoneda.map (fι i)))
    (hflat : ∀ i, Flat (rι i)) (hlfp : ∀ i, LocallyOfFinitePresentation (rι i))
    (hsec : ∀ i, ∃ sec : Xι i ⟶ Qι i, sec ≫ rι i = 𝟙 (Xι i)) :
    IsAlgebraicSpace S ∧
      HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation) q ∧
      HoldsViaSome @Surjective q := by
  have hAlg : IsAlgebraicSpace S :=
    isAlgebraicSpace_of_fppf_pullbacks fι hcover S hS q (fun i =>
      IsAlgebraicSpace.of_iso (hpb i).isoPullback (IsAlgebraicSpace.yoneda_obj (Qι i)))
  obtain ⟨U, aU, haU⟩ := hAlg.exists_etaleAtlas
  let π : EtalePresentation S := ⟨U, aU, haU⟩
  set g : U ⟶ T := yoneda.preimage (aU ≫ q) with hg_def
  have hgmap : yoneda.map g = aU ≫ q := yoneda.map_preimage _
  -- Over each `Xι i`, the pullback of `g` is represented by the base change of the
  -- etale atlas along `aι i`, composed with `rι i`.
  have key : ∀ i, ∃ (Vi : Scheme.{u}) (pi : Vi ⟶ U) (ei : Vi ⟶ Xι i),
      IsPullback pi ei g (fι i) ∧ Flat ei ∧ LocallyOfFinitePresentation ei ∧
        Surjective ei := by
    intro i
    have het : Etale (haU.relativelyRepresentable.snd (aι i)) := haU.etale_snd _
    haveI hsurjsnd : Surjective (haU.relativelyRepresentable.snd (aι i)) :=
      haU.surjective_snd _
    refine ⟨haU.relativelyRepresentable.pullback (aι i),
      haU.relativelyRepresentable.fst' (aι i),
      haU.relativelyRepresentable.snd (aι i) ≫ rι i, ?_, ?_, ?_, ?_⟩
    · have hpaste := (haU.relativelyRepresentable.isPullback' (aι i)).paste_vert (hpb i)
      refine IsPullback.of_map yoneda ?_ ?_
      · apply yoneda.map_injective
        simp only [Functor.map_comp, hgmap]
        exact hpaste.w
      · simpa only [hgmap, Functor.map_comp,
          haU.relativelyRepresentable.map_fst' (aι i)] using hpaste
    · exact MorphismProperty.comp_mem _ _ _ inferInstance (hflat i)
    · exact MorphismProperty.comp_mem _ _ _ inferInstance (hlfp i)
    · obtain ⟨sec, hsec⟩ := hsec i
      haveI : IsSplitEpi (rι i) := ⟨⟨sec, hsec⟩⟩
      haveI hsurjr : Surjective (rι i) := Stacks.AlgebraicGeometry.surjective_of_isSplitEpi _
      exact inferInstance
  choose V p e hsq hflate hlpe hsurje using key
  -- Refine the covering sieve by a precoverage family.
  haveI : Scheme.fppfPrecoverage.{u}.HasIsos := Scheme.hasIsos_fppfPrecoverage
  rw [Scheme.fppfTopology,
    Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition] at hcover
  obtain ⟨R, hR, hle⟩ := hcover
  -- A property local at the target for the fppf precoverage and stable under
  -- base change descends from the `e i` to `g`.
  have descent : ∀ {P : MorphismProperty Scheme.{u}}
      [P.IsLocalAtTarget Scheme.fppfPrecoverage] [P.IsStableUnderBaseChange],
      (∀ i, P (e i)) → P g := by
    intro P _ _ hPe
    refine MorphismProperty.IsLocalAtTarget.of_forall_pullbackSnd hR ?_
    intro Y gY _ hgY
    have hk : Sieve.ofArrows Xι fι gY := hle _ _ hgY
    obtain ⟨i, h, hh⟩ := (Sieve.mem_ofArrows_iff Xι fι gY).mp hk
    have hsqj : IsPullback (pullback.fst (e i) h ≫ p i) (pullback.snd (e i) h) g gY := by
      have h0 := (IsPullback.of_hasPullback (e i) h).paste_horiz (hsq i)
      rw [← hh] at h0
      exact h0
    have hPj : P (pullback.snd (e i) h) := P.pullback_snd (e i) h (hPe i)
    refine (MorphismProperty.cancel_left_of_respectsIso P hsqj.isoPullback.hom _).mp ?_
    rw [hsqj.isoPullback_hom_snd]
    exact hPj
  exact ⟨hAlg, ⟨π, descent hflate, descent hlpe⟩, ⟨π, descent hsurje⟩⟩

end HodgeAtoms.Stack
