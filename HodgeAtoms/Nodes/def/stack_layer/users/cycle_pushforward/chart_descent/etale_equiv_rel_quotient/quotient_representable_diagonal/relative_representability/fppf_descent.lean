module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category

import Mathlib.CategoryTheory.Sites.Precoverage
import TauCeti.AlgebraicGeometry.Sites.Fppf.Covering
import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.Subcanonical
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.chart_descent.etale_equiv_rel_quotient.quotient_representable_diagonal.relative_representability.fppf_local_rep_bridge

public section

open CategoryTheory Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Relative representability of a map `q : U ⟶ F` to an fppf sheaf descends from an fppf
covering sieve when each local representing scheme is separated, locally quasi-finite and locally
of finite type over the product of the local base with `U`. -/
@[blueprint "etale_equiv_rel_quotient_fppf_local_representation_descends"]
theorem etaleEquivRel_quotient_fppfLocalRepresentationDescends
    {U : Scheme.{u}} {F : SchemePresheaf.{u}} (q : yoneda.obj U ⟶ F)
    (hF : Presheaf.IsSheaf Scheme.fppfTopology F)
    (hLocal : ∀ ⦃T : Scheme.{u}⦄ (g : yoneda.obj T ⟶ F),
      ∃ (S : Sieve T), S ∈ Scheme.fppfTopology T ∧
        ∀ {T' : Scheme.{u}} (p : T' ⟶ T), S.arrows p →
          ∃ (V : Scheme.{u}) (a : V ⟶ U) (b : V ⟶ T'),
            IsSeparated (prod.lift b a) ∧ LocallyQuasiFinite (prod.lift b a) ∧
              LocallyOfFiniteType (prod.lift b a) ∧
              IsPullback (yoneda.map a) (yoneda.map b) q (yoneda.map p ≫ g)) :
    yoneda.relativelyRepresentable q := by
  classical
  intro T g
  obtain ⟨Sv, hSv, hRep⟩ := hLocal g
  have hS' := hSv
  rw [Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition] at hS'
  obtain ⟨R, hR, hRS⟩ := hS'
  change R ∈ Scheme.precoverage (@Flat ⊓ @LocallyOfFinitePresentation) T at hR
  obtain ⟨hSurj, hProp⟩ := hR
  have hCover (t : T) : ∃ (X0 : Scheme.{u}) (f0 : X0 ⟶ T),
      Sv f0 ∧ t ∈ Set.range f0 ∧ Flat f0 ∧ LocallyOfFinitePresentation f0 := by
    obtain ⟨X0, f0, hf0, ht⟩ :=
      ((Presieve.mem_comap_jointlySurjectivePrecoverage_iff Scheme.forget).mp hSurj) t
    exact ⟨X0, f0, hRS X0 f0 hf0, ht, (hProp hf0).1, (hProp hf0).2⟩
  choose X f hfS hfRange hfFlat hfLFP using hCover
  have hf : Presieve.ofArrows X f ∈ Scheme.fppfPrecoverage T := by
    change Presieve.ofArrows X f ∈ Scheme.precoverage (@Flat ⊓ @LocallyOfFinitePresentation) T
    rw [Scheme.ofArrows_mem_precoverage_iff]
    exact ⟨fun t => ⟨t, hfRange t⟩, fun i => ⟨hfFlat i, hfLFP i⟩⟩
  have hf' : Presieve.ofArrows (fun i => X i ⨯ U) (fun i => prod.map (f i) (𝟙 U)) ∈
      Scheme.fppfPrecoverage (T ⨯ U) :=
    Precoverage.mem_coverings_of_isPullback f hf prod.fst
      (fun i => prod.map (f i) (𝟙 U)) (fun i => prod.fst)
      (fun i => (IsPullback.of_prod_fst_with_id (f i) U).flip)
  let isoTU : yoneda.obj (T ⨯ U) ≅ yoneda.obj T ⨯ yoneda.obj U :=
    PreservesLimitPair.iso yoneda T U
  let πlc : pullback q g ⟶ yoneda.obj T ⨯ yoneda.obj U :=
    prod.lift (pullback.snd q g) (pullback.fst q g)
  let π : pullback q g ⟶ yoneda.obj (T ⨯ U) := πlc ≫ isoTU.symm.hom
  have hπiso : π ≫ isoTU.hom = πlc := by simp [π]
  have hπfst : π ≫ yoneda.map prod.fst = pullback.snd q g := by
    have h := congrArg (fun k => k ≫ prod.fst) hπiso
    simpa [Category.assoc, isoTU, PreservesLimitPair.iso_hom, prodComparison_fst, πlc] using h
  have hπsnd : π ≫ yoneda.map prod.snd = pullback.fst q g := by
    have h := congrArg (fun k => k ≫ prod.snd) hπiso
    simpa [Category.assoc, isoTU, PreservesLimitPair.iso_hom, prodComparison_snd, πlc] using h
  have hf'_fst (i : _) : yoneda.map (prod.map (f i) (𝟙 U)) ≫ yoneda.map prod.fst =
      yoneda.map prod.fst ≫ yoneda.map (f i) := by
    simp only [← Functor.map_comp, prod.map_fst]
  have hf'_snd (i : _) : yoneda.map (prod.map (f i) (𝟙 U)) ≫ yoneda.map prod.snd =
      yoneda.map prod.snd := by
    simp only [← Functor.map_comp, prod.map_snd, Category.comp_id]
  have hW : Presheaf.IsSheaf Scheme.fppfTopology (pullback q g) :=
    Stacks.CategoryTheory.Presheaf.isSheaf_pullback Scheme.fppfTopology q g
      (Scheme.fppfTopology.yoneda.obj U).property
      (Scheme.fppfTopology.yoneda.obj T).property hF
  have hLocalB : ∀ i, ∃ (V : Scheme.{u}) (b : V ⟶ X i ⨯ U)
      (c : yoneda.obj V ⟶ pullback q g),
      IsSeparated b ∧ LocallyQuasiFinite b ∧ LocallyOfFiniteType b ∧
        IsPullback c (yoneda.map b) π (yoneda.map (prod.map (f i) (𝟙 U))) := by
    intro i
    obtain ⟨V, a, b, hsep, hqf, hft, hpb⟩ := hRep (f i) (hfS i)
    have hc0 := IsPullback.of_hasPullback q g
    let c : yoneda.obj V ⟶ pullback q g :=
      hc0.lift (yoneda.map a) (yoneda.map b ≫ yoneda.map (f i))
        (by simpa [Category.assoc] using hpb.w)
    have hc_fst : c ≫ pullback.fst q g = yoneda.map a := hc0.lift_fst _ _ _
    have hc_snd : c ≫ pullback.snd q g = yoneda.map b ≫ yoneda.map (f i) :=
      hc0.lift_snd _ _ _
    have hb'_fst : yoneda.map (prod.lift b a) ≫ yoneda.map prod.fst = yoneda.map b := by
      simp only [← Functor.map_comp, prod.lift_fst]
    have hb'_snd : yoneda.map (prod.lift b a) ≫ yoneda.map prod.snd = yoneda.map a := by
      simp only [← Functor.map_comp, prod.lift_snd]
    refine ⟨V, prod.lift b a, c, hsep, hqf, hft, ?_⟩
    refine IsPullback.mk' ?_ ?_ ?_
    · apply (cancel_mono isoTU.hom).mp
      apply prod.hom_ext
      · simp [Category.assoc, isoTU, PreservesLimitPair.iso_hom, prodComparison_fst,
          hπfst, hc_snd, hf'_fst i]
        rw [← Category.assoc, hb'_fst]
      · simp [Category.assoc, isoTU, PreservesLimitPair.iso_hom, prodComparison_snd,
          hπsnd, hc_fst, hf'_snd i, hb'_snd]
    · intro 𝒯 φ φ' h1 h2
      apply hpb.hom_ext
      · have h := congrArg (fun k => k ≫ pullback.fst q g) h1
        simpa [Category.assoc, hc_fst] using h
      · have h := congrArg (fun k => k ≫ yoneda.map prod.fst) h2
        simpa [Category.assoc, hb'_fst] using h
    · intro 𝒯 α β hαβ
      have hT : α ≫ pullback.snd q g =
          (β ≫ yoneda.map prod.fst) ≫ yoneda.map (f i) := by
        have h := congrArg (fun k => k ≫ yoneda.map prod.fst) hαβ
        simpa [Category.assoc, hπfst, hf'_fst i] using h
      have hU : α ≫ pullback.fst q g = β ≫ yoneda.map prod.snd := by
        have h := congrArg (fun k => k ≫ yoneda.map prod.snd) hαβ
        simpa [Category.assoc, hπsnd, hf'_snd i] using h
      let ℓ : 𝒯 ⟶ yoneda.obj V :=
        hpb.lift (α ≫ pullback.fst q g) (β ≫ yoneda.map prod.fst) (by
          calc (α ≫ pullback.fst q g) ≫ q = (α ≫ pullback.snd q g) ≫ g := by
                rw [Category.assoc, Category.assoc, hc0.w]
            _ = ((β ≫ yoneda.map prod.fst) ≫ yoneda.map (f i)) ≫ g := by rw [hT]
            _ = (β ≫ yoneda.map prod.fst) ≫ (yoneda.map (f i) ≫ g) := by
                rw [Category.assoc])
      have hℓa : ℓ ≫ yoneda.map a = α ≫ pullback.fst q g := hpb.lift_fst _ _ _
      have hℓb : ℓ ≫ yoneda.map b = β ≫ yoneda.map prod.fst := hpb.lift_snd _ _ _
      refine ⟨ℓ, ?_, ?_⟩
      · apply hc0.hom_ext
        · simp [Category.assoc, hc_fst, hℓa]
        · calc ℓ ≫ c ≫ pullback.snd q g
              = ℓ ≫ (yoneda.map b ≫ yoneda.map (f i)) := by
                rw [hc_snd]
            _ = (β ≫ yoneda.map prod.fst) ≫ yoneda.map (f i) := by
                rw [← Category.assoc, hℓb]
            _ = α ≫ pullback.snd q g := hT.symm
      · let isoXiU : yoneda.obj (X i ⨯ U) ≅ yoneda.obj (X i) ⨯ yoneda.obj U :=
          PreservesLimitPair.iso yoneda (X i) U
        apply (cancel_mono isoXiU.hom).mp
        apply prod.hom_ext
        · simp [Category.assoc, isoXiU, PreservesLimitPair.iso_hom, prodComparison_fst,
            hb'_fst, hℓb]
        · simp [Category.assoc, isoXiU, PreservesLimitPair.iso_hom, prodComparison_snd,
            hb'_snd, hℓa, hU]
  obtain ⟨Z, ⟨e⟩⟩ := existsOverIsoOfFppfLocalRepSeparated π hW
    (fun i => prod.map (f i) (𝟙 U)) hf' hLocalB
  refine ⟨Z.left, Z.hom ≫ prod.fst, e.hom.left ≫ pullback.fst q g, ?_⟩
  have hc := IsPullback.of_hasPullback q g
  have hw : e.hom.left ≫ pullback.snd q g = yoneda.map (Z.hom ≫ prod.fst) := by
    have hwe := Over.w e.hom
    have h := congrArg (fun k => k ≫ yoneda.map prod.fst) hwe
    simpa [Category.assoc, hπfst] using h
  exact hc.of_iso' ((Over.forget _).mapIso e) (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp) (by simpa using hw) (by simp) (by simp)

end HodgeAtoms.Stack
