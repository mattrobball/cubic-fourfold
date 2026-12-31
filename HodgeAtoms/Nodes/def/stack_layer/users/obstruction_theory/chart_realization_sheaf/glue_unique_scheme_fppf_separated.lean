module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Sites.Big.Module
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.chart_realization_sheaf.glue_unique_scheme_singleton_separated
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
import StacksFrontier.AlgebraicGeometry.Descent.QuasiCoherent.FlatFamilyReflection

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The underlying presheaf of sets of the big presheaf of an arbitrary module `N` is separated
for the fppf topology on the big site `Over Z`: sections that agree on an fppf covering sieve
are equal. No quasi-coherence hypothesis on `N` is made. -/
@[blueprint "def.stack_layer.users.obstruction_theory.chart_realization_sheaf.glue_unique_scheme_fppf_separated"]
theorem chartRealization_glueUniqueSchemeFppfSeparated {Z : Scheme.{u}} (N : Z.Modules) :
    Presieve.IsSeparated (Scheme.fppfTopology.over Z)
      (N.bigPresheaf.presheaf ⋙ forget AddCommGrpCat.{u}) := by
  have saturate_exists : ∀ {X : Scheme.{u}} {R : Sieve X},
      Scheme.fppfPrecoverage.Saturate X R →
      ∃ (ι : Type (u + 1)) (Y : ι → Scheme.{u}) (g : ∀ i, Y i ⟶ X),
        (∀ i, Flat (g i)) ∧ (∀ x : X, ∃ i y, g i y = x) ∧ Sieve.ofArrows Y g ≤ R := by
    intro X R hR
    induction hR with
    | of X R hR =>
        obtain ⟨ι, Y, g, rfl⟩ := R.exists_eq_ofArrows
        rw [show Scheme.fppfPrecoverage =
          Scheme.precoverage (@Flat ⊓ @LocallyOfFinitePresentation) from rfl,
          Scheme.ofArrows_mem_precoverage_iff] at hR
        refine ⟨ι, Y, g, fun i => (hR.2 i).1, fun x => ?_, le_refl _⟩
        obtain ⟨i, y, hy⟩ := hR.1 x
        exact ⟨i, y, hy⟩
    | top X =>
        refine ⟨PUnit.{u + 2}, fun _ => X, fun _ => 𝟙 X,
          fun _ => inferInstance, fun x => ⟨PUnit.unit, x, rfl⟩, le_top⟩
    | pullback X S _hS Y f ih =>
        obtain ⟨ι, Y', g, hP, hJ, hle⟩ := ih
        refine ⟨ι, fun i => Limits.pullback (g i) f, fun i => Limits.pullback.snd (g i) f,
          fun i => ?_, fun x => ?_, ?_⟩
        · haveI := hP i
          infer_instance
        · obtain ⟨i, y, hy⟩ := hJ (f x)
          obtain ⟨z, -, hz⟩ := Scheme.Pullback.exists_preimage_pullback y x hy
          exact ⟨i, z, hz⟩
        · intro Z h hh
          obtain ⟨i, a, rfl⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 hh
          show S.arrows (a ≫ Limits.pullback.snd (g i) f ≫ f)
          rw [← Limits.pullback.condition]
          exact hle _ ((Sieve.mem_ofArrows_iff Y' g _).2
            ⟨i, a ≫ Limits.pullback.fst (g i) f, (Category.assoc a _ _).symm⟩)
    | transitive X S R _hS _hstep ihS ihR =>
        obtain ⟨ι₁, Y₁, g₁, hP₁, hJ₁, hle₁⟩ := ihS
        have hmem : ∀ c, S.arrows (g₁ c) :=
          fun c => hle₁ _ ((Sieve.mem_ofArrows_iff Y₁ g₁ (g₁ c)).2 ⟨c, 𝟙 _, by simp⟩)
        have hfam : ∀ c, ∃ (ι : Type (u + 1)) (Y : ι → Scheme.{u})
            (g : ∀ d, Y d ⟶ Y₁ c),
            (∀ d, Flat (g d)) ∧
            (∀ x : Y₁ c, ∃ d y, g d y = x) ∧ Sieve.ofArrows Y g ≤ Sieve.pullback (g₁ c) R :=
          fun c => ihR (hmem c)
        choose ι₂ Y₂ g₂ hP₂ hJ₂ hle₂ using hfam
        refine ⟨Σ c, ι₂ c, fun p => Y₂ p.1 p.2, fun p => g₂ p.1 p.2 ≫ g₁ p.1,
          fun p => ?_, fun x => ?_, ?_⟩
        · haveI := hP₂ p.1 p.2
          haveI := hP₁ p.1
          infer_instance
        · obtain ⟨c, y, hy⟩ := hJ₁ x
          obtain ⟨d, z, hz⟩ := hJ₂ c y
          exact ⟨⟨c, d⟩, z, by rw [Scheme.Hom.comp_apply, hz, hy]⟩
        · intro Z h hh
          obtain ⟨⟨c, d⟩, a, rfl⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 hh
          have ha : (Sieve.pullback (g₁ c) R).arrows (a ≫ g₂ c d) :=
            hle₂ c _ ((Sieve.mem_ofArrows_iff _ _ _).2 ⟨d, a, rfl⟩)
          rw [← Category.assoc]
          exact ha
  intro T S hS
  refine Presieve.isSeparatedFor_iso (Scheme.Modules.bigPresheafCompForgetIso N).symm ?_
  intro x t₁ t₂ h₁ h₂
  have hS' : Sieve.overEquiv T S ∈ Scheme.fppfTopology T.left := hS
  obtain ⟨ι, Y, g, hgflat, hjsurj, hle⟩ :=
    saturate_exists (CategoryTheory.Precoverage.mem_toGrothendieck_iff.mp hS')
  have hmem : ∀ i, S.arrows (Over.homMk (g i) : Over.mk (g i ≫ T.hom) ⟶ T) := by
    intro i
    have hi : (Sieve.overEquiv T S).arrows (g i) :=
      hle _ ((Sieve.mem_ofArrows_iff Y g (g i)).2 ⟨i, 𝟙 _, by simp⟩)
    exact (Sieve.overEquiv_iff S (g i)).mp hi
  let φ₁ : (Scheme.Modules.pullback T.hom).obj (MonoidalCategoryStruct.tensorUnit Z.Modules) ⟶
      (Scheme.Modules.pullback T.hom).obj N := t₁
  let φ₂ : (Scheme.Modules.pullback T.hom).obj (MonoidalCategoryStruct.tensorUnit Z.Modules) ⟶
      (Scheme.Modules.pullback T.hom).obj N := t₂
  have hpull : ∀ i, (Scheme.Modules.pullback (g i)).map (φ₁ - φ₂) = 0 := by
    intro i
    have heq : (TauCeti.AlgebraicGeometry.Descent.modulesPseudofunctor.presheafHom
        (MonoidalCategoryStruct.tensorUnit Z.Modules) N).map
        (Over.homMk (g i) : Over.mk (g i ≫ T.hom) ⟶ T).op t₁ =
      (TauCeti.AlgebraicGeometry.Descent.modulesPseudofunctor.presheafHom
        (MonoidalCategoryStruct.tensorUnit Z.Modules) N).map
        (Over.homMk (g i) : Over.mk (g i ≫ T.hom) ⟶ T).op t₂ :=
      (h₁ _ (hmem i)).trans (h₂ _ (hmem i)).symm
    have heq' : Pseudofunctor.LocallyDiscreteOpToCat.pullHom t₁ (g i)
        (Over.mk (g i ≫ T.hom)).hom (Over.mk (g i ≫ T.hom)).hom =
      Pseudofunctor.LocallyDiscreteOpToCat.pullHom t₂ (g i)
        (Over.mk (g i ≫ T.hom)).hom (Over.mk (g i ≫ T.hom)).hom := heq
    have step1 :
        (Scheme.Modules.pullbackCongr (rfl : g i ≫ T.hom =
            (Over.mk (g i ≫ T.hom)).hom)).inv.app
            (MonoidalCategoryStruct.tensorUnit Z.Modules) ≫
          (Scheme.Modules.pullbackComp (g i) T.hom).inv.app
            (MonoidalCategoryStruct.tensorUnit Z.Modules) ≫
          (Scheme.Modules.pullback (g i)).map φ₁ ≫
          (Scheme.Modules.pullbackComp (g i) T.hom).hom.app N ≫
          (Scheme.Modules.pullbackCongr (rfl : g i ≫ T.hom =
            (Over.mk (g i ≫ T.hom)).hom)).hom.app N =
        (Scheme.Modules.pullbackCongr (rfl : g i ≫ T.hom =
            (Over.mk (g i ≫ T.hom)).hom)).inv.app
            (MonoidalCategoryStruct.tensorUnit Z.Modules) ≫
          (Scheme.Modules.pullbackComp (g i) T.hom).inv.app
            (MonoidalCategoryStruct.tensorUnit Z.Modules) ≫
          (Scheme.Modules.pullback (g i)).map φ₂ ≫
          (Scheme.Modules.pullbackComp (g i) T.hom).hom.app N ≫
          (Scheme.Modules.pullbackCongr (rfl : g i ≫ T.hom =
            (Over.mk (g i ≫ T.hom)).hom)).hom.app N := by
      rw [← TauCeti.AlgebraicGeometry.Descent.modulesPseudofunctor_pullHom,
        ← TauCeti.AlgebraicGeometry.Descent.modulesPseudofunctor_pullHom]
      exact heq'
    have hmap : (Scheme.Modules.pullback (g i)).map φ₁ =
        (Scheme.Modules.pullback (g i)).map φ₂ := by
      have hcong := congrArg (fun ψ =>
        ((Scheme.Modules.pullbackComp (g i) T.hom).hom.app _ ≫
          (Scheme.Modules.pullbackCongr (rfl : g i ≫ T.hom =
            (Over.mk (g i ≫ T.hom)).hom)).hom.app _) ≫ ψ ≫
          ((Scheme.Modules.pullbackCongr (rfl : g i ≫ T.hom =
              (Over.mk (g i ≫ T.hom)).hom)).inv.app _ ≫
            (Scheme.Modules.pullbackComp (g i) T.hom).inv.app _)) step1
      simpa using hcong
    rw [CategoryTheory.Functor.map_sub, hmap, sub_self]
  have hiso : IsIso (Limits.kernel.ι (φ₁ - φ₂)) := by
    haveI : ∀ i, Flat (g i) := hgflat
    refine Stacks.Descent.isIso_of_forall_isIso_pullback g hjsurj _ (fun i => ?_)
    haveI : Limits.PreservesFiniteLimits (Scheme.Modules.pullback (g i)) :=
      Stacks.AlgebraicGeometry.preservesFiniteLimits_modulesPullback_of_flat (g i)
    have e := Limits.PreservesKernel.iso_inv_ι (Scheme.Modules.pullback (g i)) (φ₁ - φ₂)
    have key : IsIso (Limits.kernel.ι ((Scheme.Modules.pullback (g i)).map (φ₁ - φ₂))) := by
      have ekey : Limits.kernel.ι ((Scheme.Modules.pullback (g i)).map (φ₁ - φ₂)) =
          (Limits.kernelIsoOfEq (hpull i)).hom ≫ Limits.kernel.ι (0 : _ ⟶ _) :=
        (Limits.kernelIsoOfEq_hom_comp_ι (hpull i)).symm
      rw [ekey]
      infer_instance
    haveI := key
    have hmap : (Scheme.Modules.pullback (g i)).map (Limits.kernel.ι (φ₁ - φ₂)) =
        (Limits.PreservesKernel.iso _ _).hom ≫
          Limits.kernel.ι ((Scheme.Modules.pullback (g i)).map (φ₁ - φ₂)) := by
      rw [← e]; simp
    rw [hmap]
    infer_instance
  have hδ0 : φ₁ - φ₂ = 0 := by
    haveI := hiso
    refine (cancel_epi (Limits.kernel.ι (φ₁ - φ₂))).mp ?_
    rw [Limits.kernel.condition, Limits.comp_zero]
  have hφ : φ₁ = φ₂ := sub_eq_zero.mp hδ0
  exact hφ

end HodgeAtoms.Stack
