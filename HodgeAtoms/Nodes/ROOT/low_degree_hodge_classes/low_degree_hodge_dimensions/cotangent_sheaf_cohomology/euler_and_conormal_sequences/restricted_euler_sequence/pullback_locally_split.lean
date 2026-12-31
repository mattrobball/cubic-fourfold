module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- Let f : X → Y be a morphism of schemes, let (U_j) be an open cover of Y, and let
0 → M₁ → M₂ → M₃ → 0 be a short exact sequence of O_Y-modules whose restriction to every U_j
splits. Then its pullback 0 → f^*M₁ → f^*M₂ → f^*M₃ → 0 is short exact. -/
@[blueprint "pullback_locally_split_short_exact"]
theorem pullback_shortExact_of_locallySplit {X Y : Scheme.{u}} (f : X ⟶ Y)
    {ι : Type*} {U : ι → Y.Opens} (hU : TopologicalSpace.IsOpenCover U)
    (S : ShortComplex Y.Modules) (hS : S.ShortExact)
    (hsplit : ∀ j, Nonempty ((S.map (Scheme.Modules.restrictFunctor (U j).ι)).Splitting)) :
    (S.map (Scheme.Modules.pullback f)).ShortExact := by
  have h := (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi
    (Scheme.Modules.pullback f)).mp inferInstance S hS
  refine ShortComplex.ShortExact.mk' h.1 ?_ h.2
  apply (Scheme.Modules.mono_iff_of_isOpenCover (hU.comap f.base.hom) _).mpr
  intro j
  let V : Y.Opens := U j
  obtain ⟨s⟩ := hsplit j
  let e := Scheme.Modules.restrictFunctorIsoPullback V.ι
  have hsm : IsSplitMono ((Scheme.Modules.pullback V.ι).map S.f) := by
    refine ⟨⟨⟨e.inv.app S.X₂ ≫ s.r ≫ e.hom.app S.X₁, ?_⟩⟩⟩
    have hn := e.inv.naturality S.f
    rw [← Category.assoc, ← Category.assoc, hn, Category.assoc,
      Category.assoc]
    have hfr : (Scheme.Modules.restrictFunctor V.ι).map S.f ≫ s.r = 𝟙 _ := s.f_r
    rw [reassoc_of% hfr, Iso.inv_hom_id_app]
  have hm : Mono ((Scheme.Modules.pullback V.ι ⋙ Scheme.Modules.pullback (f ∣_ V)).map S.f) :=
    inferInstanceAs (Mono ((Scheme.Modules.pullback (f ∣_ V)).map
      ((Scheme.Modules.pullback V.ι).map S.f)))
  let e' : Scheme.Modules.pullback f ⋙ Scheme.Modules.pullback (f ⁻¹ᵁ V).ι ≅
      Scheme.Modules.pullback V.ι ⋙ Scheme.Modules.pullback (f ∣_ V) :=
    Scheme.Modules.pullbackComp _ f ≪≫
      Scheme.Modules.pullbackCongr (morphismRestrict_ι f V).symm ≪≫
      (Scheme.Modules.pullbackComp (f ∣_ V) V.ι).symm
  have hm' : Mono (e'.hom.app S.X₁ ≫
      (Scheme.Modules.pullback V.ι ⋙ Scheme.Modules.pullback (f ∣_ V)).map S.f) :=
    mono_comp' (IsIso.mono_of_iso _) hm
  have hn : Mono ((Scheme.Modules.pullback f ⋙ Scheme.Modules.pullback (f ⁻¹ᵁ V).ι).map S.f ≫
      e'.hom.app S.X₂) :=
    (e'.hom.naturality S.f).symm ▸ hm'
  exact @mono_of_mono _ _ _ _ _ _ _ hn

end HodgeAtoms
