module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_group_quotient.exists_finite_space_quotient.etale_slice_cover.section_closed_of_separated

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- A separated morphism `g : W ⟶ B` from an integral scheme `W`, with a section
`s : UB.toScheme ⟶ W` over an open `UB` of `B` whose range is an open `U` of `W`,
satisfies `g ⁻¹ᵁ UB = U` and restricts to an isomorphism over `UB`. -/
theorem isoOverOpen_preimage_eq_and_isIso {W B : Scheme} [IsIntegral W] {g : W ⟶ B}
    [IsSeparated g] (UB : B.Opens) (U : W.Opens) (s : UB.toScheme ⟶ W)
    (hs : s ≫ g = UB.ι) (hrange : Set.range s.base = (U : Set W)) :
    g ⁻¹ᵁ UB = U ∧ IsIso (g ∣_ UB) := by
  have hsrange : Set.range s.base ⊆ Set.range (g ⁻¹ᵁ UB).ι.base := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨t, rfl⟩
    show g.base (s.base t) ∈ (UB : Set B)
    have h : g.base (s.base t) = t.val := congrFun (congrArg (fun f => f.base) hs) t
    exact h.symm ▸ t.2
  obtain ⟨s', hs'ι⟩ : ∃ s' : UB.toScheme ⟶ (g ⁻¹ᵁ UB).toScheme,
      s' ≫ (g ⁻¹ᵁ UB).ι = s :=
    ⟨IsOpenImmersion.lift (g ⁻¹ᵁ UB).ι s hsrange,
      IsOpenImmersion.lift_fac (g ⁻¹ᵁ UB).ι s hsrange⟩
  have hsect : s' ≫ (g ∣_ UB) = 𝟙 UB.toScheme := by
    rw [← cancel_mono UB.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc, hs'ι, hs,
      Category.id_comp]
  haveI : IsClosedImmersion s' :=
    HodgeAtoms.Stack.isClosedImmersion_of_isSeparated_section (g ∣_ UB) s' hsect
  have hranges' : Set.range s'.base = {y : (g ⁻¹ᵁ UB).toScheme | y.val ∈ (U : Set W)} := by
    ext y
    constructor
    · rintro ⟨t, rfl⟩
      show (s'.base t).val ∈ (U : Set W)
      have hval : (s'.base t).val = s.base t :=
        congrFun (congrArg (fun f => f.base) hs'ι) t
      rw [hval]
      exact hrange ▸ ⟨t, rfl⟩
    · intro hy
      rw [← hrange] at hy
      obtain ⟨t, ht⟩ := hy
      refine ⟨t, Subtype.ext ?_⟩
      have h : (s'.base t).val = s.base t :=
        congrFun (congrArg (fun f => f.base) hs'ι) t
      exact h.trans ht
  have hUle : U ≤ g ⁻¹ᵁ UB := by
    intro x hx
    have hx' : x ∈ (U : Set W) := hx
    rw [← hrange] at hx'
    obtain ⟨t, rfl⟩ := hx'
    have hmem : s.base t ∈ ((g ⁻¹ᵁ UB) : Set W) :=
      Scheme.Opens.range_ι (g ⁻¹ᵁ UB) ▸ hsrange ⟨t, rfl⟩
    exact hmem
  by_cases hUB : UB = ⊥
  · subst hUB
    have hpre : g ⁻¹ᵁ (⊥ : B.Opens) = ⊥ := by simp
    have hUeq : U = ⊥ := by
      ext x
      constructor
      · intro hx
        rw [← hrange] at hx
        obtain ⟨t, -⟩ := hx
        exact False.elim t.2
      · intro hx
        exact False.elim hx
    refine ⟨by rw [hpre, hUeq], ?_⟩
    haveI : Surjective s' := (surjective_iff s').mpr (fun y => False.elim y.2)
    haveI : IsReduced ((g ⁻¹ᵁ (⊥ : B.Opens)).toScheme) := by
      rw [hpre]
      refine ⟨fun U => ⟨fun f _ => ?_⟩⟩
      have hU : U = ⊥ := by
        ext y
        constructor
        · intro _
          exact False.elim y.2
        · intro hy
          exact False.elim hy
      subst hU
      exact Subsingleton.elim f 0
    have hiso' : IsIso s' := isIso_of_isClosedImmersion_of_surjective s'
    have hginv : (g ∣_ (⊥ : B.Opens)) = inv s' := by
      calc (g ∣_ (⊥ : B.Opens)) = inv s' ≫ (s' ≫ (g ∣_ (⊥ : B.Opens))) := by
            rw [← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
        _ = inv s' := by rw [hsect, Category.comp_id]
    rw [hginv]
    infer_instance
  · have hUBne : (UB : Set B).Nonempty := by
      by_contra hcon
      apply hUB
      ext x
      constructor
      · intro hx
        exact hcon ⟨x, hx⟩
      · intro hx
        exact False.elim hx
    obtain ⟨b, hb⟩ := hUBne
    haveI : Nonempty ((g ⁻¹ᵁ UB).toScheme) := ⟨s'.base ⟨b, hb⟩⟩
    haveI : IsIntegral ((g ⁻¹ᵁ UB).toScheme) := isIntegral_of_isOpenImmersion (g ⁻¹ᵁ UB).ι
    have hTopen : IsOpen {y : (g ⁻¹ᵁ UB).toScheme | y.val ∈ (U : Set W)} :=
      U.isOpen.preimage (g ⁻¹ᵁ UB).ι.continuous
    have hTclosed : IsClosed {y : (g ⁻¹ᵁ UB).toScheme | y.val ∈ (U : Set W)} := by
      rw [← hranges']
      exact (IsClosedImmersion.isClosedEmbedding s').isClosed_range
    have hTne : {y : (g ⁻¹ᵁ UB).toScheme | y.val ∈ (U : Set W)}.Nonempty :=
      ⟨s'.base ⟨b, hb⟩, hranges' ▸ ⟨⟨b, hb⟩, rfl⟩⟩
    have hTuniv : {y : (g ⁻¹ᵁ UB).toScheme | y.val ∈ (U : Set W)} = Set.univ :=
      IsClopen.eq_univ ⟨hTclosed, hTopen⟩ hTne
    have hpre_eq : g ⁻¹ᵁ UB = U := by
      refine (le_antisymm hUle ?_).symm
      intro x hx
      have hy : (⟨x, hx⟩ : (g ⁻¹ᵁ UB).toScheme) ∈
          {y : (g ⁻¹ᵁ UB).toScheme | y.val ∈ (U : Set W)} := by
        rw [hTuniv]
        trivial
      exact hy
    refine ⟨hpre_eq, ?_⟩
    haveI : Surjective s' := (surjective_iff s').mpr (fun y => by
      have hy : y ∈ {y : (g ⁻¹ᵁ UB).toScheme | y.val ∈ (U : Set W)} := by
        rw [hTuniv]
        trivial
      rwa [← hranges'] at hy)
    have hiso' : IsIso s' := isIso_of_isClosedImmersion_of_surjective s'
    have hginv : (g ∣_ UB) = inv s' := by
      calc (g ∣_ UB) = inv s' ≫ (s' ≫ (g ∣_ UB)) := by
            rw [← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
        _ = inv s' := by rw [hsect, Category.comp_id]
    rw [hginv]
    infer_instance

/-- If `ρ : Y ⟶ W` is an isomorphism over an open `N` of `W` containing the range open
`U` of a section of `g : W ⟶ B` as in `isoOverOpen_preimage_eq_and_isIso`, then the
composite `ρ ≫ g` is an isomorphism over `UB`. -/
theorem isIso_restrict_comp_of_isIso_restrict {W B Y : Scheme} [IsIntegral W] [IsIntegral Y]
    {g : W ⟶ B} [IsSeparated g] {ρ : Y ⟶ W} [IsSeparated ρ]
    (UB : B.Opens) (U N : W.Opens) (s : UB.toScheme ⟶ W) (hs : s ≫ g = UB.ι)
    (hrange : Set.range s.base = (U : Set W)) (hUN : U ≤ N)
    (hρ : IsIso (ρ ∣_ N)) : IsIso ((ρ ≫ g) ∣_ UB) := by
  obtain ⟨hpreU, hgiso⟩ := isoOverOpen_preimage_eq_and_isIso UB U s hs hrange
  haveI := hρ
  haveI := hgiso
  have hinjbase : ∀ {P Q : Scheme} (f : P ⟶ Q) [IsIso f], Function.Injective f.base := by
    intro P Q f hf a b hab
    have h := congrArg (inv f).base hab
    have h2 : (f ≫ inv f).base a = (f ≫ inv f).base b := by
      rw [Scheme.Hom.comp_base]
      exact h
    rw [IsIso.hom_inv_id] at h2
    exact h2
  have hsNrange : Set.range s.base ⊆ Set.range N.ι.base := by
    rw [Scheme.Opens.range_ι]
    intro y hy
    rw [hrange] at hy
    exact hUN hy
  obtain ⟨sN, hsN⟩ : ∃ sN : UB.toScheme ⟶ N.toScheme, sN ≫ N.ι = s :=
    ⟨IsOpenImmersion.lift N.ι s hsNrange, IsOpenImmersion.lift_fac N.ι s hsNrange⟩
  have hsYρ : (sN ≫ inv (ρ ∣_ N) ≫ (ρ ⁻¹ᵁ N).ι) ≫ ρ = s := by
    calc (sN ≫ inv (ρ ∣_ N) ≫ (ρ ⁻¹ᵁ N).ι) ≫ ρ
        = sN ≫ (inv (ρ ∣_ N) ≫ ((ρ ∣_ N) ≫ N.ι)) := by
          simp only [Category.assoc, ← morphismRestrict_ι]
      _ = sN ≫ N.ι := by
          rw [← Category.assoc (inv (ρ ∣_ N)) (ρ ∣_ N) N.ι, IsIso.inv_hom_id,
            Category.id_comp]
      _ = s := hsN
  have hsY : (sN ≫ inv (ρ ∣_ N) ≫ (ρ ⁻¹ᵁ N).ι) ≫ (ρ ≫ g) = UB.ι := by
    rw [← Category.assoc, hsYρ, hs]
  have hrY : Set.range (sN ≫ inv (ρ ∣_ N) ≫ (ρ ⁻¹ᵁ N).ι).base = ((ρ ⁻¹ᵁ U) : Set Y) := by
    ext z
    constructor
    · rintro ⟨t, rfl⟩
      show ρ.base ((sN ≫ inv (ρ ∣_ N) ≫ (ρ ⁻¹ᵁ N).ι).base t) ∈ (U : Set W)
      have h1 : ρ.base ((sN ≫ inv (ρ ∣_ N) ≫ (ρ ⁻¹ᵁ N).ι).base t) = s.base t := by
        have h := congrFun (congrArg (fun f => f.base) hsYρ) t
        rwa [Scheme.Hom.comp_base] at h
      rw [h1]
      exact hrange ▸ ⟨t, rfl⟩
    · intro hz
      have hρz : ρ.base z ∈ (U : Set W) := hz
      have htmem : g.base (ρ.base z) ∈ (UB : Set B) := by
        have h1 : ρ.base z ∈ (g ⁻¹ᵁ UB : W.Opens) := hpreU ▸ hρz
        exact h1
      set t : UB.toScheme := ⟨g.base (ρ.base z), htmem⟩ with htdef
      have hst : s.base t = ρ.base z := by
        have hmems : s.base t ∈ (g ⁻¹ᵁ UB) := by
          rw [hpreU]
          show s.base t ∈ (U : Set W)
          exact hrange ▸ ⟨t, rfl⟩
        have hmemz : ρ.base z ∈ (g ⁻¹ᵁ UB) := by
          rw [hpreU]
          exact hρz
        have e1 : (g ∣_ UB).base ⟨s.base t, hmems⟩ = (g ∣_ UB).base ⟨ρ.base z, hmemz⟩ := by
          apply Subtype.ext
          have ev1 := morphismRestrict_base_coe g UB ⟨s.base t, hmems⟩
          have ev2 := morphismRestrict_base_coe g UB ⟨ρ.base z, hmemz⟩
          rw [ev1, ev2]
          show g.base (s.base t) = g.base (ρ.base z)
          have h : g.base (s.base t) = t.val :=
            congrFun (congrArg (fun f => f.base) hs) t
          rw [h]
        have h2 := hinjbase (g ∣_ UB) e1
        exact congrArg Subtype.val h2
      have h1 : ρ.base ((sN ≫ inv (ρ ∣_ N) ≫ (ρ ⁻¹ᵁ N).ι).base t) = s.base t := by
        have h := congrFun (congrArg (fun f => f.base) hsYρ) t
        rwa [Scheme.Hom.comp_base] at h
      have hmem1 : (sN ≫ inv (ρ ∣_ N) ≫ (ρ ⁻¹ᵁ N).ι).base t ∈ (ρ ⁻¹ᵁ N) := by
        show ρ.base ((sN ≫ inv (ρ ∣_ N) ≫ (ρ ⁻¹ᵁ N).ι).base t) ∈ (N : Set W)
        rw [h1]
        exact hUN (show s.base t ∈ (U : Set W) from hrange ▸ ⟨t, rfl⟩)
      have hmem2 : z ∈ (ρ ⁻¹ᵁ N) := hUN hρz
      have e2 : (ρ ∣_ N).base ⟨(sN ≫ inv (ρ ∣_ N) ≫ (ρ ⁻¹ᵁ N).ι).base t, hmem1⟩ =
          (ρ ∣_ N).base ⟨z, hmem2⟩ := by
        apply Subtype.ext
        have ev1 : ((ρ ∣_ N).base ⟨(sN ≫ inv (ρ ∣_ N) ≫ (ρ ⁻¹ᵁ N).ι).base t, hmem1⟩).val =
            ρ.base ((sN ≫ inv (ρ ∣_ N) ≫ (ρ ⁻¹ᵁ N).ι).base t) :=
          morphismRestrict_base_coe ρ N _
        have ev2 : ((ρ ∣_ N).base ⟨z, hmem2⟩).val = ρ.base z :=
          morphismRestrict_base_coe ρ N _
        rw [ev1, ev2, h1, hst]
      have h3 := hinjbase (ρ ∣_ N) e2
      exact ⟨t, congrArg Subtype.val h3⟩
  exact (isoOverOpen_preimage_eq_and_isIso UB (ρ ⁻¹ᵁ U)
    (sN ≫ inv (ρ ∣_ N) ≫ (ρ ⁻¹ᵁ N).ι) hsY hrY).2

end HodgeAtoms
