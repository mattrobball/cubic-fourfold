module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.RingHom.Etale
public import Mathlib.RingTheory.Unramified.Basic
public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.Algebra.DirectSum.Basic
public import TauCeti.RingTheory.Ideal.AssociatedGraded
public import TauCeti.RingTheory.Ideal.Maps
public import TauCeti.RingTheory.Etale.Lifting

/-!
# Graded maps along étale ring homomorphisms

For `f : R →+* S` étale and ideals `L ≤ S`-comap, `M ≤ S` with `R/L → S/M` bijective,
the induced map on associated graded rings `gr_L R → gr_M S` is bijective. This is a
step towards the normal-cone functorial map.
-/

universe u

namespace HodgeAtoms.Stack.SmoothAmbientConeGeometry

public section

variable {R S : Type u} [CommRing R] [CommRing S]

/-- **Infinitesimal lift of the quotient bijection.** If `f : R →+* S` is étale, `L ≤ M.comap f`
and `R/L → S/M` is bijective, then every positive power gives a bijection
`R/L^n → S/M^n`. -/
theorem etale_quotientMap_pow_bijective (f : R →+* S) (hf : RingHom.Etale f)
    {L : Ideal R} {M : Ideal S} (l : L ≤ M.comap f)
    (hb : Function.Bijective (Ideal.quotientMap M f l)) (m : ℕ) :
    Function.Bijective (Ideal.quotientMap (M ^ (m + 1)) f
      (Ideal.pow_le_comap_pow_of_le_comap f l (m + 1))) := by
  letI : Algebra R S := f.toAlgebra
  have hEtale : Algebra.Etale R S := hf
  haveI : Algebra.FormallyEtale R S := inferInstance
  haveI : Algebra.FormallyUnramified R S := inferInstance
  -- The thickening `R/L^(m+1) → R/L` is a nilpotent thickening: its kernel is `L/L^(m+1)`,
  -- whose `m+1`-th power vanishes.
  have hPowLE : L ^ (m + 1) ≤ L.comap (AlgHom.id R R) := by
    have := Ideal.pow_le_pow_right (I := L) (m := 1) (n := m + 1)
      (Nat.succ_le_succ (Nat.zero_le m))
    rwa [pow_one] at this
  set π : (R ⧸ L ^ (m + 1)) →ₐ[R] (R ⧸ L) := Ideal.quotientMapₐ L (AlgHom.id R R) hPowLE
    with hπdef
  have hπ_surj : Function.Surjective π := by
    intro q
    induction q using Quotient.inductionOn with
    | _ x => exact ⟨Ideal.Quotient.mk _ x, by rw [hπdef]; rfl⟩
  have hkerπ : RingHom.ker (π : (R ⧸ L ^ (m + 1)) →+* (R ⧸ L)) =
      Ideal.map (Ideal.Quotient.mk (L ^ (m + 1))) L := by
    ext x
    induction x using Quotient.inductionOn with
    | _ y =>
      rw [RingHom.mem_ker, hπdef]
      show Ideal.Quotient.mk L y = 0 ↔ _
      rw [Ideal.Quotient.eq_zero_iff_mem]
      refine ⟨fun h => Ideal.mem_map_of_mem _ h, fun h => ?_⟩
      rw [Ideal.mem_map_iff_of_surjective _ (Ideal.Quotient.mk_surjective)] at h
      obtain ⟨a, ha, hxy⟩ := h
      have hyq : (Ideal.Quotient.mk (L ^ (m + 1))) y = ⟦y⟧ := rfl
      rw [← hyq] at hxy
      have hxy0 : Ideal.Quotient.mk (L ^ (m + 1)) (a - y) = 0 := by
        rw [map_sub, hxy, sub_self]
      rw [Ideal.Quotient.eq_zero_iff_mem] at hxy0
      have hle : L ^ (m + 1) ≤ L := by
        have := Ideal.pow_le_pow_right (I := L) (m := 1) (n := m + 1)
          (Nat.succ_le_succ (Nat.zero_le m))
        rwa [pow_one] at this
      have hy : y = a - (a - y) := by ring
      rw [hy]
      exact sub_mem ha (hle hxy0)
  have hkerpow : (RingHom.ker (π : (R ⧸ L ^ (m + 1)) →+* (R ⧸ L))) ^ (m + 1) = ⊥ := by
    rw [hkerπ, ← Ideal.map_pow, Ideal.map_eq_bot_iff_le_ker]
    intro x hx
    rw [RingHom.mem_ker]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
  -- The isomorphism `e : R/L ≃ₐ[R] S/M` induced by `f`.
  set φ : R →ₐ[R] S := Algebra.ofId R S with hφdef
  have lφ : L ≤ Ideal.comap φ M := by rw [hφdef]; exact l
  have lβ : L ^ (m + 1) ≤ Ideal.comap φ (M ^ (m + 1)) := by
    rw [hφdef]
    exact Ideal.pow_le_comap_pow_of_le_comap f l (m + 1)
  have he : Function.Bijective (Ideal.quotientMapₐ M φ lφ) := by
    have hfun : ⇑(Ideal.quotientMapₐ M φ lφ) = ⇑(Ideal.quotientMap M f l) := rfl
    rw [hfun]
    exact hb
  set eE : (R ⧸ L) ≃ₐ[R] (S ⧸ M) := AlgEquiv.ofBijective (Ideal.quotientMapₐ M φ lφ) he
    with heEdef
  -- The map `s : S →ₐ[R] R/L` lifting the isomorphism.
  set s : S →ₐ[R] (R ⧸ L) := eE.symm.toAlgHom.comp (Ideal.Quotient.mkₐ R M) with hsdef
  -- Lift `s` along `π` (formally étale `S`).
  obtain ⟨ρ, hρ, -⟩ :=
    Algebra.FormallyEtale.existsUnique_lift_of_surjective π hπ_surj ⟨m + 1, hkerpow⟩ s
  -- The candidate map `β : R/L^(m+1) →ₐ[R] S/M^(m+1)`.
  set β : (R ⧸ L ^ (m + 1)) →ₐ[R] (S ⧸ M ^ (m + 1)) :=
    Ideal.quotientMapₐ (M ^ (m + 1)) φ lβ
    with hβdef
  have hPowLE' : M ^ (m + 1) ≤ M.comap (AlgHom.id R S) := by
    have := Ideal.pow_le_pow_right (I := M) (m := 1) (n := m + 1)
      (Nat.succ_le_succ (Nat.zero_le m))
    rwa [pow_one] at this
  set π' : (S ⧸ M ^ (m + 1)) →ₐ[R] (S ⧸ M) := Ideal.quotientMapₐ M (AlgHom.id R S) hPowLE'
    with hπ'def
  have hπ'_surj : Function.Surjective π' := by
    intro q
    induction q using Quotient.inductionOn with
    | _ x => exact ⟨Ideal.Quotient.mk _ x, by rw [hπ'def]; rfl⟩
  have hkerπ' : RingHom.ker (π' : (S ⧸ M ^ (m + 1)) →+* (S ⧸ M)) =
      Ideal.map (Ideal.Quotient.mk (M ^ (m + 1))) M := by
    ext x
    induction x using Quotient.inductionOn with
    | _ y =>
      rw [RingHom.mem_ker, hπ'def]
      show Ideal.Quotient.mk M y = 0 ↔ _
      rw [Ideal.Quotient.eq_zero_iff_mem]
      refine ⟨fun h => Ideal.mem_map_of_mem _ h, fun h => ?_⟩
      rw [Ideal.mem_map_iff_of_surjective _ (Ideal.Quotient.mk_surjective)] at h
      obtain ⟨a, ha, hxy⟩ := h
      have hyq : (Ideal.Quotient.mk (M ^ (m + 1))) y = ⟦y⟧ := rfl
      rw [← hyq] at hxy
      have hxy0 : Ideal.Quotient.mk (M ^ (m + 1)) (a - y) = 0 := by
        rw [map_sub, hxy, sub_self]
      rw [Ideal.Quotient.eq_zero_iff_mem] at hxy0
      have hle : M ^ (m + 1) ≤ M := by
        have := Ideal.pow_le_pow_right (I := M) (m := 1) (n := m + 1)
          (Nat.succ_le_succ (Nat.zero_le m))
        rwa [pow_one] at this
      have hy : y = a - (a - y) := by ring
      rw [hy]
      exact sub_mem ha (hle hxy0)
  have hkerpow' : (RingHom.ker (π' : (S ⧸ M ^ (m + 1)) →+* (S ⧸ M))) ^ (m + 1) = ⊥ := by
    rw [hkerπ', ← Ideal.map_pow, Ideal.map_eq_bot_iff_le_ker]
    intro x hx
    rw [RingHom.mem_ker]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
  -- The composite `π' ∘ β` equals `eE ∘ π`, pointwise.
  have hπ'β : ∀ x : R ⧸ L ^ (m + 1), π' (β x) = eE (π x) := by
    intro x
    induction x using Quotient.inductionOn with
    | _ y =>
      show Ideal.Quotient.mk M (f y) = eE (Ideal.Quotient.mk L y)
      rw [heEdef, AlgEquiv.ofBijective_apply]
      rfl
  -- Hence `β ∘ ρ = mkₐ`.
  have hβρ : β.comp ρ = Ideal.Quotient.mkₐ R (M ^ (m + 1)) := by
    apply Algebra.FormallyUnramified.ext' (π' : (S ⧸ M ^ (m + 1)) →+* (S ⧸ M))
      ⟨m + 1, hkerpow'⟩
    intro x
    show π' (β (ρ x)) = π' (Ideal.Quotient.mkₐ R (M ^ (m + 1)) x)
    have h1 : π' (β (ρ x)) = eE (s x) := by
      show π' (β (ρ x)) = eE (s x)
      rw [hπ'β]
      show eE (π (ρ x)) = eE (s x)
      have h3 : π (ρ x) = s x := by
        have := congr($hρ x)
        simpa only [AlgHom.comp_apply] using this
      rw [h3]
    rw [h1]
    have h2 : eE (s x) = Ideal.Quotient.mk M x := by
      show eE (eE.symm.toAlgHom (Ideal.Quotient.mkₐ R M x)) = Ideal.Quotient.mk M x
      rw [AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply, Ideal.Quotient.mkₐ_eq_mk]
    rw [h2]
    rfl
  -- `β` is surjective: every `y` is `β (ρ x)` for a suitable `x`.
  have hβ_surj : Function.Surjective β := by
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨ρ x, ?_⟩
    rw [← AlgHom.comp_apply, hβρ, Ideal.Quotient.mkₐ_eq_mk]
  -- `ρ` kills `M^(m+1)`, so `β` has a left inverse.
  have hρ_M : ∀ x : S, x ∈ M → ρ x ∈ RingHom.ker
      (π : (R ⧸ L ^ (m + 1)) →+* (R ⧸ L)) := by
    intro x hx
    rw [RingHom.mem_ker]
    show π (ρ x) = 0
    have h3 : π (ρ x) = s x := by
      have := congr($hρ x)
      simpa only [AlgHom.comp_apply] using this
    rw [h3]
    have hs : s x = 0 := by
      show eE.symm.toAlgHom (Ideal.Quotient.mkₐ R M x) = 0
      have hx0 : Ideal.Quotient.mkₐ R M x = 0 := by
        rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
        exact hx
      rw [hx0, map_zero]
    rw [hs]
  have hI : ∀ k : ℕ, ∀ x : S, x ∈ M ^ k →
      ρ x ∈ (RingHom.ker (π : (R ⧸ L ^ (m + 1)) →+* (R ⧸ L))) ^ k := by
    intro k
    induction k with
    | zero => exact fun _ _ => by rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
    | succ k ih =>
      intro x hx
      have hxk : x ∈ M ^ k * M := by rwa [pow_succ] at hx
      have hker : ρ x ∈ RingHom.ker (π : (R ⧸ L ^ (m + 1)) →+* (R ⧸ L)) ^ k *
          RingHom.ker (π : (R ⧸ L ^ (m + 1)) →+* (R ⧸ L)) :=
        Submodule.mul_induction_on hxk
          (fun a ha b hb => by rw [map_mul]; exact Ideal.mul_mem_mul (ih a ha) (hρ_M _ hb))
          (fun x y hx hy => by rw [map_add]; exact add_mem hx hy)
      exact hker
  set ν : (S ⧸ M ^ (m + 1)) →ₐ[R] (R ⧸ L ^ (m + 1)) :=
    Ideal.Quotient.liftₐ (M ^ (m + 1)) ρ (fun x hx => by
      have hk := hI (m + 1) x hx
      rwa [hkerpow, Ideal.mem_bot] at hk)
    with hνdef
  have hνβ : ν.comp β = AlgHom.id R (R ⧸ L ^ (m + 1)) := by
    apply AlgHom.ext
    intro x
    induction x using Quotient.inductionOn with
    | _ y =>
      show ν (β (Ideal.Quotient.mk _ y)) = Ideal.Quotient.mk _ y
      show ν (Ideal.Quotient.mk _ (f y)) = Ideal.Quotient.mk _ y
      show ρ (f y) = Ideal.Quotient.mk _ y
      rw [show f y = algebraMap R S y from rfl, AlgHom.commutes ρ y,
        Ideal.Quotient.algebraMap_eq]
  have hβν : β.comp ν = AlgHom.id R (S ⧸ M ^ (m + 1)) := by
    apply Algebra.FormallyUnramified.ext' (π' : (S ⧸ M ^ (m + 1)) →+* (S ⧸ M))
      ⟨m + 1, hkerpow'⟩
    intro x
    induction x using Quotient.inductionOn with
    | _ y =>
      show π' (β (ν (Ideal.Quotient.mk _ y))) = π' (Ideal.Quotient.mk _ y)
      show π' (β (ρ y)) = π' (Ideal.Quotient.mk _ y)
      rw [hπ'β]
      have h3 : π (ρ y) = s y := by
        have := congr($hρ y)
        simpa only [AlgHom.comp_apply] using this
      rw [h3]
      have h2 : eE (s y) = Ideal.Quotient.mk M y := by
        show eE (eE.symm.toAlgHom (Ideal.Quotient.mkₐ R M y)) = Ideal.Quotient.mk M y
        rw [AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply, Ideal.Quotient.mkₐ_eq_mk]
      rw [h2]
      rfl
  have hfunβ : ∀ x, β x = Ideal.quotientMap (M ^ (m + 1)) f
      (Ideal.pow_le_comap_pow_of_le_comap f l (m + 1)) x := fun _ => rfl
  refine ⟨fun a b hab => ?_, fun y => ?_⟩
  · have ha := congr($(hνβ) a)
    have hb := congr($(hνβ) b)
    simp only [AlgHom.comp_apply, AlgHom.id_apply] at ha hb
    rw [← hfunβ a, ← hfunβ b] at hab
    rw [hab] at ha
    exact ha.symm.trans hb
  · obtain ⟨x, hx⟩ := hβ_surj y
    exact ⟨x, hfunβ x ▸ hx⟩

/-- **The induced graded map is bijective.** If `f : R →+* S` is étale, `L ≤ M.comap f`
and `R/L → S/M` is bijective, then the ring homomorphism
`gr_L R → gr_M S` is bijective. -/
theorem etale_associatedGraded_map_bijective (f : R →+* S) (hf : RingHom.Etale f)
    {L : Ideal R} {M : Ideal S} (l : L ≤ M.comap f)
    (hb : Function.Bijective (Ideal.quotientMap M f l)) :
    Function.Bijective (Ideal.AssociatedGraded.map f l) := by
  -- Injectivity from the degree-zero criterion and the lifted quotient bijection.
  have hinj : Function.Injective (Ideal.AssociatedGraded.map f l) := by
    rw [Ideal.AssociatedGraded.map_injective_iff]
    intro n x hx
    rw [Submodule.mem_inf, Ideal.mem_comap] at hx
    obtain ⟨hxL, hxM⟩ := hx
    have hn := etale_quotientMap_pow_bijective f hf l hb n
    have key : Ideal.quotientMap (M ^ (n + 1)) f
        (Ideal.pow_le_comap_pow_of_le_comap f l (n + 1))
        (Ideal.Quotient.mk (L ^ (n + 1)) x) = 0 := by
      rw [Ideal.quotientMap_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact hxM
    have h00 : Ideal.quotientMap (M ^ (n + 1)) f
        (Ideal.pow_le_comap_pow_of_le_comap f l (n + 1))
        (Ideal.Quotient.mk (L ^ (n + 1)) 0) = 0 := by
      simp only [map_zero]
    have hxr := hn.1 (key.trans h00.symm)
    rwa [map_zero, Ideal.Quotient.eq_zero_iff_mem] at hxr
  -- Surjectivity degree by degree.
  have hpiece : ∀ n : ℕ, Function.Surjective (Ideal.gradedPieceMap f l n) := by
    intro n q
    induction q using Submodule.Quotient.induction_on with | _ y =>
    have hsurj_at : Function.Surjective (Ideal.quotientMap (M ^ (n + 1)) f
        (Ideal.pow_le_comap_pow_of_le_comap f l (n + 1))) :=
      (etale_quotientMap_pow_bijective f hf l hb n).2
    obtain ⟨xb, hxb⟩ := hsurj_at (Ideal.Quotient.mk (M ^ (n + 1)) y)
    induction xb using Quotient.inductionOn with | _ x =>
    have hxy : Ideal.Quotient.mk (M ^ (n + 1)) (f x) =
        Ideal.Quotient.mk (M ^ (n + 1)) (y : S) := hxb
    have hiff : f x - y ∈ M ^ (n + 1) := by
      exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp hxy
    have hfxM : f x ∈ M ^ n := by
      have h1 : f x = (y : S) + (f x - y) := by abel
      rw [h1]
      exact add_mem y.property
        ((Ideal.pow_le_pow_right (m := n) (n := n + 1) (Nat.le_succ n)) hiff)
    have hxL : x ∈ L ^ n := by
      cases n with
      | zero =>
        rw [pow_zero, Ideal.one_eq_top]
        exact Submodule.mem_top
      | succ k =>
        have hinj := (etale_quotientMap_pow_bijective f hf l hb k).1
        have key : Ideal.quotientMap (M ^ (k + 1)) f
            (Ideal.pow_le_comap_pow_of_le_comap f l (k + 1))
            (Ideal.Quotient.mk (L ^ (k + 1)) x) = 0 := by
          rw [Ideal.quotientMap_mk, Ideal.Quotient.eq_zero_iff_mem]
          exact hfxM
        have h00 : Ideal.quotientMap (M ^ (k + 1)) f
            (Ideal.pow_le_comap_pow_of_le_comap f l (k + 1))
            (Ideal.Quotient.mk (L ^ (k + 1)) 0) = 0 := by
          simp only [map_zero]
        have hxr := hinj (key.trans h00.symm)
        rwa [map_zero, Ideal.Quotient.eq_zero_iff_mem] at hxr
    refine ⟨Submodule.Quotient.mk ⟨x, hxL⟩, ?_⟩
    rw [Ideal.gradedPieceMap_mk, Submodule.Quotient.eq, Submodule.mem_comap,
      Submodule.subtype_apply]
    exact hiff
  have hsurj : Function.Surjective (Ideal.AssociatedGraded.map f l) := by
    have e := Ideal.AssociatedGraded.toAddMonoidHom_map f l
    have hDsurj : Function.Surjective
        (DirectSum.map fun n ↦ (Ideal.gradedPieceMap f l n).toAddMonoidHom) :=
      (DirectSum.map_surjective _).mpr fun n ↦ hpiece n
    have hs : Function.Surjective (Ideal.AssociatedGraded.map f l).toAddMonoidHom := e ▸ hDsurj
    exact fun y => hs y
  exact ⟨hinj, hsurj⟩

end

end HodgeAtoms.Stack.SmoothAmbientConeGeometry
