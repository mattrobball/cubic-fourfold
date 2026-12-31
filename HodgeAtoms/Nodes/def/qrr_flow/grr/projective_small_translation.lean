module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceModuli.UnitTuple
public import StacksFrontier.AlgebraicGeometry.Smooth.InfinitesimalLifting
import StacksFrontier.Deformation.Artin.Obstruction.NaiveVersalityOpenRestriction
import StacksFrontier.AlgebraicGeometry.PseudoCoherent.AffinePairLocality

public section

open CategoryTheory AlgebraicGeometry Opposite
open Stacks.ProjectiveSpaceModuli

namespace HodgeAtoms

set_option quotPrecheck false in
local notation "PP(" m ")" => Stacks.AlgebraicGeometry.projectiveSpaceAtUniverse.{0} m

/-- Two morphisms to projective space over a small extension that agree after
reduction differ, after rescaling one of them by a unit, by a tuple vanishing
after reduction. -/
@[blueprint "HodgeAtoms.qrrProjectiveSmallTranslation"]
theorem qrrProjectiveSmallTranslation {m : ℕ}
    {B' B : CommRingCat.{0}} (φ : B' ⟶ B)
    (hφ : Stacks.InfinitesimalLifting.IsSmallExtension φ)
    (u v : Spec B' ⟶ PP(m)) (he : Spec.map φ ≫ u = Spec.map φ ≫ v) :
    ∃ (j : Fin (m+1)) (b c : Fin (m+1) → (Spec B').presheaf.obj (op ⊤))
      (hb : Ideal.span (Set.range b) = ⊤)
      (h : Ideal.span (Set.range (fun i => b i + c i * b j)) = ⊤),
      u = homOfCoords b hb ∧ v = homOfCoords (fun i => b i + c i * b j) h ∧
      c j = 0 ∧ ∀ i, (Spec.map φ).appTop (c i) = 0 := by
  haveI : IsLocalRing B' := hφ.1
  haveI : IsLocalRing B := hφ.2.1
  haveI : IsArtinianRing B' := hφ.2.2.1
  -- Every morphism to projective space over `Spec B'` comes from a global
  -- tuple: the affine open from the local form at the closed point is `⊤`,
  -- as the spectrum of an Artinian local ring is a point.
  have globalTuple : ∀ g : Spec B' ⟶ PP(m),
      ∃ (t : Fin (m+1) → (Spec B').presheaf.obj (op ⊤))
        (ht : Ideal.span (Set.range t) = ⊤), g = homOfCoords t ht := by
    intro g
    obtain ⟨W, hxW, _hWaff, bW, hbW, hWg⟩ :=
      exists_isAffineOpen_comp_eq_homOfCoords g (IsLocalRing.closedPoint B')
    have hW : W = ⊤ := by
      ext y
      rw [Stacks.Deformation.Artin.subsingleton_spec_of_isArtinianRing B' y
        (IsLocalRing.closedPoint B')]
      constructor
      · intro _
        exact Set.mem_univ _
      · intro _
        exact hxW
    subst hW
    haveI : IsIso (⊤ : (Spec B').Opens).ι := by
      refine ⟨⟨Stacks.AlgebraicGeometry.Scheme.Hom.liftOpens (𝟙 (Spec B')) ⊤
        (fun x => TopologicalSpace.Opens.mem_top _), ?_, ?_⟩⟩
      · apply (cancel_mono (⊤ : (Spec B').Opens).ι).mp
        rw [Category.assoc, Stacks.AlgebraicGeometry.Scheme.Hom.liftOpens_ι,
          Category.comp_id, Category.id_comp]
      · exact Stacks.AlgebraicGeometry.Scheme.Hom.liftOpens_ι _ _ _
    refine ⟨fun i => (inv (⊤ : (Spec B').Opens).ι).appTop (bW i),
      span_range_appTop_comp _ _ hbW, ?_⟩
    have h2 : inv (⊤ : (Spec B').Opens).ι ≫ homOfCoords bW hbW = g := by
      rw [← hWg, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
    rw [comp_homOfCoords] at h2
    exact h2.symm
  obtain ⟨b, hb, hu⟩ := globalTuple u
  obtain ⟨a, ha, hv⟩ := globalTuple v
  have hsurj : Function.Surjective φ.hom := hφ.2.2.2.2.1
  -- A surjective ring hom between local rings sends the maximal ideal into
  -- the maximal ideal: the kernel is a proper ideal, hence inside it.
  have hφm : ∀ x ∈ IsLocalRing.maximalIdeal B',
      φ.hom x ∈ IsLocalRing.maximalIdeal B := by
    intro x hx
    by_contra hxB
    have hunit : IsUnit (φ.hom x) :=
      Classical.byContradiction fun h =>
        (IsLocalRing.mem_maximalIdeal (φ.hom x)).not.1 hxB
          (mem_nonunits_iff.2 h)
    obtain ⟨uB, huB⟩ := hunit
    obtain ⟨z, hz⟩ := hsurj (↑(uB⁻¹) : B)
    have hker : RingHom.ker φ.hom ≤ IsLocalRing.maximalIdeal B' := by
      apply IsLocalRing.le_maximalIdeal
      intro htop
      have h1 : (1 : B') ∈ RingHom.ker φ.hom := htop.symm ▸ Submodule.mem_top
      rw [RingHom.mem_ker, map_one] at h1
      have h01 : (0 : B) ≠ 1 := by
        intro h01
        apply (IsLocalRing.maximalIdeal.isMaximal B).ne_top
        rw [Ideal.eq_top_iff_one, ← h01]
        exact Ideal.zero_mem _
      exact h01 h1.symm
    have hxz1 : x * z - 1 ∈ IsLocalRing.maximalIdeal B' := by
      apply hker
      rw [RingHom.mem_ker, map_sub, map_mul, hz, ← huB]
      simp
    have hxz : x * z ∈ IsLocalRing.maximalIdeal B' := by
      rw [mul_comm x z]
      exact Ideal.mul_mem_left _ _ hx
    have h1mem : (1 : B') ∈ IsLocalRing.maximalIdeal B' := by
      have h := sub_mem hxz hxz1
      rwa [show x * z - (x * z - 1) = 1 from by ring] at h
    exact (IsLocalRing.maximalIdeal.isMaximal B').ne_top
      ((Ideal.eq_top_iff_one _).2 h1mem)
  -- The tuple `b` for `u` has a unit coordinate: otherwise it would span an
  -- ideal inside the maximal ideal of `B'`, via the global sections iso.
  have spanB : Ideal.span (Set.range fun i =>
      (Scheme.ΓSpecIso B').hom.hom (b i)) = ⊤ := by
    have h := congrArg (Ideal.map (Scheme.ΓSpecIso B').hom.hom) hb
    rwa [Ideal.map_span, Ideal.map_top, ← Set.range_comp] at h
  obtain ⟨j, hjb⟩ : ∃ j, IsUnit ((Scheme.ΓSpecIso B').hom.hom (b j)) := by
    by_contra hcon
    push Not at hcon
    have hle : Ideal.span (Set.range fun i =>
        (Scheme.ΓSpecIso B').hom.hom (b i)) ≤ IsLocalRing.maximalIdeal B' := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact (IsLocalRing.mem_maximalIdeal _).2 (mem_nonunits_iff.2 (hcon i))
    rw [spanB] at hle
    exact (IsLocalRing.maximalIdeal.isMaximal B').ne_top (top_unique hle)
  have hbunit : IsUnit (b j) := by
    have h := hjb.map (Scheme.ΓSpecIso B').symm.hom.hom
    rwa [show (Scheme.ΓSpecIso B').symm.hom.hom
      ((Scheme.ΓSpecIso B').hom.hom (b j)) = b j from by simp] at h
  have hbunitB : IsUnit ((Spec.map φ).appTop (b j)) :=
    hbunit.map (Spec.map φ).appTop.hom
  -- The reductions of the two tuples are proportional by a unit.
  have he2 := he
  rw [hu, hv, comp_homOfCoords, comp_homOfCoords] at he2
  obtain ⟨w, hw⟩ := (homOfCoords_eq_iff _ _ _ _).1 he2
  have hnat : ∀ s : (Spec B').presheaf.obj (op ⊤),
      (Scheme.ΓSpecIso B).hom.hom ((Spec.map φ).appTop s) =
        φ.hom ((Scheme.ΓSpecIso B').hom.hom s) := fun s =>
    ConcreteCategory.congr_hom (Scheme.SpecΓIdentity.hom.naturality φ) s
  -- Hence `j` is also a unit coordinate of the tuple `a` for `v`.
  have hnotmem : (Scheme.ΓSpecIso B').hom.hom (a j) ∉
      IsLocalRing.maximalIdeal B' := by
    intro hmem
    have hunitB : IsUnit (φ.hom ((Scheme.ΓSpecIso B').hom.hom (a j))) := by
      rw [← hnat (a j), hw j, map_mul]
      exact ((Units.isUnit w).map (Scheme.ΓSpecIso B).hom.hom).mul
        (hbunitB.map (Scheme.ΓSpecIso B).hom.hom)
    exact (mem_nonunits_iff.1 ((IsLocalRing.mem_maximalIdeal _).1
      (hφm _ hmem))) hunitB
  have haunit : IsUnit (a j) := by
    have hγa : IsUnit ((Scheme.ΓSpecIso B').hom.hom (a j)) :=
      Classical.byContradiction fun h =>
        hnotmem ((IsLocalRing.mem_maximalIdeal _).2 (mem_nonunits_iff.2 h))
    have h := hγa.map (Scheme.ΓSpecIso B').symm.hom.hom
    rwa [show (Scheme.ΓSpecIso B').symm.hom.hom
      ((Scheme.ΓSpecIso B').hom.hom (a j)) = a j from by simp] at h
  obtain ⟨ub, hub⟩ := hbunit
  obtain ⟨ua, hua⟩ := haunit
  -- Rescale `a` by `b j / a j`; the rescaled tuple still spans the unit ideal.
  have hspan' : Ideal.span (Set.range fun i => ↑(ub * ua⁻¹) * a i) = ⊤ := by
    have hle : Ideal.span (Set.range a) ≤
        Ideal.span (Set.range fun i => ↑(ub * ua⁻¹) * a i) := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      have hmem : ↑(ub * ua⁻¹) * a i ∈
          Ideal.span (Set.range fun i => ↑(ub * ua⁻¹) * a i) :=
        Ideal.subset_span ⟨i, rfl⟩
      have hmul := Ideal.mul_mem_left _ (↑((ub * ua⁻¹)⁻¹)) hmem
      have heq : (↑((ub * ua⁻¹)⁻¹) : (Spec B').presheaf.obj (op ⊤)) *
          (↑(ub * ua⁻¹) * a i) = a i := by
        rw [← mul_assoc, Units.inv_mul, one_mul]
      rwa [heq] at hmul
    rw [ha] at hle
    exact top_unique hle
  have haj : ↑(ub * ua⁻¹) * a j = b j := by
    simp [mul_assoc, ← hua, ← hub]
  set t : Fin (m+1) → (Spec B').presheaf.obj (op ⊤) :=
    fun i => b i + ((↑(ub * ua⁻¹) * a i - b i) * ↑(ub⁻¹)) * b j with ht
  have hfun : t = (fun i => ↑(ub * ua⁻¹) * a i) := by
    funext i
    show b i + ((↑(ub * ua⁻¹) * a i - b i) * ↑(ub⁻¹)) * b j = ↑(ub * ua⁻¹) * a i
    rw [← hub, mul_assoc, Units.inv_mul, mul_one]
    ring
  have hh : Ideal.span (Set.range t) = ⊤ := by
    rw [hfun]
    exact hspan'
  have hcj : (↑(ub * ua⁻¹) * a j - b j) * ↑(ub⁻¹) = 0 := by
    rw [haj, sub_self, zero_mul]
  have hv' : v = homOfCoords t hh := by
    apply hv.trans
    apply (homOfCoords_eq_iff a _ ha hh).2
    exact ⟨ub * ua⁻¹, fun i => congrFun hfun i⟩
  refine ⟨j, b, fun i => (↑(ub * ua⁻¹) * a i - b i) * ↑(ub⁻¹), hb, ?_, hu,
    ?_, ?_, ?_⟩
  · with_reducible exact hh
  · with_reducible exact hv'
  · with_reducible exact hcj
  · intro i
    -- Applying `homOfCoords_eq_iff` to the reductions of `b` and of the
    -- rescaled tuple shows they are proportional; at `j` the factor is `1`.
    have he3 := he
    rw [hu, hv'] at he3
    rw [comp_homOfCoords, comp_homOfCoords] at he3
    obtain ⟨w', hw'⟩ := (homOfCoords_eq_iff _ _ _ _).1 he3
    have hwj := hw' j
    simp only [ht, hcj, zero_mul, add_zero] at hwj
    have hw'1 : w' = 1 := by
      obtain ⟨uxB, huxB⟩ := hbunitB
      apply Units.ext
      calc (↑w' : (Spec B).presheaf.obj (op ⊤))
          = (↑w' * ↑uxB) * ↑(uxB⁻¹) := by
            rw [mul_assoc, Units.mul_inv, mul_one]
        _ = ↑uxB * ↑(uxB⁻¹) := by
            rw [huxB, ← hwj]
        _ = 1 := by rw [Units.mul_inv]
    have hwi := hw' i
    rw [hw'1] at hwi
    simp only [Units.val_one, one_mul] at hwi
    have h0 : (Spec.map φ).appTop ((↑(ub * ua⁻¹) * a i - b i) * ↑(ub⁻¹)) *
        (Spec.map φ).appTop (b j) = 0 := by
      have e1 : (Spec.map φ).appTop ((↑(ub * ua⁻¹) * a i - b i) * ↑(ub⁻¹)) *
            (Spec.map φ).appTop (b j) =
          (Spec.map φ).appTop (((↑(ub * ua⁻¹) * a i - b i) * ↑(ub⁻¹)) * b j) :=
        (map_mul _ _ _).symm
      have e2 : (Spec.map φ).appTop (b i) +
            (Spec.map φ).appTop (((↑(ub * ua⁻¹) * a i - b i) * ↑(ub⁻¹)) * b j) =
          (Spec.map φ).appTop (b i + ((↑(ub * ua⁻¹) * a i - b i) * ↑(ub⁻¹)) * b j) :=
        (map_add _ _ _).symm
      have h2 : (Spec.map φ).appTop (b i) +
          (Spec.map φ).appTop ((↑(ub * ua⁻¹) * a i - b i) * ↑(ub⁻¹)) *
            (Spec.map φ).appTop (b j) = (Spec.map φ).appTop (b i) := by
        rw [e1, e2]
        exact hwi
      apply add_left_cancel (a := (Spec.map φ).appTop (b i))
      rw [add_zero]
      exact h2
    obtain ⟨uxB, huxB⟩ := hbunitB
    calc (Spec.map φ).appTop ((↑(ub * ua⁻¹) * a i - b i) * ↑(ub⁻¹))
        = ((Spec.map φ).appTop ((↑(ub * ua⁻¹) * a i - b i) * ↑(ub⁻¹)) *
            (Spec.map φ).appTop (b j)) * ↑(uxB⁻¹) := by
          rw [← huxB, mul_assoc, Units.mul_inv, mul_one]
      _ = 0 := by rw [h0, zero_mul]

end HodgeAtoms
