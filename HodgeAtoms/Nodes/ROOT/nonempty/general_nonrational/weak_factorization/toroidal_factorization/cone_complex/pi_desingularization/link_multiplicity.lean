module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.cone_pi_profile
public import Mathlib.Order.Prod.Lex.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_desingularization.link_multiplicity.complement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_desingularization.link_multiplicity.faces
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_desingularization.link_multiplicity.index
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.cone_pi_profile.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.is_regular.api

/-!
# Link multiplicity

The common factor in the π-multiplicities of the maximal π-independent faces of a maximal cone
of the closed star of a circuit: they are all `e` times the multiplicity of the corresponding
maximal π-independent face of the circuit (Abramovich, Matsuki, Rashid, Lemma 5.10).
-/

public section

namespace HodgeAtoms

open TauCeti.Toric

universe u

/-- Let `σ` be a circuit of a simplicial cobordism `B` and `η` a maximal cone of the closed star
of `σ`. Then every maximal π-independent face `γ` of `η` meets `σ` in a maximal π-independent
face `τ` of `σ`, is the sum of `τ` and the unique maximal cone `ν` of the link of `σ` in `η`,
and there is a positive integer `e` depending only on `η` with `π-mult(γ) = e * π-mult(τ)` for
every such `γ`. In particular the profile of `η` is `(e * h_σ, b_σ, c_σ, d_σ)`. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_desingularization.link_multiplicity"]
theorem ConeComplex.Cobordism.link_multiplicity {K : ConeComplex.{u}} {B : K.Cobordism}
    {c₀ : K.Cell} {σ η : PointedCone ℝ ((K.rays c₀ → ℝ) × ℝ)}
    (hσ : B.IsCircuit c₀ σ) (hη : η ∈ (B.fan c₀).cones)
    (hηs : η.IsSimplicial) (hσs : σ.IsSimplicial) (hdσ : IsPiDependent σ)
    (hface : σ.IsFaceOf η)
    (hmax : ∀ η' ∈ (B.fan c₀).cones, σ.IsFaceOf η' → η ≤ η' → η' = η) :
    ∃ e : ℕ, 0 < e ∧
      (∀ γ : PointedCone ℝ ((K.rays c₀ → ℝ) × ℝ),
        Maximal (fun γ => γ.IsFaceOf η ∧ ¬ IsPiDependent γ) γ →
        ∃ τ ν : PointedCone ℝ ((K.rays c₀ → ℝ) × ℝ),
          τ.IsFaceOf σ ∧ ¬ IsPiDependent τ ∧
          Maximal (fun τ' => τ'.IsFaceOf σ ∧ ¬ IsPiDependent τ') τ ∧
          Maximal (fun ν' : PointedCone ℝ ((K.rays c₀ → ℝ) × ℝ) => ν'.IsFaceOf η ∧
            (Submodule.span ℝ (ν' : Set ((K.rays c₀ → ℝ) × ℝ)) ⊓
              Submodule.span ℝ (σ : Set ((K.rays c₀ → ℝ) × ℝ))) = ⊥) ν ∧
          (∀ ν' : PointedCone ℝ ((K.rays c₀ → ℝ) × ℝ),
            Maximal (fun ν'' : PointedCone ℝ ((K.rays c₀ → ℝ) × ℝ) => ν''.IsFaceOf η ∧
              (Submodule.span ℝ (ν'' : Set ((K.rays c₀ → ℝ) × ℝ)) ⊓
                Submodule.span ℝ (σ : Set ((K.rays c₀ → ℝ) × ℝ))) = ⊥) ν' → ν' = ν) ∧
          Submodule.span ℝ (γ : Set ((K.rays c₀ → ℝ) × ℝ)) =
            Submodule.span ℝ (τ : Set ((K.rays c₀ → ℝ) × ℝ)) ⊔
              Submodule.span ℝ (ν : Set ((K.rays c₀ → ℝ) × ℝ)) ∧
          piMultiplicity (K.cellLattice c₀) γ = e * piMultiplicity (K.cellLattice c₀) τ) ∧
      (let p := ofLex (conePiProfile (K.cellLattice c₀) σ hσs)
       conePiProfile (K.cellLattice c₀) η hηs = toLex (e * p.1, p.2)) := by
  classical
  haveI : Finite K.Ray := (PreConeComplex.isRegular_iff.1 K.isRegular).2.1
  haveI : Fintype (K.rays c₀) := Fintype.ofFinite _
  have hσmem : σ ∈ (B.fan c₀).cones := (ConeComplex.Cobordism.isCircuit_iff.1 hσ).1.1
  have hsalη : (η : ConvexCone ℝ ((K.rays c₀ → ℝ) × ℝ)).Salient :=
    ((B.fan c₀).isToricCone hη).salient
  have hsalσ : (σ : ConvexCone ℝ ((K.rays c₀ → ℝ) × ℝ)).Salient :=
    ((B.fan c₀).isToricCone hσmem).salient
  haveI : Finite (ToricRay η) := ToricRay.finite_of_fg ((B.fan c₀).isToricCone hη).fg
  haveI : Fintype (ToricRay η) := Fintype.ofFinite _
  haveI : Finite (ToricRay σ) := ToricRay.finite_of_fg ((B.fan c₀).isToricCone hσmem).fg
  haveI : Fintype (ToricRay σ) := Fintype.ofFinite _
  choose gen hgen using fun i : ToricRay η => exists_mem_toricRay_ne_zero i
  obtain ⟨n, hn⟩ := linkMult_exists_primGen hη hηs hsalη hgen
  obtain ⟨t0, ht0supp, ht0ne, ht0sum, ht0uniq⟩ :=
    linkMult_exists_unique_relation hσmem hη hηs hsalη hdσ hσ hface hgen
  obtain ⟨ρ0, hρ0⟩ := linkMult_exists_rayGen_mem hη hηs hsalη hdσ hface hgen
  set S0 : Set (ToricRay η) := {ρ | gen ρ ∈ σ} with hS0def
  have hσeq' : σ = faceOfRays η S0 := linkMult_face_eq_faceOfRays hηs hsalη hface hgen
  have hunion : ∀ x : ToricRay η, gen x ∈ σ →
      (S0 \ {x}) ∪ S0ᶜ = {ρ | ρ ≠ x} := by
    intro x hxS
    ext ρ
    constructor
    · rintro (⟨-, hρ⟩ | hρ)
      · exact fun hreq => hρ (Set.mem_singleton_iff.2 hreq)
      · intro hreq
        subst hreq
        exact hρ hxS
    · intro hρ
      by_cases hρS : ρ ∈ S0
      · exact Or.inl ⟨hρS, fun hmem => hρ (Set.mem_singleton_iff.1 hmem)⟩
      · exact Or.inr hρS
  have hprojx_mem : ∀ (T : Set (ToricRay η)) (x : ToricRay η), gen x ∈ σ → x ∈ T →
      (∀ ρ ∉ T, t0 ρ = 0) →
      (gen x).1 ∈ Submodule.span ℝ ((fun ρ => (gen ρ).1) '' (T \ {x})) := by
    intro T x hxσ hxT hsuppT
    have htx : t0 x ≠ 0 := ht0ne x hxσ
    set G : ToricRay η → ℝ := fun ρ => if ρ = x then 0 else t0 ρ with hGdef
    have hGzero : ∀ ρ ∉ (T \ {x} : Set (ToricRay η)), G ρ = 0 := by
      intro ρ hρ
      by_cases hρx : ρ = x
      · subst hρx
        simp [hGdef]
      · have hρT : ρ ∉ T := fun hρT => hρ ⟨hρT, fun hmem => hρx (Set.mem_singleton_iff.1 hmem)⟩
        simp only [hGdef, if_neg hρx]
        exact hsuppT ρ hρT
    have hGsum : (∑ ρ, G ρ • (gen ρ).1) ∈
        Submodule.span ℝ ((fun ρ => (gen ρ).1) '' (T \ {x})) := by
      rw [linkMult_sum_eq_sum_subtype_of_support (v := fun ρ => (gen ρ).1) hGzero]
      exact Submodule.sum_mem _ (fun ρ _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨ρ.1, ρ.2, rfl⟩))
    have hsplit : (∑ ρ, t0 ρ • (gen ρ).1) =
        t0 x • (gen x).1 + ∑ ρ, G ρ • (gen ρ).1 := by
      have hterm : ∀ ρ : ToricRay η, t0 ρ • (gen ρ).1 =
          G ρ • (gen ρ).1 + (if ρ = x then t0 x • (gen x).1 else 0) := by
        intro ρ
        by_cases hρx : ρ = x
        · subst hρx
          simp only [hGdef, if_pos rfl, if_true, zero_smul, zero_add]
        · simp only [hGdef, if_neg hρx, add_zero]
      calc (∑ ρ, t0 ρ • (gen ρ).1)
          = ∑ ρ, (G ρ • (gen ρ).1 + (if ρ = x then t0 x • (gen x).1 else 0)) :=
            Finset.sum_congr rfl (fun ρ _ => hterm ρ)
        _ = (∑ ρ, G ρ • (gen ρ).1) + ∑ ρ, (if ρ = x then t0 x • (gen x).1 else 0) :=
            Finset.sum_add_distrib
        _ = (∑ ρ, G ρ • (gen ρ).1) + t0 x • (gen x).1 := by simp
        _ = t0 x • (gen x).1 + ∑ ρ, G ρ • (gen ρ).1 := add_comm _ _
    have htxproj : t0 x • (gen x).1 ∈
        Submodule.span ℝ ((fun ρ => (gen ρ).1) '' (T \ {x})) := by
      have heq : t0 x • (gen x).1 = -(∑ ρ, G ρ • (gen ρ).1) := by
        have h0 := ht0sum
        rw [hsplit] at h0
        exact eq_neg_of_add_eq_zero_left h0
      rw [heq]
      exact Submodule.neg_mem _ hGsum
    have hρeq : (gen x).1 = (t0 x)⁻¹ • (t0 x • (gen x).1) := by
      rw [smul_smul, inv_mul_cancel₀ htx, one_smul]
    rw [hρeq]
    exact Submodule.smul_mem _ _ htxproj
  have hspanS0 : ∀ x : ToricRay η, gen x ∈ σ →
      Submodule.span ℝ ((fun ρ => (gen ρ).1) '' (S0 \ {x})) =
        Submodule.span ℝ ((fun ρ => (gen ρ).1) '' S0) := by
    intro x hx
    apply le_antisymm (Submodule.span_mono (Set.image_mono Set.diff_subset))
    rw [Submodule.span_le]
    rintro _ ⟨ρ, hρ, rfl⟩
    show (gen ρ).1 ∈ Submodule.span ℝ ((fun ρ => (gen ρ).1) '' (S0 \ {x}))
    by_cases hρx : ρ = x
    · subst hρx
      exact hprojx_mem S0 ρ hx (by exact hx) (fun ρ' hρ' => ht0supp ρ' hρ')
    · exact Submodule.subset_span ⟨ρ, ⟨hρ, fun hmem => hρx (Set.mem_singleton_iff.1 hmem)⟩, rfl⟩
  have hspanUniv : ∀ x : ToricRay η, gen x ∈ σ →
      Submodule.span ℝ ((fun ρ : ToricRay η => (gen ρ).1) '' {ρ | ρ ≠ x}) =
        Submodule.span ℝ ((fun ρ : ToricRay η => (gen ρ).1) '' Set.univ) := by
    intro x hx
    rw [show ({ρ : ToricRay η | ρ ≠ x}) = Set.univ \ {x} from by ext ρ; simp]
    apply le_antisymm (Submodule.span_mono (Set.image_mono (fun ρ _ => Set.mem_univ ρ)))
    rw [Submodule.span_le]
    rintro _ ⟨ρ, -, rfl⟩
    show (gen ρ).1 ∈ Submodule.span ℝ ((fun ρ : ToricRay η => (gen ρ).1) '' (Set.univ \ {x}))
    by_cases hρx : ρ = x
    · subst hρx
      exact hprojx_mem Set.univ ρ hx (Set.mem_univ ρ)
        (fun ρ' hρ' => absurd (Set.mem_univ ρ') hρ')
    · exact Submodule.subset_span ⟨ρ, ⟨Set.mem_univ ρ, hρx⟩, rfl⟩
  set e : ℕ := ((Submodule.span ℝ ((fun ρ : ToricRay η => (gen ρ).1) '' S0)).toAddSubgroup.comap
      (K.cellLattice c₀) ⊔ AddSubgroup.closure (n '' S0ᶜ)).relIndex
      ((Submodule.span ℝ ((fun ρ : ToricRay η => (gen ρ).1) '' Set.univ)).toAddSubgroup.comap
        (K.cellLattice c₀)) with hedef
  have hγσ_of : ∀ (γ : PointedCone ℝ ((K.rays c₀ → ℝ) × ℝ)) (x : ToricRay η),
      γ = faceOfRays η {ρ | ρ ≠ x} → γ ⊓ σ = faceOfRays η (S0 \ {x}) := by
    intro γ x hγeq
    have hseteq : {ρ : ToricRay η | ρ ≠ x} ∩ S0 = S0 \ {x} := by
      ext ρ
      exact and_comm
    rw [hγeq, hσeq', linkMult_faceOfRays_eq_hull _ hsalη hgen, linkMult_faceOfRays_eq_hull _ hsalη hgen,
      hull_image_inf_of_linearIndependent
        (linearIndependent_rayGen_of_isSimplicial hηs hsalη hgen),
      linkMult_faceOfRays_eq_hull _ hsalη hgen, hseteq]
  have hmul : ∀ γ : PointedCone ℝ ((K.rays c₀ → ℝ) × ℝ),
      Maximal (fun γ => γ.IsFaceOf η ∧ ¬ IsPiDependent γ) γ →
      piMultiplicity (K.cellLattice c₀) γ =
        e * piMultiplicity (K.cellLattice c₀) (γ ⊓ σ) := by
    intro γ hγmax
    obtain ⟨hγface, hγindep⟩ := hγmax.1
    obtain ⟨x, hxS, hγeq⟩ :=
      (linkMult_maximal_eta_iff hσmem hη hηs hsalη hdσ hσ hface γ hgen).1 hγmax
    have hγA : ¬ IsPiDependent (faceOfRays η {ρ | ρ ≠ x}) := hγeq.symm ▸ hγindep
    have hident := linkMult_piMultiplicity_eq_mul hηs hsalη hgen n hn σ {ρ | ρ ≠ x} hγA
    have hset1 : {ρ : ToricRay η | ρ ≠ x} ∩ {ρ | gen ρ ∈ σ} = S0 \ {x} := by
      ext ρ
      exact and_comm
    have hset2 : {ρ : ToricRay η | ρ ≠ x} ∩ {ρ | gen ρ ∈ σ}ᶜ = S0ᶜ := by
      ext ρ
      constructor
      · intro h
        exact h.2
      · intro hρ
        refine ⟨?_, hρ⟩
        intro hreq
        subst hreq
        exact hρ hxS
    rw [hγσ_of γ x hγeq, hγeq, hident, hset1, hset2]
    congr 1
    rw [hspanS0 x hxS, hspanUniv x hxS, hedef]
  have hepos : 0 < e := by
    have hmax0 : Maximal (fun γ => γ.IsFaceOf η ∧ ¬ IsPiDependent γ)
        (faceOfRays η {ρ | ρ ≠ ρ0}) :=
      (linkMult_maximal_eta_iff hσmem hη hηs hsalη hdσ hσ hface _ hgen).2 ⟨ρ0, hρ0, rfl⟩
    have hposγ := linkMult_piMultiplicity_pos hηs hsalη hgen n hn _
      (hmax0.1.2)
    rw [hmul _ hmax0] at hposγ
    by_cases he : e = 0
    · rw [he, zero_mul] at hposγ
      exact (lt_irrefl 0 hposγ).elim
    · exact Nat.pos_of_ne_zero he
  refine ⟨e, hepos, ?_, ?_⟩
  · intro γ hγmax
    obtain ⟨x, hxS, hγeq⟩ :=
      (linkMult_maximal_eta_iff hσmem hη hηs hsalη hdσ hσ hface γ hgen).1 hγmax
    obtain ⟨ν, hνeq, hνface, hνdisj, hνmax, hνuniq⟩ :=
      linkMult_complement hη hηs hsalη hface hgen
    rw [← hS0def] at hνeq
    have hτmax : Maximal (fun γ => γ.IsFaceOf σ ∧ ¬ IsPiDependent γ)
        (faceOfRays η (S0 \ {x})) :=
      (linkMult_maximal_sigma_iff hσmem hη hηs hsalη hdσ hσ hface _ hgen).2 ⟨x, hxS, rfl⟩
    refine ⟨faceOfRays η (S0 \ {x}), ν, hτmax.1.1, hτmax.1.2, hτmax, hνmax, hνuniq, ?_, ?_⟩
    · rw [hγeq, hνeq, linkMult_span_faceOfRays _ hsalη hgen, linkMult_span_faceOfRays _ hsalη hgen,
        linkMult_span_faceOfRays _ hsalη hgen, ← hunion x hxS, Set.image_union,
        Submodule.span_union]
    · rw [hmul γ hγmax, hγσ_of γ x hγeq]
  · have hdη : IsPiDependent η := by
      rw [isPiDependent_iff] at hdσ ⊢
      intro hinjη
      exact hdσ (hinjη.mono hface.le)
    have hminσ : Minimal (fun τ => τ.IsFaceOf σ ∧ IsPiDependent τ) σ := by
      refine ⟨⟨PointedCone.IsFaceOf.refl σ, hdσ⟩, ?_⟩
      intro τ hτ hle
      obtain ⟨hτface, hτdep⟩ := hτ
      exact (ConeComplex.Cobordism.isCircuit_iff.1 hσ).2
        ⟨(B.fan c₀).mem_of_isFaceOf hσmem hτface, hτdep⟩ hle
    have hcircσ : σ = piCircuit σ hσs hdσ := eq_piCircuit hσs hdσ hminσ
    have hminη : Minimal (fun τ => τ.IsFaceOf η ∧ IsPiDependent τ) σ := by
      refine ⟨⟨hface, hdσ⟩, ?_⟩
      intro τ hτ hle
      obtain ⟨hτface, hτdep⟩ := hτ
      have hτfaceσ : τ.IsFaceOf σ := linkMult_isFaceOf_sigma_of_le hface hτface hle
      exact (ConeComplex.Cobordism.isCircuit_iff.1 hσ).2
        ⟨(B.fan c₀).mem_of_isFaceOf hσmem hτfaceσ, hτdep⟩ hle
    have hcircη : σ = piCircuit η hηs hdη := eq_piCircuit hηs hdη hminη
    have hfinrank : Module.finrank ℝ
          (Submodule.span ℝ (piCircuit η hηs hdη : Set ((K.rays c₀ → ℝ) × ℝ))) =
        Module.finrank ℝ (Submodule.span ℝ (piCircuit σ hσs hdσ : Set ((K.rays c₀ → ℝ) × ℝ))) := by
      rw [← hcircη, ← hcircσ]
    have hfinη : (piMultiplicity (K.cellLattice c₀) ''
        {γ | γ.IsFaceOf η ∧ ¬ IsPiDependent γ}).Finite := by
      refine Set.Finite.subset (Set.finite_range
        (fun B : Set (ToricRay η) => piMultiplicity (K.cellLattice c₀) (faceOfRays η B))) ?_
      rintro _ ⟨γ, ⟨hγface, -⟩, rfl⟩
      exact ⟨{ρ | gen ρ ∈ γ},
        (congrArg _ (linkMult_face_eq_faceOfRays hηs hsalη hγface hgen)).symm⟩
    have hfinσ : (piMultiplicity (K.cellLattice c₀) ''
        {γ | γ.IsFaceOf σ ∧ ¬ IsPiDependent γ}).Finite := by
      refine Set.Finite.subset (Set.finite_range
        (fun B : Set (ToricRay η) => piMultiplicity (K.cellLattice c₀) (faceOfRays η B))) ?_
      rintro _ ⟨γ, ⟨hγface, -⟩, rfl⟩
      exact ⟨{ρ | gen ρ ∈ γ},
        (congrArg _ (linkMult_face_eq_faceOfRays hηs hsalη
          (isFaceOf_trans hγface hface) hgen)).symm⟩
    have htop : piTopMultiplicity (K.cellLattice c₀) η =
        e * piTopMultiplicity (K.cellLattice c₀) σ := by
      rw [piTopMultiplicity_def, piTopMultiplicity_def]
      apply le_antisymm
      · apply csSup_le
        · exact ⟨piMultiplicity (K.cellLattice c₀) (faceOfRays η {ρ | ρ ≠ ρ0}),
            ⟨faceOfRays η {ρ | ρ ≠ ρ0},
              ⟨faceOfRays_isFaceOf hηs hsalη _,
                ((linkMult_maximal_eta_iff hσmem hη hηs hsalη hdσ hσ hface _ hgen).2
                  ⟨ρ0, hρ0, rfl⟩).1.2⟩, rfl⟩⟩
        · rintro _ ⟨γ, ⟨hγface, hγindep⟩, rfl⟩
          have hγeq : γ = faceOfRays η {ρ : ToricRay η | gen ρ ∈ γ} :=
            linkMult_face_eq_faceOfRays hηs hsalη hγface hgen
          have hγA : ¬ IsPiDependent (faceOfRays η {ρ : ToricRay η | gen ρ ∈ γ}) := by
            rw [← hγeq]
            exact hγindep
          have hnotsub : ¬ (S0 ⊆ {ρ : ToricRay η | gen ρ ∈ γ}) := by
            refine linkMult_not_subset_of_piIndep (A := {ρ : ToricRay η | gen ρ ∈ γ})
              hσmem hη hηs hsalη hdσ hσ hface ?_ hgen
            rw [← hγeq]
            exact hγindep
          obtain ⟨x, hxS, hxγ⟩ := Set.not_subset.1 hnotsub
          have hmaxηx : Maximal (fun γ => γ.IsFaceOf η ∧ ¬ IsPiDependent γ)
              (faceOfRays η {ρ | ρ ≠ x}) :=
            (linkMult_maximal_eta_iff hσmem hη hηs hsalη hdσ hσ hface _ hgen).2 ⟨x, hxS, rfl⟩
          have hleγ : piMultiplicity (K.cellLattice c₀) γ ≤
              piMultiplicity (K.cellLattice c₀) (faceOfRays η {ρ | ρ ≠ x}) := by
            rw [hγeq]
            exact linkMult_piMultiplicity_mono hηs hsalη hgen n hn
              (fun ρ hρ hρx => hxγ (hρx ▸ hρ)) hγA hmaxηx.1.2
          have hτle : piMultiplicity (K.cellLattice c₀) (faceOfRays η (S0 \ {x})) ≤
              sSup (piMultiplicity (K.cellLattice c₀) ''
                {γ | γ.IsFaceOf σ ∧ ¬ IsPiDependent γ}) :=
            le_csSup hfinσ.bddAbove
              ⟨faceOfRays η (S0 \ {x}),
                ((linkMult_maximal_sigma_iff hσmem hη hηs hsalη hdσ hσ hface _ hgen).2
                  ⟨x, hxS, rfl⟩).1, rfl⟩
          calc piMultiplicity (K.cellLattice c₀) γ
              ≤ piMultiplicity (K.cellLattice c₀) (faceOfRays η {ρ | ρ ≠ x}) := hleγ
            _ = e * piMultiplicity (K.cellLattice c₀) (faceOfRays η (S0 \ {x})) := by
                rw [hmul _ hmaxηx, hγσ_of _ x rfl]
            _ ≤ e * sSup (piMultiplicity (K.cellLattice c₀) ''
                  {γ | γ.IsFaceOf σ ∧ ¬ IsPiDependent γ}) :=
                Nat.mul_le_mul le_rfl hτle
      · have hnonemptyσ : (piMultiplicity (K.cellLattice c₀) ''
            {γ | γ.IsFaceOf σ ∧ ¬ IsPiDependent γ}).Nonempty :=
          ⟨piMultiplicity (K.cellLattice c₀) (faceOfRays η (S0 \ {ρ0})),
            ⟨faceOfRays η (S0 \ {ρ0}),
              ((linkMult_maximal_sigma_iff hσmem hη hηs hsalη hdσ hσ hface _ hgen).2
                ⟨ρ0, hρ0, rfl⟩).1, rfl⟩⟩
        obtain ⟨τ0, ⟨hτ0face, hτ0indep⟩, hτ0eq⟩ :=
          Nat.sSup_mem hnonemptyσ hfinσ.bddAbove
        have hτ0faceη : τ0.IsFaceOf η := isFaceOf_trans hτ0face hface
        have hτ0eq' : τ0 = faceOfRays η {ρ : ToricRay η | gen ρ ∈ τ0} :=
          linkMult_face_eq_faceOfRays hηs hsalη hτ0faceη hgen
        have hBsub : {ρ : ToricRay η | gen ρ ∈ τ0} ⊆ S0 :=
          fun ρ hρ => hτ0face.le hρ
        have hBne : {ρ : ToricRay η | gen ρ ∈ τ0} ≠ S0 := by
          intro heq
          apply hτ0indep
          rw [hτ0eq', heq, ← hσeq']
          exact hdσ
        obtain ⟨x, hxS, hxτ⟩ := Set.not_subset.1 (fun hsub => hBne (le_antisymm hBsub hsub))
        have hτ0A : ¬ IsPiDependent (faceOfRays η {ρ : ToricRay η | gen ρ ∈ τ0}) := by
          rw [← hτ0eq']
          exact hτ0indep
        have hτle : piMultiplicity (K.cellLattice c₀) τ0 ≤
            piMultiplicity (K.cellLattice c₀) (faceOfRays η (S0 \ {x})) := by
          rw [hτ0eq']
          exact linkMult_piMultiplicity_mono hηs hsalη hgen n hn
            (fun ρ hρ => ⟨hBsub hρ, fun hmem => hxτ (Set.mem_singleton_iff.1 hmem ▸ hρ)⟩)
            hτ0A
            (((linkMult_maximal_sigma_iff hσmem hη hηs hsalη hdσ hσ hface _ hgen).2
              ⟨x, hxS, rfl⟩).1.2)
        have hmaxηx : Maximal (fun γ => γ.IsFaceOf η ∧ ¬ IsPiDependent γ)
            (faceOfRays η {ρ | ρ ≠ x}) :=
          (linkMult_maximal_eta_iff hσmem hη hηs hsalη hdσ hσ hface _ hgen).2 ⟨x, hxS, rfl⟩
        have hγxle : piMultiplicity (K.cellLattice c₀) (faceOfRays η {ρ | ρ ≠ x}) ≤
            sSup (piMultiplicity (K.cellLattice c₀) ''
              {γ | γ.IsFaceOf η ∧ ¬ IsPiDependent γ}) :=
          le_csSup hfinη.bddAbove ⟨faceOfRays η {ρ | ρ ≠ x}, hmaxηx.1, rfl⟩
        calc e * sSup (piMultiplicity (K.cellLattice c₀) ''
                {γ | γ.IsFaceOf σ ∧ ¬ IsPiDependent γ})
            = e * piMultiplicity (K.cellLattice c₀) τ0 := by rw [← hτ0eq]
          _ ≤ e * piMultiplicity (K.cellLattice c₀) (faceOfRays η (S0 \ {x})) :=
              Nat.mul_le_mul le_rfl hτle
          _ = piMultiplicity (K.cellLattice c₀) (faceOfRays η {ρ | ρ ≠ x}) := by
              rw [hmul _ hmaxηx, hγσ_of _ x rfl]
          _ ≤ sSup (piMultiplicity (K.cellLattice c₀) ''
                {γ | γ.IsFaceOf η ∧ ¬ IsPiDependent γ}) := hγxle
    have hcount : piTopCount (K.cellLattice c₀) η =
        piTopCount (K.cellLattice c₀) σ := by
      rw [piTopCount_def, piTopCount_def, htop]
      have himage : (fun γ => γ ⊓ σ) ''
            {γ | Maximal (fun γ => γ.IsFaceOf η ∧ ¬ IsPiDependent γ) γ ∧
              piMultiplicity (K.cellLattice c₀) γ =
                e * piTopMultiplicity (K.cellLattice c₀) σ} =
          {δ | Maximal (fun γ => γ.IsFaceOf σ ∧ ¬ IsPiDependent γ) δ ∧
            piMultiplicity (K.cellLattice c₀) δ =
              piTopMultiplicity (K.cellLattice c₀) σ} := by
        ext δ
        constructor
        · rintro ⟨γ, ⟨hγmax, hγtop⟩, rfl⟩
          obtain ⟨x, hxS, hγeq⟩ :=
            (linkMult_maximal_eta_iff hσmem hη hηs hsalη hdσ hσ hface γ hgen).1 hγmax
          dsimp only
          rw [hγσ_of γ x hγeq]
          refine ⟨(linkMult_maximal_sigma_iff hσmem hη hηs hsalη hdσ hσ hface _ hgen).2
            ⟨x, hxS, rfl⟩, ?_⟩
          have h1 := hmul γ hγmax
          rw [hγσ_of γ x hγeq] at h1
          exact mul_left_cancel₀ hepos.ne' (h1.symm.trans hγtop)
        · rintro ⟨hδmax, hδtop⟩
          obtain ⟨x, hxS, hδeq⟩ :=
            (linkMult_maximal_sigma_iff hσmem hη hηs hsalη hdσ hσ hface δ hgen).1 hδmax
          have hmaxηx : Maximal (fun γ => γ.IsFaceOf η ∧ ¬ IsPiDependent γ)
              (faceOfRays η {ρ | ρ ≠ x}) :=
            (linkMult_maximal_eta_iff hσmem hη hηs hsalη hdσ hσ hface _ hgen).2 ⟨x, hxS, rfl⟩
          refine ⟨faceOfRays η {ρ | ρ ≠ x}, ⟨hmaxηx, ?_⟩, ?_⟩
          · rw [hmul _ hmaxηx, hγσ_of _ x rfl, ← hδeq, hδtop]
          · dsimp only
            rw [hγσ_of _ x rfl, hδeq]
      have hinj : Set.InjOn (fun γ => γ ⊓ σ)
          {γ | Maximal (fun γ => γ.IsFaceOf η ∧ ¬ IsPiDependent γ) γ ∧
            piMultiplicity (K.cellLattice c₀) γ =
              e * piTopMultiplicity (K.cellLattice c₀) σ} := by
        intro γ1 hγ1 γ2 hγ2 heq
        have key : ∀ γ ∈ {γ | Maximal (fun γ => γ.IsFaceOf η ∧ ¬ IsPiDependent γ) γ ∧
              piMultiplicity (K.cellLattice c₀) γ =
                e * piTopMultiplicity (K.cellLattice c₀) σ},
            faceOfRays η ({ρ : ToricRay η | gen ρ ∈ (γ ⊓ σ)} ∪ S0ᶜ) = γ := by
          intro γ hγm
          obtain ⟨x, hxS, hγeq⟩ :=
            (linkMult_maximal_eta_iff hσmem hη hηs hsalη hdσ hσ hface γ hgen).1 hγm.1
          rw [hγσ_of γ x hγeq]
          have hrays : {ρ : ToricRay η | gen ρ ∈ faceOfRays η (S0 \ {x})} =
              S0 \ {x} := by
            ext ρ
            exact rayGen_mem_faceOfRays_iff hηs hsalη (S0 \ {x}) ρ hgen
          rw [hrays, hunion x hxS, hγeq]
        have e1 := key γ1 hγ1
        have e2 := key γ2 hγ2
        have heq' : γ1 ⊓ σ = γ2 ⊓ σ := heq
        rw [← e1, ← e2, heq']
      rw [← himage, Set.InjOn.ncard_image hinj]
    rw [conePiProfile_of_isPiDependent hηs hdη, conePiProfile_of_isPiDependent hσs hdσ]
    dsimp only []
    simp only [ofLex_toLex]
    rw [htop, hcount, hfinrank]

end HodgeAtoms
