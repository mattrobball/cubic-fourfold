module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.shape
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.nodal_virtual_class_finite_locally_free_push_pull
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.flags
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.shape_orbit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.key_multiplicity

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical

namespace HodgeAtoms


set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

open CategoryTheory.Limits Finset
open scoped Bicategory Pseudofunctor.StrongTrans
local notation "S" => Spec (CommRingCat.of ℂ)

/-- Descent for the part of the ordering cover carrying one prescribed key.
The factorial normalization gives the reciprocal number of distinct shapes,
including when the stabilizer permutes indistinguishable branches. -/
theorem bigJFixed_shape_push_pull (Y F : SmoothProjectiveComplexVariety)
    (i : F.over ⟶ Y.over) [IsClosedImmersion i.left] {m s : ℕ}
    (G : MarkedMapObject Y.over.hom (𝟙 S) (m+1))
    (e : effectiveNumericalCurveClasses F.over.hom)
    (σ : Fin m → Fin s) (d : Fin s → effectiveNumericalCurveClasses Y.over.hom)
    (h : IsBigJFixedShape Y F i G ⟨s,e,σ,d⟩)
    (K : Finset (Σ t : ℕ, effectiveNumericalCurveClasses F.over.hom × (Fin m → Fin t) ×
      (Fin t → effectiveNumericalCurveClasses Y.over.hom)))
    (hK : ∀ z, z ∈ K ↔ IsBigJFixedShape Y F i G z) :
    let key := fun π : Equiv.Perm (Fin s) =>
      (⟨s,e,π ∘ σ,d ∘ π.symm⟩ : Σ t : ℕ, effectiveNumericalCurveClasses F.over.hom ×
        (Fin m → Fin t) × (Fin t → effectiveNumericalCurveClasses Y.over.hom))
    ∀ g ∈ K,
    let I := ↥(univ.filter fun π => key π = g)
    ∀ {B Z : StackOver S} (hB : IsSeparatedDMFiniteType B) (hZ : IsSeparatedDMFiniteType Z)
      (q : StackOver.Hom B Z) {U : Scheme.{0}}
      (p : StackInGroupoids.Hom (schemeStack U) Z.X),
      IsRepresentableWith (HoldsViaSome @Etale) p →
      IsRepresentableWith (HoldsViaSome @Surjective) p →
      ∀ R : SpaceRep q.left p,
        Nonempty (Over.mk (yoneda.map (Sigma.desc fun _ : I => 𝟙 U)) ≅ Over.mk R.toBase) →
        ∃ (hp : IsProperMorphismDMStacks hB hZ q) (hf : IsFlatMorphismDMStacks q.left)
          (hd : IsPureRelativeDimensionDMStacks q.left 0),
        ∀ (k : ℤ) (a : rationalChowGroup Z.X k),
          ((s.factorial : ℚ)⁻¹) • rationalChowReindex (X := Z.X) (Int.add_zero k)
            (chowProperPushforward ℂ (k + ((0 : ℕ) : ℤ)) hB hZ q hp
              (rationalChowFlatPullback hB hZ q hf 0 hd k a)) = (K.card : ℚ)⁻¹ • a := by
  intro key g hg I B Z hB hZ q U p hp hs R hR
  obtain ⟨proper,flat,pure,fin⟩ := bigJFixed_flags_of_fintype hB hZ q I p hp hs R hR
  refine ⟨proper,flat,pure,?_⟩
  have hc : K.card * Fintype.card I = s.factorial := by
    as_aux_lemma =>
      have count {C Γ : Type} (e₀ : C) (d₀ : Fin s → Γ)
          (K₀ : Finset (Σ t : ℕ, C × (Fin m → Fin t) × (Fin t → Γ)))
          (g₀) (hg₀ : g₀ ∈ K₀) :
          let k := fun π : Equiv.Perm (Fin s) =>
            (⟨s,e₀,π ∘ σ,d₀ ∘ π.symm⟩ : Σ t : ℕ, C × (Fin m → Fin t) × (Fin t → Γ))
          (∀ z, z ∈ K₀ ↔ ∃ π, z = k π) →
          K₀.card * (univ.filter fun π => k π = g₀).card = s.factorial := by
        intro k hk
        have eq : K₀ = univ.image k := by
          ext z
          rw [hk, mem_image]
          exact ⟨fun ⟨π,hπ⟩ => ⟨π,mem_univ _,hπ.symm⟩,fun ⟨π,_,hπ⟩ => ⟨π,hπ.symm⟩⟩
        subst K₀
        exact (bigJFixed_key_multiplicity e₀ σ d₀ g₀ hg₀).1
      dsimp only [I]
      rw [Fintype.card_coe]
      have hc₀ := count e d K g hg fun z => (hK z).trans (bigJFixed_shape_orbit Y F i G e σ d h z)
      refine Eq.trans (congrArg (K.card * ·) (congrArg Finset.card ?_)) hc₀
      exact congrArg (fun dec => @Finset.filter _ (fun π => key π = g) dec univ) (Subsingleton.elim _ _)
  have hc' : (K.card : ℚ) * (Fintype.card I : ℚ) = s.factorial := by exact_mod_cast hc
  have hne : (s.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero s
  have hn : (K.card : ℚ) ≠ 0 := left_ne_zero_of_mul (hc'.symm ▸ hne)
  intro k a
  rw [chowProperPushforward_flatPullback_of_finiteLocallyFree hB hZ q proper flat pure
    (Fintype.card I) fin k a, smul_smul]
  congr 1
  field_simp
  exact (mul_comm _ _).trans hc'

end HodgeAtoms
