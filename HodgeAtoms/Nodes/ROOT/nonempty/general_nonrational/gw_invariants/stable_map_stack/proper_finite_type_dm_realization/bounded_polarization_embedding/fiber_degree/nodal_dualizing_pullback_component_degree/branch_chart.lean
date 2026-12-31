module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.AlgebraicGeometry.PullbackCarrier
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Purity.GlobalPurity
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

namespace HodgeAtoms

universe u

/-- Let `ν : N → D` be an open immersion over the open subset `V` of `D`, with `N` integral and
smooth over a field, and let `t : T → D` be étale. Points `y` of `N` and `w` of `T` over the same
point of `D` lie under a point `z` of an integral scheme `Z` that is étale over `N` and maps to
`T` over `D` by an open immersion over `V`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.branch_chart"]
theorem exists_integral_etale_branch_chart {K : Type u} [Field K] {D N T : Scheme.{u}}
    (ρ : D ⟶ Spec (CommRingCat.of K)) (ν : N ⟶ D) [IsIntegral N] [Smooth (ν ≫ ρ)]
    (V : D.Opens) [IsOpenImmersion ((ν ⁻¹ᵁ V).ι ≫ ν)]
    (t : T ⟶ D) [Etale t] (y : N) (w : T) (hyw : ν y = t w) :
    ∃ (Z : Scheme.{u}) (_ : IsIntegral Z) (p : Z ⟶ N) (_ : Etale p) (q : Z ⟶ T) (z : Z),
      p ≫ ν = q ≫ t ∧ p z = y ∧ q z = w ∧ p (genericPoint Z) = genericPoint N ∧
        IsOpenImmersion ((p ⁻¹ᵁ (ν ⁻¹ᵁ V)).ι ≫ q) := by
  have hopenRange : ∀ {X Y : Scheme.{u}} (f : X ⟶ Y) [Etale f], IsOpen (Set.range f) := by
    intro X Y f _
    have : Smooth f := inferInstance
    have : Flat f := inferInstance
    have : LocallyOfFinitePresentation f := inferInstance
    have : UniversallyOpen f := UniversallyOpen.of_flat f
    exact f.isOpenMap.isOpen_range
  let P := pullback ν t
  let p₀ : P ⟶ N := pullback.fst ν t
  let q₀ : P ⟶ T := pullback.snd ν t
  obtain ⟨z₀, hz₀, hw₀⟩ := Scheme.Pullback.exists_preimage_pullback y w hyw
  have hp₀ : Etale p₀ := inferInstance
  have hsm : Smooth (p₀ ≫ ν ≫ ρ) := inferInstance
  obtain ⟨O, hO, hzO, hirr⟩ :=
    Stacks.AlgebraicGeometry.exists_isOpen_isIrreducible_of_smooth (p₀ ≫ ν ≫ ρ) z₀
  let U : P.Opens := ⟨O, hO⟩
  have hred : IsReduced P := Scheme.Hom.isReduced_of_smooth (p₀ ≫ ν ≫ ρ)
  have hUirr : IrreducibleSpace U.toScheme := isIrreducible_iff_irreducibleSpace.mp hirr
  have hUint : IsIntegral U.toScheme := isIntegral_of_irreducibleSpace_of_isReduced _
  let p : U.toScheme ⟶ N := U.ι ≫ p₀
  have hp : Etale p := inferInstance
  -- the part of the fibre product over `V` is a base change of an open immersion
  have hsq : IsPullback (p₀ ∣_ (ν ⁻¹ᵁ V)) ((p₀ ⁻¹ᵁ (ν ⁻¹ᵁ V)).ι ≫ q₀) ((ν ⁻¹ᵁ V).ι ≫ ν) t :=
    (isPullback_morphismRestrict p₀ (ν ⁻¹ᵁ V)).paste_vert (IsPullback.of_hasPullback ν t)
  have hopen : IsOpenImmersion ((p₀ ⁻¹ᵁ (ν ⁻¹ᵁ V)).ι ≫ q₀) :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) hsq inferInstance
  have hopen' : IsOpenImmersion ((p ⁻¹ᵁ (ν ⁻¹ᵁ V)).ι ≫ U.ι ≫ q₀) := by
    have hr : Set.range ((p ⁻¹ᵁ (ν ⁻¹ᵁ V)).ι ≫ U.ι) ⊆ Set.range (p₀ ⁻¹ᵁ (ν ⁻¹ᵁ V)).ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨x, rfl⟩
      exact x.2
    let k := IsOpenImmersion.lift (p₀ ⁻¹ᵁ (ν ⁻¹ᵁ V)).ι ((p ⁻¹ᵁ (ν ⁻¹ᵁ V)).ι ≫ U.ι) hr
    have hk : k ≫ (p₀ ⁻¹ᵁ (ν ⁻¹ᵁ V)).ι = (p ⁻¹ᵁ (ν ⁻¹ᵁ V)).ι ≫ U.ι :=
      IsOpenImmersion.lift_fac _ _ _
    have hkopen : IsOpenImmersion k := by
      have : IsOpenImmersion (k ≫ (p₀ ⁻¹ᵁ (ν ⁻¹ᵁ V)).ι) := by
        rw [hk]
        infer_instance
      exact IsOpenImmersion.of_comp k (p₀ ⁻¹ᵁ (ν ⁻¹ᵁ V)).ι
    rw [← Category.assoc, ← hk, Category.assoc]
    infer_instance
  -- étale maps are open, so the generic point goes to the generic point
  have hgen : p (genericPoint U.toScheme) = genericPoint N := by
    have hpo := hopenRange p
    have hmem : genericPoint N ∈ Set.range p :=
      ((genericPoint_spec N).mem_open_set_iff hpo).mpr
        ⟨p (genericPoint U.toScheme), trivial, ⟨_, rfl⟩⟩
    obtain ⟨x, hx⟩ := hmem
    have h₁ : p (genericPoint U.toScheme) ⤳ genericPoint N := by
      rw [← hx]
      exact (genericPoint_specializes x).map p.continuous
    exact (h₁.antisymm (genericPoint_specializes _)).eq
  exact ⟨U.toScheme, hUint, p, hp, U.ι ≫ q₀, ⟨z₀, hzO⟩, by
    simp only [p, Category.assoc]
    rw [pullback.condition], hz₀, hw₀, hgen, hopen'⟩

end HodgeAtoms
