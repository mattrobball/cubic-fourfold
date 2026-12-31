module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.exterior_derivative.wedge_algebra.fibre_wedge_eq_paired_wedge
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.pointwise_direct_sum
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.pointwise_type_pieces
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.AlmostComplexType
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.cup_type_additive.type_zero_eq_top
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.smooth_forms_of_type_pq_public.smoothKFormsToSmoothFormEquiv

@[expose] public section

open scoped ContDiff

open scoped Manifold

universe u v

noncomputable section

/-- The fibrewise wedge of smooth complex differential forms on a complex manifold preserves
bidegree. The smooth spaces and the pointwise type subspaces are the existing HodgeAtoms providers.
The bidegree assertion is the Tau Ceti lemma
`TauCeti.SmoothForm.IsOfType.wedgeWith`, the pointwise scaling assertion its reading on fibres. -/
@[blueprint "ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.cup_type_additive.wedge_type_additive"]
theorem wedge_type_additive
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (Y : Type v) [TopologicalSpace Y] [ChartedSpace E Y]
    [IsManifold 𝓘(ℂ, E) ⊤ Y]
    (p q r s : ℕ)
    (omega : (letI : IsManifold 𝓘(ℝ, E) ∞ Y := (HodgeAtoms.underlyingRealTangent (Module.finrank ℂ E) rfl Y).2.1; ((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E Y).typeForms p q).comap (HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := E) Y (p + q)).toLinearMap))
    (eta : (letI : IsManifold 𝓘(ℝ, E) ∞ Y := (HodgeAtoms.underlyingRealTangent (Module.finrank ℂ E) rfl Y).2.1; ((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E Y).typeForms r s).comap (HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := E) Y (r + s)).toLinearMap)) :
    ∃ w : ∀ k l : ℕ,
        (HodgeAtoms.smoothKForms (E := E) Y).1 k →ₗ[ℂ]
          (HodgeAtoms.smoothKForms (E := E) Y).1 l →ₗ[ℂ]
            (HodgeAtoms.smoothKForms (E := E) Y).1 (k + l),
      (∀ (k l : ℕ)
          (alpha : (HodgeAtoms.smoothKForms (E := E) Y).1 k)
          (beta : (HodgeAtoms.smoothKForms (E := E) Y).1 l) (y : Y),
        ((((w k l) alpha) beta : (HodgeAtoms.smoothKForms (E := E) Y).1 (k + l)) :
            ∀ y : Y, TangentSpace 𝓘(ℝ, E) y [⋀^Fin (k + l)]→L[ℝ] ℂ) y =
          (HodgeAtoms.fibreWedge E).1
            ((alpha : ∀ y : Y, TangentSpace 𝓘(ℝ, E) y [⋀^Fin k]→L[ℝ] ℂ) y)
            ((beta : ∀ y : Y, TangentSpace 𝓘(ℝ, E) y [⋀^Fin l]→L[ℝ] ℂ) y)) ∧
      let product : (HodgeAtoms.smoothKForms (E := E) Y).1 ((p + r) + (q + s)) :=
        Nat.add_add_add_comm p q r s ▸ ((w (p + q) (r + s)) omega eta)
      (product ∈ (letI : IsManifold 𝓘(ℝ, E) ∞ Y := (HodgeAtoms.underlyingRealTangent (Module.finrank ℂ E) rfl Y).2.1; ((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E Y).typeForms (p + r) (q + s)).comap (HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := E) Y ((p + r) + (q + s))).toLinearMap)) ∧
      (∀ (y : Y) (z : ℂ)
          (v : Fin ((p + r) + (q + s)) → TangentSpace 𝓘(ℝ, E) y),
        letI : Module ℂ (TangentSpace 𝓘(ℝ, E) y) :=
          (HodgeAtoms.underlyingRealTangent (Module.finrank ℂ E) rfl Y).1 y
        letI : FiniteDimensional ℂ (TangentSpace 𝓘(ℝ, E) y) :=
          ((HodgeAtoms.underlyingRealTangent (Module.finrank ℂ E) rfl Y).2.2.2 y).1
        (product.1 y).toAlternatingMap (fun i => z • v i) =
          z ^ (p + r) * star z ^ (q + s) * (product.1 y).toAlternatingMap v) ∧
      (letI : IsManifold 𝓘(ℝ, E) ∞ Y := (HodgeAtoms.underlyingRealTangent (Module.finrank ℂ E) rfl Y).2.1; ((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E Y).typeForms 0 0).comap (HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := E) Y (0 + 0)).toLinearMap) = ⊤ ∧
      ∃ one : (HodgeAtoms.smoothKForms (E := E) Y).1 0,
        one ∈ (letI : IsManifold 𝓘(ℝ, E) ∞ Y := (HodgeAtoms.underlyingRealTangent (Module.finrank ℂ E) rfl Y).2.1; ((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E Y).typeForms 0 0).comap (HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := E) Y (0 + 0)).toLinearMap) ∧
        ∀ y : Y,
          (one : ∀ y : Y, TangentSpace 𝓘(ℝ, E) y [⋀^Fin 0]→L[ℝ] ℂ) y =
            ContinuousAlternatingMap.constOfIsEmpty ℝ
              (TangentSpace 𝓘(ℝ, E) y) (Fin 0) (1 : ℂ) := by
  letI : IsManifold 𝓘(ℝ, E) ∞ Y :=
    (HodgeAtoms.underlyingRealTangent (Module.finrank ℂ E) rfl Y).2.1
  let forms := HodgeAtoms.smoothKForms (E := E) Y
  let w : ∀ k l : ℕ,
      (HodgeAtoms.smoothKForms (E := E) Y).1 k →ₗ[ℂ]
        (HodgeAtoms.smoothKForms (E := E) Y).1 l →ₗ[ℂ]
          (HodgeAtoms.smoothKForms (E := E) Y).1 (k + l) :=
    forms.2.2.2.2.2.choose
  have hw := forms.2.2.2.2.2.choose_spec
  let J := TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E Y
  let C := HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := E) Y
  -- the project wedge is the library wedge of the same two forms
  have hwedge : C _ (w (p + q) (r + s) omega eta) =
      TauCeti.SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ) (C _ omega.1) (C _ eta.1) := by
    apply Subtype.ext
    funext y
    rw [TauCeti.SmoothForm.coe_wedgeWith, TauCeti.RoughForm.wedgeWith_apply']
    exact (hw.1 (p + q) (r + s) omega eta y).trans (HodgeAtoms.fibreWedge_eq_pairedWedge E _ _)
  have htype : (C _ (w (p + q) (r + s) omega eta)).IsOfType J (p + r) (q + s) := by
    rw [hwedge]
    exact TauCeti.SmoothForm.IsOfType.wedgeWith (fun c a b => smul_mul_assoc c a b)
      (fun c a b => mul_smul_comm c a b) ((J.mem_typeForms p q _).1 omega.2)
      ((J.mem_typeForms r s _).1 eta.2)
  have hcast : ∀ (m : ℕ) (h : p + q + (r + s) = m)
      (x : (HodgeAtoms.smoothKForms (E := E) Y).1 (p + q + (r + s))),
      (C _ x).IsOfType J (p + r) (q + s) → (C m (h ▸ x)).IsOfType J (p + r) (q + s) := by
    rintro _ rfl x hx
    exact hx
  have hproduct1 := hcast _ (Nat.add_add_add_comm p q r s) _ htype
  have hzero := typeZeroEqTop (E := E) Y
  refine ⟨w, ?_, ?_, ?_, ?_, ?_⟩
  · intro k l alpha beta y
    exact hw.1 k l alpha beta y
  · exact (J.mem_typeForms (p + r) (q + s) _).2 hproduct1
  · intro y z v
    have hy := (TauCeti.SmoothForm.isOfType_iff_forall.1 hproduct1).2 y
    rw [TauCeti.SmoothAlmostComplexStructure.toEndomorphism_ofComplexManifold] at hy
    exact HodgeAtoms.pointwiseTypePieces_apply_smul E (p + r) (q + s) _
      ((HodgeAtoms.isOfType_iff_mem_complexTypeEigenspace E (p + r) (q + s) _).1 hy) z v
  · exact hzero.1
  · exact hzero.2

end
