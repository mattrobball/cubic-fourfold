module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.exterior_derivative.to_tau_ceti_smooth_form
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.exterior_derivative.wedge_algebra_public.wedgeAlgebra

/-!
# Restriction of complex-valued smooth forms to an open subset, and local families of operators

For a smooth real manifold `M` and an open subset `U` of `M` (a manifold through the charts of `M`
restricted to `U`), a form `η ∈ A^k(M;ℂ)` restricts to the form on `U` whose value at `x` is
`η x`, transported along the derivative at `x` of the inclusion of `U` in `M`. A family of
operators `D_k : A^k(N;ℂ) → A^(k+1)(N;ℂ)`, given for every manifold `N`, is local when it commutes
with these restrictions.
-/

@[expose] public section

open Bundle Set
open scoped Manifold ContDiff Bundle Topology

universe u v w

/-- Restriction of complex-valued smooth differential forms to open subsets, and the predicate
"local" for a family of operators.

The forms are the elements of `(HodgeAtoms.complexValuedForms I M).1 k`, the complex vector space
`A^k(M;ℂ)` of the node `complex_valued_forms`; an open subset `U : TopologicalSpace.Opens M` carries
Mathlib's manifold structure, whose charts are the charts of `M` restricted to `U`. The definition
returns a pair. Its first component is the family of restriction maps, one complex-linear map
`A^k(M;ℂ) → A^k(U;ℂ)` for every manifold `M` (in the universe `w`), every open `U` and every `k`
(that the restriction of a smooth section is smooth is what makes the codomain well defined). Its
second component is the predicate "local" on families of complex-linear maps
`D N k : A^k(N;ℂ) → A^(k+1)(N;ℂ)` given for every manifold `N` and every `k`. The subtype records:
* the defining formula: the value of `η|_U` at `x : U` is `η x` precomposed with the derivative
  `mfderiv I I Subtype.val x : T_x U → T_x M` of the inclusion;
* restriction carries the wedge product (of the node `wedge_algebra`) to the wedge product;
* restriction carries the constant function `1` to the constant function `1`;
* transitivity: for opens `V ≤ U` of `M`, the restriction of `η` to `V` and the restriction to
  `V`, seen as an open subset of `U`, of the restriction of `η` to `U`, have the same value at
  every point of `V`;
* a family `D` is local exactly when `(D η)|_U = D (η|_U)` for every `N`, `U`, `k`, `η`. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.exterior_derivative.restriction_to_open"]
noncomputable def HodgeAtoms.restrictionToOpen
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type v} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) :
    { p : (∀ (M : Type w) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
          (U : TopologicalSpace.Opens M) (k : ℕ),
          (HodgeAtoms.complexValuedForms I M).1 k →ₗ[ℂ] (HodgeAtoms.complexValuedForms I U).1 k) ×
        ((∀ (N : Type w) [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] (k : ℕ),
          (HodgeAtoms.complexValuedForms I N).1 k →ₗ[ℂ]
            (HodgeAtoms.complexValuedForms I N).1 (k + 1)) → Prop) //
      (∀ (M : Type w) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
          (U : TopologicalSpace.Opens M) (k : ℕ) (η : (HodgeAtoms.complexValuedForms I M).1 k)
          (x : U),
        ((p.1 M U k η : (HodgeAtoms.complexValuedForms I U).1 k) :
            ∀ x : U, TangentSpace I x [⋀^Fin k]→L[ℝ] ℂ) x =
          ((η : ∀ x : M, TangentSpace I x [⋀^Fin k]→L[ℝ] ℂ) x.1).compContinuousLinearMap
            (mfderiv I I (Subtype.val : U → M) x)) ∧
      (∀ (M : Type w) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
          (U : TopologicalSpace.Opens M) (k l : ℕ) (α : (HodgeAtoms.complexValuedForms I M).1 k)
          (β : (HodgeAtoms.complexValuedForms I M).1 l),
        p.1 M U (k + l) ((HodgeAtoms.wedgeAlgebra I M).1 k l α β) =
          (HodgeAtoms.wedgeAlgebra I U).1 k l (p.1 M U k α) (p.1 M U l β)) ∧
      (∀ (M : Type w) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
          (U : TopologicalSpace.Opens M) (one : (HodgeAtoms.complexValuedForms I M).1 0),
        (∀ x : M, (one : ∀ x : M, TangentSpace I x [⋀^Fin 0]→L[ℝ] ℂ) x =
          ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I x) (Fin 0) (1 : ℂ)) →
        ∀ x : U, ((p.1 M U 0 one : (HodgeAtoms.complexValuedForms I U).1 0) :
            ∀ x : U, TangentSpace I x [⋀^Fin 0]→L[ℝ] ℂ) x =
          ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I x) (Fin 0) (1 : ℂ)) ∧
      (∀ (M : Type w) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
          (U V : TopologicalSpace.Opens M) (hVU : V ≤ U) (k : ℕ)
          (η : (HodgeAtoms.complexValuedForms I M).1 k) (x : M) (hx : x ∈ V)
          (v : Fin k → E),
        ((p.1 M V k η : (HodgeAtoms.complexValuedForms I V).1 k) :
            ∀ x : V, TangentSpace I x [⋀^Fin k]→L[ℝ] ℂ) ⟨x, hx⟩ v =
          ((p.1 U ⟨Subtype.val ⁻¹' (V : Set M), V.2.preimage continuous_subtype_val⟩ k
              (p.1 M U k η) :
              (HodgeAtoms.complexValuedForms I
                (⟨Subtype.val ⁻¹' (V : Set M), V.2.preimage continuous_subtype_val⟩ :
                  TopologicalSpace.Opens U)).1 k) :
            ∀ x : (⟨Subtype.val ⁻¹' (V : Set M), V.2.preimage continuous_subtype_val⟩ :
                TopologicalSpace.Opens U), TangentSpace I x [⋀^Fin k]→L[ℝ] ℂ)
            ⟨⟨x, hVU hx⟩, hx⟩ v) ∧
      (∀ D : (∀ (N : Type w) [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] (k : ℕ),
          (HodgeAtoms.complexValuedForms I N).1 k →ₗ[ℂ]
            (HodgeAtoms.complexValuedForms I N).1 (k + 1)),
        p.2 D ↔ ∀ (N : Type w) [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
          (U : TopologicalSpace.Opens N) (k : ℕ) (η : (HodgeAtoms.complexValuedForms I N).1 k),
          p.1 N U (k + 1) (D N k η) = D U k (p.1 N U k η)) } := by
  -- so transport of a covector along it changes nothing
  have hres : ∀ (M : Type w) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
      (U : TopologicalSpace.Opens M) (k : ℕ) (a : E [⋀^Fin k]→L[ℝ] ℂ) (x : U),
      a.compContinuousLinearMap (mfderiv I I (Subtype.val : U → M) x : E →L[ℝ] E) = a := by
    intro M _ _ _ U k a x
    ext v
    exact congrArg a (funext fun i => TauCeti.Manifold.mfderiv_subtype_val_apply x (v i))
  -- the pointwise formula of the wedge product of the node `wedge_algebra`
  have hw : ∀ (M : Type w) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
      (k l : ℕ) (α : (HodgeAtoms.complexValuedForms I M).1 k)
      (β : (HodgeAtoms.complexValuedForms I M).1 l) (x : M),
      (((HodgeAtoms.wedgeAlgebra I M).1 k l α β : (HodgeAtoms.complexValuedForms I M).1 (k + l)) :
        ∀ x : M, TangentSpace I x [⋀^Fin (k + l)]→L[ℝ] ℂ) x =
        (HodgeAtoms.fibreWedge E).1
          ((α : ∀ x : M, TangentSpace I x [⋀^Fin k]→L[ℝ] ℂ) x)
          ((β : ∀ x : M, TangentSpace I x [⋀^Fin l]→L[ℝ] ℂ) x) :=
    fun M _ _ _ => (HodgeAtoms.wedgeAlgebra I M).2.1
  -- the restriction maps
  let r : ∀ (M : Type w) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
      (U : TopologicalSpace.Opens M) (k : ℕ),
      (HodgeAtoms.complexValuedForms I M).1 k →ₗ[ℂ] (HodgeAtoms.complexValuedForms I U).1 k :=
    fun M _ _ _ U k =>
    { toFun := fun η => by
        let restriction := TauCeti.SmoothForm.mpullback (Subtype.val : U → M)
          contMDiff_subtypeVal (HodgeAtoms.toTauCetiSmoothForm I M k η)
        exact ⟨restriction.val,
          (HodgeAtoms.mem_complexValuedForms_iff_isSmoothForm I U k _).2
            restriction.isSmoothForm⟩
      map_add' := fun η₁ η₂ => Subtype.ext (funext fun x => by
        ext v
        change
          (TauCeti.SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtypeVal
            (HodgeAtoms.toTauCetiSmoothForm I M k (η₁ + η₂))).val x v =
          (TauCeti.SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtypeVal
            (HodgeAtoms.toTauCetiSmoothForm I M k η₁)).val x v +
          (TauCeti.SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtypeVal
            (HodgeAtoms.toTauCetiSmoothForm I M k η₂)).val x v
        rw [map_add, map_add]
        rfl)
      map_smul' := fun c η => Subtype.ext (funext fun x => by
        ext v
        change
          (TauCeti.SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtypeVal
            (HodgeAtoms.toTauCetiSmoothForm I M k (c • η))).val x v =
          c * (TauCeti.SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtypeVal
            (HodgeAtoms.toTauCetiSmoothForm I M k η)).val x v
        rw [TauCeti.SmoothForm.coe_mpullback, TauCeti.mpullback_apply,
          TauCeti.SmoothForm.coe_mpullback, TauCeti.mpullback_apply]
        rfl) }
  have hr : ∀ (M : Type w) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
      (U : TopologicalSpace.Opens M) (k : ℕ) (η : (HodgeAtoms.complexValuedForms I M).1 k)
      (x : U),
      ((r M U k η : (HodgeAtoms.complexValuedForms I U).1 k) :
          ∀ x : U, TangentSpace I x [⋀^Fin k]→L[ℝ] ℂ) x =
        ((η : ∀ x : M, TangentSpace I x [⋀^Fin k]→L[ℝ] ℂ) x.1).compContinuousLinearMap
          (mfderiv I I (Subtype.val : U → M) x) :=
    fun M _ _ _ U k η x => by
      refine (congrFun (TauCeti.SmoothForm.coe_mpullback (Subtype.val : U → M)
          contMDiff_subtypeVal (HodgeAtoms.toTauCetiSmoothForm I M k η)) x).trans ?_
      ext v
      rw [TauCeti.mpullback_apply]
      rfl
  -- the value of a restricted form is the value of the form
  have hrv : ∀ (M : Type w) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
      (U : TopologicalSpace.Opens M) (k : ℕ) (η : (HodgeAtoms.complexValuedForms I M).1 k)
      (x : U),
      (((r M U k η : (HodgeAtoms.complexValuedForms I U).1 k) :
          ∀ x : U, TangentSpace I x [⋀^Fin k]→L[ℝ] ℂ) x : E [⋀^Fin k]→L[ℝ] ℂ) =
        (η : ∀ x : M, TangentSpace I x [⋀^Fin k]→L[ℝ] ℂ) x.1 :=
    fun M _ _ _ U k η x => (hr M U k η x).trans (hres M U k _ x)
  refine ⟨⟨r, fun D => ∀ (N : Type w) [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
      (U : TopologicalSpace.Opens N) (k : ℕ) (η : (HodgeAtoms.complexValuedForms I N).1 k),
      r N U (k + 1) (D N k η) = D U k (r N U k η)⟩, hr, ?_, ?_, ?_, fun D => Iff.rfl⟩
  · intro M _ _ _ U k l α β
    apply Subtype.ext
    funext x
    refine Eq.trans ?_ (hw U k l (r M U k α) (r M U l β) x).symm
    exact ((hrv M U (k + l) _ x).trans (hw M k l α β x.1)).trans
      (congrArg₂ (fun a b => (HodgeAtoms.fibreWedge E).1 a b)
        (hrv M U k α x).symm (hrv M U l β x).symm)
  · intro M _ _ _ U one hone x
    exact (hrv M U 0 one x).trans (hone x.1)
  · intro M _ _ _ U V hVU k η x hx v
    exact (congrArg (fun a : E [⋀^Fin k]→L[ℝ] ℂ => a v) (hrv M V k η ⟨x, hx⟩)).trans
      (congrArg (fun a : E [⋀^Fin k]→L[ℝ] ℂ => a v)
        ((hrv U ⟨Subtype.val ⁻¹' (V : Set M), V.2.preimage continuous_subtype_val⟩ k
          (r M U k η) ⟨⟨x, hVU hx⟩, hx⟩).trans (hrv M U k η ⟨x, hVU hx⟩))).symm
