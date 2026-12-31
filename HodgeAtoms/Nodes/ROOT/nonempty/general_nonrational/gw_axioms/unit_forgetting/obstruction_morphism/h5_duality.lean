module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_trace_vector_bundle_duality_public.traceDualityMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.etale_trace_duality_base_change_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.closed_monoidal_trace_bijective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.closed_monoidal_trace_bijective.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.trace_duality_base_change_generic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.trace_duality_base_change.dualTensorTransport_eval
import TauCeti.CategoryTheory.Monoidal.Closed.Equivalence

public section

open CategoryTheory MonoidalCategory MonoidalClosed

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- A trace-preserving comparison induces an isomorphism on the dual
coefficient twisted by the line as soon as it does on the original coefficient.
No invertibility of the map between the lines is required. -/
theorem traceDuality_contraction_isIso
    {A A' B : Type*} [Category* A] [Category* A'] [Category* B]
    [MonoidalCategory A] [MonoidalCategory A'] [MonoidalCategory B]
    [BraidedCategory A] [BraidedCategory A'] [BraidedCategory B]
    [MonoidalClosed A] [MonoidalClosed A'] [MonoidalClosed B]
    {L : B ⥤ A} {R : A ⥤ B} (adj : L ⊣ R) [L.Monoidal]
    {L' : B ⥤ A'} {R' : A' ⥤ B} (adj' : L' ⊣ R') [L'.Monoidal]
    {K : A ⥤ A'} [K.Braided]
    (φ : 𝟭 B ⋙ L' ⟶ L ⋙ K) [φ.IsMonoidal]
    (X H : A) (H' : A') (l : K.obj H ⟶ H') (U : B)
    (τ : R.obj H ⟶ U) (τ' : R'.obj H' ⟶ U)
    (hτ : (mateEquiv adj adj' φ).app H ≫ R'.map l ≫ τ' = τ)
    (hx : IsIso ((mateEquiv adj adj' φ).app X))
    (h : IsIso (traceDualityMorphism adj (traceEvalPair X H) τ))
    (h' : IsIso (traceDualityMorphism adj' (traceEvalPair (K.obj X) H') τ')) :
    IsIso ((mateEquiv adj adj' φ).app ((ihom X).obj (𝟙_ A) ⊗ H) ≫
      R'.map (dualTensorTransport K (Iso.refl (K.obj X)) l)) := by
  let c := dualTensorTransport K (Iso.refl (K.obj X)) l
  let T := (ihom X).obj (𝟙_ A) ⊗ H
  have he : Functor.OplaxMonoidal.δ K T X ≫ (c ▷ K.obj X) ≫
      traceEvalPair (K.obj X) H' = K.map (traceEvalPair X H) ≫ l := by
    have h₀ := dualTensorTransport_eval K (Iso.refl (K.obj X)) l
    rw [Iso.refl_hom, tensorHom_id] at h₀
    rw [traceEvalPair_eq, traceEvalPair_eq, ← h₀, ← Category.assoc,
      Functor.Monoidal.δ_μ, Category.id_comp]
  have eq := traceDualityMorphism_baseChange_of_mate adj adj' φ
    (traceEvalPair X H) (traceEvalPair (K.obj X) H') c l (𝟙 U) τ τ' he
    (by rw [hτ]; exact (Category.comp_id τ).symm)
  have hi := Functor.ihomComparison_isIso_of_equivalence (𝟭 B) (R.obj X)
  have hp : IsIso (pre ((mateEquiv adj adj' φ).app X)) :=
    (internalHom (C := B)).map_isIso ((mateEquiv adj adj' φ).app X).op
  let g := traceDualityMorphism adj' (traceEvalPair (K.obj X) H') τ' ≫
    (pre ((mateEquiv adj adj' φ).app X)).app U
  have hg : IsIso g := by dsimp only [g]; infer_instance
  have hh : IsIso (((mateEquiv adj adj' φ).app T ≫ R'.map c) ≫ g) := by
    rw [Category.assoc, ← eq]
    change IsIso (traceDualityMorphism adj (traceEvalPair X H) τ ≫
      ((𝟭 B).ihomComparison (R.obj X)).app U ≫ (ihom (R.obj X)).map (𝟙 U))
    rw [(ihom (R.obj X)).map_id U]
    have hj : IsIso (((𝟭 B).ihomComparison (R.obj X)).app U) := inferInstance
    exact Iso.isIso_hom (asIso (traceDualityMorphism adj (traceEvalPair X H) τ) ≪≫
      asIso (((𝟭 B).ihomComparison (R.obj X)).app U) ≪≫ Iso.refl _)
  exact IsIso.of_isIso_comp_right _ g

end HodgeAtoms.Stack
