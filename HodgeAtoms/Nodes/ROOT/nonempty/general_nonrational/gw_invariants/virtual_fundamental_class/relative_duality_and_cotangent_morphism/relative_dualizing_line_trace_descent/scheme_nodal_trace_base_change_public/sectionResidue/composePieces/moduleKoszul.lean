module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.defs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_koszul_top_evaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.moduleKoszul.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.moduleKoszul.last
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.moduleKoszul.quotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.moduleKoszul.chain
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_koszul_top_evaluation.api

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.Scheme.Modules (pullback)

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

/-- The sign of the normalized Koszul class for one more equation. -/
theorem koszulSign_succ (A : Type u) [CommRing A] (c : ℕ) :
    (-1 : A) ^ c * (-1 : A) ^ (c * (c - 1) / 2) = (-1 : A) ^ ((c + 1) * (c + 1 - 1) / 2) := by
  rw [← pow_add]
  congr 1
  have h1 := Finset.sum_range_succ (fun i => i) c
  rw [Finset.sum_range_id, Finset.sum_range_id] at h1
  omega

/-- The normalized Koszul class of a sequence `r` composed with the Koszul class of the image of `t` in
`A ⧸ (r)` is the normalized Koszul class of `r_1, …, r_c, t`. -/
theorem IsKoszulTopEvaluation.comp_snoc {A : Type u} [CommRing A] {c : ℕ} (r : Fin c → A) (t : A)
    (hreg : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn (Fin.snoc r t : Fin (c + 1) → A))) :
    let I := Ideal.span (Set.range (dotProductEquiv A (Fin c) r))
    let B := A ⧸ I
    let t' : Fin 1 → B := fun _ => Ideal.Quotient.mk I t
    let B₀ := B ⧸ Ideal.span (Set.range (dotProductEquiv B (Fin 1) t'))
    let r' : Fin (c + 1) → A := Fin.snoc r t
    let B' := A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin (c + 1)) r'))
    let G := ModuleCat.restrictScalars.{u} (Ideal.Quotient.mk I)
    let G₀ := ModuleCat.restrictScalars.{u} (Ideal.Quotient.mk
      (Ideal.span (Set.range (dotProductEquiv B (Fin 1) t'))))
    let G' := ModuleCat.restrictScalars.{u} (Ideal.Quotient.mk
      (Ideal.span (Set.range (dotProductEquiv A (Fin (c + 1)) r'))))
    ∀ (σκ : (DerivedCategory.singleFunctor (ModuleCat.{u} A) (-1)).obj
          (G.obj (ModuleCat.of B (ULift.{u} B))) ⟶
        (DerivedCategory.singleFunctor (ModuleCat.{u} A) (-1 - c)).obj (ModuleCat.of A A))
      (σρ : (DerivedCategory.singleFunctor (ModuleCat.{u} B) (-1)).obj
          (G₀.obj (ModuleCat.of B₀ (ULift.{u} B₀))) ⟶
        (DerivedCategory.singleFunctor (ModuleCat.{u} B) (-1 - (1 : ℕ))).obj (ModuleCat.of B B))
      (β : G'.obj (ModuleCat.of B' (ULift.{u} B')) ⟶ G.obj (G₀.obj (ModuleCat.of B₀ (ULift.{u} B₀))))
      (γ : G.obj (ModuleCat.of B B) ⟶ G.obj (ModuleCat.of B (ULift.{u} B))),
      IsKoszulTopEvaluation A r (ModuleCat.of A A) ((-1 : A) ^ (c * (c - 1) / 2)) σκ →
      IsKoszulTopEvaluation B t' (ModuleCat.of B B) (1 : B) σρ →
      (∀ x : A, β.hom (ULift.up (Ideal.Quotient.mk _ x) : ULift.{u} B') =
        (ULift.up (Ideal.Quotient.mk _ (Ideal.Quotient.mk _ x)) : ULift.{u} B₀)) →
      (∀ x : B, γ.hom x = (ULift.up x : ULift.{u} B)) →
      IsKoszulTopEvaluation A r' (ModuleCat.of A A) ((-1 : A) ^ ((c + 1) * (c + 1 - 1) / 2))
        ((DerivedCategory.singleFunctor (ModuleCat.{u} A) (-1)).map β ≫
          (G.mapDerivedCategorySingleFunctor (-1)).inv.app _ ≫ G.mapDerivedCategory.map σρ ≫
          (G.mapDerivedCategorySingleFunctor (-1 - (1 : ℕ))).hom.app _ ≫
          (DerivedCategory.singleFunctor (ModuleCat.{u} A) (-1 - (1 : ℕ))).map γ ≫
          shiftedSingleMap (by omega) (by omega) σκ) := by
  intro I B t' B₀ r' B' G G₀ G' σκ σρ β γ hκ hρ hβ hγ
  obtain ⟨σκ₀, qκ, vκ, -, eκ, rfl⟩ := (isKoszulTopEvaluation_iff_unshifted r _ _ σκ).mp hκ
  obtain ⟨σρ₀, qρ, vρ, -, eρ, rfl⟩ := (isKoszulTopEvaluation_iff_unshifted t' _ _ σρ).mp hρ
  obtain ⟨δ, hδ, vδ⟩ := exists_koszulCochain_last r t
  obtain ⟨π, hπ, hπ'⟩ := exists_koszulCochain_quotient r t δ (hδ 0) β γ hβ hγ
  obtain ⟨σ', hσ', -⟩ := IsKoszulTopEvaluation.existsUnique r' hreg (ModuleCat.of A A) 0
  obtain ⟨-, -, -, hiso, -, -⟩ := (isKoszulTopEvaluation_iff_unshifted r' _ _ σ').mp hσ'
  refine (isKoszulTopEvaluation_iff_unshifted r' _ _ _).mpr
    ⟨(DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).map β ≫
      ((G.mapDerivedCategorySingleFunctor 0).inv.app _ ≫ G.mapDerivedCategory.map σρ₀ ≫
        (G.mapDerivedCategorySingleFunctor (-((1 : ℕ) : ℤ))).hom.app _) ≫
      (DerivedCategory.singleFunctor (ModuleCat.{u} A) (-((1 : ℕ) : ℤ))).map γ ≫
      shiftedSingleMap (by omega) (by omega) σκ₀,
      δ ≫ qκ⟦(1 : ℤ)⟧' ≫ ((CochainComplex.singleFunctors (ModuleCat.{u} A)).shiftIso 1
        (-((c + 1 : ℕ) : ℤ)) (-(c : ℤ)) (by omega)).hom.app _, ?_, hiso, ?_, ?_⟩
  · rw [vδ, vκ]
    exact koszulSign_succ A c
  · exact Q_map_snoc_chain (Ideal.Quotient.mk I) (koszulCochainAug r') (koszulCochainAug t') qρ σρ₀ eρ
      (koszulCochainAug r) qκ σκ₀ eκ π δ β γ hπ _ _ _ _ (hπ' qρ vρ)
  · exact shiftedSingleMap_snoc_chain (Ideal.Quotient.mk I) β γ σρ₀ σκ₀ (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

end HodgeAtoms
