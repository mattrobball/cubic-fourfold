module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.monoidal_internal_dual_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.closed_monoidal_trace_bijective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.dual_contraction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.contract_pair
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.projection_contraction
import TauCeti.CategoryTheory.Monoidal.Rigid.Braided

public section
open CategoryTheory MonoidalCategory Functor.OplaxMonoidal Functor.LaxMonoidal
namespace HodgeAtoms.Stack

open MonoidalClosed BraidedCategory
set_option quotPrecheck false in
local notation "Dual[" X "]" => (ihom X).obj (𝟙_ _)
set_option quotPrecheck false in
local notation "Eval[" X "]" => (β_ (Dual[X]) X).hom ≫ (ihom.ev X).app (𝟙_ _)
set_option quotPrecheck false in
local notation "contract(" X "," W "," K "," t "," e ")" =>
  ((ρ_ X).inv ≫ X ◁ t ≫ (α_ X W K).inv ≫ (e) ▷ K ≫ (λ_ K).hom)
set_option quotPrecheck false in
local notation "proj(" a "," F "," R "," X "," K ")" =>
  ((a).homEquiv ((R).obj X ⊗ K) (X ⊗ (F).obj K)
    (δ F ((R).obj X) K ≫ tensorHom ((a).counit.app X) (𝟙 ((F).obj K))))

theorem traceKernel_abstract_identity
    {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    [SymmetricCategory C] [SymmetricCategory D] [MonoidalClosed C] [MonoidalClosed D]
    {F : C ⥤ D} [F.Braided] {R : D ⥤ C} (a : F ⊣ R)
    {V H A : D} (B : D) [ExactPairing B V] {K U : C}
    (tr : R.obj H ⟶ U) (j : U ⟶ 𝟙_ C) (b : A ⟶ Dual[V]) [IsIso b]
    (s : A ⟶ F.obj K)
    [IsIso (monoidalInternalDualComparison F (R.obj V))]
    [IsIso proj(a,F,R,V,K)] [IsIso proj(a,F,R,H,K)]
    (l : R.obj (A ⊗ H) ⟶ Dual[R.obj V]) [IsIso l]
    (hl : l = R.map (b ▷ H) ≫ traceDualityMorphism a (traceEvalPair V H) tr ≫
      (ihom (R.obj V)).map j) :
    (b ≫ (pre (a.counit.app V)).app (𝟙_ D) ≫
      inv (monoidalInternalDualComparison F (R.obj V)) ≫ F.map (inv l)) ≫
      F.map (R.map ((β_ A H).hom ≫ H ◁ s) ≫ inv proj(a,F,R,H,K) ≫
        (tr ≫ j) ▷ K ≫ (λ_ K).hom) = s := by
  let lax := a.rightAdjointLaxMonoidal
  let W := R.obj V
  let T := Dual[V] ⊗ H
  let ev := traceEvalPair V H
  let d := traceDualityMorphism a ev tr
  let m := d ≫ (ihom W).map j
  let pair₁ : ExactPairing (Dual[V]) V := TauCeti.exactPairingIhomUnit B V
  let pair₂ : ExactPairing V (Dual[V]) := exactPairing_swap (Dual[V]) V
  let u := η_ V (Dual[V]) ≫ V ◁ (inv b ≫ s)
  have hu : contract(Dual[V], V, F.obj K, u, Eval[V]) = inv b ≫ s := by
    have h := tensorLeftHomEquiv_symm_coevaluation_comp_whiskerLeft (Y := V) (inv b ≫ s)
    change Dual[V] ◁ u ≫ (α_ (Dual[V]) V (F.obj K)).inv ≫
      (ε_ V (Dual[V])) ▷ F.obj K ≫ (λ_ (F.obj K)).hom = _ at h
    rw [TauCeti.exactPairing_swap_evaluation, TauCeti.exactPairingIhomUnit_evaluation] at h
    rw [h, Iso.inv_hom_id_assoc]
  let t : 𝟙_ C ⟶ W ⊗ K := a.homEquiv _ _ (η F ≫ u) ≫ inv proj(a,F,R,V,K)
  have ht : ε F ≫ F.map t ≫ δ F W K ≫ a.counit.app V ▷ F.obj K = u := by
    have h : (a.homEquiv _ _).symm (t ≫ proj(a,F,R,V,K)) = η F ≫ u := by
      dsimp only [t]
      rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id, Equiv.symm_apply_apply]
    rw [← a.homEquiv_naturality_left, Equiv.symm_apply_apply, tensorHom_id] at h
    rw [h, Functor.Monoidal.ε_η_assoc]
  let g := contract(Dual[W], W, K, t, Eval[W])
  have hg : (pre (a.counit.app V)).app (𝟙_ D) ≫
      inv (monoidalInternalDualComparison F W) ≫ F.map g = inv b ≫ s := by
    have h := traceKernel_dual_contraction (F := F) (V := V) (W := W) (a.counit.app V) t
    erw [ht, hu] at h
    exact h
  have hm : m ▷ W ≫ (Eval[W]) = (μ R T V ≫ R.map ev) ≫ tr ≫ j := by
    have h := traceDualityMorphism_uncurry a ev tr
    change uncurry d = _ at h
    rw [uncurry_eq] at h
    dsimp only [m]
    rw [braiding_naturality_left_assoc, whiskerLeft_comp, Category.assoc,
      ihom.ev_naturality, ← Category.assoc (W ◁ d), h]
    simp only [Category.assoc, SymmetricCategory.symmetry_assoc, W, T]
  let z := (ρ_ (R.obj T)).inv ≫ R.obj T ◁ t ≫ (α_ (R.obj T) W K).inv ≫
    (μ R T V ≫ R.map ev) ▷ K
  have hz : z ≫ proj(a,F,R,H,K) = R.map ((β_ (Dual[V]) H).hom ≫ H ◁ (inv b ≫ s)) := by
    have h := traceKernel_projection_contraction a ev t
    dsimp only at h
    erw [ht, traceKernel_contract_pair, hu] at h
    exact h
  have hmg : m ≫ g = z ≫ (tr ≫ j) ▷ K ≫ (λ_ K).hom := by
    dsimp only [g, z]
    rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
      associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc (m ▷ W),
      hm, comp_whiskerRight]
    simp only [Category.assoc, T]
  have hlg : l ≫ g = R.map ((β_ A H).hom ≫ H ◁ s) ≫ inv proj(a,F,R,H,K) ≫
        (tr ≫ j) ▷ K ≫ (λ_ K).hom := by
    have hl' : l = R.map (b ▷ H) ≫ m := hl
    have hz' : R.map (b ▷ H) ≫ z = R.map ((β_ A H).hom ≫ H ◁ s) ≫ inv proj(a,F,R,H,K) := by
      apply (cancel_mono proj(a,F,R,H,K)).mp
      rw [Category.assoc, hz, Category.assoc, IsIso.inv_hom_id, Category.comp_id,
        ← R.map_comp, braiding_naturality_left_assoc, ← whiskerLeft_comp, IsIso.hom_inv_id_assoc]
    rw [hl', Category.assoc, hmg, ← Category.assoc, hz']
    simp only [Category.assoc]
  rw [← hlg]
  simp only [Category.assoc, ← F.map_comp, IsIso.inv_hom_id_assoc]
  erw [hg, IsIso.hom_inv_id_assoc]

end HodgeAtoms.Stack
