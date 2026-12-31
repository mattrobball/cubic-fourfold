module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.monoidal_internal_dual_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.dual_contraction
import TauCeti.CategoryTheory.Monoidal.Rigid.Braided
import TauCeti.CategoryTheory.Monoidal.Rigid.Closed
import Mathlib.CategoryTheory.HomCongr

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

/-- Dualizing the map on the first tensor factor represents the adjunction
bijection on sections whenever the projection map is invertible. -/
theorem traceKernel_bijective
    {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    [SymmetricCategory C] [SymmetricCategory D] [MonoidalClosed C] [MonoidalClosed D]
    {F : C ⥤ D} [F.Braided] {R : D ⥤ C} (a : F ⊣ R)
    {W K E : C} {V A : D} (B : D) [ExactPairing B V] (G : C) [ExactPairing G W]
    (v : F.obj W ⟶ V) (b : A ⟶ Dual[V]) [IsIso b] (l : E ⟶ Dual[W]) [IsIso l]
    [IsIso (monoidalInternalDualComparison F W)]
    [IsIso (a.homEquiv (W ⊗ K) (V ⊗ F.obj K) (δ F W K ≫ v ▷ F.obj K))] :
    Function.Bijective (fun x : E ⟶ K =>
      (b ≫ (pre v).app (𝟙_ D) ≫ inv (monoidalInternalDualComparison F W) ≫
        F.map (inv l)) ≫ F.map x) := by
  let pairW : ExactPairing (Dual[W]) W := TauCeti.exactPairingIhomUnit G W
  let pairWswap : ExactPairing W (Dual[W]) := exactPairing_swap (Dual[W]) W
  let pairV : ExactPairing (Dual[V]) V := TauCeti.exactPairingIhomUnit B V
  let pairVswap : ExactPairing V (Dual[V]) := exactPairing_swap (Dual[V]) V
  let p := a.homEquiv (W ⊗ K) (V ⊗ F.obj K) (δ F W K ≫ v ▷ F.obj K)
  let m : (𝟙_ C ⟶ W ⊗ K) ≃ (𝟙_ D ⟶ V ⊗ F.obj K) :=
    (Iso.homCongr (Iso.refl _) (asIso p)).trans
      ((a.homEquiv _ _).symm.trans
        (Iso.homCongr (Functor.Monoidal.εIso F).symm (Iso.refl _)))
  have hm (t : 𝟙_ C ⟶ W ⊗ K) : m t = ε F ≫ F.map t ≫ δ F W K ≫ v ▷ F.obj K := by
    change ε F ≫ (a.homEquiv _ _).symm (𝟙 _ ≫ t ≫ p) ≫ 𝟙 _ = _
    rw [Category.id_comp, Category.comp_id, a.homEquiv_naturality_left_symm,
      Equiv.symm_apply_apply]
  let c : (𝟙_ C ⟶ W ⊗ K) ≃ (E ⟶ K) :=
    (tensorLeftHomEquiv (𝟙_ C) W (Dual[W]) K).symm.trans
      (Iso.homCongr ((ρ_ (Dual[W])) ≪≫ (asIso l).symm) (Iso.refl _))
  let d : (𝟙_ D ⟶ V ⊗ F.obj K) ≃ (A ⟶ F.obj K) :=
    (tensorLeftHomEquiv (𝟙_ D) V (Dual[V]) (F.obj K)).symm.trans
      (Iso.homCongr ((ρ_ (Dual[V])) ≪≫ (asIso b).symm) (Iso.refl _))
  have hc (t : 𝟙_ C ⟶ W ⊗ K) : c t = l ≫ contract(Dual[W], W, K, t, Eval[W]) := by
    change (l ≫ (ρ_ (Dual[W])).inv) ≫
      (Dual[W] ◁ t ≫ (α_ _ _ _).inv ≫ (ε_ W (Dual[W])) ▷ K ≫ (λ_ K).hom) ≫ 𝟙 _ = _
    rw [Category.comp_id, Category.assoc, TauCeti.exactPairing_swap_evaluation,
      TauCeti.exactPairingIhomUnit_evaluation]
  have hd (t : 𝟙_ D ⟶ V ⊗ F.obj K) :
      d t = b ≫ contract(Dual[V], V, F.obj K, t, Eval[V]) := by
    change (b ≫ (ρ_ (Dual[V])).inv) ≫
      (Dual[V] ◁ t ≫ (α_ _ _ _).inv ≫ (ε_ V (Dual[V])) ▷ F.obj K ≫
        (λ_ (F.obj K)).hom) ≫ 𝟙 _ = _
    rw [Category.comp_id, Category.assoc, TauCeti.exactPairing_swap_evaluation,
      TauCeti.exactPairingIhomUnit_evaluation]
  apply (Function.Bijective.of_comp_iff _ c.bijective).mp
  convert (m.trans d).bijective using 1
  funext t
  simp only [Function.comp_apply, Equiv.trans_apply, hc, hd, hm, Category.assoc,
    ← F.map_comp, IsIso.inv_hom_id_assoc]
  rw [traceKernel_dual_contraction]

end HodgeAtoms.Stack
