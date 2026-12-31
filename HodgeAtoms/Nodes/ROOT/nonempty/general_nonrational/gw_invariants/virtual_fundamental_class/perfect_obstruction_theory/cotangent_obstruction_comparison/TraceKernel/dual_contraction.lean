module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.monoidal_internal_dual_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.monoidal_internal_dual_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.map_contraction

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

theorem traceKernel_dual_contraction
    {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    [SymmetricCategory C] [SymmetricCategory D] [MonoidalClosed C] [MonoidalClosed D]
    {F : C ⥤ D} [F.Braided]
    {W K : C} {V : D} (v : F.obj W ⟶ V) (t : 𝟙_ C ⟶ W ⊗ K)
    [IsIso (monoidalInternalDualComparison F W)] :
    (pre v).app (𝟙_ D) ≫ inv (monoidalInternalDualComparison F W) ≫
        F.map contract(Dual[W], W, K, t, Eval[W]) =
      contract(Dual[V], V, F.obj K, (ε F ≫ F.map t ≫ δ F W K ≫ v ▷ F.obj K), Eval[V]) := by
  let χ := monoidalInternalDualComparison F W
  let q := (pre v).app (𝟙_ D) ≫ inv χ
  have hχ : F.obj W ◁ χ ≫ (ihom.ev (F.obj W)).app (𝟙_ D) =
      μ F W (Dual[W]) ≫ F.map ((ihom.ev W).app (𝟙_ C)) ≫ η F := by
    dsimp only [χ]
    rw [monoidalInternalDualComparison_eq, whiskerLeft_comp, Category.assoc,
      ihom.ev_naturality, Functor.ihomComparison_ev_assoc]
  have he : F.map (Eval[W]) ≫ η F =
      δ F (Dual[W]) W ≫ F.obj (Dual[W]) ◁ 𝟙 (F.obj W) ≫
        χ ▷ F.obj W ≫ (Eval[F.obj W]) := by
    rw [whiskerLeft_id, Category.id_comp, braiding_naturality_left_assoc, hχ,
      Functor.map_comp, Functor.map_braiding]
    simp only [Category.assoc]
  have hq : q ▷ F.obj W ≫ χ ▷ F.obj W ≫ (Eval[F.obj W]) =
      Dual[V] ◁ v ≫ (Eval[V]) := by
    dsimp only [q]
    rw [comp_whiskerRight, Category.assoc, ← comp_whiskerRight_assoc (inv χ) χ,
      IsIso.inv_hom_id, id_whiskerRight, Category.id_comp, braiding_naturality_left_assoc,
      id_tensor_pre_app_comp_ev, braiding_naturality_right_assoc]
  have hm := traceKernel_map_contraction F t (Eval[W]) (𝟙 (F.obj W)) (η F)
    (χ ▷ F.obj W ≫ (Eval[F.obj W])) he
  rw [id_whiskerRight, Category.comp_id] at hm
  let r := (ρ_ (Dual[W])).inv ≫ Dual[W] ◁ t ≫ (α_ (Dual[W]) W K).inv ≫ (Eval[W]) ▷ K
  rw [← Category.assoc]
  have hr : contract(Dual[W], W, K, t, Eval[W]) = r ≫ (λ_ K).hom := by
    simp only [r, Category.assoc]
  rw [hr]
  change q ≫ F.map (r ≫ (λ_ K).hom) = _
  rw [Functor.map_comp, ← Functor.OplaxMonoidal.left_unitality_hom,
    ← Category.assoc (δ F (𝟙_ C) K), ← Category.assoc (F.map r)]
  erw [hm]
  simp only [Category.assoc]
  erw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc (q ▷ F.obj W), hq,
    comp_whiskerRight, Category.assoc, ← associator_inv_naturality_middle_assoc,
    ← whiskerLeft_comp_assoc]
  simp only [Category.assoc]

end HodgeAtoms.Stack
