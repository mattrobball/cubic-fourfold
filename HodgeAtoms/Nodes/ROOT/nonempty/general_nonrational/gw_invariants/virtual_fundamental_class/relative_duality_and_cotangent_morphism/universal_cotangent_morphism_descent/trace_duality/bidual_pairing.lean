module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.monoidal_internal_dual_comparison
public import TauCeti.CategoryTheory.Monoidal.Rigid.DoubleDual
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.map_dual_evaluation
import TauCeti.CategoryTheory.Monoidal.Closed.Functor

public section

open CategoryTheory MonoidalCategory MonoidalClosed BraidedCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace HodgeAtoms

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
  [MonoidalClosed C] [MonoidalClosed D] [MonoidalClosed E]
  [BraidedCategory D] [BraidedCategory E]

/-- The pairing for the sheaf part of the cotangent comparison is evaluation
transported by the pullback functor, with its two arguments exchanged. -/
theorem uncurry_pullbackBidual (F : C ⥤ D) [F.Monoidal] (P : C) :
    uncurry (TauCeti.doubleDualMap (F.obj P) ≫
      (pre (monoidalInternalDualComparison F P)).app (𝟙_ D)) =
      (β_ (F.obj (P ⟶[C] 𝟙_ C)) (F.obj P)).hom ≫ μ F P (P ⟶[C] 𝟙_ C) ≫
        F.map ((ihom.ev P).app (𝟙_ C)) ≫ η F := by
  rw [uncurry_eq, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    id_tensor_pre_app_comp_ev, whisker_exchange_assoc, TauCeti.whiskerLeft_doubleDualMap_comp_ev,
    braiding_naturality_left_assoc]
  exact congrArg (fun t => (β_ _ _).hom ≫ t)
    (F.whiskerLeft_ihomComparison_app_unit_comp_map_η_comp_ev P)

/-- The comparison from the pulled back object to the dual of its pulled back
dual commutes with further braided pullback and a monoidal composition map. -/
theorem pullbackBidual_comp (F : C ⥤ D) [F.Monoidal] (K : D ⥤ E) [K.Monoidal]
    (G : C ⥤ E) [G.Monoidal] (a : F ⋙ K ⟶ G) [NatTrans.IsMonoidal a] (P : C)
    (hβ : μ K (F.obj (P ⟶[C] 𝟙_ C)) (F.obj P) ≫
        K.map (β_ (F.obj (P ⟶[C] 𝟙_ C)) (F.obj P)).hom =
      (β_ (K.obj (F.obj (P ⟶[C] 𝟙_ C))) (K.obj (F.obj P))).hom ≫
        μ K (F.obj P) (F.obj (P ⟶[C] 𝟙_ C))) :
    a.app P ≫ (TauCeti.doubleDualMap (G.obj P) ≫
        (pre (monoidalInternalDualComparison G P)).app (𝟙_ E)) ≫
      (pre (a.app (P ⟶[C] 𝟙_ C))).app (𝟙_ E) =
    K.map (TauCeti.doubleDualMap (F.obj P) ≫
        (pre (monoidalInternalDualComparison F P)).app (𝟙_ D)) ≫
      monoidalInternalDualComparison K (F.obj (P ⟶[C] 𝟙_ C)) := by
  have hu : a.app (𝟙_ C) ≫ η G = η (F ⋙ K) := by
    rw [← cancel_epi (ε (F ⋙ K)), ← Category.assoc, NatTrans.IsMonoidal.unit,
      Functor.Monoidal.ε_η, Functor.Monoidal.ε_η]
  apply uncurry_injective
  rw [uncurry_comp_pre_app_unit, uncurry_map_comp_monoidalInternalDualComparison,
    uncurry_pullbackBidual, uncurry_pullbackBidual, braiding_naturality_assoc,
    ← NatTrans.IsMonoidal.tensor_assoc, ← a.naturality_assoc]
  dsimp only [Functor.id_obj]
  rw [hu,
    comp_μ, comp_η, Functor.comp_map]
  simp only [Functor.map_comp, Category.assoc, Functor.comp_obj]
  rw [reassoc_of% hβ]

end HodgeAtoms
