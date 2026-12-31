module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.etale_trace_duality_base_change_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.etale_trace_duality_base_change_square.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.etale_trace_duality_base_change_square_public.dualityTargetTransport.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.etale_trace_duality_base_change_square_public.dualityTargetTransport

public noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace HodgeAtoms

variable {A A' : Type*} [Category* A] [Category* A'] [MonoidalCategory A] [MonoidalCategory A']
  [BraidedCategory A] [BraidedCategory A'] [MonoidalClosed A] [MonoidalClosed A']
  (K : A ⥤ A') [K.Braided]

/-- Evaluation of the dual of an object commutes with a braided monoidal functor, with the dual
transported by `dualTensorTransport`. -/
theorem dualTensorTransport_eval {V H : A} {V' H' : A'} (a : K.obj V ≅ V') (l : K.obj H ⟶ H') :
    μ K ((ihom V).obj (𝟙_ A) ⊗ H) V ≫
        K.map ((β_ ((ihom V).obj (𝟙_ A) ⊗ H) V).hom ≫ (α_ V ((ihom V).obj (𝟙_ A)) H).inv ≫
          ((ihom.ev V).app (𝟙_ A) ▷ H) ≫ (λ_ H).hom) ≫ l =
      (dualTensorTransport K a l ⊗ₘ a.hom) ≫
        (β_ ((ihom V').obj (𝟙_ A') ⊗ H') V').hom ≫ (α_ V' ((ihom V').obj (𝟙_ A')) H').inv ≫
          ((ihom.ev V').app (𝟙_ A') ▷ H') ≫ (λ_ H').hom := by
  set D := (ihom V).obj (𝟙_ A) with hD
  set c : K.obj D ⟶ (ihom V').obj (𝟙_ A') :=
    dualityTargetTransport K a (η K) with hc
  -- evaluation against the transported dual
  have hev : (a.hom ⊗ₘ c) ≫ (ihom.ev V').app (𝟙_ A') =
      μ K V D ≫ K.map ((ihom.ev V).app (𝟙_ A)) ≫ η K := by
    rw [tensorHom_def, Category.assoc, ← uncurry_eq, hc, uncurry_dualityTargetTransport]
  have hbr : μ K (D ⊗ H) V ≫ K.map (β_ (D ⊗ H) V).hom =
      (β_ (K.obj (D ⊗ H)) (K.obj V)).hom ≫ μ K V (D ⊗ H) :=
    Functor.LaxBraided.braided (F := K) (D ⊗ H) V
  have hassoc : K.obj V ◁ μ K D H ≫ μ K V (D ⊗ H) ≫ K.map (α_ V D H).inv =
      (α_ (K.obj V) (K.obj D) (K.obj H)).inv ≫ μ K V D ▷ K.obj H ≫ μ K (V ⊗ D) H :=
    associativity_inv K V D H
  have hun : μ K (𝟙_ A) H ≫ K.map (λ_ H).hom = η K ▷ K.obj H ≫ (λ_ (K.obj H)).hom := by
    rw [Functor.LaxMonoidal.left_unitality K H, ← comp_whiskerRight_assoc]
    simp
  have hdef : dualTensorTransport K a l = δ K D H ≫ (c ⊗ₘ l) :=
    dualTensorTransport_def K a l
  have hL : μ K (D ⊗ H) V ≫ K.map ((β_ (D ⊗ H) V).hom ≫ (α_ V D H).inv ≫
        ((ihom.ev V).app (𝟙_ A) ▷ H) ≫ (λ_ H).hom) ≫ l =
      (β_ (K.obj (D ⊗ H)) (K.obj V)).hom ≫ K.obj V ◁ δ K D H ≫
        (α_ (K.obj V) (K.obj D) (K.obj H)).inv ≫
          (μ K V D ≫ K.map ((ihom.ev V).app (𝟙_ A)) ≫ η K) ▷ K.obj H ≫
            (λ_ (K.obj H)).hom ≫ l := by
    have h3 : K.obj V ◁ δ K D H ≫ (α_ (K.obj V) (K.obj D) (K.obj H)).inv ≫
        μ K V D ▷ K.obj H ≫ μ K (V ⊗ D) H = μ K V (D ⊗ H) ≫ K.map (α_ V D H).inv := by
      rw [← hassoc, ← whiskerLeft_comp_assoc, Functor.Monoidal.δ_μ, whiskerLeft_id,
        Category.id_comp]
    simp only [Functor.map_comp, Category.assoc, comp_whiskerRight]
    have hν : K.map ((ihom.ev V).app (𝟙_ A)) ▷ K.obj H ≫ μ K (𝟙_ A) H =
        μ K (V ⊗ D) H ≫ K.map ((ihom.ev V).app (𝟙_ A) ▷ H) :=
      μ_natural_left (F := K) ((ihom.ev V).app (𝟙_ A)) H
    rw [reassoc_of% hbr, ← reassoc_of% hun, reassoc_of% hν, reassoc_of% h3]
  have h4 : (a.hom ⊗ₘ (δ K D H ≫ (c ⊗ₘ l))) =
      K.obj V ◁ δ K D H ≫ (a.hom ⊗ₘ (c ⊗ₘ l)) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
  have h5 : ((a.hom ⊗ₘ c) ⊗ₘ l) ≫ (ihom.ev V').app (𝟙_ A') ▷ H' ≫ (λ_ H').hom =
      ((a.hom ⊗ₘ c) ≫ (ihom.ev V').app (𝟙_ A')) ▷ K.obj H ≫ (λ_ (K.obj H)).hom ≫ l := by
    rw [tensorHom_def (a.hom ⊗ₘ c) l, Category.assoc, whisker_exchange_assoc,
      comp_whiskerRight, Category.assoc]
    congr 2
    exact leftUnitor_naturality l
  rw [hL, ← hev, hdef, BraidedCategory.braiding_naturality_assoc, h4, Category.assoc,
    associator_inv_naturality_assoc, h5]

end HodgeAtoms
