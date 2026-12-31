module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.transition_class_tensor_lawsChild1_public.cechSigmaOfMathlib
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.transition_class_tensor_lawsChild1_public.cechSigmaOfMathlib.api
import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Basic
import Mathlib.Algebra.Homology.ConcreteCategory
import TauCeti.Algebra.Category.Grp.Preadditive
import TauCeti.Algebra.Category.Grp.ForgetCorepresentable

public section

open CategoryTheory TopologicalSpace Opposite

namespace HodgeAtoms

/-- An Oka Čech 1-cocycle gives a cycle in Mathlib's Čech complex whose image
under `iCycles` is `cechSigmaOfMathlib F W u`, with pair projections given by
restriction of the Oka components. -/
theorem cechSigmaOfMathlib_cycle {Y : Type} [TopologicalSpace Y]
    (F : Sheaf (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat.{0})
    {ι : Type} (W : ι → Opens Y)
    (u : TopCat.Presheaf.CechCochain (X := TopCat.of Y) W F.obj 1)
    (hu : TopCat.Presheaf.cechD W F.obj 1 u = 0) :
    ∃ z : (((CategoryTheory.cechComplexFunctor (C := Opens Y)
        (A := AddCommGrpCat.{0}) W).obj F.obj).cycles 1),
      AddCommGrpCat.Hom.hom
          (((CategoryTheory.cechComplexFunctor (C := Opens Y)
            (A := AddCommGrpCat.{0}) W).obj F.obj).iCycles 1) z =
        cechSigmaOfMathlib F W u ∧
      ∀ p : Fin 2 → ι,
        AddCommGrpCat.Hom.hom
            (((CategoryTheory.cechComplexFunctor (C := Opens Y)
              (A := AddCommGrpCat.{0}) W).obj F.obj).iCycles 1 ≫
              Limits.Pi.π _ p) z =
          F.obj.map (homOfLE (show (∏ᶜ fun a => W (p a)) ≤
            TopCat.Presheaf.cechOpen (X := TopCat.of Y) W p from
            le_iInf fun a => leOfHom (Limits.Pi.π _ a))).op
            (u p) := by
  set K := ((CategoryTheory.cechComplexFunctor (C := Opens Y)
    (A := AddCommGrpCat.{0}) W).obj F.obj) with hK
  have hd : AddCommGrpCat.Hom.hom (K.d 1 2) (cechSigmaOfMathlib F W u) = 0 := by
    have hpi_ext : ∀ {x y : ((∏ᶜ fun τ : Fin 3 → ι => F.obj.obj (Opposite.op
        (∏ᶜ fun a => W (τ a)))) : AddCommGrpCat.{0})},
        (∀ τ, (Limits.Pi.π (fun τ : Fin 3 → ι => F.obj.obj (Opposite.op
            (∏ᶜ fun a => W (τ a)))) τ) x =
          (Limits.Pi.π (fun τ : Fin 3 → ι => F.obj.obj (Opposite.op
            (∏ᶜ fun a => W (τ a)))) τ) y) → x = y := by
      intro x y h
      apply (AddCommGrpCat.uliftZMultiplesAddEquiv _).symm.injective
      refine Limits.Pi.hom_ext _ _ fun b => ?_
      apply (AddCommGrpCat.uliftZMultiplesAddEquiv _).injective
      rw [AddCommGrpCat.uliftZMultiplesAddEquiv_comp,
        AddCommGrpCat.uliftZMultiplesAddEquiv_comp,
        AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
      exact h b
    apply hpi_ext
    intro τ
    have hτle : (∏ᶜ fun a => W (τ a)) ≤
        TopCat.Presheaf.cechOpen (X := TopCat.of Y) W τ :=
      le_iInf fun a => leOfHom (Limits.Pi.π _ a)
    have hterm : ∀ m : Fin 3,
        AddCommGrpCat.Hom.hom (Limits.Pi.π
            (fun σ : Fin 2 → ι => F.obj.obj (Opposite.op
              (∏ᶜ fun a => W (σ a)))) (τ ∘ m.succAbove) ≫
          F.obj.map (Limits.Pi.lift (fun x : Fin 2 =>
            Limits.Pi.π (fun j => W (τ j)) (m.succAbove x))).op)
          (cechSigmaOfMathlib F W u) =
        F.obj.map (homOfLE hτle).op (F.obj.map
            (homOfLE (TopCat.Presheaf.cechOpen_le_comp (X := TopCat.of Y) W τ m.succAbove)).op
            (u (τ ∘ m.succAbove))) := by
      intro m
      have hσ : (∏ᶜ fun a => W ((τ ∘ m.succAbove) a)) ≤
          TopCat.Presheaf.cechOpen (X := TopCat.of Y) W (τ ∘ m.succAbove) :=
        le_iInf fun a => leOfHom (Limits.Pi.π _ a)
      have hAB : (homOfLE hσ).op ≫ (Limits.Pi.lift (fun x : Fin 2 =>
            Limits.Pi.π (fun j => W (τ j)) (m.succAbove x))).op =
          ((homOfLE (TopCat.Presheaf.cechOpen_le_comp (X := TopCat.of Y) W τ m.succAbove)).op ≫
            (homOfLE hτle).op :
            Opposite.op (TopCat.Presheaf.cechOpen (X := TopCat.of Y) W
                (τ ∘ m.succAbove)) ⟶
              Opposite.op (∏ᶜ fun a => W (τ a))) :=
        Subsingleton.elim _ _
      calc AddCommGrpCat.Hom.hom (Limits.Pi.π
              (fun σ : Fin 2 → ι => F.obj.obj (Opposite.op
                (∏ᶜ fun a => W (σ a)))) (τ ∘ m.succAbove) ≫
            F.obj.map (Limits.Pi.lift (fun x : Fin 2 =>
              Limits.Pi.π (fun j => W (τ j)) (m.succAbove x))).op)
            (cechSigmaOfMathlib F W u)
          = F.obj.map (Limits.Pi.lift (fun x : Fin 2 =>
                Limits.Pi.π (fun j => W (τ j)) (m.succAbove x))).op
              (F.obj.map (homOfLE hσ).op (u (τ ∘ m.succAbove))) := by
            rw [AddCommGrpCat.comp_apply, cechSigmaOfMathlib_f_π]
        _ = F.obj.map ((homOfLE hσ).op ≫ (Limits.Pi.lift (fun x : Fin 2 =>
                Limits.Pi.π (fun j => W (τ j)) (m.succAbove x))).op)
              (u (τ ∘ m.succAbove)) := by
            rw [← AddCommGrpCat.comp_apply, ← F.obj.map_comp]
        _ = F.obj.map ((homOfLE
                (TopCat.Presheaf.cechOpen_le_comp (X := TopCat.of Y) W τ m.succAbove)).op ≫
              (homOfLE hτle).op) (u (τ ∘ m.succAbove)) := by
            rw [hAB]
        _ = F.obj.map (homOfLE hτle).op (F.obj.map
              (homOfLE (TopCat.Presheaf.cechOpen_le_comp (X := TopCat.of Y) W τ m.succAbove)).op
              (u (τ ∘ m.succAbove))) := by
            rw [F.obj.map_comp, AddCommGrpCat.comp_apply]
    have hdπ : K.d 1 2 ≫ Limits.Pi.π
          (fun τ : Fin 3 → ι => F.obj.obj (Opposite.op
            (∏ᶜ fun a => W (τ a)))) τ =
        ∑ m : Fin 3, (-1 : ℤ) ^ (m : ℕ) • (Limits.Pi.π
            (fun σ : Fin 2 → ι => F.obj.obj (Opposite.op
              (∏ᶜ fun a => W (σ a)))) (τ ∘ m.succAbove) ≫
          F.obj.map (Limits.Pi.lift (fun x : Fin 2 =>
            Limits.Pi.π (fun j => W (τ j)) (m.succAbove x))).op) :=
      TauCeti.CategoryTheory.cechComplexFunctor_obj_d_comp_π W F.obj 1 τ
    calc (Limits.Pi.π (fun τ : Fin 3 → ι => F.obj.obj (Opposite.op
              (∏ᶜ fun a => W (τ a)))) τ)
            (AddCommGrpCat.Hom.hom (K.d 1 2) (cechSigmaOfMathlib F W u))
        = AddCommGrpCat.Hom.hom (K.d 1 2 ≫ Limits.Pi.π
            (fun τ : Fin 3 → ι => F.obj.obj (Opposite.op
              (∏ᶜ fun a => W (τ a)))) τ) (cechSigmaOfMathlib F W u) :=
        (AddCommGrpCat.comp_apply _ _ _).symm
      _ = ∑ m : Fin 3, AddCommGrpCat.Hom.hom
            ((-1 : ℤ) ^ (m : ℕ) • (Limits.Pi.π
              (fun σ : Fin 2 → ι => F.obj.obj (Opposite.op
                (∏ᶜ fun a => W (σ a)))) (τ ∘ m.succAbove) ≫
              F.obj.map (Limits.Pi.lift (fun x : Fin 2 =>
                Limits.Pi.π (fun j => W (τ j)) (m.succAbove x))).op))
            (cechSigmaOfMathlib F W u) := by
        rw [hdπ]
        exact AddCommGrpCat.sum_apply _ _ _
      _ = ∑ m : Fin 3, (-1 : ℤ) ^ (m : ℕ) • AddCommGrpCat.Hom.hom
            (Limits.Pi.π (fun σ : Fin 2 → ι => F.obj.obj (Opposite.op
                (∏ᶜ fun a => W (σ a)))) (τ ∘ m.succAbove) ≫
              F.obj.map (Limits.Pi.lift (fun x : Fin 2 =>
                Limits.Pi.π (fun j => W (τ j)) (m.succAbove x))).op)
            (cechSigmaOfMathlib F W u) :=
        Finset.sum_congr rfl fun m _ => by
          simp only [AddCommGrpCat.hom_zsmul, AddMonoidHom.zsmul_apply]
      _ = ∑ m : Fin 3, F.obj.map (homOfLE hτle).op
            ((-1 : ℤ) ^ (m : ℕ) • F.obj.map
              (homOfLE (TopCat.Presheaf.cechOpen_le_comp (X := TopCat.of Y) W τ m.succAbove)).op
              (u (τ ∘ m.succAbove))) :=
        Finset.sum_congr rfl fun m _ => by rw [hterm m, map_zsmul]
      _ = F.obj.map (homOfLE hτle).op
            (∑ m : Fin 3, (-1 : ℤ) ^ (m : ℕ) • F.obj.map
              (homOfLE (TopCat.Presheaf.cechOpen_le_comp (X := TopCat.of Y) W τ m.succAbove)).op
              (u (τ ∘ m.succAbove))) := by
        rw [map_sum]
      _ = F.obj.map (homOfLE hτle).op
            ((TopCat.Presheaf.cechD W F.obj 1 u) τ) := by
        rw [TopCat.Presheaf.cechD_apply]
      _ = (Limits.Pi.π (fun τ : Fin 3 → ι => F.obj.obj (Opposite.op
              (∏ᶜ fun a => W (τ a)))) τ) 0 := by
        rw [hu]
        simp
  letI : HasForget₂ AddCommGrpCat.{0} Ab.{0} := ⟨𝟭 AddCommGrpCat.{0}, rfl⟩
  haveI : (forget₂ AddCommGrpCat.{0} Ab.{0}).Additive := by
    show (𝟭 AddCommGrpCat.{0}).Additive
    infer_instance
  haveI : (forget₂ AddCommGrpCat.{0} Ab.{0}).PreservesHomology := by
    show (𝟭 AddCommGrpCat.{0}).PreservesHomology
    constructor <;> infer_instance
  have hx : ((forget₂ AddCommGrpCat Ab).map (K.d 1 2))
      (cechSigmaOfMathlib F W u) = 0 := hd
  have hj : (ComplexShape.up ℕ).next 1 = 2 :=
    ComplexShape.next_eq' _ rfl
  refine ⟨K.cyclesMk (cechSigmaOfMathlib F W u) 2 hj hx, ?_, ?_⟩
  · exact K.i_cyclesMk (cechSigmaOfMathlib F W u) 2 hj hx
  · intro p
    have hz : AddCommGrpCat.Hom.hom (K.iCycles 1)
        (K.cyclesMk (cechSigmaOfMathlib F W u) 2 hj hx) =
        cechSigmaOfMathlib F W u :=
      K.i_cyclesMk (cechSigmaOfMathlib F W u) 2 hj hx
    calc AddCommGrpCat.Hom.hom (K.iCycles 1 ≫ Limits.Pi.π
          (fun τ : Fin 2 → ι => F.obj.obj (Opposite.op
            (∏ᶜ fun a => W (τ a)))) p)
          (K.cyclesMk (cechSigmaOfMathlib F W u) 2 hj hx)
        = AddCommGrpCat.Hom.hom (Limits.Pi.π
            (fun τ : Fin 2 → ι => F.obj.obj (Opposite.op
              (∏ᶜ fun a => W (τ a)))) p)
            (AddCommGrpCat.Hom.hom (K.iCycles 1)
              (K.cyclesMk (cechSigmaOfMathlib F W u) 2 hj hx)) :=
        (AddCommGrpCat.comp_apply _ _ _).symm
      _ = F.obj.map (homOfLE (show (∏ᶜ fun a => W (p a)) ≤
            TopCat.Presheaf.cechOpen (X := TopCat.of Y) W p from
            le_iInf fun a => leOfHom (Limits.Pi.π _ a))).op (u p) := by
        rw [hz]
        exact cechSigmaOfMathlib_f_π F W u p

end HodgeAtoms
