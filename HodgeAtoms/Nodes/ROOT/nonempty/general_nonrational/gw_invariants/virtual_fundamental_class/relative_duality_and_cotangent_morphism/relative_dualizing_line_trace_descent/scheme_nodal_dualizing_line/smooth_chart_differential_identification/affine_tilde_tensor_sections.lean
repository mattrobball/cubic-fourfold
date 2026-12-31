module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.line_bundle_cohomology.cubic_hypersurface_twist_exact_sequence.twist_square.forget_tensor_map
public import TauCeti.AlgebraicGeometry.Modules.Tilde.Monoidal
import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorAlgebraConstruction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.adjunction_from_conormal.determinant_wedge_formula
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Sections
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Affine
import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.adjunction_from_conormal.exterior_power_mul_wedge_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.ses_det_lift_formula
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.sheaf_contraction_sections
public section
open CategoryTheory AlgebraicGeometry Opposite exteriorPower
open scoped TensorProduct MonoidalCategory
universe u
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
@[blueprint "HodgeAtoms.tilde_tensor_delta_tmul"]
theorem tilde_tensor_delta_tmul {R : CommRingCat.{u}} (M N : ModuleCat.{u} R)
    (m : M) (n : N) :
    (Functor.Monoidal.μIso (tilde.functor R) M N).inv.app ⊤
      (tilde.toOpen (M ⊗ N) ⊤ (m ⊗ₜ[R] n)) =
    Scheme.Modules.tmulRight (tilde M) (tilde.toOpen N ⊤ n) (tilde.toOpen M ⊤ m) := by
  let e := Functor.Monoidal.μIso (tilde.functor R) M N
  have hμ := TauCeti.AlgebraicGeometry.tilde_μ_app_top_toOpen M N m n
  have hb := forgetTensorMap_comp_apply_tmulRight (X := Spec R) (F := tilde M) (L := tilde N) (op (⊤ : (Spec R).Opens))
    (tilde.toOpen M ⊤ m) (tilde.toOpen N ⊤ n) (Functor.LaxMonoidal.μ (tilde.functor R) M N)
  rw [ModuleCat.comp_apply] at hb
  have hμ' := hb.symm.trans hμ
  change e.hom.app ⊤ (Scheme.Modules.tmulRight (tilde M) (tilde.toOpen N ⊤ n)
    (tilde.toOpen M ⊤ m)) = tilde.toOpen (M ⊗ N) ⊤ (m ⊗ₜ[R] n) at hμ'
  have h := congrArg (e.inv.app ⊤) hμ' 
  have hc : e.inv.app ⊤ (e.hom.app ⊤
      (Scheme.Modules.tmulRight (tilde M) (tilde.toOpen N ⊤ n) (tilde.toOpen M ⊤ m))) =
      Scheme.Modules.tmulRight (tilde M) (tilde.toOpen N ⊤ n) (tilde.toOpen M ⊤ m) :=
    Stacks.SheafOfModules.iso_inv_hom_app_apply e (op ⊤) _
  exact h.symm.trans hc

set_option profiler true in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private theorem sheaf_wedge_aux {Y : Scheme.{u}} (N E Q : Y.Modules) (m : ℕ) (a : N ⟶ E) (b : E ⟶ Q)
    (w : (SheafOfModules.exteriorPower Y.sheaf m).obj N ⊗ Q ⟶
      (SheafOfModules.exteriorPower Y.sheaf (m + 1)).obj E)
    (hw : (𝟙 ((SheafOfModules.exteriorPower Y.sheaf m).obj N) ⊗ₘ b) ≫ w =
      (((SheafOfModules.exteriorPower Y.sheaf m).map a) ⊗ₘ
        ((SheafOfModules.exteriorPowerOneIso Y.sheaf).inv.app E)) ≫
        SheafOfModules.exteriorPowerMul E m 1)
    (U : Y.Opens) (x : Fin m → Γ(N, U)) (z : Fin 1 → Γ(E, U)) :
    Scheme.Modules.Hom.app w U (Scheme.Modules.tmulRight ((SheafOfModules.exteriorPower Y.sheaf m).obj N)
      (b.app U (Scheme.Modules.Hom.app ((SheafOfModules.exteriorPowerOneIso Y.sheaf).hom.app E) U (E.exteriorPowerSections U 1 (ModuleCat.exteriorPower.mk z))))
      (N.exteriorPowerSections U m (ModuleCat.exteriorPower.mk x))) =
    Scheme.Modules.Hom.app (SheafOfModules.exteriorPowerMul E m 1) U
      (Scheme.Modules.Hom.app
        (((SheafOfModules.exteriorPower Y.sheaf m).map a) ⊗ₘ
          ((SheafOfModules.exteriorPowerOneIso Y.sheaf).inv.app E)) U
        (Scheme.Modules.tmulRight ((SheafOfModules.exteriorPower Y.sheaf m).obj N) (Scheme.Modules.Hom.app ((SheafOfModules.exteriorPowerOneIso Y.sheaf).hom.app E) U (E.exteriorPowerSections U 1 (ModuleCat.exteriorPower.mk z))) (N.exteriorPowerSections U m (ModuleCat.exteriorPower.mk x)))) := by
  let e : Iso (C := Y.Modules) ((SheafOfModules.exteriorPower Y.sheaf 1).obj E) E :=
    (SheafOfModules.exteriorPowerOneIso Y.sheaf).app E
  let n := N.exteriorPowerSections U m (ModuleCat.exteriorPower.mk x)
  let z₁ := E.exteriorPowerSections U 1 (ModuleCat.exteriorPower.mk z)
  let v := e.hom.app U z₁
  have h := congrArg (fun t : ((SheafOfModules.exteriorPower Y.sheaf m).obj N ⊗ E) ⟶
      (SheafOfModules.exteriorPower Y.sheaf (m + 1)).obj E =>
        Scheme.Modules.Hom.app t U (Scheme.Modules.tmulRight ((SheafOfModules.exteriorPower Y.sheaf m).obj N) v n)) hw
  erw [Scheme.Modules.Hom.comp_app (U := U)
      (𝟙 ((SheafOfModules.exteriorPower Y.sheaf m).obj N) ⊗ₘ b) w,
    Scheme.Modules.Hom.comp_app (U := U)
      (((SheafOfModules.exteriorPower Y.sheaf m).map a) ⊗ₘ
        ((SheafOfModules.exteriorPowerOneIso Y.sheaf).inv.app E))
      (SheafOfModules.exteriorPowerMul E m 1)] at h
  simp only [ConcreteCategory.comp_apply] at h
  have h1 := sheafTensorHom_app_tmulRight U (𝟙 ((SheafOfModules.exteriorPower Y.sheaf m).obj N)) b v n
  rw [h1] at h
  simp only [Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply] at h
  exact h

private theorem sheaf_wedge_aux2 {Y : Scheme.{u}} (N E Q : Y.Modules) (m : ℕ) (a : N ⟶ E) (b : E ⟶ Q)
    (w : (SheafOfModules.exteriorPower Y.sheaf m).obj N ⊗ Q ⟶
      (SheafOfModules.exteriorPower Y.sheaf (m + 1)).obj E)
    (hw : (𝟙 ((SheafOfModules.exteriorPower Y.sheaf m).obj N) ⊗ₘ b) ≫ w =
      (((SheafOfModules.exteriorPower Y.sheaf m).map a) ⊗ₘ
        ((SheafOfModules.exteriorPowerOneIso Y.sheaf).inv.app E)) ≫
        SheafOfModules.exteriorPowerMul E m 1)
    (U : Y.Opens) (x : Fin m → Γ(N, U)) (z : Fin 1 → Γ(E, U)) :
    Scheme.Modules.Hom.app w U (Scheme.Modules.tmulRight ((SheafOfModules.exteriorPower Y.sheaf m).obj N)
      (b.app U (Scheme.Modules.Hom.app ((SheafOfModules.exteriorPowerOneIso Y.sheaf).hom.app E) U (E.exteriorPowerSections U 1 (ModuleCat.exteriorPower.mk z))))
      (N.exteriorPowerSections U m (ModuleCat.exteriorPower.mk x))) =
    Scheme.Modules.Hom.app (SheafOfModules.exteriorPowerMul E m 1) U
      (Scheme.Modules.tmulRight ((SheafOfModules.exteriorPower Y.sheaf m).obj E) (E.exteriorPowerSections U 1 (ModuleCat.exteriorPower.mk z)) (E.exteriorPowerSections U m (ModuleCat.exteriorPower.mk (fun j => a.app U (x j))))) := by
  have h := sheaf_wedge_aux N E Q m a b w hw U x z
  have hone : Scheme.Modules.Hom.app ((SheafOfModules.exteriorPowerOneIso Y.sheaf).inv.app E) U (Scheme.Modules.Hom.app ((SheafOfModules.exteriorPowerOneIso Y.sheaf).hom.app E) U (E.exteriorPowerSections U 1 (ModuleCat.exteriorPower.mk z))) =
      E.exteriorPowerSections U 1 (ModuleCat.exteriorPower.mk z) :=
    Stacks.SheafOfModules.iso_inv_hom_app_apply
      ((SheafOfModules.exteriorPowerOneIso Y.sheaf).app E) (op U) _
  have hnat : Scheme.Modules.Hom.app ((SheafOfModules.exteriorPower Y.sheaf m).map a) U (N.exteriorPowerSections U m (ModuleCat.exteriorPower.mk x)) =
      E.exteriorPowerSections U m (ModuleCat.exteriorPower.mk (fun j => a.app U (x j))) := by
    have happ : E.exteriorPowerSections U m
          (ModuleCat.exteriorPower.map
            ((AlgebraicGeometry.Scheme.Modules.sectionsFunctor U).map a) m
            (ModuleCat.exteriorPower.mk x)) =
        (AlgebraicGeometry.Scheme.Modules.sectionsFunctor U).map
          ((SheafOfModules.exteriorPower Y.sheaf m).map a)
          (N.exteriorPowerSections U m (ModuleCat.exteriorPower.mk x)) :=
      ConcreteCategory.congr_hom (N.exteriorPowerSections_naturality a U m)
        (ModuleCat.exteriorPower.mk x)
    erw [ModuleCat.exteriorPower.map_mk] at happ
    exact happ.symm
  have h2 := sheafTensorHom_app_tmulRight U ((SheafOfModules.exteriorPower Y.sheaf m).map a)
      ((SheafOfModules.exteriorPowerOneIso Y.sheaf).inv.app E) (Scheme.Modules.Hom.app ((SheafOfModules.exteriorPowerOneIso Y.sheaf).hom.app E) U (E.exteriorPowerSections U 1 (ModuleCat.exteriorPower.mk z))) (N.exteriorPowerSections U m (ModuleCat.exteriorPower.mk x))
  have step := congrArg (fun t => Scheme.Modules.Hom.app
      (SheafOfModules.exteriorPowerMul E m 1) U t) h2
  rw [hone, hnat] at step
  exact h.trans step

@[blueprint "HodgeAtoms.sheaf_wedge_equation_sections"]
theorem sheaf_wedge_equation_sections {Y : Scheme.{u}} (N E Q : Y.Modules) (m : ℕ) (a : N ⟶ E) (b : E ⟶ Q)
    (w : (SheafOfModules.exteriorPower Y.sheaf m).obj N ⊗ Q ⟶
      (SheafOfModules.exteriorPower Y.sheaf (m + 1)).obj E)
    (hw : (𝟙 ((SheafOfModules.exteriorPower Y.sheaf m).obj N) ⊗ₘ b) ≫ w =
      (((SheafOfModules.exteriorPower Y.sheaf m).map a) ⊗ₘ
        ((SheafOfModules.exteriorPowerOneIso Y.sheaf).inv.app E)) ≫
        SheafOfModules.exteriorPowerMul E m 1)
    (U : Y.Opens) (x : Fin m → Γ(N, U)) (z : Fin 1 → Γ(E, U)) :
    Scheme.Modules.Hom.app w U (Scheme.Modules.tmulRight ((SheafOfModules.exteriorPower Y.sheaf m).obj N)
      (b.app U (Scheme.Modules.Hom.app ((SheafOfModules.exteriorPowerOneIso Y.sheaf).hom.app E) U
        (E.exteriorPowerSections U 1 (ModuleCat.exteriorPower.mk z))))
      (N.exteriorPowerSections U m (ModuleCat.exteriorPower.mk x))) =
      E.exteriorPowerSections U (m + 1) (ModuleCat.exteriorPower.mk
        (Fin.append (fun j => a.app U (x j)) z)) := by
  exact (sheaf_wedge_aux2 N E Q m a b w hw U x z).trans
    (exteriorPowerMul_app_tmulRight_wedge E m 1 U (fun j => a.app U (x j)) z)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
@[blueprint "HodgeAtoms.affine_sheaf_wedge_sections"]
theorem affine_sheaf_wedge_sections {R : CommRingCat.{u}} (N E Q : ModuleCat.{u} R) (m : ℕ) (a : N ⟶ E) (b : tilde E ⟶ tilde Q)
    (w : (SheafOfModules.exteriorPower (Spec R).sheaf m).obj (tilde N) ⊗ tilde Q ⟶
      (SheafOfModules.exteriorPower (Spec R).sheaf (m + 1)).obj (tilde E))
    (hw : (𝟙 ((SheafOfModules.exteriorPower (Spec R).sheaf m).obj (tilde N)) ⊗ₘ b) ≫ w =
      (((SheafOfModules.exteriorPower (Spec R).sheaf m).map (tilde.map a)) ⊗ₘ
        ((SheafOfModules.exteriorPowerOneIso (Spec R).sheaf).inv.app (tilde E))) ≫
        SheafOfModules.exteriorPowerMul (tilde E) m 1)
    (x : Fin m → N) (z : Fin 1 → E) :
    Scheme.Modules.Hom.app w ⊤
      (Scheme.Modules.tmulRight ((SheafOfModules.exteriorPower (Spec R).sheaf m).obj (tilde N))
        (b.app ⊤ (Scheme.Modules.Hom.app ((SheafOfModules.exteriorPowerOneIso (Spec R).sheaf).hom.app (tilde E)) ⊤
          ((TauCeti.AlgebraicGeometry.tildeExteriorPowerIso 1 E).hom.app ⊤
            (tilde.toOpen (E.exteriorPower 1) ⊤ (ModuleCat.exteriorPower.mk z)))))
        ((TauCeti.AlgebraicGeometry.tildeExteriorPowerIso m N).hom.app ⊤
          (tilde.toOpen (N.exteriorPower m) ⊤ (ModuleCat.exteriorPower.mk x)))) =
    (TauCeti.AlgebraicGeometry.tildeExteriorPowerIso (m + 1) E).hom.app ⊤
      (tilde.toOpen (E.exteriorPower (m + 1)) ⊤ (ModuleCat.exteriorPower.mk (Fin.append (a.hom ∘ x) z))) := by
  have h := sheaf_wedge_equation_sections (tilde N) (tilde E) (tilde Q) m (tilde.map a) b w hw ⊤
    (fun j => tilde.toOpen N ⊤ (x j)) (fun j => tilde.toOpen E ⊤ (z j))
  simp only [Scheme.Modules.exteriorPowerSections_mk] at h
  have hx := TauCeti.AlgebraicGeometry.tildeExteriorPowerIso_hom_toOpen_mk m N ⊤ x
  have hz := TauCeti.AlgebraicGeometry.tildeExteriorPowerIso_hom_toOpen_mk 1 E ⊤ z
  have hr := TauCeti.AlgebraicGeometry.tildeExteriorPowerIso_hom_toOpen_mk (m+1) E ⊤
    (Fin.append (a.hom ∘ x) z)
  have ha (j : Fin m) : (tilde.map a).app ⊤ (tilde.toOpen N ⊤ (x j)) =
      tilde.toOpen E ⊤ (a.hom (x j)) := by
    exact TauCeti.AlgebraicGeometry.tilde_map_val_app_toOpen a ⊤ (x j)
  have hfin : Fin.append (fun j => (tilde.map a).app ⊤ (tilde.toOpen N ⊤ (x j)))
      (fun j => tilde.toOpen E ⊤ (z j)) =
      (fun j => tilde.toOpen E ⊤ (Fin.append (a.hom ∘ x) z j)) := by
    funext j
    refine Fin.addCases ?_ ?_ j
    · intro i
      simpa only [Fin.append_left, Function.comp_apply] using ha i
    · intro i
      simp only [Fin.append_right]
  rw [hfin] at h
  rw [← hx, ← hz, ← hr] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
@[blueprint "HodgeAtoms.tilde_exteriorPower_one_section"]
theorem tilde_exteriorPower_one_section {R : CommRingCat.{u}} (E : ModuleCat.{u} R) (z : Fin 1 → E) :
    Scheme.Modules.Hom.app ((SheafOfModules.exteriorPowerOneIso (Spec R).sheaf).hom.app (tilde E)) ⊤
      ((TauCeti.AlgebraicGeometry.tildeExteriorPowerIso 1 E).hom.app ⊤
        (tilde.toOpen (E.exteriorPower 1) ⊤ (ModuleCat.exteriorPower.mk z))) =
      tilde.toOpen E ⊤ (z 0) := by
  have hz := TauCeti.AlgebraicGeometry.tildeExteriorPowerIso_hom_toOpen_mk 1 E ⊤ z
  have hz' : Scheme.Modules.Hom.app (TauCeti.AlgebraicGeometry.tildeExteriorPowerIso 1 E).hom ⊤
      (tilde.toOpen (E.exteriorPower 1) ⊤ (ModuleCat.exteriorPower.mk z)) =
      (tilde E).exteriorPowerMk (R := (Spec R).sheaf) (op ⊤) (fun j => tilde.toOpen E ⊤ (z j)) := hz
  rw [hz']
  erw [SheafOfModules.exteriorPowerMk_def (tilde E) (op ⊤) (fun j => tilde.toOpen E ⊤ (z j))]
  have hunit := SheafOfModules.unit_comp_val_exteriorPowerOneIso_hom_app (tilde E)
  have hv := congrArg (fun φ => φ.app (op (⊤ : (Spec R).Opens))) hunit
  have hv' := ConcreteCategory.congr_hom hv
    (ModuleCat.exteriorPower.mk (fun j : Fin 1 => tilde.toOpen E ⊤ (z j)))
  simp only [PresheafOfModules.comp_app, SheafOfModules.comp_val, ConcreteCategory.comp_apply,
    PresheafOfModulesOfCommRing.exteriorPowerOneIso_hom_app_app,
    ModuleCat.exteriorPower.iso₁_hom_apply] at hv'
  have hmk := ModuleCat.exteriorPower.iso₁_hom_apply
    (M := (Scheme.Modules.sectionsFunctor (X := Spec R) ⊤).obj (tilde E))
    (fun j : Fin 1 => tilde.toOpen E ⊤ (z j))
  erw [ModuleCat.comp_apply, ModuleCat.comp_apply, hmk] at hv'
  exact hv' 

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
@[blueprint "HodgeAtoms.affine_ses_wedge_sections"]
theorem affine_ses_wedge_sections {R : CommRingCat.{u}} (N E Q : ModuleCat.{u} R) (m : ℕ)
    [Module.Finite R N] [Module.Projective R N] [Module.Finite R Q] [Module.Projective R Q]
    (hN : ∀ p, Module.rankAtStalk (R := R) N p = m)
    (hQ : ∀ p, Module.rankAtStalk (R := R) Q p = 1)
    (a : N ⟶ E) (b : E ⟶ Q)
    (ha : Function.Injective a.hom) (hab : Function.Exact a.hom b.hom) (hb : Function.Surjective b.hom)
    (w : (SheafOfModules.exteriorPower (Spec R).sheaf m).obj (tilde N) ⊗ tilde Q ⟶
      (SheafOfModules.exteriorPower (Spec R).sheaf (m + 1)).obj (tilde E))
    (hw : (𝟙 ((SheafOfModules.exteriorPower (Spec R).sheaf m).obj (tilde N)) ⊗ₘ tilde.map b) ≫ w =
      (((SheafOfModules.exteriorPower (Spec R).sheaf m).map (tilde.map a)) ⊗ₘ
        ((SheafOfModules.exteriorPowerOneIso (Spec R).sheaf).inv.app (tilde E))) ≫
        SheafOfModules.exteriorPowerMul (tilde E) m 1)
    (x : Fin m → N) (z : Fin 1 → Q) (v : Fin 1 → E) (hv : ∀ j, b.hom (v j) = z j) :
    Scheme.Modules.Hom.app w ⊤
      (Scheme.Modules.tmulRight ((SheafOfModules.exteriorPower (Spec R).sheaf m).obj (tilde N))
        (tilde.toOpen Q ⊤ (z 0))
        ((TauCeti.AlgebraicGeometry.tildeExteriorPowerIso m N).hom.app ⊤
          (tilde.toOpen (N.exteriorPower m) ⊤ (ModuleCat.exteriorPower.mk x)))) =
    (TauCeti.AlgebraicGeometry.tildeExteriorPowerIso (m + 1) E).hom.app ⊤
      (tilde.toOpen (E.exteriorPower (m + 1)) ⊤
        (sesDetIso hN hQ a.hom b.hom ha hab hb
          (ιMulti R m x ⊗ₜ[R] ιMulti R 1 z))) := by
  rw [sesDetIso_lift_formula hN hQ a.hom b.hom ha hab hb x z v hv]
  have h := affine_sheaf_wedge_sections N E Q m a (tilde.map b) w hw x v
  have hone := tilde_exteriorPower_one_section E v
  have hmap := TauCeti.AlgebraicGeometry.tilde_map_val_app_toOpen b ⊤ (v 0)
  have hmap' : (tilde.map b).app ⊤ (tilde.toOpen E ⊤ (v 0)) =
      tilde.toOpen Q ⊤ (b.hom (v 0)) := hmap
  erw [hone, hmap', hv 0] at h
  exact h
end HodgeAtoms
