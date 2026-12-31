module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_higher_vanishing_chart.relative_cech_split_descent_nice_split.ext_zero_of_contraction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.proper_direct_image_upper_bound.Child1
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_higher_vanishing_chart.relative_cech_split_descent_nice_split.direct_image_vanishing_of_ext_locally_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image.api.map_app

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian CategoryTheory.Sheaf Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open Stacks.Cohomology.SheafOfSets

namespace HodgeAtoms.Stack

universe w u

variable {C D : Type u} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {R : Sheaf J CommRingCat.{u}} {S : Sheaf K CommRingCat.{u}}

/-- The inverse images of the sheafified representables along a morphism of ringed topoi. -/
noncomputable abbrev inverseImageRepresentable (φ : RingedToposMorphism R S) :
    C ⥤ Sheaf K (Type u) :=
  yoneda ⋙ presheafToSheaf J (Type u) ⋙ φ.geometric.L

/-- Sections of a module direct image over `W` are the maps from the free abelian sheaf on the
inverse image of the sheaf represented by `W`, naturally in the module and in `W`. -/
private theorem exists_directImage_sections_equiv (φ : RingedToposMorphism R S) :
    ∃ sec : ∀ (M : SheafOfModules.{u} (ringCatSheaf S)) (W : C),
      ↑(((SheafOfModules.toSheaf (ringCatSheaf R)).obj
          ((moduleDirectImage φ).obj M)).obj.obj (op W)) ≃
        (freeAbelianSheafOn K ((inverseImageRepresentable φ).obj W) ⟶
          (SheafOfModules.toSheaf (ringCatSheaf S)).obj M),
      (∀ {M N : SheafOfModules.{u} (ringCatSheaf S)} (f : M ⟶ N) (W : C)
        (y : ↑(((SheafOfModules.toSheaf (ringCatSheaf R)).obj
          ((moduleDirectImage φ).obj M)).obj.obj (op W))),
        sec N W (((SheafOfModules.toSheaf (ringCatSheaf R)).map
          ((moduleDirectImage φ).map f)).hom.app (op W) y) =
          sec M W y ≫ (SheafOfModules.toSheaf (ringCatSheaf S)).map f) ∧
      (∀ (M : SheafOfModules.{u} (ringCatSheaf S)) {W W' : C} (g : W' ⟶ W)
        (y : ↑(((SheafOfModules.toSheaf (ringCatSheaf R)).obj
          ((moduleDirectImage φ).obj M)).obj.obj (op W))),
        sec M W' (((SheafOfModules.toSheaf (ringCatSheaf R)).obj
          ((moduleDirectImage φ).obj M)).obj.map g.op y) =
          freeAbelianSheafOnMap K ((inverseImageRepresentable φ).map g) ≫ sec M W y) := by
  let G := SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{u})
  let A := sheafificationAdjunction J (Type u)
  let B := φ.geometric.adj
  let E := Stacks.CategoryTheory.Presheaf.freeAbelianSheafAdj K
  let hom : ∀ (F F' : Sheaf K (Type u)), (F ⟶ F') ≃ (F.obj ⟶ F'.obj) := fun F F' =>
    (fullyFaithfulSheafToPresheaf K (Type u)).homEquiv
  refine ⟨fun M W => (show (φ.geometric.R.obj (G.obj M)).obj.obj (op W) ≃ _ from
    yonedaEquiv.symm.trans ((A.homEquiv (yoneda.obj W) (φ.geometric.R.obj (G.obj M))).symm.trans
      ((B.homEquiv _ (G.obj M)).symm.trans ((hom _ (G.obj M)).trans
        (E.homEquiv _ ((SheafOfModules.toSheaf (ringCatSheaf S)).obj M)).symm)))), ?_, ?_⟩
  · intro M N f W y
    have h₁ : yonedaEquiv.symm ((φ.geometric.R.map (G.map f)).hom.app (op W) y) =
        yonedaEquiv.symm y ≫ (φ.geometric.R.map (G.map f)).hom :=
      (yonedaEquiv_symm_naturality_right W (φ.geometric.R.map (G.map f)).hom y).symm
    have h₂ := A.homEquiv_naturality_right_symm (yonedaEquiv.symm y) (φ.geometric.R.map (G.map f))
    have h₃ := B.homEquiv_naturality_right_symm
      ((A.homEquiv (yoneda.obj W) (φ.geometric.R.obj (G.obj M))).symm (yonedaEquiv.symm y))
      (G.map f)
    have h₄ := E.homEquiv_naturality_right_symm
      ((B.homEquiv _ (G.obj M)).symm
        ((A.homEquiv (yoneda.obj W) (φ.geometric.R.obj (G.obj M))).symm
          (yonedaEquiv.symm y))).hom ((SheafOfModules.toSheaf (ringCatSheaf S)).map f)
    refine Eq.trans ?_ h₄
    refine congrArg (E.homEquiv _ ((SheafOfModules.toSheaf (ringCatSheaf S)).obj N)).symm ?_
    refine congrArg (fun z => (hom _ (G.obj N)) z) (Eq.trans ?_ h₃)
    refine congrArg (B.homEquiv _ (G.obj N)).symm (Eq.trans ?_ h₂)
    refine congrArg (A.homEquiv (yoneda.obj W) (φ.geometric.R.obj (G.obj N))).symm
      (Eq.trans ?_ h₁)
    exact congrArg yonedaEquiv.symm (moduleDirectImage_map_app φ f (op W) y)
  · intro M W W' g y
    have h₁ : yonedaEquiv.symm ((φ.geometric.R.obj (G.obj M)).obj.map g.op y) =
        yoneda.map g ≫ yonedaEquiv.symm y :=
      (yonedaEquiv_symm_naturality_left g (φ.geometric.R.obj (G.obj M)).obj y).symm
    have h₂ := A.homEquiv_naturality_left_symm (yoneda.map g)
      (Y := φ.geometric.R.obj (G.obj M)) (yonedaEquiv.symm y)
    have h₃ := B.homEquiv_naturality_left_symm ((presheafToSheaf J (Type u)).map (yoneda.map g))
      ((A.homEquiv (yoneda.obj W) (φ.geometric.R.obj (G.obj M))).symm (yonedaEquiv.symm y))
    have h₄ := E.homEquiv_naturality_left_symm
      ((inverseImageRepresentable φ).map g).hom
      (Y := (SheafOfModules.toSheaf (ringCatSheaf S)).obj M)
      ((B.homEquiv _ (G.obj M)).symm
        ((A.homEquiv (yoneda.obj W) (φ.geometric.R.obj (G.obj M))).symm
          (yonedaEquiv.symm y))).hom
    refine Eq.trans ?_ h₄
    refine congrArg (E.homEquiv _ ((SheafOfModules.toSheaf (ringCatSheaf S)).obj M)).symm ?_
    refine congrArg (fun z => (hom _ (G.obj M)) z) (Eq.trans ?_ h₃)
    refine congrArg (B.homEquiv _ (G.obj M)).symm (Eq.trans ?_ h₂)
    exact congrArg (A.homEquiv (yoneda.obj W') (φ.geometric.R.obj (G.obj M))).symm h₁

/-- Let `φ` be a morphism of ringed topoi given on small sites and `M` a module on its source.
If every positive-degree class with values in `M` over the inverse image of the sheaf represented
by an object `W` dies after a covering of `W`, then all higher direct images of `M` vanish. -/
theorem isZero_rightDerived_moduleDirectImage_of_ext_locally_zero (φ : RingedToposMorphism R S)
    [HasExt.{w} (Sheaf K AddCommGrpCat.{u})]
    (M : SheafOfModules.{u} (ringCatSheaf S))
    (hM : ∀ (W : C) (n : ℕ)
      (ξ : Ext.{w} (freeAbelianSheafOn K ((inverseImageRepresentable φ).obj W))
        ((SheafOfModules.toSheaf (ringCatSheaf S)).obj M) (n + 1)),
      ∃ T ∈ J W, ∀ ⦃W' : C⦄ (g : W' ⟶ W), T g →
        (Ext.mk₀ (freeAbelianSheafOnMap K ((inverseImageRepresentable φ).map g))).comp ξ
          (zero_add _) = 0) (n : ℕ) :
    letI : (moduleDirectImage φ).Additive := _root_.Child1 φ
    IsZero (((moduleDirectImage φ).rightDerived (n + 1)).obj M) := by
  let _ : (moduleDirectImage φ).Additive := _root_.Child1 φ
  have : (moduleDirectImage φ).IsRightAdjoint :=
    ⟨⟨_, ⟨modulePullbackDirectImageAdjunction _ _ φ⟩⟩⟩
  obtain ⟨sec, h₁, h₂⟩ := exists_directImage_sections_equiv φ
  exact isZero_rightDerived_of_ext_locally_zero K J (inverseImageRepresentable φ)
    (moduleDirectImage φ) sec h₁ h₂ M hM n

end HodgeAtoms.Stack
