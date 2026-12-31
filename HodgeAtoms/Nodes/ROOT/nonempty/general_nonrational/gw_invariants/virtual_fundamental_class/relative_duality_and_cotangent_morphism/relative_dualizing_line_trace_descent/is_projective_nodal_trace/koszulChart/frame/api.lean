module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace.koszulChart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.restrict
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_local_determinant_identification.api
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.InternalHom.Flat
public import TauCeti.AlgebraicGeometry.Modules.Pullback.InternalHom.Coherence
public import TauCeti.CategoryTheory.Monoidal.Closed.Functor
public import TauCeti.CategoryTheory.Monoidal.Closed.InternalCurrying
import StacksFrontier.CategoryTheory.Monoidal.InternalHomUnitQuotient

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules (pullback pullbackComp pullbackCongr pullbackId pullbackObjUnitIso
  pullbackExteriorPowerComparison)
open TauCeti.SymmetricAlgebra (homogeneousSubmodule projToSpec)
open scoped MonoidalCategory

namespace HodgeAtoms

universe u

/-- The canonical comparison of the dual of the structure sheaf under module pullback, written
through the unit isomorphism of the closed structure. -/
noncomputable def pullbackDualUnitComparison {X X' : Scheme.{u}} (g : X' ⟶ X) :
    (pullback g).obj ((ihom (𝟙_ X.Modules)).obj (𝟙_ X.Modules)) ≅
      (ihom (𝟙_ X'.Modules)).obj (𝟙_ X'.Modules) :=
  (pullback g).mapIso ((MonoidalClosed.unitNatIso (C := X.Modules)).app (𝟙_ X.Modules)).symm
  ≪≫ pullbackObjUnitIso g
  ≪≫ (MonoidalClosed.unitNatIso (C := X'.Modules)).app (𝟙_ X'.Modules)

/-- The canonical comparison of the tensor factors of the affine determinant frame under module
pullback. -/
noncomputable def pullbackTargetComparison {X X' : Scheme.{u}} (g : X' ⟶ X) :
    (pullback g).obj (𝟙_ X.Modules ⊗ (ihom (𝟙_ X.Modules)).obj (𝟙_ X.Modules)) ≅
      𝟙_ X'.Modules ⊗ (ihom (𝟙_ X'.Modules)).obj (𝟙_ X'.Modules) :=
  @asIso _ _ _ _ (Functor.OplaxMonoidal.δ (pullback g)
      (𝟙_ X.Modules) ((ihom (𝟙_ X.Modules)).obj (𝟙_ X.Modules)))
    (Scheme.Modules.isIso_pullback_δ g _ _)
  ≪≫ MonoidalCategory.tensorIso (pullbackObjUnitIso g) (pullbackDualUnitComparison g)

/-- The comparison of the tensor factors, written out. -/
theorem pullbackTargetComparison_hom {X X' : Scheme.{u}} (g : X' ⟶ X) :
    (pullbackTargetComparison g).hom =
      Functor.OplaxMonoidal.δ (pullback g)
          (𝟙_ X.Modules) ((ihom (𝟙_ X.Modules)).obj (𝟙_ X.Modules)) ≫
        ((pullbackObjUnitIso g).hom ⊗ₘ (pullbackDualUnitComparison g).hom) := by rfl

/-- The dual-unit comparison equals the internal-Hom comparison at the unit followed by the unit
isomorphisms. -/
theorem pullbackDualUnitComparison_hom_eq {X X' : Scheme.{u}} (g : X' ⟶ X) :
    (pullbackDualUnitComparison g).hom =
      ((pullback g).ihomComparison (𝟙_ X.Modules)).app (𝟙_ X.Modules) ≫
        (ihom ((pullback g).obj (𝟙_ X.Modules))).map (pullbackObjUnitIso g).hom ≫
        (MonoidalClosed.pre (pullbackObjUnitIso g).inv).app (𝟙_ X'.Modules) := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_eq]
  let F : X.Modules ⥤ X'.Modules := pullback g
  let N : X.Modules := (ihom (𝟙_ X.Modules)).obj (𝟙_ X.Modules)
  let u : F.obj (𝟙_ X.Modules) ≅ 𝟙_ X'.Modules := pullbackObjUnitIso g
  let φ : N ≅ 𝟙_ X.Modules :=
    ((MonoidalClosed.unitNatIso (C := X.Modules)).app (𝟙_ X.Modules)).symm
  let ψ : 𝟙_ X'.Modules ≅ (ihom (𝟙_ X'.Modules)).obj (𝟙_ X'.Modules) :=
    (MonoidalClosed.unitNatIso (C := X'.Modules)).app (𝟙_ X'.Modules)
  let F1 : X'.Modules := F.obj (𝟙_ X.Modules)
  let c1 : F.obj N ⟶ (ihom F1).obj F1 :=
    (F.ihomComparison (𝟙_ X.Modules)).app (𝟙_ X.Modules)
  let c2 : (ihom F1).obj F1 ⟶ (ihom F1).obj (𝟙_ X'.Modules) :=
    (ihom F1).map u.hom
  let c3 : (ihom F1).obj (𝟙_ X'.Modules) ⟶ (ihom (𝟙_ X'.Modules)).obj (𝟙_ X'.Modules) :=
    (MonoidalClosed.pre u.inv).app (𝟙_ X'.Modules)
  change (𝟙_ X'.Modules ◁ (F.map φ.hom ≫ u.hom ≫ ψ.hom)) ≫
      (ihom.ev (𝟙_ X'.Modules)).app (𝟙_ X'.Modules) =
    (𝟙_ X'.Modules ◁ (c1 ≫ c2 ≫ c3)) ≫
      (ihom.ev (𝟙_ X'.Modules)).app (𝟙_ X'.Modules)
  have hψ : (𝟙_ X'.Modules ◁ ψ.hom) ≫
      (ihom.ev (𝟙_ X'.Modules)).app (𝟙_ X'.Modules) =
      (λ_ (𝟙_ X'.Modules)).hom := by
    rw [← MonoidalClosed.uncurry_eq]
    exact Stacks.MonoidalClosed.uncurry_unitNatIso_app (C := X'.Modules) (𝟙_ X'.Modules)
  have hφ : φ.hom =
      (λ_ N).inv ≫ (ihom.ev (𝟙_ X.Modules)).app (𝟙_ X.Modules) := by
    dsimp [φ, N]
    exact MonoidalClosed.unitNatIso_inv_app (C := X.Modules) (𝟙_ X.Modules)
  have hε : Functor.LaxMonoidal.ε F = u.inv := Scheme.Modules.pullback_ε g
  have hη : Functor.OplaxMonoidal.η F = u.hom := Scheme.Modules.pullback_η g
  have hc2 : F1 ◁ c2 ≫ (ihom.ev F1).app (𝟙_ X'.Modules) =
      (ihom.ev F1).app F1 ≫ u.hom := by
    rw [← MonoidalClosed.uncurry_eq]
    exact MonoidalClosed.uncurry_ihom_map (A := F1)
      (Y := F1) (Y' := 𝟙_ X'.Modules) (g := u.hom)
  have hcomp : F1 ◁ c1 ≫ (ihom.ev F1).app F1 =
      Functor.LaxMonoidal.μ F (𝟙_ X.Modules) N ≫
        F.map ((ihom.ev (𝟙_ X.Modules)).app (𝟙_ X.Modules)) := by
    exact Functor.ihomComparison_ev (F := F) (A := 𝟙_ X.Modules)
      (B := 𝟙_ X.Modules)
  have hμ : (u.inv ▷ F.obj N) ≫ Functor.LaxMonoidal.μ F (𝟙_ X.Modules) N =
      (λ_ (F.obj N)).hom ≫ F.map ((λ_ N).inv) := by
    have hleft := Functor.LaxMonoidal.left_unitality F N
    rw [hε] at hleft
    have hcancel := congrArg (fun t => t ≫ inv (F.map ((λ_ N).hom))) hleft
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id,
      Category.comp_id] at hcancel
    rw [← Functor.map_inv] at hcancel
    simpa using hcancel.symm
  calc
    (𝟙_ X'.Modules ◁ (F.map φ.hom ≫ u.hom ≫ ψ.hom)) ≫
        (ihom.ev (𝟙_ X'.Modules)).app (𝟙_ X'.Modules)
      = (𝟙_ X'.Modules ◁ F.map φ.hom) ≫ (𝟙_ X'.Modules ◁ u.hom) ≫
          (𝟙_ X'.Modules ◁ ψ.hom) ≫
          (ihom.ev (𝟙_ X'.Modules)).app (𝟙_ X'.Modules) := by
          simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = (𝟙_ X'.Modules ◁ F.map φ.hom) ≫ (𝟙_ X'.Modules ◁ u.hom) ≫
          (λ_ (𝟙_ X'.Modules)).hom := by
          rw [hψ]
    _ = (𝟙_ X'.Modules ◁ F.map φ.hom) ≫ (λ_ (F.obj (𝟙_ X.Modules))).hom ≫ u.hom := by
          rw [MonoidalCategory.leftUnitor_naturality u.hom]
    _ = (λ_ (F.obj N)).hom ≫ F.map φ.hom ≫ u.hom := by
          rw [← Category.assoc (𝟙_ X'.Modules ◁ F.map φ.hom)
            (λ_ (F.obj (𝟙_ X.Modules))).hom u.hom]
          rw [MonoidalCategory.leftUnitor_naturality (F.map φ.hom)]
          rw [Category.assoc]
    _ = (𝟙_ X'.Modules ◁ (c1 ≫ c2 ≫ c3)) ≫
          (ihom.ev (𝟙_ X'.Modules)).app (𝟙_ X'.Modules) := by
          have hE : (𝟙_ X'.Modules ◁ c3) ≫
              (ihom.ev (𝟙_ X'.Modules)).app (𝟙_ X'.Modules) =
              (u.inv ▷ ((ihom F1).obj (𝟙_ X'.Modules))) ≫
                (ihom.ev F1).app (𝟙_ X'.Modules) := by
            simpa only [c3] using
              MonoidalClosed.id_tensor_pre_app_comp_ev u.inv (𝟙_ X'.Modules)
          have hw2 := MonoidalCategory.whisker_exchange u.inv c2
          have hw1 := MonoidalCategory.whisker_exchange u.inv c1
          have hR : (𝟙_ X'.Modules ◁ (c1 ≫ c2 ≫ c3)) ≫
              (ihom.ev (𝟙_ X'.Modules)).app (𝟙_ X'.Modules) =
              (λ_ (F.obj N)).hom ≫ F.map φ.hom ≫ u.hom := by
            calc
              (𝟙_ X'.Modules ◁ (c1 ≫ c2 ≫ c3)) ≫
                  (ihom.ev (𝟙_ X'.Modules)).app (𝟙_ X'.Modules)
                = (𝟙_ X'.Modules ◁ c1) ≫ ((𝟙_ X'.Modules ◁ c2) ≫
                    ((𝟙_ X'.Modules ◁ c3) ≫
                      (ihom.ev (𝟙_ X'.Modules)).app (𝟙_ X'.Modules))) := by
                    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
              _ = (𝟙_ X'.Modules ◁ c1) ≫ ((𝟙_ X'.Modules ◁ c2) ≫
                    ((u.inv ▷ ((ihom F1).obj (𝟙_ X'.Modules))) ≫
                      (ihom.ev F1).app (𝟙_ X'.Modules))) := by
                    rw [hE]
              _ = (𝟙_ X'.Modules ◁ c1) ≫
                    (((𝟙_ X'.Modules ◁ c2) ≫
                      (u.inv ▷ ((ihom F1).obj (𝟙_ X'.Modules)))) ≫
                      (ihom.ev F1).app (𝟙_ X'.Modules)) := by
                    simp only [Category.assoc]
              _ = (𝟙_ X'.Modules ◁ c1) ≫
                    (((u.inv ▷ ((ihom F1).obj F1)) ≫ (F1 ◁ c2)) ≫
                      (ihom.ev F1).app (𝟙_ X'.Modules)) := by
                    rw [hw2]
              _ = (𝟙_ X'.Modules ◁ c1) ≫ ((u.inv ▷ ((ihom F1).obj F1)) ≫
                    ((F1 ◁ c2) ≫ (ihom.ev F1).app (𝟙_ X'.Modules))) := by
                    simp only [Category.assoc]
              _ = (𝟙_ X'.Modules ◁ c1) ≫ ((u.inv ▷ ((ihom F1).obj F1)) ≫
                    ((ihom.ev F1).app F1 ≫ u.hom)) := by
                    rw [hc2]
              _ = ((𝟙_ X'.Modules ◁ c1) ≫ (u.inv ▷ ((ihom F1).obj F1))) ≫
                    ((ihom.ev F1).app F1 ≫ u.hom) := by
                    simp only [Category.assoc]
              _ = ((u.inv ▷ F.obj N) ≫ (F1 ◁ c1)) ≫
                    ((ihom.ev F1).app F1 ≫ u.hom) := by
                    rw [hw1]
              _ = (u.inv ▷ F.obj N) ≫ ((F1 ◁ c1) ≫
                    ((ihom.ev F1).app F1 ≫ u.hom)) := by
                    simp only [Category.assoc]
              _ = (u.inv ▷ F.obj N) ≫
                    (Functor.LaxMonoidal.μ F (𝟙_ X.Modules) N ≫
                      F.map ((ihom.ev (𝟙_ X.Modules)).app (𝟙_ X.Modules)) ≫
                      u.hom) := by
                    rw [← Category.assoc (F1 ◁ c1) ((ihom.ev F1).app F1) u.hom]
                    rw [hcomp]
                    simp only [Category.assoc]
              _ = (λ_ (F.obj N)).hom ≫ F.map ((λ_ N).inv) ≫
                    F.map ((ihom.ev (𝟙_ X.Modules)).app (𝟙_ X.Modules)) ≫
                    u.hom := by
                    rw [← Category.assoc (u.inv ▷ F.obj N)
                      (Functor.LaxMonoidal.μ F (𝟙_ X.Modules) N)
                      (F.map ((ihom.ev (𝟙_ X.Modules)).app (𝟙_ X.Modules)) ≫ u.hom)]
                    rw [hμ]
                    simp only [Category.assoc]
              _ = (λ_ (F.obj N)).hom ≫ F.map φ.hom ≫ u.hom := by
                    rw [← Category.assoc (F.map ((λ_ N).inv))
                      (F.map ((ihom.ev (𝟙_ X.Modules)).app (𝟙_ X.Modules))) u.hom]
                    rw [← Functor.map_comp, ← hφ]
          exact hR.symm

/-- The target comparison is compatible with the tail of the affine frame. -/
theorem pullbackTargetComparison_tail {X X' : Scheme.{u}} (g : X' ⟶ X) :
    pullbackTargetComparison g ≪≫
      (MonoidalCategory.tensorIso (Iso.refl (𝟙_ X'.Modules))
        (MonoidalClosed.unitNatIso.app (𝟙_ X'.Modules)).symm ≪≫
        MonoidalCategory.rightUnitor (𝟙_ X'.Modules))
    =
    (pullback g).mapIso
      (MonoidalCategory.tensorIso (Iso.refl (𝟙_ X.Modules))
        (MonoidalClosed.unitNatIso.app (𝟙_ X.Modules)).symm ≪≫
        MonoidalCategory.rightUnitor (𝟙_ X.Modules)) ≪≫
      pullbackObjUnitIso g := by
  apply Iso.ext
  simp only [pullbackTargetComparison, pullbackDualUnitComparison,
    Iso.trans_hom, Functor.mapIso_hom, MonoidalCategory.tensorIso_hom,
    Iso.symm_hom, Iso.refl_hom, Category.id_comp, Category.comp_id,
    Functor.id_obj, Category.assoc]
  let F : X.Modules ⥤ X'.Modules := pullback g
  let u : F.obj (𝟙_ X.Modules) ≅ 𝟙_ X'.Modules := pullbackObjUnitIso g
  let N : X.Modules := (ihom (𝟙_ X.Modules)).obj (𝟙_ X.Modules)
  let φ : N ≅ 𝟙_ X.Modules :=
    ((MonoidalClosed.unitNatIso (C := X.Modules)).app (𝟙_ X.Modules)).symm
  let φ' : (ihom (𝟙_ X'.Modules)).obj (𝟙_ X'.Modules) ≅ 𝟙_ X'.Modules :=
    ((MonoidalClosed.unitNatIso (C := X'.Modules)).app (𝟙_ X'.Modules)).symm
  change (Functor.OplaxMonoidal.δ (pullback g) (𝟙_ X.Modules) N ≫
      (u.hom ⊗ₘ (F.map φ.hom ≫ u.hom ≫
        ((MonoidalClosed.unitNatIso (C := X'.Modules)).app (𝟙_ X'.Modules)).hom)) ≫
      (𝟙 (𝟙_ X'.Modules) ⊗ₘ φ'.hom) ≫
      (MonoidalCategory.rightUnitor (𝟙_ X'.Modules)).hom) =
    (F.map ((𝟙 (𝟙_ X.Modules) ⊗ₘ φ.hom) ≫
      (MonoidalCategory.rightUnitor (𝟙_ X.Modules)).hom) ≫ u.hom)
  have hT : (u.hom ⊗ₘ (F.map φ.hom ≫ u.hom ≫
        ((MonoidalClosed.unitNatIso (C := X'.Modules)).app (𝟙_ X'.Modules)).hom)) ≫
      (𝟙 (𝟙_ X'.Modules) ⊗ₘ φ'.hom) =
      u.hom ⊗ₘ (F.map φ.hom ≫ u.hom) := by
    rw [MonoidalCategory.tensorHom_comp_tensorHom]
    dsimp [φ']
    simp only [Category.comp_id, Category.assoc, Iso.hom_inv_id_app,
      Functor.id_obj, Category.comp_id]
  have hnat := Functor.OplaxMonoidal.δ_natural F
    (𝟙 (𝟙_ X.Modules)) φ.hom
  simp only [F.map_id] at hnat
  have hη : Functor.OplaxMonoidal.η F = u.hom := by
    simpa [F, u] using Scheme.Modules.pullback_η g
  have hunit : ((Functor.OplaxMonoidal.δ (pullback g) (𝟙_ X.Modules) (𝟙_ X.Modules) ≫
      (𝟙 (F.obj (𝟙_ X.Modules)) ⊗ₘ u.hom)) ≫
      (ρ_ (F.obj (𝟙_ X.Modules))).hom) =
      F.map (ρ_ (𝟙_ X.Modules)).hom := by
    have h := Functor.OplaxMonoidal.right_unitality_hom (F := F)
      (X := 𝟙_ X.Modules)
    rw [hη] at h
    simpa only [Category.assoc, MonoidalCategory.id_tensorHom, F] using h
  have hfac1 : (u.hom ⊗ₘ (F.map φ.hom ≫ u.hom)) =
      (𝟙 (F.obj (𝟙_ X.Modules)) ⊗ₘ F.map φ.hom) ≫ (u.hom ⊗ₘ u.hom) := by
    rw [MonoidalCategory.tensorHom_comp_tensorHom]
    simp
  have hfac2 : (u.hom ⊗ₘ u.hom) ≫ (ρ_ (𝟙_ X'.Modules)).hom =
      (𝟙 (F.obj (𝟙_ X.Modules)) ⊗ₘ u.hom) ≫
        (ρ_ (F.obj (𝟙_ X.Modules))).hom ≫ u.hom := by
    calc
      (u.hom ⊗ₘ u.hom) ≫ (ρ_ (𝟙_ X'.Modules)).hom
        = ((𝟙 (F.obj (𝟙_ X.Modules)) ⊗ₘ u.hom) ≫
            (u.hom ⊗ₘ 𝟙 (𝟙_ X'.Modules))) ≫
              (ρ_ (𝟙_ X'.Modules)).hom := by
            rw [MonoidalCategory.tensorHom_comp_tensorHom]
            simp
      _ = (𝟙 (F.obj (𝟙_ X.Modules)) ⊗ₘ u.hom) ≫
            ((u.hom ⊗ₘ 𝟙 (𝟙_ X'.Modules)) ≫
              (ρ_ (𝟙_ X'.Modules)).hom) := by
            rw [Category.assoc]
      _ = (𝟙 (F.obj (𝟙_ X.Modules)) ⊗ₘ u.hom) ≫
            (ρ_ (F.obj (𝟙_ X.Modules))).hom ≫ u.hom := by
            rw [MonoidalCategory.tensorHom_id]
            rw [MonoidalCategory.rightUnitor_naturality u.hom]
  calc
    (Functor.OplaxMonoidal.δ (pullback g) (𝟙_ X.Modules) N ≫
        (u.hom ⊗ₘ (F.map φ.hom ≫ u.hom ≫
          ((MonoidalClosed.unitNatIso (C := X'.Modules)).app (𝟙_ X'.Modules)).hom)) ≫
        (𝟙 (𝟙_ X'.Modules) ⊗ₘ φ'.hom) ≫
        (MonoidalCategory.rightUnitor (𝟙_ X'.Modules)).hom)
      = Functor.OplaxMonoidal.δ (pullback g) (𝟙_ X.Modules) N ≫
          (((u.hom ⊗ₘ (F.map φ.hom ≫ u.hom ≫
            ((MonoidalClosed.unitNatIso (C := X'.Modules)).app (𝟙_ X'.Modules)).hom)) ≫
            (𝟙 (𝟙_ X'.Modules) ⊗ₘ φ'.hom)) ≫
            (MonoidalCategory.rightUnitor (𝟙_ X'.Modules)).hom) := by
          simp only [Category.assoc]
    _ = Functor.OplaxMonoidal.δ (pullback g) (𝟙_ X.Modules) N ≫
          ((u.hom ⊗ₘ (F.map φ.hom ≫ u.hom)) ≫
            (MonoidalCategory.rightUnitor (𝟙_ X'.Modules)).hom) := by
          rw [hT]
    _ = Functor.OplaxMonoidal.δ (pullback g) (𝟙_ X.Modules) N ≫
          (((𝟙 (F.obj (𝟙_ X.Modules)) ⊗ₘ F.map φ.hom) ≫
            (u.hom ⊗ₘ u.hom)) ≫
            (MonoidalCategory.rightUnitor (𝟙_ X'.Modules)).hom) := by
          rw [hfac1]
    _ = (Functor.OplaxMonoidal.δ (pullback g) (𝟙_ X.Modules) N ≫
          (𝟙 (F.obj (𝟙_ X.Modules)) ⊗ₘ F.map φ.hom)) ≫
          ((u.hom ⊗ₘ u.hom) ≫
            (MonoidalCategory.rightUnitor (𝟙_ X'.Modules)).hom) := by
          simp only [Category.assoc]
    _ = (F.map (𝟙 (𝟙_ X.Modules) ⊗ₘ φ.hom) ≫
          Functor.OplaxMonoidal.δ (pullback g) (𝟙_ X.Modules) (𝟙_ X.Modules)) ≫
          ((u.hom ⊗ₘ u.hom) ≫
            (MonoidalCategory.rightUnitor (𝟙_ X'.Modules)).hom) := by
          rw [hnat]
    _ = F.map (𝟙 (𝟙_ X.Modules) ⊗ₘ φ.hom) ≫
          (Functor.OplaxMonoidal.δ (pullback g) (𝟙_ X.Modules) (𝟙_ X.Modules) ≫
            ((u.hom ⊗ₘ u.hom) ≫
              (MonoidalCategory.rightUnitor (𝟙_ X'.Modules)).hom)) := by
          simp only [Category.assoc]
    _ = F.map (𝟙 (𝟙_ X.Modules) ⊗ₘ φ.hom) ≫
          (Functor.OplaxMonoidal.δ (pullback g) (𝟙_ X.Modules) (𝟙_ X.Modules) ≫
            ((𝟙 (F.obj (𝟙_ X.Modules)) ⊗ₘ u.hom) ≫
              ((ρ_ (F.obj (𝟙_ X.Modules))).hom ≫ u.hom))) := by
          rw [hfac2]
    _ = F.map (𝟙 (𝟙_ X.Modules) ⊗ₘ φ.hom) ≫
          (((Functor.OplaxMonoidal.δ (pullback g) (𝟙_ X.Modules) (𝟙_ X.Modules) ≫
            (𝟙 (F.obj (𝟙_ X.Modules)) ⊗ₘ u.hom)) ≫
              (ρ_ (F.obj (𝟙_ X.Modules))).hom) ≫ u.hom) := by
          simp only [Category.assoc]
    _ = F.map (𝟙 (𝟙_ X.Modules) ⊗ₘ φ.hom) ≫
          (F.map (ρ_ (𝟙_ X.Modules)).hom ≫ u.hom) := by
          rw [hunit]
    _ = F.map ((𝟙 (𝟙_ X.Modules) ⊗ₘ φ.hom) ≫
          (MonoidalCategory.rightUnitor (𝟙_ X.Modules)).hom) ≫ u.hom := by
          rw [← Category.assoc, ← Functor.map_comp]

/-- Pulling back a map along a composite agrees with pulling back in two steps. -/
theorem pullback_mapIso_comp {X X' C : Scheme.{u}} (Q : X' ⟶ X) (k : X ⟶ C)
    {L N : C.Modules} (α : L ≅ N) :
    (pullback (Q ≫ k)).mapIso α =
      ((pullbackComp Q k).app L).symm ≪≫
        (pullback Q).mapIso ((pullback k).mapIso α) ≪≫
        (pullbackComp Q k).app N := by
  apply Iso.ext
  have h := (pullbackComp Q k).hom.naturality α.hom
  simp only [Functor.comp_map, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    Iso.app_hom, Iso.app_inv] at h ⊢
  have h2 : (pullback (Q ≫ k)).map α.hom =
      (pullbackComp Q k).inv.app L ≫
        ((pullback Q).map ((pullback k).map α.hom) ≫
          (pullbackComp Q k).hom.app N) := by
    calc
      (pullback (Q ≫ k)).map α.hom =
          (pullbackComp Q k).inv.app L ≫
            ((pullbackComp Q k).hom.app L ≫ (pullback (Q ≫ k)).map α.hom) := by
            simp [Iso.inv_hom_id_app_assoc]
      _ = (pullbackComp Q k).inv.app L ≫
            ((pullback Q).map ((pullback k).map α.hom) ≫
              (pullbackComp Q k).hom.app N) := by
            rw [h]
  simpa [Category.assoc, Iso.app_hom, Iso.app_inv] using h2

end HodgeAtoms
