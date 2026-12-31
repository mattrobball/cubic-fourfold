module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.torus_chart.api
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.torus_weight_chart_orthogonality.monomial_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_monomial.api
import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_spec_iso.api
import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom
open TauCeti.SheafOfModules (ringCatSheaf)
public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "T(" k "," r ")" => TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))

local notation "Torus" => T(ℂ,1)
local notation "SpecC" => Spec (CommRingCat.of ℂ)
open MonoidalClosed MonoidalCategory
local notation "wt" => Fin 1 →₀ ℤ
local notation "sc" M:max p:max b:max => Scheme.Modules.globalSectionsSmul M
  ((p).appTop ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ((2 : ℂ) ^ ((b) 0))))

open Opposite


open scoped Classical
set_option warn.classDefReducibility false in
attribute [local instance] _root_.Child1

/-- Evaluation of a monomial at any complex point is evaluation
of its group scheme character, in base-changed coordinates. -/
theorem bigJFixed_point_coordinate (s : 𝟙_ (Over SpecC) ⟶ (Torus).X)
    (v : ULift.{0} (Fin 1) →₀ ℤ) :
    (s ≫ (splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))).inv.hom.hom).left.appTop
        (splitTorusMonomial SpecC (fun i => v ⟨i⟩)) =
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv
        (TauCeti.DiagonalizableGroup.multiplicativeGroupSchemePointsMulEquiv (R := ℂ) (A := ℂ)
          ((ClosedPointAction.baseIso.hom ≫ s) ≫
            (TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ) v).hom.hom)).val := by
  have hp : (ClosedPointAction.baseIso.hom ≫ s).left = s.left := by
    rw [Over.comp_left]
    have hε : (ClosedPointAction.baseIso (R := ℂ)).hom.left = 𝟙 _ := by
      simp [ClosedPointAction.baseIso]
      exact AlgebraicGeometry.η_algSpec_left
    rw [hε, Category.id_comp]
  have hw : TauCeti.SplitTorus.weightCharacter (fun i : ULift.{0} (Fin 1) => v i)
      = Multiplicative.ofAdd v := TauCeti.SplitTorus.weightCharacter_coe _
  have hmor : (s ≫ (splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))).inv.hom.hom).left ≫
        Limits.pullback.fst (TauCeti.SplitTorus.groupScheme (ULift.{0} ℤ) (ULift.{0} (Fin 1))).X.hom
          (specULiftZIsTerminal.from SpecC) ≫
        eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left (ULift.{0} ℤ)
          (TauCeti.SplitTorus.characterGroup (ULift.{0} (Fin 1))))
      = s.left ≫ eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
          (TauCeti.SplitTorus.characterGroup (ULift.{0} (Fin 1)))) ≫
        AlgebraicGeometry.Spec.map (CommRingCat.ofHom
          (MonoidAlgebra.mapRingHom (TauCeti.SplitTorus.characterGroup (ULift.{0} (Fin 1)))
            ((Int.castRingHom ℂ).comp ULift.ringEquiv.toRingHom))) := by
    rw [Over.comp_left, Category.assoc, splitTorusOverSpecIso_inv_fst_eqToHom]
  have hnatcast : (AlgebraicGeometry.Spec.map (CommRingCat.ofHom
        (MonoidAlgebra.mapRingHom (TauCeti.SplitTorus.characterGroup (ULift.{0} (Fin 1)))
          ((Int.castRingHom ℂ).comp ULift.ringEquiv.toRingHom)))).appTop
      ((Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra (ULift.{0} ℤ)
          (TauCeti.SplitTorus.characterGroup (ULift.{0} (Fin 1)))))).inv
        (MonoidAlgebra.single (TauCeti.SplitTorus.weightCharacter
          (fun i : ULift.{0} (Fin 1) => v i)) 1))
      = (Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra ℂ
          (TauCeti.SplitTorus.characterGroup (ULift.{0} (Fin 1)))))).inv
        (MonoidAlgebra.single (TauCeti.SplitTorus.weightCharacter
          (fun i : ULift.{0} (Fin 1) => v i)) 1) := by
    rw [AlgebraicGeometry.Spec.map_appTop]
    simp only [ConcreteCategory.comp_apply]
    congr 1
    rw [Iso.inv_hom_id_apply]
    simp [MonoidAlgebra.mapRingHom_single]
  have hmap : s.left ≫ eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
        (TauCeti.SplitTorus.characterGroup (ULift.{0} (Fin 1))))
      = AlgebraicGeometry.Spec.map (CommRingCat.ofHom
        ((TauCeti.DiagonalizableGroup.groupSchemePointsMulEquiv (R := ℂ) (A := ℂ)
          (TauCeti.SplitTorus.characterGroup (ULift.{0} (Fin 1)))
          (ClosedPointAction.baseIso.hom ≫ s)).ofConv.toRingHom)) := by
    have h1 := TauCeti.DiagonalizableGroup.groupSchemePointsMulEquiv_apply_left_comp
      (R := ℂ) (A := ℂ) (TauCeti.SplitTorus.characterGroup (ULift.{0} (Fin 1)))
      (ClosedPointAction.baseIso.hom ≫ s)
    rw [hp] at h1
    exact h1
  rw [splitTorusMonomial_eq_fst_appTop]
  have happ := congrArg (fun f => f.appTop
    ((Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra (ULift.{0} ℤ)
      (TauCeti.SplitTorus.characterGroup (ULift.{0} (Fin 1)))))).inv
      (MonoidAlgebra.single (TauCeti.SplitTorus.weightCharacter
        (fun i : ULift.{0} (Fin 1) => v i)) 1))) hmor
  simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at happ
  have happ2 := congrArg (fun f => f.appTop
    ((Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra ℂ
      (TauCeti.SplitTorus.characterGroup (ULift.{0} (Fin 1)))))).inv
      (MonoidAlgebra.single (TauCeti.SplitTorus.weightCharacter
        (fun i : ULift.{0} (Fin 1) => v i)) 1))) hmap
  simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at happ2
  refine happ.trans ?_
  rw [hnatcast]
  refine happ2.trans ?_
  rw [AlgebraicGeometry.Spec.map_appTop]
  simp only [ConcreteCategory.comp_apply]
  congr 1
  rw [Iso.inv_hom_id_apply]
  change (TauCeti.DiagonalizableGroup.groupSchemePointsMulEquiv (R := ℂ) (A := ℂ)
    (TauCeti.SplitTorus.characterGroup (ULift.{0} (Fin 1))) (ClosedPointAction.baseIso.hom ≫ s)).ofConv
      (MonoidAlgebra.single (TauCeti.SplitTorus.weightCharacter (fun i : ULift.{0} (Fin 1) => v i)) 1) = _
  rw [← TauCeti.DiagonalizableGroup.schemePointsMulEquiv_apply_coe, hw,
    TauCeti.SplitTorus.characterGroupSchemeMap_def,
    TauCeti.DiagonalizableGroup.multiplicativeGroupSchemePointsMulEquiv_characterGroupSchemeMap]
  rfl

end HodgeAtoms.Stack
