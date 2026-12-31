module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry_public.degenerationGeometry
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import TauCeti.AlgebraicGeometry.GroupScheme.Diagonalizable.Smooth
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fixed_point_restrictions.exceptional_fixed_point_restriction.exceptional_center_family_lift
import HodgeAtoms.Nodes.«def».iritani.master_blowup.api
import HodgeAtoms.Nodes.«def».iritani.master_blowup.centre_def.api
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.slice_ker_cartier
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.master_fixed_normal_z.cartier_lift_zero
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory Scheme.Modules Opposite
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry MonObj
namespace HodgeAtoms
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "pback" => Scheme.Modules.pullback

theorem exceptionalCenterFamily_conormal_vanish
    (X : Over S) (I : X.left.IdealSheafData)
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    let Z₀ : Over S := Over.mk (I.subschemeι ≫ X.hom)
    let i_c : Z₀ ⊗ 𝟙_ (Over S) ⟶ X ⊗ Pline :=
      Over.homMk I.subschemeι rfl ⊗ₘ scalingActionEndpoint (B := S) (0 : Fin 2)
    let Ic := i_c.left.ker
    let W' : Over S := Over.mk (Ic.blowUpπ ≫ (X ⊗ Pline).hom)
    let J := Ic.exceptionalDivisor
    let D' : Over S := Over.mk (J.subschemeι ≫ W'.hom)
    ∀ (eW : masterBlowup X I ≅ W')
      (_ : eW.hom ≫ (Over.homMk Ic.blowUpπ rfl : W' ⟶ X ⊗ Pline) = masterBlowupBlowdown X I)
      (s' : Z₀ ⟶ D') (_ : s'.left ≫ J.subschemeι = g.centerComponent.left ≫ eW.hom.left)
      (πZ : J.subscheme ⟶ I.subscheme) (_ : s'.left ≫ πZ = 𝟙 I.subscheme)
      (_ : J.IsEffectiveCartier)
      (hJ_sq : J.subschemeι ≫ (Ic.blowUpπ ≫ (fst X Pline).left) = πZ ≫ I.subschemeι),
      (Scheme.Modules.pullback s'.left).map (Stack.conormalSquareMap hJ_sq) = 0 := by
    intro Z₀ i_c Ic W' J D' eW heW_bd s' hs'_J πZ hsπ hJ hJ_sq
    obtain ⟨liftZP, hliftBd, -, hliftZero, hliftComap, -⟩ := exceptionalCenterFamilyLift g
    let slice0 : Z₀ ⟶ Z₀ ⊗ Pline :=
      CartesianMonoidalCategory.lift (𝟙 Z₀)
        (toUnit Z₀ ≫ scalingActionEndpoint (B := S) (0 : Fin 2))
    have hslice0_fst : slice0.left ≫ (fst Z₀ Pline).left = 𝟙 I.subscheme := by
      have h := congrArg CommaMorphism.left (CartesianMonoidalCategory.lift_fst (𝟙 Z₀)
        (toUnit Z₀ ≫ scalingActionEndpoint (B := S) (0 : Fin 2)))
      exact h
    have hclSlice0 : IsClosedImmersion slice0.left := by
      have hsqP : IsPullback (fst Z₀ Pline).left (snd Z₀ Pline).left Z₀.hom (Pline).hom :=
        IsPullback.of_hasPullback Z₀.hom (Pline).hom
      have : IsSeparated (fst Z₀ Pline).left :=
        MorphismProperty.of_isPullback hsqP.flip
          (inferInstance : IsSeparated (ProjectiveSpace.toBase (Fin 2) S))
      exact Scheme.Hom.isClosedImmersion_of_comp_eq_id slice0.left hslice0_fst
    let liftZP' : Z₀ ⊗ Pline ⟶ W' := liftZP ≫ eW.hom
    have hlift_J : slice0.left ≫ liftZP'.left = s'.left ≫ J.subschemeι := by
      rw [hs'_J]
      have h1 : slice0 ≫ liftZP' = g.centerComponent ≫ eW.hom := by
        dsimp only [liftZP']
        rw [← Category.assoc, hliftZero]
      exact congrArg CommaMorphism.left h1
    have hlift_bd' : liftZP'.left ≫ Ic.blowUpπ =
        ((Over.homMk I.subschemeι rfl : Z₀ ⟶ X) ⊗ₘ 𝟙 Pline).left := by
      have h1 : liftZP' ≫ (Over.homMk Ic.blowUpπ rfl : W' ⟶ X ⊗ Pline) =
          ((Over.homMk I.subschemeι rfl : Z₀ ⟶ X) ⊗ₘ 𝟙 Pline) := by
        dsimp only [liftZP']
        rw [Category.assoc, heW_bd, hliftBd]
      exact congrArg CommaMorphism.left h1
    have hlift_comap : J.comap liftZP'.left = slice0.left.ker := by
      dsimp only [J, Scheme.IdealSheafData.exceptionalDivisor]
      rw [← Scheme.IdealSheafData.comap_comp, hlift_bd',
        ← show masterBlowupCentre X I = Ic from masterBlowupCentre_def X I]
      exact hliftComap
    have hjk : J.subschemeι.ker.IsEffectiveCartier := by rw [J.ker_subschemeι]; exact hJ
    have hcom : J.subschemeι.ker.comap liftZP'.left = slice0.left.ker := by
      rw [J.ker_subschemeι]; exact hlift_comap
    have hright_eq : liftZP'.left ≫ Ic.blowUpπ ≫ (fst X Pline).left =
        (fst Z₀ Pline).left ≫ I.subschemeι := by
      rw [← Category.assoc, hlift_bd']
      exact congrArg CommaMorphism.left
        (CartesianMonoidalCategory.tensorHom_fst (Over.homMk I.subschemeι rfl : Z₀ ⟶ X) (𝟙 Pline))
    exact conormalSquareMap_pullback_zero_of_cartier_lift hJ_sq hlift_J hsπ hslice0_fst
      hright_eq hjk (sliceZeroKer_isEffectiveCartier Z₀) hcom

end HodgeAtoms
