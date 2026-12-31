module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.affine_scheme_base.affine_representable_base
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.affine_adjoint
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.coinduced_module.upper_bound
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.smooth_exact_cochain
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_total_qc_weak_serre_aux
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.affine_scheme_base.affine_amplitude
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_truncLT_preserves_qc
import Mathlib.Algebra.Homology.Double
import Mathlib.Algebra.Homology.DerivedCategory.TStructure

/-!
# Direct image along affine morphisms of stacks is exact on quasi-coherent modules
-/

public section

open CategoryTheory Limits TauCeti.AlgebraicGeometry CategoryTheory.Sheaf HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

universe u

namespace HodgeAtoms

attribute [local instance] _root_.Child1 smallEtaleHasDerivedCategory

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

local notation "Mod(" X ")" => DifferentialStackModules X
local notation "qc(" X ")" => SheafOfModules.isQuasicoherent
  (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)))
local notation "Φ(" h ", " hX ", " hY ")" => inducedEtaleRingedToposMorphism h hX hY

/-- The direct image of a complex of quasi-coherent modules in degrees zero and one, along a morphism
represented by affine schemes, is exact in degree one if the complex is. -/
theorem affine_moduleDirectImage_isLE {P Y : StackInGroupoids.{u}} (f : StackInGroupoids.Hom P Y)
    (hY : IsDeligneMumford Y) (hP : IsDeligneMumford P)
    (hf : IsRepresentableWith affineOverTest.{u} f)
    [(moduleDirectImage Φ(f, hY, hP)).Additive] (K : CochainComplex Mod(P) ℤ)
    (hK : ∀ i, (K.X i).IsQuasicoherent) (hb : {i : ℤ | ¬ IsZero (K.X i)}.Finite) (n : ℤ)
    (hn : K.IsLE n) :
    CochainComplex.IsLE
      (((moduleDirectImage Φ(f, hY, hP)).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) n := by
  obtain ⟨ρ, -, hI⟩ := exists_directImageCochainUnit Φ(f, hY, hP)
  have hi := affine_directImageCochainComparison f hY hP hf ρ hI K hK hb
  have hs := isWeakSerreClass_isQuasicoherent_smallRing_aux hP
  have hk := hs.toIsClosedUnderKernels
  have hc := hs.toIsClosedUnderCokernels
  have hq : ∀ j : ℤ, ((DerivedCategory.homologyFunctor Mod(P) j).obj
      (DerivedCategory.Q.obj K)).IsQuasicoherent := fun j =>
    qc(P).prop_of_iso
      ((DerivedCategory.homologyFunctorFactors Mod(P) j).app K).symm
      (prop_homology_of_prop qc(P) (K.sc j) (hK _) (hK _) (hK _))
  have h : DerivedCategory.TStructure.t.IsLE
      ((DerivedCategory.Q ⋙ unboundedTotalDirectImage Φ(f, hY, hP)).obj K) n :=
    affine_directImage_isLE f hY hP hf (DerivedCategory.Q.obj K) n hq
    ((DerivedCategory.isLE_Q_obj_iff K n).mpr hn)
  exact (DerivedCategory.isLE_Q_obj_iff _ n).mp
    (DerivedCategory.TStructure.t.isLE_of_iso (asIso (ρ.app K)).symm n)

/-- Direct image along a morphism represented by affine schemes takes epimorphisms of quasi-coherent
modules to epimorphisms. -/
theorem affine_moduleDirectImage_epi {P Y : StackInGroupoids.{u}} (f : StackInGroupoids.Hom P Y)
    (hY : IsDeligneMumford Y) (hP : IsDeligneMumford P)
    (hf : IsRepresentableWith affineOverTest.{u} f) {M N : Mod(P)} (g : M ⟶ N) [Epi g]
    (hM : M.IsQuasicoherent) (hN : N.IsQuasicoherent) :
    Epi ((moduleDirectImage Φ(f, hY, hP)).map g) := by
  have hA := (modulePullback_moduleDirectImage_additive f hY hP).2
  have h01 : (ComplexShape.up ℤ).Rel 0 1 := by simp
  have hne : (0 : ℤ) ≠ 1 := by lia
  let K : CochainComplex Mod(P) ℤ := HomologicalComplex.double g h01
  have hz : ∀ i : ℤ, i ≠ 0 → i ≠ 1 → IsZero (K.X i) := fun i h₀ h₁ =>
    HomologicalComplex.isZero_double_X g h01 i h₀ h₁
  have hd : K.d 0 1 = (HomologicalComplex.doubleXIso₀ g h01).hom ≫ g ≫
      (HomologicalComplex.doubleXIso₁ g h01 hne).inv := HomologicalComplex.double_d g h01 hne
  have hq : ∀ i, (K.X i).IsQuasicoherent := by
    intro i
    by_cases h₀ : i = 0
    · subst h₀
      exact qc(P).prop_of_iso
        (HomologicalComplex.doubleXIso₀ g h01).symm hM
    · by_cases h₁ : i = 1
      · subst h₁
        exact qc(P).prop_of_iso
          (HomologicalComplex.doubleXIso₁ g h01 hne).symm hN
      · exact isQuasicoherent_of_zero_object (R := ringCatSheaf (structureSheafCommRing P.toSchPseudofunctor)) _
          (hz i h₀ h₁)
  have hb : {i : ℤ | ¬ IsZero (K.X i)}.Finite :=
    (Set.toFinite ({0, 1} : Set ℤ)).subset fun i hi => by
      by_contra h
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
      exact hi (hz i h.1 h.2)
  have hK : K.IsLE 0 := (isLE_zero_iff_epi K fun i hi => hz i (by lia) (by lia)).mpr (by
    rw [hd]
    infer_instance)
  have h := affine_moduleDirectImage_isLE f hY hP hf K hq hb 0 hK
  have he : Epi ((moduleDirectImage Φ(f, hY, hP)).map (K.d 0 1)) :=
    (isLE_zero_iff_epi _ fun i hi =>
      (moduleDirectImage Φ(f, hY, hP)).map_isZero (hz i (by lia) (by lia))).mp h
  rw [hd, Functor.map_comp, Functor.map_comp] at he
  exact (epi_comp_iff_of_isIso _ _).mp ((epi_comp_iff_of_epi _ _).mp he)

end HodgeAtoms
