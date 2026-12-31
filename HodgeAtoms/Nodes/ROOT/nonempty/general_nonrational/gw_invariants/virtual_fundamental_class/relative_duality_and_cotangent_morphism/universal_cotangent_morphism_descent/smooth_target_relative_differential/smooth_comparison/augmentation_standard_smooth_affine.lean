module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.AlgebraicGeometry.Scheme
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.AffineRelativeDimension
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.degree_zero_augmentation
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.same_site_cotangent_vanishing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.scheme_stack_smooth_cotangent_vanishing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_complex_public.cotangentCochainComplexOfSheafMap.api

@[expose] public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

universe u

local notation "EtaleRing" X:arg => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)

variable {Y B : Scheme.{u}} (p : Y ⟶ B)
variable (U : B.Opens) (V : Y.Opens) (e : V ≤ p ⁻¹ᵁ U)
variable (hVdm : IsDeligneMumford (schemeStack V.toScheme))
variable (hUdm : IsDeligneMumford (schemeStack U.toScheme))
variable [HasDerivedCategory.{u + 1}
  (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing (schemeStack V.toScheme))))]

local notation "φ" => inducedEtaleRingedToposMorphism
  (HodgeAtoms.schemeStackMap (p.resLE U V e) :
    StackInGroupoids.Hom (schemeStack (V.toScheme)) (schemeStack (U.toScheme))) hUdm hVdm

/-- The canonical degree-zero augmentation of a map of sheaves of rings is an
isomorphism in the derived category iff the corresponding ringed-topos cotangent
complex has no homology in negative degrees. -/
private theorem augmentationChooseIsIso_iff_isGE_zero
    {C D : Type u} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify K AddCommGrpCat.{u}] [K.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {A : Sheaf J CommRingCat.{u}} {B : Sheaf K CommRingCat.{u}}
    [HasDerivedCategory.{u} (SheafOfModules.{u} (ringCatSheaf B))]
    (F : Sheaf.RingedToposMorphism A B) :
    IsIso (DerivedCategory.Q.map
      (cotangentDegreeZeroAugmentation_existsUnique F.structureMap).choose) ↔
    (ringedToposCotangentComplex F).IsGE 0 := by
  set e := (cotangentDegreeZeroAugmentation_existsUnique F.structureMap).choose with he
  have h0 : IsIso ((DerivedCategory.homologyFunctor _ 0).map
      (DerivedCategory.Q.map e)) :=
    (cotangentDegreeZeroAugmentation_existsUnique F.structureMap).choose_spec.2.1
  have hle : (ringedToposCotangentComplex F).IsLE 0 :=
    ringedToposCotangentComplex_isLE F
  have hsingle {X : SheafOfModules.{u} (ringCatSheaf B)} {n : ℤ} (hn : n ≠ 0) :
      Limits.IsZero ((DerivedCategory.homologyFunctor _ n).obj
        (DerivedCategory.Q.obj ((CochainComplex.singleFunctor _ 0).obj X))) := by
    rw [DerivedCategory.Q_obj_single_obj]
    rcases lt_or_gt_of_ne hn with h | h
    · exact DerivedCategory.isZero_of_isGE _ 0 n h
    · exact DerivedCategory.isZero_of_isLE _ 0 n h
  have hiso_zero {X Y : SheafOfModules.{u} (ringCatSheaf B)} (hX : Limits.IsZero X)
      (hY : Limits.IsZero Y) (f : X ⟶ Y) : IsIso f := by
    rw [hX.eq_of_src f (hX.iso hY).hom]
    infer_instance
  constructor
  · intro hIso
    rw [DerivedCategory.isGE_iff]
    intro i hi
    exact Limits.IsZero.of_iso (hsingle (ne_of_lt hi))
      ((DerivedCategory.homologyFunctor _ i).mapIso (@asIso _ _ _ _ _ hIso))
  · intro hGE
    rw [DerivedCategory.isIso_iff]
    intro n
    rcases lt_trichotomy n 0 with h | h | h
    · exact hiso_zero
        ((DerivedCategory.isGE_iff (ringedToposCotangentComplex F) 0).mp hGE n h)
        (hsingle (ne_of_lt h)) _
    · subst h
      exact h0
    · exact hiso_zero
        ((DerivedCategory.isLE_iff (ringedToposCotangentComplex F) 0).mp hle n h)
        (hsingle (ne_of_gt h)) _

/-- The affine standard smooth chart case of the small étale cotangent comparison. -/
@[blueprint "smooth_etale_cotangent_comparison.augmentation_is_iso.standard_smooth_affine"]
theorem smoothEtaleCotangentComparisonAugmentation_standardSmoothAffine
    (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (hStandard : (p.appLE U V e).hom.IsStandardSmooth) :
    IsIso (DerivedCategory.Q.map
      (cotangentDegreeZeroAugmentation_existsUnique (Sheaf.RingedToposMorphism.structureMap φ)).choose) := by
  apply (augmentationChooseIsIso_iff_isGE_zero φ).2
  rw [DerivedCategory.isGE_iff]
  intro i hi
  have hring : (p.appLE U V e).hom.IsStandardSmooth := hStandard
  obtain ⟨n, hstd⟩ :=
    AlgebraicGeometry.RingHom.IsStandardSmooth.exists_isStandardSmoothOfRelativeDimension hring
  have hrel : AlgebraicGeometry.SmoothOfRelativeDimension n (p.resLE U V e) :=
    AlgebraicGeometry.smoothOfRelativeDimension_resLE_of_isStandardSmooth
      p hU hV e hstd
  have hSmooth : AlgebraicGeometry.Smooth (p.resLE U V e) := hrel.smooth
  have hneg : Limits.IsZero
      ((DerivedCategory.homologyFunctor _ i).obj
        (ringedToposCotangentComplex.{u + 1} φ)) := by
    have : IsAffine U.toScheme := hU
    have : AlgebraicGeometry.Smooth (p.resLE U V e) := hSmooth
    have hst := isZero_homology_stacksCotangentComplex_smooth_affine
      (p.resLE U V e) hUdm hVdm i (ne_of_lt hi)
    have hc := isZero_homology_cotangentCochainComplexOfSheafMap_of_stacks
      (J := etaleTopology (schemeStack V.toScheme).toSchPseudofunctor)
      (Sheaf.RingedToposMorphism.structureMap φ) i hst
    exact hc.of_iso ((DerivedCategory.homologyFunctorFactors _ i).app _)
  exact hneg

end HodgeAtoms.Stack
