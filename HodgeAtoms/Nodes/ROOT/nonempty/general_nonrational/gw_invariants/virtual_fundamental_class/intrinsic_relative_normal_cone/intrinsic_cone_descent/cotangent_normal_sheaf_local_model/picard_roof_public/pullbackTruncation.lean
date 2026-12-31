module

public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison
import StacksFrontier.AlgebraicGeometry.Quot.DegreeZeroSectionsValue
import StacksFrontier.AlgebraicGeometry.Duality.KoszulHighDegreeOrthogonality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_gamma_natural.lv_natural

public section

open CategoryTheory Limits
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

/-- A right exact functor preserves an isomorphism on the cokernels in
degrees at least n. Together with termwise isomorphisms above n this
suffices for an isomorphism on the lower truncation. -/
theorem isIso_truncGE_map_of_opcycles
    {A B : Type*} [Category A] [Category B] [Abelian A] [Abelian B] [HasDerivedCategory B]
    (F : A ⥤ B) [F.Additive] [PreservesFiniteColimits F]
    {P X : CochainComplex A ℤ} (f : P ⟶ X) (n : ℤ)
    (hc : ∀ i : ℤ, n ≤ i → IsIso (HomologicalComplex.opcyclesMap f i))
    (ht : ∀ i : ℤ, n < i → IsIso (f.f i)) :
    IsIso ((DerivedCategory.TStructure.t.truncGE n).map
      (DerivedCategory.Q.map ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map f))) := by
  let g := (F.mapHomologicalComplex (ComplexShape.up ℤ)).map f
  apply (Stacks.DerivedTruncation.isIso_truncGE_map_iff_forall_isIso_homologyMap _ n).mpr
  intro i hi
  have := hc i hi
  have hop : IsIso (HomologicalComplex.opcyclesMap g i) := by
    exact IsIso.of_isIso_fac_left
      (Stacks.HomologicalComplex.map_opcyclesMap_mapOpcyclesIso_hom F P (i-1) i
        (sub_add_cancel i 1) f).symm
  have hn : IsIso (g.f (i+1)) := by
    have := ht (i+1) (by omega)
    change IsIso (F.map (f.f (i+1)))
    infer_instance
  have hm : IsIso (HomologicalComplex.homologyMap g i) := by
    apply ShortComplex.isIso_homologyMap_of_isIso_opcyclesMap_of_mono
      (φ := (HomologicalComplex.shortComplexFunctor B (ComplexShape.up ℤ) i).map g)
    · exact hop
    · change Mono (g.f ((ComplexShape.up ℤ).next i))
      rw [(ComplexShape.up ℤ).next_eq' (show (ComplexShape.up ℤ).Rel i (i+1) from rfl)]
      infer_instance
  exact IsIso.of_isIso_fac_right (DerivedCategory.homologyFunctorFactors_hom_naturality g i)

set_option backward.isDefEq.respectTransparency false in
/-- Transfer the pullback comparison along a resolution which preserves
the terms above the cutoff and cokernels from the cutoff onwards. -/
theorem isIso_truncGE_pullbackComparison_of_resolution
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (v : Sheaf.RingedToposMorphism R S)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    {P X : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ} (f : P ⟶ X) (n : ℤ)
    (hf : IsIso (DerivedCategory.Q.map f))
    (hc : ∀ i : ℤ, n ≤ i → IsIso (HomologicalComplex.opcyclesMap f i))
    (ht : ∀ i : ℤ, n < i → IsIso (f.f i))
    (hp : IsIso ((Sheaf.ringedToposPullbackCochainComparison R S v).app P)) :
    IsIso ((DerivedCategory.TStructure.t.truncGE n).map
      ((Sheaf.ringedToposPullbackCochainComparison R S v).app X)) := by
  let := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R S v).choose
  let := (Sheaf.modulePullbackDirectImageAdjunction R S v).isLeftAdjoint
  have h := isIso_truncGE_map_of_opcycles (Sheaf.modulePullback R S v) f n hc ht
  let T := (DerivedCategory.TStructure.t (C := SheafOfModules.{w} (ringCatSheaf S))).truncGE n
  have eq := congrArg T.map (ringedToposPullbackCochainComparison_natural R S v f)
  rw [Functor.map_comp, Functor.map_comp] at eq
  exact IsIso.of_isIso_fac_left eq

end HodgeAtoms.Stack
