module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_upper_bound
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case_universe_bridge

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

universe u

local notation "O(" X ")" =>
  ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X))

attribute [local instance] _root_.Child1

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

/-- Transfer to the small-Hom derived categories of the bound in
`HodgeAtoms.Stack.proper_direct_image_upper_bound`. That theorem is stated for
the standard derived-category model (`HasDerivedCategory.standard`, morphism
types in `Type (u + 2)` for `SheafOfModules.{u + 1}`); here both derived
categories carry the small-Hom model `smallEtaleHasDerivedCategory` (morphism
types in `Type (u + 1)`), which is the model used by
`dm_flat_base_change_from_singles`. For a proper flat finitely presented
morphism `f : X → S` of quasi-compact Deligne–Mumford stacks with
quasi-compact and quasi-separated diagonals whose base change along every
test scheme is represented by a scheme, the same integer `d ≥ 0` supplied by
the standard-model theorem bounds the unbounded total derived direct image
along the induced étale ringed-topos morphism in the small-Hom model: every
complex with quasi-coherent cohomology bounded above by `n` maps to a complex
bounded above by `n + d`. -/
@[blueprint "dm_proper_direct_image_upper_bound_small_etale"]
theorem dmProperDirectImageUpperBoundSmallEtale
    {X S : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hXqc : ∃ A : SmoothAtlas X.toSchPseudofunctor, CompactSpace A.U)
    (hSqc : ∃ A : SmoothAtlas S.toSchPseudofunctor, CompactSpace A.U)
    (hXqs : dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal X)
    (hSqs : dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal S)
    (f : StackInGroupoids.Hom X S)
    (hproper : IsRepresentableWith IsProperHom f)
    (hflat : IsRepresentableWith (HoldsViaSome @Flat) f)
    (hfp : IsRepresentableWith (HoldsViaSome @LocallyOfFinitePresentation) f)
    (hScheme : ∀ (T : Scheme.{u})
      (t : (schemeStack T).toSchPseudofunctor.StrongTrans S.toSchPseudofunctor),
      ∃ (R : SpaceRep f t) (U : Scheme.{u}), Nonempty (R.space ≅ yoneda.obj U)) :
    letI : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (O(X))) :=
      smallEtaleHasDerivedCategory X
    letI : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (O(S))) :=
      smallEtaleHasDerivedCategory S
    letI : (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism f hS hX)).Additive :=
      _root_.Child1 (inducedEtaleRingedToposMorphism f hS hX)
    ∃ d : ℤ, 0 ≤ d ∧
      ∀ (n : ℤ) (E : DerivedCategory.{u + 1} (SheafOfModules.{u + 1} (O(X)))),
        (∀ j : ℤ, SheafOfModules.isQuasicoherent (O(X))
          ((DerivedCategory.homologyFunctor (SheafOfModules.{u + 1} (O(X))) j).obj E)) →
        E.IsLE n →
        ((HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.unboundedTotalDirectImage
          (inducedEtaleRingedToposMorphism f hS hX)).obj E).IsLE (n + d) := by
  letI iSrc : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (O(X))) :=
    smallEtaleHasDerivedCategory X
  letI iTgt : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (O(S))) :=
    smallEtaleHasDerivedCategory S
  letI hAdd : (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism f hS hX)).Additive :=
    _root_.Child1 (inducedEtaleRingedToposMorphism f hS hX)
  letI jSrc : HasDerivedCategory.{u + 2} (SheafOfModules.{u + 1} (O(X))) :=
    HasDerivedCategory.standard _
  letI jTgt : HasDerivedCategory.{u + 2} (SheafOfModules.{u + 1} (O(S))) :=
    HasDerivedCategory.standard _
  obtain ⟨d, hd, hstd⟩ :=
    proper_direct_image_upper_bound hX hS hXqc hSqc hXqs hSqs f hproper hflat hfp hScheme
  refine ⟨d, hd, ?_⟩
  intro n E hqc hLE
  have hess : (@DerivedCategory.Q _ _ _ iSrc).EssSurj :=
    Localization.essSurj _ (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
  obtain ⟨K, ⟨e⟩⟩ := hess.mem_essImage E
  have hKqc : ∀ j : ℤ, SheafOfModules.isQuasicoherent (O(X))
      ((HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) j).obj K) := by
    intro j
    exact (SheafOfModules.isQuasicoherent (O(X))).prop_of_iso
      (((@DerivedCategory.homologyFunctor _ _ _ iSrc j).mapIso e).symm ≪≫
        (@DerivedCategory.homologyFunctorFactors _ _ _ iSrc j).app K) (hqc j)
  have hKvan : ∀ i : ℤ, n < i → Limits.IsZero
      ((HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) i).obj K) := by
    intro i hi
    have hz := (@DerivedCategory.isLE_iff _ _ _ iSrc E n).mp hLE i hi
    exact hz.of_iso (((@DerivedCategory.homologyFunctorFactors _ _ _ iSrc i).app K).symm ≪≫
      ((@DerivedCategory.homologyFunctor _ _ _ iSrc i).mapIso e))
  have hqc2 : ∀ j : ℤ, SheafOfModules.isQuasicoherent (O(X))
      ((@DerivedCategory.homologyFunctor _ _ _ jSrc j).obj
        ((@DerivedCategory.Q _ _ _ jSrc).obj K)) := by
    intro j
    exact (SheafOfModules.isQuasicoherent (O(X))).prop_of_iso
      ((@DerivedCategory.homologyFunctorFactors _ _ _ jSrc j).app K).symm (hKqc j)
  have hvan2 : ∀ i : ℤ, n < i → Limits.IsZero
      ((@DerivedCategory.homologyFunctor _ _ _ jSrc i).obj
        ((@DerivedCategory.Q _ _ _ jSrc).obj K)) := by
    intro i hi
    exact (hKvan i hi).of_iso ((@DerivedCategory.homologyFunctorFactors _ _ _ jSrc i).app K)
  have hstd' := hstd n ((@DerivedCategory.Q _ _ _ jSrc).obj K) hqc2 hvan2
  apply (@DerivedCategory.isLE_iff _ _ _ iTgt _ (n + d)).mpr
  intro i hi
  obtain ⟨eIso⟩ := unboundedTotalDirectImage_homology_Q_obj_iso
    (inducedEtaleRingedToposMorphism f hS hX) iSrc iTgt jSrc jTgt K i
  have hz := hstd' i hi
  exact hz.of_iso
    (((@DerivedCategory.homologyFunctor _ _ _ iTgt i).mapIso
      ((@unboundedTotalDirectImage _ _ _ _ _ _ _ _
        (inducedEtaleRingedToposMorphism f hS hX) iSrc iTgt hAdd).mapIso e)).symm ≪≫
      eIso.symm)

end HodgeAtoms.Stack
