module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.proper_direct_image_upper_bound.Child1
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_upper_bound.derived_direct_image_bound_from_qcoh
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_upper_bound.proper_stack_direct_image_cohomological_bound
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_upper_bound.proper_direct_image_postnikov_convergence
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_upper_bound.proper_direct_image_preserves_countable_products
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_upper_bound.proper_direct_image_qcoh_cohomology_preservation
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_upper_bound.etale_site_affine_basis_acyclic
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal

/-!
# A cohomological upper bound for proper flat direct images

New-layer restatement (stacks over all schemes of a universe `u`, no base) of the old
`proper_direct_image_upper_bound` (stated there over `Spec ℂ` at universe 0; nothing in it uses the
complex numbers; the old condition "the atlas scheme is quasi-compact over `Spec ℂ`" is here
"the atlas scheme is quasi-compact", the same condition since `Spec ℂ` is affine). The unbounded
total direct image of a morphism of ringed topoi and the additivity of the module direct image are
general and are used as they are.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

/-- For a morphism `f : X ⟶ S` of quasi-compact Deligne–Mumford stacks with quasi-compact and
quasi-separated diagonals that is representable by algebraic spaces with proper, with flat and
with locally finitely presented projections, and whose base change along every `h_T ⟶ S` is
represented by a scheme, there is an integer `d ≥ 0` such that for every integer `n` and every
`E ∈ D(O_X^{comm})` with quasi-coherent cohomology sheaves and `H^i(E) = 0` for `i > n`, the
unbounded total direct image `Rf_* E` along the induced étale ringed-topos morphism has
`H^i(Rf_* E) = 0` for `i > n + d`. -/
@[blueprint "def.stack_layer.users.relative_duality.proper_direct_image_upper_bound"]
theorem proper_direct_image_upper_bound {X S : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (_hXqc : ∃ A : SmoothAtlas X.toSchPseudofunctor, CompactSpace A.U)
    (_hSqc : ∃ A : SmoothAtlas S.toSchPseudofunctor, CompactSpace A.U)
    (_hXqs : dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal X)
    (_hSqs : dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal S)
    (f : StackInGroupoids.Hom X S)
    (_hproper : IsRepresentableWith IsProperHom f)
    (_hflat : IsRepresentableWith (HoldsViaSome @Flat) f)
    (_hfp : IsRepresentableWith (HoldsViaSome @LocallyOfFinitePresentation) f)
    (_hScheme : ∀ (T : Scheme.{u})
      (t : (schemeStack T).toSchPseudofunctor.StrongTrans S.toSchPseudofunctor),
      ∃ (R : SpaceRep f t) (U : Scheme.{u}), Nonempty (R.space ≅ yoneda.obj U)) :
    letI : HasDerivedCategory (SheafOfModules.{u + 1}
        (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) :=
      HasDerivedCategory.standard _
    letI : HasDerivedCategory (SheafOfModules.{u + 1}
        (ringCatSheaf (structureSheafCommRing S.toSchPseudofunctor))) :=
      HasDerivedCategory.standard _
    letI : (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism f hS hX)).Additive :=
      _root_.Child1
        (inducedEtaleRingedToposMorphism f hS hX)
    ∃ d : ℤ, 0 ≤ d ∧
      ∀ (n : ℤ)
        (E : DerivedCategory (SheafOfModules.{u + 1}
          (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))),
        (∀ j : ℤ, SheafOfModules.isQuasicoherent
          (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))
          ((HomologicalComplexUpToQuasiIso.homologyFunctor
            (C := SheafOfModules.{u + 1}
              (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
            (c := ComplexShape.up ℤ) j).obj E)) →
        (∀ i : ℤ, n < i → Limits.IsZero
          ((HomologicalComplexUpToQuasiIso.homologyFunctor
            (C := SheafOfModules.{u + 1}
              (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
            (c := ComplexShape.up ℤ) i).obj E)) →
        ∀ i : ℤ, n + d < i → Limits.IsZero
          ((HomologicalComplexUpToQuasiIso.homologyFunctor
            (C := SheafOfModules.{u + 1}
              (ringCatSheaf (structureSheafCommRing S.toSchPseudofunctor)))
            (c := ComplexShape.up ℤ) i).obj
            ((HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.unboundedTotalDirectImage
              (inducedEtaleRingedToposMorphism f hS hX)).obj E)) := by
  letI : HasDerivedCategory (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) :=
    HasDerivedCategory.standard _
  letI : HasDerivedCategory (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing S.toSchPseudofunctor))) :=
    HasDerivedCategory.standard _
  letI : (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism f hS hX)).Additive :=
    _root_.Child1 (inducedEtaleRingedToposMorphism f hS hX)
  obtain ⟨d, hd, hcd⟩ :=
    HodgeAtoms.Stack.properStackDirectImageQcohCohomologicalBound
      hX hS _hXqc _hSqc _hXqs _hSqs f _hproper _hflat _hfp _hScheme
  refine ⟨d, hd, ?_⟩
  intro n E hq hvan i hi
  exact HodgeAtoms.Stack.derivedDirectImageUpperBound_of_singleBound
    (inducedEtaleRingedToposMorphism f hS hX) d hcd
    (fun E hE => dmStackPostnikovConvergence hX E hE)
    (fun Y => (unboundedTotalDirectImage_preservesLimits.{u + 1, 0, 0, _, _}
      (inducedEtaleRingedToposMorphism f hS hX)).preservesLimitsOfShape.preservesLimit)
    (HodgeAtoms.Stack.properStackDirectImageQcohCohomologyPreservation
      hX hS _hXqc _hSqc _hXqs _hSqs f _hproper _hflat _hfp _hScheme)
    (HodgeAtoms.Stack.etaleSiteAffineBasisAcyclic hS)
    n E hq hvan i hi

end HodgeAtoms.Stack
