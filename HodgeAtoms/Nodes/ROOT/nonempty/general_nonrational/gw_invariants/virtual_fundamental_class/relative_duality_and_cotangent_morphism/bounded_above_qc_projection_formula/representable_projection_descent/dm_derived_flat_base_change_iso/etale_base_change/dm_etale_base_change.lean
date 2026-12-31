module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.etale_base_change.ringed_topos_cochain_compatibility
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.etale_base_change.ringed_square_mate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.etale_base_change.etale_module_pullback_exactness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_pullback_single_comparison_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_comparison_of_cell.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.two_fibre_product_fst_is_representable_with
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.etale_base_change.etale_module_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison.api.dmEtaleDerivedTwoMorphism_eq
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry CategoryTheory.Sheaf
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] _root_.Child1

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

local notation "O(" X ")" =>
  ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X))

local notation "Φ(" h ", " hX ", " hY ")" => inducedEtaleRingedToposMorphism h hX hY

/-- The cochain comparison of the derived pullback along a representable étale morphism of
Deligne--Mumford stacks is invertible. -/
private theorem isIso_etalePullbackCochainComparison
    {X Y : StackInGroupoids.{u}} (h : StackInGroupoids.Hom Y X)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (he : IsRepresentableWith (HoldsViaSome @Etale) h)
    (K : CochainComplex (SheafOfModules.{u + 1} (O(X))) ℤ) :
    IsIso ((ringedToposPullbackCochainComparison _ _ Φ(h, hX, hY)).app K) :=
  have hex := etaleModulePullback_exact_and_kInjective h hX hY he
  relativeCechPullbackSingleComparisonIso _ _ _ hex.1 hex.2.1 K

/-- Pullback along a representable étale morphism of Deligne--Mumford stacks preserves
K-injective complexes. -/
private theorem etalePullback_isKInjective
    {X Y : StackInGroupoids.{u}} (h : StackInGroupoids.Hom Y X)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (he : IsRepresentableWith (HoldsViaSome @Etale) h)
    [(modulePullback _ _ Φ(h, hX, hY)).Additive]
    (I : CochainComplex (SheafOfModules.{u + 1} (O(X))) ℤ) [I.IsKInjective] :
    CochainComplex.IsKInjective
      (((modulePullback _ _ Φ(h, hX, hY)).mapHomologicalComplex (ComplexShape.up ℤ)).obj I) :=
  (etaleModulePullback_exact_and_kInjective h hX hY he).2.2 I

/-- For a square of Deligne--Mumford stacks with étale horizontal maps, the derived base change map
is an isomorphism as soon as the base change map of modules is one. -/
private theorem isIso_derivedComparison_of_isIso_etaleSquareMate
    {X S W P : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X S) (a : StackInGroupoids.Hom W S)
    (p : StackInGroupoids.Hom P X) (q : StackInGroupoids.Hom P W)
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S) (hW : IsDeligneMumford W)
    (hP : IsDeligneMumford P)
    (γ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := P.toSchPseudofunctor) (G := S.toSchPseudofunctor))
      (p.vcomp f) (q.vcomp a))
    (hp : IsRepresentableWith (HoldsViaSome @Etale) p)
    (ha : IsRepresentableWith (HoldsViaSome @Etale) a)
    (hm : IsIso (etaleSquareMate f a p q hX hS hW hP γ))
    (A : DerivedCategory (SheafOfModules.{u + 1} (O(X)))) :
    IsIso ((dmDerivedBaseChangeComparisonOfCell f a p q γ hX hS hP hW
      (dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose hS hW hP a q)
      (dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose hS hX hP f p)).app A) := by
  obtain ⟨Y, ⟨eY⟩⟩ : ∃ Y : CochainComplex (SheafOfModules.{u + 1} (O(X))) ℤ,
      Nonempty (DerivedCategory.Q.obj Y ≅ A) :=
    ⟨_, ⟨DerivedCategory.Q.objObjPreimageIso A⟩⟩
  obtain ⟨I, i, hi, hI⟩ := _root_.unbounded_k_injective_replacement _ _ _ Y
  haveI := hi
  haveI := hI
  rw [← NatTrans.isIso_app_iff_of_iso _ ((asIso (DerivedCategory.Q.map i)).symm ≪≫ eY)]
  obtain ⟨-, -, -, -, -, -, -, hcomp⟩ :=
    dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose_spec
  rw [dmDerivedBaseChangeComparisonOfCell_eq, hcomp, hcomp,
    dmDerivedPullbackCompIso_eq, dmDerivedPullbackCompIso_eq,
    dmEtaleDerivedTwoMorphism_eq, ← totalPullbackSquareIso_eq]
  letI : (modulePullback _ _ Φ(p, hX, hP)).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso _ _ Φ(p, hX, hP)).choose
  rw [etaleSquareMate_eq] at hm
  exact isIso_derivedSquareMate Φ(f, hS, hX) Φ(p, hX, hP) Φ(a, hS, hW) Φ(q, hW, hP)
    (etaleRingedToposCompositionIso a q hS hW hP)
    (etaleRingedToposCompositionIso f p hS hX hP)
    (etaleRingedToposTwoCellIso hS hP γ) hm I hI
    (etalePullback_isKInjective p hX hP hp I)
    (isIso_etalePullbackCochainComparison p hX hP hp I)
    (isIso_etalePullbackCochainComparison a hS hW ha)

/-- The derived base change map of the 2-fibre square, with its projections and its 2-morphism
given up to equality. -/
private theorem isIso_derivedComparison_twoFibreProduct
    {X S W : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X S) (a : StackInGroupoids.Hom W S)
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S) (hW : IsDeligneMumford W)
    (hP : IsDeligneMumford (twoFibreProductStack f a))
    (p : StackInGroupoids.Hom (twoFibreProductStack f a) X)
    (q : StackInGroupoids.Hom (twoFibreProductStack f a) W)
    (hp : p = TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f a)
    (hq : q = TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f a)
    (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (ha : IsRepresentableWith (HoldsViaSome @Etale) a)
    (γ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (twoFibreProductStack f a).toSchPseudofunctor) (G := S.toSchPseudofunctor))
      (p.vcomp f) (q.vcomp a))
    (hγ : HEq γ (twoFibreProductComm.{u, u + 1} f a))
    (A : DerivedCategory (SheafOfModules.{u + 1} (O(X)))) :
    IsIso ((dmDerivedBaseChangeComparisonOfCell f a p q γ hX hS hP hW
      (dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose hS hW hP a q)
      (dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose hS hX hP f p)).app A) :=
  have hpe : IsRepresentableWith (HoldsViaSome @Etale) p := by
    rw [hp]
    exact twoFiberProductFst_isRepresentableWith_gen f a X.isGroupoid W.isGroupoid ha
  isIso_derivedComparison_of_isIso_etaleSquareMate f a p q hX hS hW hP γ hpe ha
    (isIso_etaleModuleMate f a hX hS hW hP p q hp hq hf ha γ hγ) A

/-- Base change along an étale map from a scheme, for a representable morphism of
Deligne--Mumford stacks and an arbitrary complex of modules. -/
@[blueprint "dm_etale_base_change"]
theorem dmEtaleBaseChange
    {X S : StackInGroupoids.{u}} {W : Scheme.{u}}
    (f : StackInGroupoids.Hom X S) (a : StackInGroupoids.Hom (schemeStack W) S)
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hW : IsDeligneMumford (schemeStack W))
    (hP : IsDeligneMumford (twoFibreProductStack f a))
    (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (ha : IsRepresentableWith (HoldsViaSome @Etale) a)
    (A : DerivedCategory (SheafOfModules.{u + 1} (O(X)))) :
    IsIso ((dmDerivedBaseChangeComparison f a hX hS hW hP).app A) := by
  rw [dmDerivedBaseChangeComparison_eq]
  exact isIso_derivedComparison_twoFibreProduct f a hX hS hW hP _ _ rfl rfl hf ha _ HEq.rfl A

end HodgeAtoms.Stack
