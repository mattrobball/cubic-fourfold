module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.fibre
public import HodgeAtoms.Nodes.«def».stack_layer.proper_stack_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_truncLT_preserves_qc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.derived_of_ordinary
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.atlas_pasting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.ordinary_scheme_base.scheme_base_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.helpers_api.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.single_mate_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.vanishing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.family_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.etale_base_change.etale_square_mate_sections
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.stacks_08F4_dm_derived_pullback_qcoh
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_fibre_product_is_dm
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_surjective
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.two_fibre_product_fst_is_representable_with

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open HodgeAtoms.SchemeEtaleZariski
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance 10000]
  HodgeAtoms.Stack.smallSheafModuleDerivedCategory_dm_derived_base_change_comparison
attribute [local irreducible] Sheaf.moduleDirectImage Sheaf.modulePullback

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

local notation "ℂₛ" => Spec (CommRingCat.of ℂ)
local notation "RingEt[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Oet[" X "]" => ringCatSheaf (RingEt[X])
set_option quotPrecheck false in
local notation "ModEt[" X "]" => SheafOfModules.{1} (Oet[X])

/-- Derived pullback of a finite locally free module placed in any degree is its ordinary
pullback placed in that degree. -/
theorem nonempty_totalLeftPullback_single_iso_of_finiteLocallyFree
    {C D : Type 1} [SmallCategory.{1} C] [SmallCategory.{1} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {R : Sheaf J CommRingCat.{1}} {S : Sheaf K CommRingCat.{1}}
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf R))]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf S))]
    (φ : RingedToposMorphism R S) (M : SheafOfModules.{1} (ringCatSheaf R))
    (hM : SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) M) (n : ℤ) :
    Nonempty ((ringedToposTotalLeftPullback R S φ).obj
        ((DerivedCategory.singleFunctor (SheafOfModules.{1} (ringCatSheaf R)) n).obj M) ≅
      (DerivedCategory.singleFunctor (SheafOfModules.{1} (ringCatSheaf S)) n).obj
        ((modulePullback R S φ).obj M)) := by
  let : (modulePullback R S φ).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso R S φ).choose
  have := HodgeAtoms.isIso_pullbackCochainComparison_single_of_finiteLocallyFree φ M hM n
  exact ⟨(ringedToposTotalLeftPullback R S φ).mapIso
      ((DerivedCategory.singleFunctorIsoCompQ _ n).app M) ≪≫
    asIso ((ringedToposPullbackCochainComparison R S φ).app
      ((HomologicalComplex.single _ (ComplexShape.up ℤ) n).obj M)) ≪≫
    DerivedCategory.Q.mapIso
      ((HomologicalComplex.singleMapHomologicalComplex
        (modulePullback R S φ) (ComplexShape.up ℤ) n).app M) ≪≫
    ((DerivedCategory.singleFunctorIsoCompQ _ n).app _).symm⟩

/-- A finite locally free module placed in any degree on a stack has quasi-coherent
cohomology. -/
theorem isQuasicoherent_homology_single_of_finiteLocallyFree (X : StackInGroupoids.{0})
    (M : ModEt[X]) (hM : SheafOfModules.isFiniteLocallyFree (Oet[X]) M) (n i : ℤ) :
    SheafOfModules.isQuasicoherent (Oet[X])
      ((DerivedCategory.homologyFunctor (ModEt[X]) i).obj
        ((DerivedCategory.singleFunctor (ModEt[X]) n).obj M)) := by
  by_cases h : i = n
  · subst h
    have : M.IsFinitePresentation := hM.2
    have hq : SheafOfModules.isQuasicoherent (Oet[X]) M :=
      (inferInstance : M.IsQuasicoherent)
    exact (SheafOfModules.isQuasicoherent (Oet[X])).prop_of_iso
      ((DerivedCategory.singleFunctorCompHomologyFunctorIso (ModEt[X]) i).app M).symm hq
  · have hz : IsZero ((DerivedCategory.homologyFunctor (ModEt[X]) i).obj
        ((DerivedCategory.singleFunctor (ModEt[X]) n).obj M)) :=
      IsZero.of_iso
        (HomologicalComplex.isZero_single_obj_homology (ComplexShape.up ℤ) n M i h)
        ((DerivedCategory.homologyFunctor (ModEt[X]) i).mapIso
            ((DerivedCategory.singleFunctorIsoCompQ (ModEt[X]) n).app M) ≪≫
          (DerivedCategory.homologyFunctorFactors (ModEt[X]) i).app _)
    exact isQuasicoherent_of_zero_object _ hz

/-- If the direct image of a module `M` is finite locally free and the derived direct image of
`M` is concentrated in degree zero, then the derived direct image of `M` placed in any degree has
quasi-coherent cohomology. -/
theorem isQuasicoherent_homology_directImage_single {X Y : StackInGroupoids.{0}}
    (h : StackInGroupoids.Hom Y X) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    [(Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism h hX hY)).Additive]
    (M : ModEt[Y])
    (hfin : SheafOfModules.isFiniteLocallyFree (Oet[X])
      ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism h hX hY)).obj M))
    (hv : ∀ q : ℤ, q ≠ 0 → IsZero
      ((HomologicalComplexUpToQuasiIso.homologyFunctor (ModEt[X]) (ComplexShape.up ℤ) q).obj
        ((unboundedTotalDirectImage (inducedEtaleRingedToposMorphism h hX hY)).obj
          ((DerivedCategory.singleFunctor (ModEt[Y]) 0).obj M))))
    (n i : ℤ) :
    SheafOfModules.isQuasicoherent (Oet[X])
      ((DerivedCategory.homologyFunctor (ModEt[X]) i).obj
        ((unboundedTotalDirectImage (inducedEtaleRingedToposMorphism h hX hY)).obj
          ((DerivedCategory.singleFunctor (ModEt[Y]) n).obj M))) := by
  obtain ⟨e⟩ := HodgeAtoms.directImage_single_iso
    (inducedEtaleRingedToposMorphism h hX hY) M hv n
  exact (SheafOfModules.isQuasicoherent (Oet[X])).prop_of_iso
    ((DerivedCategory.homologyFunctor (ModEt[X]) i).mapIso e).symm
    (isQuasicoherent_homology_single_of_finiteLocallyFree X _ hfin n i)

/-- Over a scheme `T`, the direct image of the pullback of `F` along the second projection of
`C ×_M T` is finite locally free and concentrated in degree zero. -/
theorem stackPushforwardFiniteAndConcentrated_snd {C M : StackOver ℂₛ}
    (π : StackOver.Hom C M) (hC : IsDeligneMumford C.X) (hM : IsDeligneMumford M.X)
    (hProper : IsProperStack π.left)
    (hFlatFP : IsRepresentableWith (HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation)) π.left)
    (hFibre : ∀ (k : Type) [Field k] [IsAlgClosed k]
      (s : StackInGroupoids.Hom (schemeStack (Spec (.of k))) M.X),
      ∃ (R : SpaceRep π.left s) (D : Scheme.{0}) (d : D ⟶ Spec (.of k))
        (e : R.space ≅ yoneda.obj D),
        e.hom ≫ yoneda.map d = R.toBase ∧ IsProper d ∧ topologicalKrullDim D ≤ 1 ∧
          IsZero ((Scheme.Modules.cohomologyFunctor D 1).obj (SheafOfModules.unit D.ringCatSheaf)))
    (F : ModEt[C.X]) (hF : SheafOfModules.isFiniteLocallyFree (Oet[C.X]) F)
    (hFV : StackFibreAcyclic π hC hM F)
    (T : Scheme.{0}) (g : StackInGroupoids.Hom (schemeStack T) M.X)
    (hT : IsDeligneMumford (schemeStack T))
    (hP : IsDeligneMumford (twoFibreProductStack π.left g))
    [(Sheaf.modulePullback (RingEt[C.X]) (RingEt[twoFibreProductStack π.left g])
      (inducedEtaleRingedToposMorphism
        (TauCeti.Stack.twoFiberProduct.fst.{1, 0} π.left g) hC hP)).Additive]
    [(Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism
      (TauCeti.Stack.twoFiberProduct.snd.{1, 0} π.left g) hT hP)).Additive] :
    SheafOfModules.isFiniteLocallyFree (Oet[schemeStack T])
        ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism
          (TauCeti.Stack.twoFiberProduct.snd.{1, 0} π.left g) hT hP)).obj
          ((Sheaf.modulePullback (RingEt[C.X]) (RingEt[twoFibreProductStack π.left g])
            (inducedEtaleRingedToposMorphism
              (TauCeti.Stack.twoFiberProduct.fst.{1, 0} π.left g) hC hP)).obj F)) ∧
      ∀ q : ℤ, q ≠ 0 → IsZero
        ((HomologicalComplexUpToQuasiIso.homologyFunctor (ModEt[schemeStack T])
          (ComplexShape.up ℤ) q).obj
          ((unboundedTotalDirectImage (inducedEtaleRingedToposMorphism
            (TauCeti.Stack.twoFiberProduct.snd.{1, 0} π.left g) hT hP)).obj
            ((DerivedCategory.singleFunctor (ModEt[twoFibreProductStack π.left g]) 0).obj
              ((Sheaf.modulePullback (RingEt[C.X]) (RingEt[twoFibreProductStack π.left g])
                (inducedEtaleRingedToposMorphism
                  (TauCeti.Stack.twoFiberProduct.fst.{1, 0} π.left g) hC hP)).obj F)))) := by
  let B : StackOver ℂₛ := ⟨schemeStack T, g.vcomp M.toBase⟩
  have h1 := stackPushforwardFiniteAndConcentrated (pulledFamily π (B := B) g)
    hP hT
    (isProperStack_pulledFamily π (B := B) g hProper)
    (isRepresentableWith_pulledFamily π (B := B) g hFlatFP)
    (pulledFamily_fibre π (B := B) g hFibre) _
    (pulledFamily_pullback_finite π (B := B) hC hM hT F hF g)
    (stackFibreAcyclic_pulledFamily π (B := B) hC hM hT F hF hFV g)
  rw [pulledFamily_left] at h1
  exact h1

/-- The derived direct image along `q` of the derived pullback along `p` of a finite locally
free module placed in any degree has quasi-coherent cohomology, when the ordinary direct image
of the pullback is finite locally free and nothing else survives. -/
theorem isQuasicoherent_homology_directImage_pullback_single {X Y S : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom Y X) (q : StackInGroupoids.Hom Y S)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hS : IsDeligneMumford S)
    [(Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism q hS hY)).Additive]
    (F : ModEt[X]) (hF : SheafOfModules.isFiniteLocallyFree (Oet[X]) F)
    (hfin : SheafOfModules.isFiniteLocallyFree (Oet[S])
      ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism q hS hY)).obj
        ((Sheaf.modulePullback (RingEt[X]) (RingEt[Y])
          (inducedEtaleRingedToposMorphism p hX hY)).obj F)))
    (hv : ∀ j : ℤ, j ≠ 0 → IsZero
      ((HomologicalComplexUpToQuasiIso.homologyFunctor (ModEt[S]) (ComplexShape.up ℤ) j).obj
        ((unboundedTotalDirectImage (inducedEtaleRingedToposMorphism q hS hY)).obj
          ((DerivedCategory.singleFunctor (ModEt[Y]) 0).obj
            ((Sheaf.modulePullback (RingEt[X]) (RingEt[Y])
              (inducedEtaleRingedToposMorphism p hX hY)).obj F)))))
    (n i : ℤ) :
    ((DerivedCategory.homologyFunctor (ModEt[S]) i).obj
      ((unboundedTotalDirectImage (inducedEtaleRingedToposMorphism q hS hY)).obj
        ((Sheaf.ringedToposTotalLeftPullback.{1} _ _
          (inducedEtaleRingedToposMorphism p hX hY)).obj
          ((DerivedCategory.singleFunctor (ModEt[X]) n).obj F)))).IsQuasicoherent := by
  obtain ⟨eE⟩ := nonempty_totalLeftPullback_single_iso_of_finiteLocallyFree
    (inducedEtaleRingedToposMorphism p hX hY) F hF n
  have hq := isQuasicoherent_homology_directImage_single q hS hY
    ((Sheaf.modulePullback (RingEt[X]) (RingEt[Y])
      (inducedEtaleRingedToposMorphism p hX hY)).obj F) hfin hv n i
  have e := (DerivedCategory.homologyFunctor (ModEt[S]) i).mapIso
    ((unboundedTotalDirectImage (inducedEtaleRingedToposMorphism q hS hY)).mapIso eE)
  exact (SheafOfModules.isQuasicoherent (Oet[S])).prop_of_iso e.symm hq

/-- Over a scheme base `S₀`, the derived base-change map of the pulled-back family along
`z : Z ⟶ S₀` is invertible at the derived pullback of `F` placed in any degree. -/
theorem isIso_derivedBaseChange_pulled_single {C M : StackOver ℂₛ}
    (π : StackOver.Hom C M) (hC : IsDeligneMumford C.X) (hM : IsDeligneMumford M.X)
    (hProper : IsProperStack π.left)
    (hFlatFP : IsRepresentableWith (HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation)) π.left)
    (hFibre : ∀ (k : Type) [Field k] [IsAlgClosed k]
      (s : StackInGroupoids.Hom (schemeStack (Spec (.of k))) M.X),
      ∃ (R : SpaceRep π.left s) (D : Scheme.{0}) (d : D ⟶ Spec (.of k))
        (e : R.space ≅ yoneda.obj D),
        e.hom ≫ yoneda.map d = R.toBase ∧ IsProper d ∧ topologicalKrullDim D ≤ 1 ∧
          IsZero ((Scheme.Modules.cohomologyFunctor D 1).obj (SheafOfModules.unit D.ringCatSheaf)))
    (F : ModEt[C.X]) (hF : SheafOfModules.isFiniteLocallyFree (Oet[C.X]) F)
    (hFV : StackFibreAcyclic π hC hM F)
    (S0 Z : Scheme.{0}) (s : StackInGroupoids.Hom (schemeStack S0) M.X)
    (z : StackInGroupoids.Hom (schemeStack Z) (schemeStack S0))
    (hS0 : IsDeligneMumford (schemeStack S0)) (hZ : IsDeligneMumford (schemeStack Z))
    (hX0 : IsDeligneMumford (twoFibreProductStack π.left s))
    (n : ℤ) :
    IsIso ((dmDerivedBaseChangeComparison
        (TauCeti.Stack.twoFiberProduct.snd.{1, 0} π.left s :
          StackInGroupoids.Hom (twoFibreProductStack π.left s) (schemeStack S0)) z
        hX0 hS0 hZ (dmStackFibreProduct_isDeligneMumford _ z hX0 hS0 hZ)).app
      ((Sheaf.ringedToposTotalLeftPullback.{1} _ _
        (inducedEtaleRingedToposMorphism
          (TauCeti.Stack.twoFiberProduct.fst.{1, 0} π.left s) hC hX0)).obj
        ((DerivedCategory.singleFunctor (ModEt[C.X]) n).obj F))) := by
  let := fun {X Y : StackInGroupoids.{0}} (h : StackInGroupoids.Hom Y X)
      (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) =>
    (CategoryTheory.Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _
      (inducedEtaleRingedToposMorphism h hX hY)).choose
  let := fun {X Y : StackInGroupoids.{0}} (h : StackInGroupoids.Hom Y X)
      (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) =>
    (Sheaf.modulePullbackDirectImageAdjunction _ _
      (inducedEtaleRingedToposMorphism h hX hY)).right_adjoint_additive
  obtain ⟨eE⟩ := nonempty_totalLeftPullback_single_iso_of_finiteLocallyFree
    (inducedEtaleRingedToposMorphism
      (TauCeti.Stack.twoFiberProduct.fst.{1, 0} π.left s) hC hX0) F hF n
  refine (NatTrans.isIso_app_iff_of_iso _ eE).2 ?_
  let B : StackOver ℂₛ := ⟨schemeStack S0, s.vcomp M.toBase⟩
  have hB : IsDeligneMumford B.X := hS0
  have hProper0 := isProperStack_pulledFamily π (B := B) s hProper
  have hFlat0 := isRepresentableWith_pulledFamily π (B := B) s hFlatFP
  have hFibre0 := pulledFamily_fibre π (B := B) s hFibre
  have hF0 := pulledFamily_pullback_finite π (B := B) hC hM hB F hF s
  have hFV0 := stackFibreAcyclic_pulledFamily π (B := B) hC hM hB F hF hFV s
  have hP0 : IsDeligneMumford (twoFibreProductStack (pulledFamily π (B := B) s).left z) :=
    dmStackFibreProduct_isDeligneMumford _ z hX0 hS0 hZ
  have hord := isIso_etaleSquareMate_app_of_scheme_base (s.vcomp M.toBase)
    (pulledFamily π (B := B) s) hX0 hS0 hProper0 hFlat0 hFibre0 _ hF0 hFV0
    (pulledFamily π (B := B) s).left rfl z hZ hP0
    (TauCeti.Stack.twoFiberProduct.fst.{1, 0} (pulledFamily π (B := B) s).left z)
    (TauCeti.Stack.twoFiberProduct.snd.{1, 0} (pulledFamily π (B := B) s).left z) rfl rfl
    (twoFibreProductComm.{0, 1} (pulledFamily π (B := B) s).left z)
  rw [etaleSquareMate_eq] at hord
  have key := isIso_derivedBaseChange_single_of_isIso_ordinary (pulledFamily π (B := B) s)
    hX0 hB hProper0 hFlat0 hFibre0 _ hF0 hFV0 Z z
    (by
      rw [stackOrdinaryBaseChange_eq_modulePullbackSquareMate]
      exact hord) n
  revert key
  rw [pulledFamily_left]
  exact id

/-- For a proper flat family of curves over a Deligne--Mumford stack and a finite locally free
fibre-acyclic module `F`, the derived base-change map along a morphism from a scheme is
invertible at `F` placed in any degree. -/
theorem isIso_derivedBaseChange_single {C M : StackOver ℂₛ}
    (π : StackOver.Hom C M) (hC : IsDeligneMumford C.X) (hM : IsDeligneMumford M.X)
    (hProper : IsProperStack π.left)
    (hFlatFP : IsRepresentableWith (HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation)) π.left)
    (hFibre : ∀ (k : Type) [Field k] [IsAlgClosed k]
      (s : StackInGroupoids.Hom (schemeStack (Spec (.of k))) M.X),
      ∃ (R : SpaceRep π.left s) (D : Scheme.{0}) (d : D ⟶ Spec (.of k))
        (e : R.space ≅ yoneda.obj D),
        e.hom ≫ yoneda.map d = R.toBase ∧ IsProper d ∧ topologicalKrullDim D ≤ 1 ∧
          IsZero ((Scheme.Modules.cohomologyFunctor D 1).obj (SheafOfModules.unit D.ringCatSheaf)))
    (F : ModEt[C.X]) (hF : SheafOfModules.isFiniteLocallyFree (Oet[C.X]) F)
    (hFV : StackFibreAcyclic π hC hM F)
    (T : Scheme.{0}) (g : StackInGroupoids.Hom (schemeStack T) M.X) (n : ℤ) :
    IsIso ((dmDerivedBaseChangeComparison π.left g hC hM (schemeStack_isDeligneMumford T)
        (dmStackFibreProduct_isDeligneMumford π.left g hC hM
          (schemeStack_isDeligneMumford T))).app
      ((DerivedCategory.singleFunctor (ModEt[C.X]) n).obj F)) := by
  let := fun {X Y : StackInGroupoids.{0}} (h : StackInGroupoids.Hom Y X)
      (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) =>
    (CategoryTheory.Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _
      (inducedEtaleRingedToposMorphism h hX hY)).choose
  let := fun {X Y : StackInGroupoids.{0}} (h : StackInGroupoids.Hom Y X)
      (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) =>
    (Sheaf.modulePullbackDirectImageAdjunction _ _
      (inducedEtaleRingedToposMorphism h hX hY)).right_adjoint_additive
  -- An étale atlas of the base and a scheme over it and over `T`.
  obtain ⟨S0, s, hsEt, hsSurj⟩ := hM.exists_etale_atlas
  have hS0 : IsDeligneMumford (schemeStack S0) :=
    algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj S0)
  have hT : IsDeligneMumford (schemeStack T) := schemeStack_isDeligneMumford T
  have hT0 : IsDeligneMumford (twoFibreProductStack g s) :=
    dmStackFibreProduct_isDeligneMumford g s hT hM hS0
  obtain ⟨Z, p, hpEt, hpSurj⟩ := hT0.exists_etale_atlas
  have hZ : IsDeligneMumford (schemeStack Z) :=
    algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Z)
  let aZ : StackInGroupoids.Hom (schemeStack Z) (schemeStack T) :=
    p.vcomp (TauCeti.Stack.twoFiberProduct.fst.{1, 0} g s)
  let z : StackInGroupoids.Hom (schemeStack Z) (schemeStack S0) :=
    p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{1, 0} g s)
  let cell : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (schemeStack Z).toSchPseudofunctor) (G := M.X.toSchPseudofunctor))
      (aZ.vcomp g) (z.vcomp s) :=
    Pseudofunctor.StrongTrans.associator _ _ _ ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) p
        (twoFibreProductComm.{0, 1} g s) ≪≫
      (Pseudofunctor.StrongTrans.associator _ _ _).symm
  have haEt : IsRepresentableWith (HoldsViaSome @Etale) aZ :=
    compositionRepresentableEtale _ _ hpEt
      (twoFiberProductFst_isRepresentableWith_gen g s (schemeStack T).isGroupoid
        (schemeStack S0).isGroupoid hsEt)
  have haSurj : IsRepresentableWith (HoldsViaSome @Surjective) aZ :=
    compositionRepresentableSurjective _ _ hpEt hpSurj
      (twoFiberProductFst_isRepresentableWith_gen g s (schemeStack T).isGroupoid
        (schemeStack S0).isGroupoid hsSurj)
  have hX0 : IsDeligneMumford (twoFibreProductStack π.left s) :=
    dmStackFibreProduct_isDeligneMumford π.left s hC hM hS0
  have hP : IsDeligneMumford (twoFibreProductStack π.left g) :=
    dmStackFibreProduct_isDeligneMumford π.left g hC hM hT
  have hfTrue : IsRepresentableWith (fun _ _ _ => True) π.left := by
    refine ⟨hFlatFP.1, hFlatFP.2.1, fun V v => ?_⟩
    obtain ⟨R, _⟩ := hFlatFP.2.2 V v
    exact ⟨R, trivial⟩
  have h0 := stackPushforwardFiniteAndConcentrated π hC hM hProper hFlatFP hFibre F hF hFV
  refine dmDerivedBaseChange_isIso_of_atlas π.left g s z aZ cell hC hM hT hS0 hZ hP hX0
    hfTrue hsEt haEt haSurj _ ?_ ?_ ?_
  · -- Over the atlas the base is a scheme.
    exact isIso_derivedBaseChange_pulled_single π hC hM hProper hFlatFP hFibre F hF hFV
      S0 Z s z hS0 hZ hX0 n
  · -- Quasi-coherence of the source.
    intro i
    exact stacksTag08F4DerivedPullbackQcoh g hM hT _
      (fun j => isQuasicoherent_homology_directImage_single π.left hM hC F h0.1 h0.2 n j) i
  · -- Quasi-coherence of the target.
    intro i
    have h1 := stackPushforwardFiniteAndConcentrated_snd π hC hM hProper hFlatFP hFibre F hF
      hFV T g hT hP
    exact isQuasicoherent_homology_directImage_pullback_single
      (X := C.X) (Y := twoFibreProductStack π.left g) (S := schemeStack T)
      (TauCeti.Stack.twoFiberProduct.fst.{1, 0} π.left g)
      (TauCeti.Stack.twoFiberProduct.snd.{1, 0} π.left g) hC hP hT F hF h1.1 h1.2 n i

end HodgeAtoms.Stack
