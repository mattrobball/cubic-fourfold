module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_homotopy_premate_paste
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_descended_map_comp_public.ringedToposPastedPullbackComp
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_locally_small
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_descent_object
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford

public noncomputable section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory CategoryTheory.Sheaf Bicategory TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] _root_.Child1

universe u

namespace RelativeDmCotangentPresentationMap

local notation "EtaleRing" Z:max =>
  ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor Z))

local notation "StackIso" Z:max W:max p:max q:max =>
  @Iso (StackInGroupoids.toSchPseudofunctor Z ⟶ StackInGroupoids.toSchPseudofunctor W)
    (Bicategory.homCategory
      (StackInGroupoids.toSchPseudofunctor Z) (StackInGroupoids.toSchPseudofunctor W)) p q

local notation "SchemeMap" k:arg => HodgeAtoms.Stack.ofPresheafHom (yoneda.map k)

local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

variable {X S X' S' : StackInGroupoids.{u}}
variable (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
variable (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S')
variable {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
  {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
variable {A : RelativeDmCotangentPresentation f}
  {B : RelativeDmCotangentPresentation f'}
variable {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
  {h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
variable {e : StackIso X' S (g.vcomp f) (f'.vcomp h)}
variable (R1 R2 : RelativeDmCotangentPresentationMap (X := X) (S := S) (X' := X') (S' := S')
  A B g h e)
variable (ℓX : (schemeStack B.source.U).toSchPseudofunctor ⟶
    (twoFibreProductStack A.source.map A.source.map).toSchPseudofunctor)
variable (ℓS : (schemeStack B.base.U).toSchPseudofunctor ⟶
    (twoFibreProductStack A.base.map A.base.map).toSchPseudofunctor)
variable (hℓX1 : ℓX ≫ TauCeti.Stack.twoFiberProduct.fst A.source.map A.source.map =
    SchemeMap R1.sourceMap)
  (hℓX2 : ℓX ≫ TauCeti.Stack.twoFiberProduct.snd A.source.map A.source.map =
    SchemeMap R2.sourceMap)
  (hℓS1 : ℓS ≫ TauCeti.Stack.twoFiberProduct.fst A.base.map A.base.map =
    SchemeMap R1.baseMap)
  (hℓS2 : ℓS ≫ TauCeti.Stack.twoFiberProduct.snd A.base.map A.base.map =
    SchemeMap R2.baseMap)
variable (cA : (twoFibreProductStack A.source.map A.source.map).toSchPseudofunctor ⟶
    (twoFibreProductStack A.base.map A.base.map).toSchPseudofunctor)
  (hcA1 : cA ≫ TauCeti.Stack.twoFiberProduct.fst A.base.map A.base.map ≅
    TauCeti.Stack.twoFiberProduct.fst A.source.map A.source.map ≫ SchemeMap A.chartMap)
  (hcA2 : cA ≫ TauCeti.Stack.twoFiberProduct.snd A.base.map A.base.map ≅
    TauCeti.Stack.twoFiberProduct.snd A.source.map A.source.map ≫ SchemeMap A.chartMap)
  (hcAcompat :
    (Bicategory.associator cA (TauCeti.Stack.twoFiberProduct.fst A.base.map A.base.map)
      A.base.map).hom ≫
      (Bicategory.whiskerLeftIso cA
        (TauCeti.Stack.twoFiberProduct.iso A.base.map A.base.map)).hom ≫
        (Bicategory.associator cA (TauCeti.Stack.twoFiberProduct.snd A.base.map A.base.map)
          A.base.map).inv =
      (Bicategory.whiskerRightIso hcA1 A.base.map).hom ≫
        (Bicategory.associator (TauCeti.Stack.twoFiberProduct.fst A.source.map A.source.map)
          (SchemeMap A.chartMap) A.base.map).hom ≫
          (Bicategory.whiskerLeftIso
            (TauCeti.Stack.twoFiberProduct.fst A.source.map A.source.map) A.chartComm).hom ≫
            (Bicategory.associator
              (TauCeti.Stack.twoFiberProduct.fst A.source.map A.source.map) A.source.map f).inv ≫
              (Bicategory.whiskerRightIso
                (TauCeti.Stack.twoFiberProduct.iso A.source.map A.source.map) f).hom ≫
                (Bicategory.associator
                  (TauCeti.Stack.twoFiberProduct.snd A.source.map A.source.map) A.source.map
                  f).hom ≫
                  (Bicategory.whiskerLeftIso
                    (TauCeti.Stack.twoFiberProduct.snd A.source.map A.source.map)
                    A.chartComm).inv ≫
                    (Bicategory.associator
                      (TauCeti.Stack.twoFiberProduct.snd A.source.map A.source.map)
                      (SchemeMap A.chartMap) A.base.map).inv ≫
                      (Bicategory.whiskerRightIso hcA2 A.base.map).inv)
  (hchart : SchemeMap B.chartMap ≫ ℓS ≅ ℓX ≫ cA)
  (hAugX :
    (Bicategory.associator ℓX (TauCeti.Stack.twoFiberProduct.fst A.source.map A.source.map)
      A.source.map).hom ≫
      (Bicategory.whiskerLeftIso ℓX
        (TauCeti.Stack.twoFiberProduct.iso A.source.map A.source.map)).hom ≫
        (Bicategory.associator ℓX (TauCeti.Stack.twoFiberProduct.snd A.source.map A.source.map)
          A.source.map).inv =
      (eqToIso (congrArg (· ≫ A.source.map) hℓX1)).hom ≫ R1.sourceComm.hom ≫
        R2.sourceComm.inv ≫ (eqToIso (congrArg (· ≫ A.source.map) hℓX2)).inv)
  (hAugS :
    (Bicategory.associator ℓS (TauCeti.Stack.twoFiberProduct.fst A.base.map A.base.map)
      A.base.map).hom ≫
      (Bicategory.whiskerLeftIso ℓS
        (TauCeti.Stack.twoFiberProduct.iso A.base.map A.base.map)).hom ≫
        (Bicategory.associator ℓS (TauCeti.Stack.twoFiberProduct.snd A.base.map A.base.map)
          A.base.map).inv =
      (eqToIso (congrArg (· ≫ A.base.map) hℓS1)).hom ≫ R1.baseComm.hom ≫
        R2.baseComm.inv ≫ (eqToIso (congrArg (· ≫ A.base.map) hℓS2)).inv)
variable [hCatX : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing X))]
  [hCatX' : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing X'))]

set_option hygiene false in
set_option quotPrecheck false in
local notation "R0" => structureSheafCommRing X.toSchPseudofunctor

set_option hygiene false in
set_option quotPrecheck false in
local notation "R0'" => structureSheafCommRing X'.toSchPseudofunctor

set_option hygiene false in
set_option quotPrecheck false in
local notation "eta" => inducedEtaleRingedToposMorphism g hX hX'

set_option hygiene false in
set_option quotPrecheck false in
local notation "idR" => RingedToposMorphism.id R0

include hX hX' hS hS' R1 R2 ℓX ℓS hℓX1 hℓX2 hℓS1 hℓS2 cA hcA1 hcA2 hcAcompat hchart hAugX
  hAugS in
/-- The intermediate ringed sites are the total Čech sites of the two fibre products of
the atlas of `A` with itself: `Bm` is the structure sheaf on the total étale site of the
strictified relative Čech diagram of the pair (`A.source.map`, `A.source.map`) over `X`
(levels the iterated fibre products of the source atlas scheme over `X`, starting with
the source 2-fibre product), and `Tm` is the analogous structure sheaf for the pair
(`A.base.map`, `A.base.map`) over `S`. Here `R0` is the structure sheaf of commutative
rings on the small étale site of `X`, `R0'` that on `X'`, `eta` is
`inducedEtaleRingedToposMorphism g hX hX'`, the ringed-topos morphism from the small
étale ringed topos of `X'` to that of `X` induced by `g`, and `idR` is the identity
ringed-topos morphism of `R0`. For the specific sites `Bm`, `Tm`: the category of
sheaves of modules over `Bm` (in universe `u + 1`) has a derived category; the module
pullback functors along `eta`, along `idR` composed with `eta`, and along `idR` are
additive (`.Additive`); and each such pullback, passed to homotopy categories of
unbounded complexes (`ComplexShape.up ℤ`) and composed with the derived-category
localization `DerivedCategory.Qh`, has a left derived functor at the quasi-isomorphisms
(`Functor.HasLeftDerivedFunctor` at `HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)`).
There is also an augmentation, i.e. a ringed-topos morphism `R0 ⟶ Bm`. The downstream
nodes `relative_dm_cotangent_homotopy_intermediate_morphisms` (the augmentation, chart
and factorization morphisms for these specific sites) and
`relative_dm_cotangent_homotopy_intermediate_isos` (the comparison isomorphisms for
those morphisms) refer to the `Bm`, `Tm` fixed here; this node does not use them. -/
@[blueprint "relative_dm_cotangent_homotopy_intermediate_data"]
theorem intermediateData_exists :
    let hfSrc : IsRepresentableWith (fun _ _ _ => True) A.source.map :=
      ⟨A.source.isSmooth.1, A.source.isSmooth.2.1,
        fun T t => (A.source.isSmooth.2.2 T t).imp fun _ _ => trivial⟩
    let hfBase : IsRepresentableWith (fun _ _ _ => True) A.base.map :=
      ⟨A.base.isSmooth.1, A.base.isSmooth.2.1,
        fun T t => (A.base.isSmooth.2.2 T t).imp fun _ _ => trivial⟩
    let diagBm := strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u})
        A.source.map A.source.map)
      (fun n => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack A.source.map hfSrc
        A.source n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack A.source.map hfSrc
        A.source n).1.2)
    let diagTm := strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u})
        A.base.map A.base.map)
      (fun n => (relativeCechAlgebraicSpaceModels hS A.base.map hfBase A.base n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hS A.base.map hfBase A.base n).1.2)
    let Bm := SimplicialSpaceEtaleSite.structureSheaf diagBm
    let Tm := SimplicialSpaceEtaleSite.structureSheaf diagTm
    ∃ (_ : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf Bm)))
      (_ : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf Tm)))
      (_ : (modulePullback R0 R0' eta).Additive)
      (_ : Functor.HasLeftDerivedFunctor
        ((modulePullback R0 R0' eta).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
          DerivedCategory.Qh)
        (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)))
      (_ : (modulePullback R0 R0' ((idR).comp eta)).Additive)
      (_ : Functor.HasLeftDerivedFunctor
        ((modulePullback R0 R0' ((idR).comp eta)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
          DerivedCategory.Qh)
        (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)))
      (_ : (modulePullback R0 R0 idR).Additive)
      (_ : Functor.HasLeftDerivedFunctor
        ((modulePullback R0 R0 idR).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
          DerivedCategory.Qh)
        (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))),
    Nonempty (RingedToposMorphism R0 Bm) := by
  intro hfSrc hfBase diagBm diagTm Bm Tm
  have hDBm : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf Bm)) := by
    letI := derivedSheafLocallySmall (ringCatSheaf Bm)
    exact MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso (SheafOfModules.{u + 1} (ringCatSheaf Bm)) (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))
  have hDTm : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf Tm)) := by
    letI := derivedSheafLocallySmall (ringCatSheaf Tm)
    exact MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso (SheafOfModules.{u + 1} (ringCatSheaf Tm)) (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))
  obtain ⟨hAddη, _, hLη⟩ :=
    modulePullback_preserves_kflat_and_quasi_iso R0 R0' eta
  obtain ⟨hAddιη, _, hLιη⟩ :=
    modulePullback_preserves_kflat_and_quasi_iso R0 R0' ((idR).comp eta)
  obtain ⟨hAddι, _, hLι⟩ :=
    modulePullback_preserves_kflat_and_quasi_iso R0 R0 idR
  -- Domain X, then the source atlas scheme, then the total Čech site.
  refine ⟨hDBm, hDTm, hAddη, ?_, hAddιη, ?_, hAddι, ?_, ?_⟩
  · exact hLη
  · exact hLιη
  · exact hLι
  · exact ⟨(inducedEtaleRingedToposMorphism A.source.map hX
        (schemeStack_isDeligneMumford A.source.U)).comp
      (relativeCotangentAugmentation hX.isAlgebraicStack A.source.map hfSrc A.source
        (schemeStack_isDeligneMumford A.source.U))⟩

end RelativeDmCotangentPresentationMap

end HodgeAtoms.Stack
