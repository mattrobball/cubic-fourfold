module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.has_separated_unramified_diagonal
public import HodgeAtoms.Nodes.«def».stack_layer.relative_stack_diagonal
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import TauCeti.AlgebraicGeometry.Morphisms.Unramified.Basic
public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Torsor.Defs
public import Mathlib.CategoryTheory.Limits.Shapes.Diagonal
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.cotangentConormalCycleValue
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dmEtaleStructureSection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.cotangentConormalCycleValue.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.structureMap_comp_dmEtaleStructureSection_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.has_right_derived
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_conormal_homology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_etale_diagonal_structure_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.degree_zero_augmentation.cotangentDegreeZeroHomologyIso_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf_public.sheafDifferentialPair_universal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dmEtaleDiagonal_derivations
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import StacksFrontier.CategoryTheory.Sites.Modules.ConormalSequence.Sheaf
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.QuasiIsoOfLocalSections
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ULiftUnit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.sheafDifferentialPair_iso_conormalSheaf

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open Opposite
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

attribute [local instance] _root_.Child1
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u


set_option quotPrecheck false in
local notation "Fibre" X:max T:max => (StackInGroupoids.toSchPseudofunctor X).obj (.mk (op T))





namespace RelativeDmCotangentPresentationMap

variable {X S X' S' : StackInGroupoids.{u}}
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor} {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {A : RelativeDmCotangentPresentation f} {A' : RelativeDmCotangentPresentation f'}
    {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor} {h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {e : g ≫ f ≅ f' ≫ h}
    (P : RelativeDmCotangentPresentationMap A A' g h e)

local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)



end RelativeDmCotangentPresentationMap

set_option quotPrecheck false in
local notation "EtaleRing" T:max =>
  ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor)









section

universe w

variable {C : Type w} [SmallCategory C] {τ : GrothendieckTopology C}
  [τ.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify τ AddCommGrpCat.{w}] [τ.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {A B : Sheaf τ CommRingCat.{w}} (φ : A ⟶ B)


variable [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]









end





section RingedIsoHelpers

universe w

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}



end RingedIsoHelpers








set_option hygiene false in
set_option quotPrecheck false in
local notation "StackDiagonal" p:max => relativeStackDiagonal.{u, u + 1} (C := Scheme.{u}) p

section

universe w

variable {C : Type w} [SmallCategory C] {τ : GrothendieckTopology C}
  [τ.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify τ AddCommGrpCat.{w}] [τ.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {A B P : Sheaf τ CommRingCat.{w}}
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]



end

section

variable {M : Type*} [Category M] [Abelian M] [HasDerivedCategory M]



end




section DerivedDifference

variable {M : Type*} [Category M] [Abelian M] [HasDerivedCategory M]



end DerivedDifference

section TopDegreePullback

universe w

open CategoryTheory.Sheaf

variable {C D : Type w} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {J' : GrothendieckTopology D}
  {A : Sheaf J CommRingCat.{w}} {B : Sheaf J' CommRingCat.{w}}
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf A))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]




end TopDegreePullback





section DmDiagonal

set_option quotPrecheck false in
local notation "DmRing" W:max => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor W)


set_option maxHeartbeats 1800000 in
/-- The comparison of cotangent homology for an absolute Deligne–Mumford
source and base. The two sections are induced by the projections of the
self-fibre product, and the polynomial cycle formula fixes their order. -/
theorem dmEtaleDiagonalHomology_existsUnique
    {W V : StackInGroupoids.{u}}
    (hW : IsDeligneMumford W) (hV : IsDeligneMumford V)
    (q : StackInGroupoids.Hom W V) (_hq : HasSeparatedUnramifiedDiagonal q)
    (hD : IsDeligneMumford (twoFibreProductStack q q))
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (DmRing W)))] :
    let D := twoFibreProductStack q q
    let δ : StackInGroupoids.Hom W D := StackDiagonal q
    let idW : W.toSchPseudofunctor ⟶ W.toSchPseudofunctor := 𝟙 _
    let H := (twoFibreProduct_universal.{u, u + 1, u, u + 1} (C := Scheme.{u})
      (F := W.toSchPseudofunctor) (G := V.toSchPseudofunctor) (H := W.toSchPseudofunctor)
      q q W.toSchPseudofunctor).1 idW idW (Iso.refl (idW ≫ q))
    let l := dmEtaleStructureSection hW hD δ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q q)
      H.choose_spec.choose
    let r := dmEtaleStructureSection hW hD δ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q q)
      H.choose_spec.choose_spec.choose
    let φ := (inducedEtaleRingedToposMorphism q hV hW).structureMap
    let μ := (inducedEtaleRingedToposMorphism δ hD hW).structureMap
    ∃! e : (cotangentCochainComplexOfSheafMap φ).homology 0 ≅
        (cotangentCochainComplexOfSheafMap μ).homology (-1),
      IsCotangentDiagonalHomologyComparison φ l r μ e := by
  intro D δ idW H l r φ μ
  have hsurj : Sheaf.IsLocallySurjective μ :=
    dmEtaleDiagonalStructureMap_isLocallySurjective hW q _hq hD
  have hlμ : l ≫ μ = 𝟙 _ := dmEtaleStructureSection_comp_structureMap hW hD δ _ _
  have hrμ : r ≫ μ = 𝟙 _ := dmEtaleStructureSection_comp_structureMap hW hD δ _ _
  have hker : ∀ (V : _) (b : _), μ.hom.app (Opposite.op V)
      (r.hom.app (Opposite.op V) b - l.hom.app (Opposite.op V) b) = 0 := by
    intro V b
    have hl : μ.hom.app (Opposite.op V) (l.hom.app (Opposite.op V) b) = b := by
      have h := congrArg (fun f : DmRing W ⟶ DmRing W =>
        f.hom.app (Opposite.op V) b) hlμ
      simpa using h
    have hr : μ.hom.app (Opposite.op V) (r.hom.app (Opposite.op V) b) = b := by
      have h := congrArg (fun f : DmRing W ⟶ DmRing W =>
        f.hom.app (Opposite.op V) b) hrμ
      simpa using h
    rw [map_sub, hl, hr, sub_self]
  obtain ⟨e0, e0form⟩ := cotangentDegreeZeroHomologyIso_exists φ
  obtain ⟨e1, he1⟩ := cotangentConormalHomology_exists μ hsurj
  let e1' : (cotangentCochainComplexOfSheafMap μ).homology (-1) ≅
      Stacks.Sites.Conormal.conormalSheaf.{u + 1, u + 1, u + 1, u + 1} _ _ _ μ := e1
  have he1' : ∀ (V : AlgebraicSpaceEtaleObject W.toSchPseudofunctor)
      (a : ((Sheaf.ringedInverseImage
        (inducedEtaleRingedToposMorphism δ hD hW).geometric).obj
          (structureSheafCommRing D.toSchPseudofunctor)).obj.obj (Opposite.op V))
      (ha : μ.hom.app (Opposite.op V) a = 0),
      ∃ z : ((cotangentCochainComplexOfSheafMap μ).cycles (-1)).val.obj (Opposite.op V),
        ((cotangentCochainComplexOfSheafMap μ).iCycles (-1)).val.app (Opposite.op V) z =
          cotangentConormalCycleValue μ V a ∧
        (((cotangentCochainComplexOfSheafMap μ).homologyπ (-1) ≫
          e1'.hom).val.app (Opposite.op V)) z =
          Stacks.Sites.Conormal.conormalClass.{u + 1, u + 1, u + 1, u + 1} _ _ _ _
            (𝟙 _) μ (Opposite.op V) ⟨a, RingHom.mem_ker.mpr ha⟩ := he1
  have hθ : ∃ θ : (sheafDifferentialPair φ).1 ≅
        Stacks.Sites.Conormal.conormalSheaf.{u + 1, u + 1, u + 1, u + 1} _ _ _ μ,
      ∀ (V : _) (b : _),
        θ.hom.val.app (Opposite.op V) ((sheafDifferentialPair φ).2.d b) =
          Stacks.Sites.Conormal.conormalClass.{u + 1, u + 1, u + 1, u + 1} _ _ _ _
            (𝟙 _) μ (Opposite.op V)
            ⟨r.hom.app (Opposite.op V) b - l.hom.app (Opposite.op V) b,
              RingHom.mem_ker.mpr (hker V b)⟩ := by
    have hφcomp : φ ≫ l = φ ≫ r :=
      structureMap_comp_dmEtaleStructureSection_eq hW hV hD q δ _ _
        H.choose_spec.choose H.choose_spec.choose_spec.choose (twoFibreProductComm q q)
        (Iso.ext ((Category.comp_id _).symm.trans H.choose_spec.choose_spec.choose_spec))
    haveI : Presheaf.IsLocallySurjective (etaleTopology W.toSchPseudofunctor) μ.hom := hsurj
    have hker' : ∀ (X : (AlgebraicSpaceEtaleObject W.toSchPseudofunctor)ᵒᵖ)
        (b : (DmRing W).obj.obj X),
        μ.hom.app X (r.hom.app X b - l.hom.app X b) = 0 := fun X b => hker X.unop b
    have cls_add : ∀ (X : (AlgebraicSpaceEtaleObject W.toSchPseudofunctor)ᵒᵖ)
        (x y : Stacks.Sites.Conormal.kernelIdeal μ.hom X),
        Stacks.Sites.Conormal.conormalClass.{u + 1, u + 1, u + 1, u + 1}
            (etaleTopology W.toSchPseudofunctor) _ _ _ (𝟙 _) μ X (x + y) =
          Stacks.Sites.Conormal.conormalClass.{u + 1, u + 1, u + 1, u + 1}
              (etaleTopology W.toSchPseudofunctor) _ _ _ (𝟙 _) μ X x +
            Stacks.Sites.Conormal.conormalClass.{u + 1, u + 1, u + 1, u + 1}
              (etaleTopology W.toSchPseudofunctor) _ _ _ (𝟙 _) μ X y :=
      fun X x y => (congrArg _ (map_add _ x y)).trans
        (Stacks.Sites.Conormal.toAssociatedModule_add _ _ _ _ _ _ _ _)
    have cls_smul : ∀ (X : (AlgebraicSpaceEtaleObject W.toSchPseudofunctor)ᵒᵖ)
        (a : ((Sheaf.ringedInverseImage
          (inducedEtaleRingedToposMorphism δ hD hW).geometric).obj
            (DmRing D)).obj.obj X)
        (y : Stacks.Sites.Conormal.kernelIdeal μ.hom X),
        Stacks.Sites.Conormal.conormalClass.{u + 1, u + 1, u + 1, u + 1}
            (etaleTopology W.toSchPseudofunctor) _ _ _ (𝟙 _) μ X
            ⟨a * y.1, Ideal.mul_mem_left _ a y.2⟩ =
          (μ.hom.app X a) • Stacks.Sites.Conormal.conormalClass.{u + 1, u + 1, u + 1, u + 1}
            (etaleTopology W.toSchPseudofunctor) _ _ _ (𝟙 _) μ X y := by
      intro X a y
      have hquot : (Stacks.Sites.Conormal.quotientToRingSheaf
            (etaleTopology W.toSchPseudofunctor) _ _ μ).app X
          (Ideal.Quotient.mk _ a) = μ.hom.app X a := by
        rfl
      have hsmul : (Stacks.Sites.Conormal.kernelIdeal μ.hom X).toCotangent
          ⟨a * y.1, Ideal.mul_mem_left _ a y.2⟩ =
          (Ideal.Quotient.mk (I := Stacks.Sites.Conormal.kernelIdeal μ.hom X) a) • (Stacks.Sites.Conormal.kernelIdeal μ.hom X).toCotangent y := by
        have h1 : (Ideal.Quotient.mk (I := Stacks.Sites.Conormal.kernelIdeal μ.hom X) a) •
            (Stacks.Sites.Conormal.kernelIdeal μ.hom X).toCotangent y =
            a • (Stacks.Sites.Conormal.kernelIdeal μ.hom X).toCotangent y :=
          Module.IsTorsionBySet.mk_smul (Ideal.isTorsionBySet_cotangent _) a _
        rw [h1, ← map_smul]
        congr 1
      exact (congrArg _ hsmul).trans
        ((Stacks.Sites.Conormal.toAssociatedModule_smul _ _ _ _ _ _ _ _).trans
          (congrArg (· • _) hquot))
    let D : PresheafOfModulesOfCommRing.Derivation'
        (M := (Stacks.Sites.Conormal.conormalSheaf.{u + 1, u + 1, u + 1, u + 1}
          (etaleTopology W.toSchPseudofunctor) _ _ μ).val) φ.hom :=
      { d := fun {X} => AddMonoidHom.mk'
          (fun b => Stacks.Sites.Conormal.conormalClass.{u + 1, u + 1, u + 1, u + 1}
            (etaleTopology W.toSchPseudofunctor) _ _ _ (𝟙 _) μ X
            ⟨r.hom.app X b - l.hom.app X b, RingHom.mem_ker.mpr (hker' X b)⟩)
          (by
            intro b b'
            have hsub : (⟨r.hom.app _ (b + b') - l.hom.app _ (b + b'),
                RingHom.mem_ker.mpr (hker' _ (b + b'))⟩ :
                Stacks.Sites.Conormal.kernelIdeal μ.hom _) =
              ⟨r.hom.app _ b - l.hom.app _ b, RingHom.mem_ker.mpr (hker' _ b)⟩ +
                ⟨r.hom.app _ b' - l.hom.app _ b', RingHom.mem_ker.mpr (hker' _ b')⟩ := by
              apply Subtype.ext
              simp only [map_add, Submodule.coe_add]
              abel
            rw [hsub]
            exact (congrArg _ (map_add _ _ _)).trans
              (Stacks.Sites.Conormal.toAssociatedModule_add _ _ _ _ _ _ _ _))
        d_mul := by
            intro X a b
            have hrX : μ.hom.app X (r.hom.app X a) = a := by
              have h := congrArg (fun f : DmRing W ⟶ DmRing W => f.hom.app X a) hrμ
              simpa using h
            have hlX : μ.hom.app X (l.hom.app X b) = b := by
              have h := congrArg (fun f : DmRing W ⟶ DmRing W => f.hom.app X b) hlμ
              simpa using h
            have hsub : (⟨r.hom.app X (a * b) - l.hom.app X (a * b),
                RingHom.mem_ker.mpr (hker' X (a * b))⟩ :
                Stacks.Sites.Conormal.kernelIdeal μ.hom X) =
              ⟨r.hom.app X a * (r.hom.app X b - l.hom.app X b), by
                apply Ideal.mul_mem_left
                exact (RingHom.mem_ker.mpr (hker' X b) : _ ∈ _)⟩ +
                ⟨l.hom.app X b * (r.hom.app X a - l.hom.app X a), by
                apply Ideal.mul_mem_left
                exact (RingHom.mem_ker.mpr (hker' X a) : _ ∈ _)⟩ := by
              apply Subtype.ext
              simp only [map_mul, Submodule.coe_add]
              show r.hom.app X a * r.hom.app X b - l.hom.app X a * l.hom.app X b =
                r.hom.app X a * (r.hom.app X b - l.hom.app X b) +
                  l.hom.app X b * (r.hom.app X a - l.hom.app X a)
              ring
            show Stacks.Sites.Conormal.conormalClass.{u + 1, u + 1, u + 1, u + 1}
                (etaleTopology W.toSchPseudofunctor) _ _ _ (𝟙 _) μ X
                ⟨r.hom.app X (a * b) - l.hom.app X (a * b),
                  RingHom.mem_ker.mpr (hker' X (a * b))⟩ =
              a • Stacks.Sites.Conormal.conormalClass.{u + 1, u + 1, u + 1, u + 1}
                  (etaleTopology W.toSchPseudofunctor) _ _ _ (𝟙 _) μ X
                  ⟨r.hom.app X b - l.hom.app X b, RingHom.mem_ker.mpr (hker' X b)⟩ +
                b • Stacks.Sites.Conormal.conormalClass.{u + 1, u + 1, u + 1, u + 1}
                  (etaleTopology W.toSchPseudofunctor) _ _ _ (𝟙 _) μ X
                  ⟨r.hom.app X a - l.hom.app X a, RingHom.mem_ker.mpr (hker' X a)⟩
            rw [hsub, cls_add, cls_smul X (r.hom.app X a) ⟨r.hom.app X b - l.hom.app X b, RingHom.mem_ker.mpr (hker' X b)⟩, cls_smul X (l.hom.app X b) ⟨r.hom.app X a - l.hom.app X a, RingHom.mem_ker.mpr (hker' X a)⟩,
              hrX, hlX]
        d_map := by
            intro X Y f b
            have hrN : r.hom.app Y ((DmRing W).obj.map f b) =
                ((Sheaf.ringedInverseImage
                  (inducedEtaleRingedToposMorphism δ hD hW).geometric).obj
                    (DmRing D)).obj.map f (r.hom.app X b) := by
              exact r.hom.naturality_apply f b
            have hlN : l.hom.app Y ((DmRing W).obj.map f b) =
                ((Sheaf.ringedInverseImage
                  (inducedEtaleRingedToposMorphism δ hD hW).geometric).obj
                    (DmRing D)).obj.map f (l.hom.app X b) := by
              exact l.hom.naturality_apply f b
            have hmap : (Stacks.Sites.Conormal.conormalPresheaf μ.hom).map f
                ((Stacks.Sites.Conormal.kernelIdeal μ.hom X).toCotangent
                  ⟨r.hom.app X b - l.hom.app X b, RingHom.mem_ker.mpr (hker' X b)⟩) =
                (Stacks.Sites.Conormal.kernelIdeal μ.hom Y).toCotangent
                  ⟨((Sheaf.ringedInverseImage
                    (inducedEtaleRingedToposMorphism δ hD hW).geometric).obj
                      (DmRing D)).obj.map f (r.hom.app X b - l.hom.app X b), by
                    rw [RingHom.mem_ker, μ.hom.naturality_apply, hker' X b, map_zero]⟩ := rfl
            have step1 : Stacks.Sites.Conormal.conormalClass.{u + 1, u + 1, u + 1, u + 1}
                  (etaleTopology W.toSchPseudofunctor) _ _ _ (𝟙 _) μ Y
                  ⟨r.hom.app Y ((DmRing W).obj.map f b) -
                    l.hom.app Y ((DmRing W).obj.map f b),
                    RingHom.mem_ker.mpr (hker' Y _)⟩ =
                Stacks.Sites.Conormal.conormalClass.{u + 1, u + 1, u + 1, u + 1}
                  (etaleTopology W.toSchPseudofunctor) _ _ _ (𝟙 _) μ Y
                  ⟨((Sheaf.ringedInverseImage
                    (inducedEtaleRingedToposMorphism δ hD hW).geometric).obj
                      (DmRing D)).obj.map f (r.hom.app X b - l.hom.app X b), by
                    rw [RingHom.mem_ker, μ.hom.naturality_apply, hker' X b, map_zero]⟩ := by
              congr 1
              apply Subtype.ext
              simp only [map_sub]
              rw [hrN, hlN]
            have step2 : Stacks.Sites.Conormal.conormalClass.{u + 1, u + 1, u + 1, u + 1}
                  (etaleTopology W.toSchPseudofunctor) _ _ _ (𝟙 _) μ Y
                  ⟨((Sheaf.ringedInverseImage
                    (inducedEtaleRingedToposMorphism δ hD hW).geometric).obj
                      (DmRing D)).obj.map f (r.hom.app X b - l.hom.app X b), by
                    rw [RingHom.mem_ker, μ.hom.naturality_apply, hker' X b, map_zero]⟩ =
                ((Stacks.Sites.Conormal.conormalSheaf.{u + 1, u + 1, u + 1, u + 1}
                  (etaleTopology W.toSchPseudofunctor) _ _ μ).val).map f
                  (Stacks.Sites.Conormal.conormalClass.{u + 1, u + 1, u + 1, u + 1}
                    (etaleTopology W.toSchPseudofunctor) _ _ _ (𝟙 _) μ X
                    ⟨r.hom.app X b - l.hom.app X b,
                      RingHom.mem_ker.mpr (hker' X b)⟩) :=
              ((congrArg (Stacks.Sites.Conormal.toAssociatedModule
                (etaleTopology W.toSchPseudofunctor) _ _ μ
                  (Stacks.Sites.Conormal.conormalPresheaf μ.hom) Y) hmap).symm).trans
                (Stacks.Sites.Conormal.toAssociatedModule_map _ _ _ _ _ _ _)
            exact step1.trans step2
        d_app := by
            intro X a
            have hφa : r.hom.app X (φ.hom.app X a) = l.hom.app X (φ.hom.app X a) := by
              have h := congrArg (fun f => f.hom.app X a) hφcomp
              simpa using h.symm
            have hsub : (⟨r.hom.app X (φ.hom.app X a) - l.hom.app X (φ.hom.app X a),
                RingHom.mem_ker.mpr (hker' X (φ.hom.app X a))⟩ :
                Stacks.Sites.Conormal.kernelIdeal μ.hom X) = 0 := by
              apply Subtype.ext
              simp [hφa]
            show Stacks.Sites.Conormal.conormalClass.{u + 1, u + 1, u + 1, u + 1}
                (etaleTopology W.toSchPseudofunctor) _ _ _ (𝟙 _) μ X _ = 0
            exact (congrArg _ hsub).trans ((congrArg _ (map_zero _)).trans (map_zero _)) }
    obtain ⟨hext, hdet⟩ := dmEtaleDiagonal_derivations hW hV hD q _ _
      (stackTwoFibreProductCartesianCell_isTwoCartesian q q) δ H.choose_spec.choose
      H.choose_spec.choose_spec.choose
    obtain ⟨θ, hθform⟩ := sheafDifferentialPair_iso_conormalSheaf φ μ l r hlμ hrμ hφcomp
      hext (hdet _)
    refine ⟨θ, fun V b => ?_⟩
    obtain ⟨hb, hbform⟩ := hθform (Opposite.op V) b
    exact hbform
  obtain ⟨θ, hθform⟩ := hθ
  refine ⟨e0 ≪≫ θ ≪≫ e1'.symm, ?_, ?_⟩
  · show IsCotangentDiagonalHomologyComparison φ l r μ (e0 ≪≫ θ ≪≫ e1'.symm)
    rw [isCotangentDiagonalHomologyComparison_iff.{u + 1}]
    intro V b
    obtain ⟨z, hz1, hz2⟩ := e0form V b
    obtain ⟨t, ht1, ht2⟩ := he1' V (r.hom.app (Opposite.op V) b - l.hom.app (Opposite.op V) b)
      (hker V b)
    refine ⟨z, t, hz1, ht1, ?_⟩
    simp only [SheafOfModules.comp_val, PresheafOfModules.comp_app,
      ModuleCat.comp_apply] at hz2 ht2
    have hid1 : ∀ x, (e1'.inv).val.app (Opposite.op V) ((e1'.hom).val.app (Opposite.op V) x) =
        x := by
      intro x
      have h := congrArg (fun f => f.val.app (Opposite.op V) x) e1'.hom_inv_id
      exact h
    have ht3 : (e1'.inv).val.app (Opposite.op V)
        (Stacks.Sites.Conormal.conormalClass.{u + 1, u + 1, u + 1, u + 1} _ _ _ _
          (𝟙 _) μ (Opposite.op V)
          ⟨r.hom.app (Opposite.op V) b - l.hom.app (Opposite.op V) b,
            RingHom.mem_ker.mpr (hker V b)⟩) =
        ((cotangentCochainComplexOfSheafMap μ).homologyπ (-1)).val.app (Opposite.op V) t := by
      rw [← hid1 (((cotangentCochainComplexOfSheafMap μ).homologyπ (-1)).val.app
        (Opposite.op V) t)]
      exact congrArg ((e1'.inv).val.app (Opposite.op V)) ht2.symm
    calc (((e0 ≪≫ θ ≪≫ e1'.symm).hom).val.app (Opposite.op V))
          (((cotangentCochainComplexOfSheafMap φ).homologyπ 0).val.app (Opposite.op V) z)
        = (e1'.inv).val.app (Opposite.op V)
          ((θ.hom).val.app (Opposite.op V)
            ((e0.hom).val.app (Opposite.op V)
              (((cotangentCochainComplexOfSheafMap φ).homologyπ 0).val.app
                (Opposite.op V) z))) := rfl
      _ = (e1'.inv).val.app (Opposite.op V)
          (Stacks.Sites.Conormal.conormalClass.{u + 1, u + 1, u + 1, u + 1} _ _ _ _
            (𝟙 _) μ (Opposite.op V)
            ⟨r.hom.app (Opposite.op V) b - l.hom.app (Opposite.op V) b,
              RingHom.mem_ker.mpr (hker V b)⟩) := by
          rw [hz2, hθform V b]
      _ = ((cotangentCochainComplexOfSheafMap μ).homologyπ (-1)).val.app
          (Opposite.op V) t := ht3
  · intro e' he'
    set θ' := e0.symm ≪≫ e' ≪≫ e1' with hθ'def
    have hθ'form : ∀ (V : AlgebraicSpaceEtaleObject W.toSchPseudofunctor)
        (b : (DmRing W).obj.obj (Opposite.op V)),
        θ'.hom.val.app (Opposite.op V) ((sheafDifferentialPair φ).2.d b) =
          Stacks.Sites.Conormal.conormalClass.{u + 1, u + 1, u + 1, u + 1} _ _ _ _
            (𝟙 _) μ (Opposite.op V)
            ⟨r.hom.app (Opposite.op V) b - l.hom.app (Opposite.op V) b,
              RingHom.mem_ker.mpr (hker V b)⟩ := by
      intro V b
      rw [isCotangentDiagonalHomologyComparison_iff.{u + 1}] at he'
      obtain ⟨z, t, hz1, ht1, hcomp⟩ := he' V b
      obtain ⟨z0, hz01, hz02⟩ := e0form V b
      have hzz : z = z0 := by
        apply _root_.Stacks.SheafOfModules.injective_app_of_mono
          ((cotangentCochainComplexOfSheafMap φ).iCycles 0) (Opposite.op V)
        exact hz1.trans hz01.symm
      subst hzz
      obtain ⟨t0, ht01, ht02⟩ := he1' V
        (r.hom.app (Opposite.op V) b - l.hom.app (Opposite.op V) b) (hker V b)
      have htt : t = t0 := by
        apply _root_.Stacks.SheafOfModules.injective_app_of_mono
          ((cotangentCochainComplexOfSheafMap μ).iCycles (-1)) (Opposite.op V)
        exact ht1.trans ht01.symm
      subst htt
      simp only [SheafOfModules.comp_val, PresheafOfModules.comp_app,
        ModuleCat.comp_apply] at hz02 ht02
      have hid0 : ∀ x, (e0.inv).val.app (Opposite.op V) ((e0.hom).val.app (Opposite.op V) x) =
          x := by
        intro x
        have h := congrArg (fun f => f.val.app (Opposite.op V) x) e0.hom_inv_id
        simpa only [SheafOfModules.comp_val, PresheafOfModules.comp_app,
          ModuleCat.comp_apply, SheafOfModules.id_val, PresheafOfModules.id_app,
          ModuleCat.id_apply] using h
      have hinv : (e0.inv).val.app (Opposite.op V) ((sheafDifferentialPair φ).2.d b) =
          ((cotangentCochainComplexOfSheafMap φ).homologyπ 0).val.app (Opposite.op V) z := by
        rw [← hid0 (((cotangentCochainComplexOfSheafMap φ).homologyπ 0).val.app
          (Opposite.op V) z), hz02]
      show (e1'.hom).val.app (Opposite.op V)
          ((e'.hom).val.app (Opposite.op V)
            ((e0.inv).val.app (Opposite.op V) ((sheafDifferentialPair φ).2.d b))) =
        Stacks.Sites.Conormal.conormalClass.{u + 1, u + 1, u + 1, u + 1} _ _ _ _
          (𝟙 _) μ (Opposite.op V)
          ⟨r.hom.app (Opposite.op V) b - l.hom.app (Opposite.op V) b,
            RingHom.mem_ker.mpr (hker V b)⟩
      rw [hinv, hcomp]
      exact ht02
    have hθeq : θ'.hom = θ.hom := by
      apply (sheafDifferentialPair_universal φ _).injective
      ext V b
      exact (hθ'form V.unop b).trans (hθform V.unop b).symm
    apply Iso.ext
    haveI : IsIso e1'.hom := ⟨e1'.inv, e1'.hom_inv_id, e1'.inv_hom_id⟩
    haveI : Mono e1'.hom := IsIso.mono_of_iso e1'.hom
    apply (cancel_mono e1'.hom).mp
    apply (cancel_epi e0.inv).mp
    show e0.inv ≫ (e'.hom ≫ e1'.hom) =
      e0.inv ≫ (((e0.hom ≫ θ.hom) ≫ e1'.inv) ≫ e1'.hom)
    have step1 : ((e0.hom ≫ θ.hom) ≫ e1'.inv) ≫ e1'.hom = e0.hom ≫ θ.hom :=
      (Category.assoc _ _ _).trans
        ((congrArg _ e1'.inv_hom_id).trans (Category.comp_id _))
    rw [step1]
    calc e0.inv ≫ (e'.hom ≫ e1'.hom)
        = (e0.inv ≫ e'.hom) ≫ e1'.hom := (Category.assoc _ _ _).symm
      _ = θ'.hom := rfl
      _ = θ.hom := hθeq
      _ = (e0.inv ≫ e0.hom) ≫ θ.hom :=
          ((congrArg (· ≫ θ.hom) e0.inv_hom_id).trans (Category.id_comp θ.hom)).symm
      _ = e0.inv ≫ (e0.hom ≫ θ.hom) := Category.assoc _ _ _




end DmDiagonal

section BaseChangedLiftingProblem
















end BaseChangedLiftingProblem

end HodgeAtoms.Stack
