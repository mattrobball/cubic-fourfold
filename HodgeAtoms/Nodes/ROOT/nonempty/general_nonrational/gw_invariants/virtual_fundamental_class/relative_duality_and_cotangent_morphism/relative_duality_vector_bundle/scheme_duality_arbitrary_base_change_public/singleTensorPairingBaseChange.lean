module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeDerivedSingleTensorIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.totalLeftDerivedShiftIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.derived_single_cochain_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeDerivedSingleTensorIsoPullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeDerivedSingleTensorIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.totalLeftDerivedShiftIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.derived_single_cochain_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.derived_single_cochain_comparison_shift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.native_etale_structure_sheaf_pullback
import HodgeAtoms.Nodes.«def».SchemeDerivedStructureSheafUnit.api.derivedPullbackStructureSheafIso_hom

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Opposite
open MonoidalCategory MonoidalClosed
open _root_.AlgebraicGeometry.Scheme.Modules (derivedStructureSheaf derivedPullbackStructureSheafIso)

namespace HodgeAtoms

set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] _root_.HodgeAtoms.instHasLeftDerivedFunctorHomologicalComplexIntModulesUpDerivedCategoryCompMapHomologicalComplexPullbackQQuasiIso_hodgeAtoms

local notation "L[" f "]" => Functor.totalLeftDerived
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q) DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))

local notation "α[" f "]" => Functor.totalLeftDerivedCounit
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q) DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))

local notation "single[" X "," n "]" => DerivedCategory.singleFunctor (Scheme.Modules X) n

local notation "D[" g "," n "," M "]" =>
  derivedSingleCochainComparison (Scheme.Modules.pullback g) L[g] α[g] n M

local notation "σ[" g "]" => totalLeftDerivedShiftIso
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback g) (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q) DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)) (1 : ℤ)

private theorem comp_shift_map_comp {E : Type*} [Category* E] [HasShift E ℤ]
    {w x₁ x₂ x₃ z : E} (s : w ⟶ x₁⟦(1 : ℤ)⟧) (d : x₁ ⟶ x₂) (e : x₂ ⟶ x₃) (r : x₃⟦(1 : ℤ)⟧ ⟶ z) :
    (s ≫ (d ≫ e)⟦(1 : ℤ)⟧') ≫ r = s ≫ d⟦(1 : ℤ)⟧' ≫ e⟦(1 : ℤ)⟧' ≫ r := by
  rw [Functor.map_comp, Category.assoc, Category.assoc]

/-- The degree-zero comparison at the structure sheaf, followed by the identification of the
pulled-back structure sheaf, is the comparison of derived structure sheaves. -/
theorem derivedSingleCochainComparison_structureSheaf {C C' : Scheme.{0}} (g : C' ⟶ C) :
    D[g, 0, 𝟙_ C.Modules] ≫ (single[C', 0]).map (Scheme.Modules.pullbackObjUnitIso g).hom =
      (derivedPullbackStructureSheafIso g).hom := by
  rw [Scheme.Modules.derivedPullbackStructureSheafIso_hom, Functor.map_comp,
    derivedSingleCochainComparison_eq_public, Category.assoc]
  rfl

/-- Tensor comparison of flat single complexes under derived pullback, followed by maps out of
the pulled-back factors. -/
theorem schemeDerivedSingleTensorIso_pullback_map {C C' : Scheme.{0}} (g : C' ⟶ C)
    {M N : C.Modules} {M' N' : C'.Modules} (n : ℤ)
    (a : (Scheme.Modules.pullback g).obj M ⟶ M') (b : (Scheme.Modules.pullback g).obj N ⟶ N')
    (hM : _root_.Flat C.sheaf M) (hN : _root_.Flat C.sheaf N)
    (hFM : _root_.Flat C'.sheaf ((Scheme.Modules.pullback g).obj M))
    (hFN : _root_.Flat C'.sheaf ((Scheme.Modules.pullback g).obj N))
    (hM' : _root_.Flat C'.sheaf M') (hN' : _root_.Flat C'.sheaf N') :
    letI : MonoidalCategory (DerivedCategory C.Modules) := schemeDerivedMonoidal C
    letI : MonoidalCategory (DerivedCategory C'.Modules) := schemeDerivedMonoidal C'
    letI : (L[g]).OplaxMonoidal := schemeDerivedPullbackOplax g
    L[g].map (schemeDerivedSingleTensorIso C M N n hM hN).hom ≫ D[g, n, M ⊗ N] ≫
        (single[C', n]).map
          (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) M N ≫ (a ⊗ₘ b)) =
      Functor.OplaxMonoidal.δ L[g] ((single[C, 0]).obj M) ((single[C, n]).obj N) ≫
        ((D[g, 0, M] ≫ (single[C', 0]).map a) ⊗ₘ (D[g, n, N] ≫ (single[C', n]).map b)) ≫
        (schemeDerivedSingleTensorIso C' M' N' n hM' hN').hom := by
  letI : MonoidalCategory (DerivedCategory C.Modules) := schemeDerivedMonoidal C
  letI : MonoidalCategory (DerivedCategory C'.Modules) := schemeDerivedMonoidal C'
  letI : (L[g]).OplaxMonoidal := schemeDerivedPullbackOplax g
  have h1 := schemeDerivedSingleTensorIso_pullback C C' g n hM hN hFM hFN
  have h2 := schemeDerivedSingleTensorIso_naturality C' n a b hFM hFN hM' hN'
  rw [Functor.map_comp, reassoc_of% h1, ← h2, ← tensorHom_comp_tensorHom, Category.assoc]

/-- Base change of the map from the shifted single complex on `D ⊗ ω` to the tensor of the
single complexes on `D` in degree zero and on `ω` in degree minus one. -/
theorem singleTensorShift_baseChange {C C' : Scheme.{0}} (g : C' ⟶ C)
    {M N : C.Modules} {M' N' : C'.Modules}
    (a : (Scheme.Modules.pullback g).obj M ⟶ M') (b : (Scheme.Modules.pullback g).obj N ⟶ N')
    (hM : _root_.Flat C.sheaf M) (hN : _root_.Flat C.sheaf N)
    (hFM : _root_.Flat C'.sheaf ((Scheme.Modules.pullback g).obj M))
    (hFN : _root_.Flat C'.sheaf ((Scheme.Modules.pullback g).obj N))
    (hM' : _root_.Flat C'.sheaf M') (hN' : _root_.Flat C'.sheaf N') :
    letI : MonoidalCategory (DerivedCategory C.Modules) := schemeDerivedMonoidal C
    letI : MonoidalCategory (DerivedCategory C'.Modules) := schemeDerivedMonoidal C'
    letI : (L[g]).OplaxMonoidal := schemeDerivedPullbackOplax g
    L[g].map (((DerivedCategory.singleFunctors C.Modules).shiftIso (1 : ℤ) (-1) 0
          (by decide)).hom.app (M ⊗ N) ≫ (schemeDerivedSingleTensorIso C M N (-1) hM hN).inv) ≫
        Functor.OplaxMonoidal.δ L[g] ((single[C, 0]).obj M) ((single[C, -1]).obj N) ≫
        ((D[g, 0, M] ≫ (single[C', 0]).map a) ⊗ₘ (D[g, -1, N] ≫ (single[C', -1]).map b)) =
      ((σ[g]).hom.app ((single[C, 0]).obj (M ⊗ N)) ≫
          (D[g, 0, M ⊗ N] ≫ (single[C', 0]).map
            (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) M N ≫ (a ⊗ₘ b)))⟦(1 : ℤ)⟧') ≫
        ((DerivedCategory.singleFunctors C'.Modules).shiftIso (1 : ℤ) (-1) 0
          (by decide)).hom.app (M' ⊗ N') ≫
          (schemeDerivedSingleTensorIso C' M' N' (-1) hM' hN').inv := by
  letI : MonoidalCategory (DerivedCategory C.Modules) := schemeDerivedMonoidal C
  letI : MonoidalCategory (DerivedCategory C'.Modules) := schemeDerivedMonoidal C'
  letI : (L[g]).OplaxMonoidal := schemeDerivedPullbackOplax g
  have h1 := schemeDerivedSingleTensorIso_pullback_map g (-1) a b hM hN hFM hFN hM' hN'
  have h2 := derivedSingleCochainComparison_shift (Scheme.Modules.pullback g) L[g] α[g] (1 : ℤ)
    (σ[g]).hom (fun K => totalLeftDerivedShiftIso_hom_app_L _ _ _ (1 : ℤ) K) (-1) 0
    (by decide) (M ⊗ N)
  have h3 := ((DerivedCategory.singleFunctors C'.Modules).shiftIso (1 : ℤ) (-1) 0
    (by decide)).hom.naturality
      (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) M N ≫ (a ⊗ₘ b))
  have h4 : L[g].map (schemeDerivedSingleTensorIso C M N (-1) hM hN).inv ≫
        Functor.OplaxMonoidal.δ L[g] ((single[C, 0]).obj M) ((single[C, -1]).obj N) ≫
        ((D[g, 0, M] ≫ (single[C', 0]).map a) ⊗ₘ (D[g, -1, N] ≫ (single[C', -1]).map b)) =
      D[g, -1, M ⊗ N] ≫ (single[C', -1]).map
          (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) M N ≫ (a ⊗ₘ b)) ≫
        (schemeDerivedSingleTensorIso C' M' N' (-1) hM' hN').inv := by
    rw [← cancel_mono (schemeDerivedSingleTensorIso C' M' N' (-1) hM' hN').hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← h1, ← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
      Category.id_comp]
  have h5 : ((DerivedCategory.singleFunctors C'.Modules).shiftIso (1 : ℤ) (-1) 0
        (by decide)).hom.app ((Scheme.Modules.pullback g).obj (M ⊗ N)) ≫
        (single[C', -1]).map
          (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) M N ≫ (a ⊗ₘ b)) ≫
        (schemeDerivedSingleTensorIso C' M' N' (-1) hM' hN').inv =
      ((single[C', 0]).map
          (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) M N ≫ (a ⊗ₘ b)))⟦(1 : ℤ)⟧' ≫
        ((DerivedCategory.singleFunctors C'.Modules).shiftIso (1 : ℤ) (-1) 0
          (by decide)).hom.app (M' ⊗ N') ≫
          (schemeDerivedSingleTensorIso C' M' N' (-1) hM' hN').inv :=
    ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ (schemeDerivedSingleTensorIso C' M' N' (-1) hM' hN').inv) h3.symm)).trans
        (Category.assoc _ _ _)
  rw [Functor.map_comp, Category.assoc, h4, reassoc_of% h2]
  exact (congrArg (fun k => (σ[g]).hom.app ((single[C, 0]).obj (M ⊗ N)) ≫
    (D[g, 0, M ⊗ N])⟦(1 : ℤ)⟧' ≫ k) h5).trans (comp_shift_map_comp _ _ _ _).symm

/-- Base change of a pairing of flat sheaves with values in the structure sheaf, as a pairing of
single complexes in degree zero with values in the derived tensor unit. -/
theorem singleTensorPairing_baseChange {C C' : Scheme.{0}} (g : C' ⟶ C)
    {V M : C.Modules} {M' : C'.Modules}
    (a : (Scheme.Modules.pullback g).obj M ⟶ M')
    (ev : V ⊗ M ⟶ 𝟙_ C.Modules) (ev' : (Scheme.Modules.pullback g).obj V ⊗ M' ⟶ 𝟙_ C'.Modules)
    (hev : Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) V M ≫ (𝟙 _ ⊗ₘ a) ≫ ev' =
      (Scheme.Modules.pullback g).map ev ≫ (Scheme.Modules.pullbackObjUnitIso g).hom)
    (hV : _root_.Flat C.sheaf V) (hM : _root_.Flat C.sheaf M)
    (hFV : _root_.Flat C'.sheaf ((Scheme.Modules.pullback g).obj V))
    (hFM : _root_.Flat C'.sheaf ((Scheme.Modules.pullback g).obj M))
    (hM' : _root_.Flat C'.sheaf M') :
    letI : MonoidalCategory (DerivedCategory C.Modules) := schemeDerivedMonoidal C
    letI : MonoidalCategory (DerivedCategory C'.Modules) := schemeDerivedMonoidal C'
    letI : (L[g]).OplaxMonoidal := schemeDerivedPullbackOplax g
    Functor.OplaxMonoidal.δ L[g] ((single[C, 0]).obj V) ((single[C, 0]).obj M) ≫
        (D[g, 0, V] ⊗ₘ (D[g, 0, M] ≫ (single[C', 0]).map a)) ≫
        (schemeDerivedSingleTensorIso C' ((Scheme.Modules.pullback g).obj V) M' 0 hFV hM').hom ≫
          (single[C', 0]).map ev' ≫ (schemeDerivedTensorUnitIso C').inv =
      L[g].map ((schemeDerivedSingleTensorIso C V M 0 hV hM).hom ≫ (single[C, 0]).map ev ≫
        (schemeDerivedTensorUnitIso C).inv) ≫ Functor.OplaxMonoidal.η L[g] := by
  letI : MonoidalCategory (DerivedCategory C.Modules) := schemeDerivedMonoidal C
  letI : MonoidalCategory (DerivedCategory C'.Modules) := schemeDerivedMonoidal C'
  letI : (L[g]).OplaxMonoidal := schemeDerivedPullbackOplax g
  have h1 := schemeDerivedSingleTensorIso_pullback_map g 0
    (𝟙 ((Scheme.Modules.pullback g).obj V)) a hV hM hFV hFM hFV hM'
  rw [CategoryTheory.Functor.map_id, Category.comp_id] at h1
  have h2 := derivedSingleCochainComparison_naturality_public (F := Scheme.Modules.pullback g)
    (L := L[g]) (α := α[g]) (n := 0) (g := ev)
  have h3 := schemeDerivedPullbackOplax_η_eq_derivedPullbackStructureSheafIso g
  have h4 := derivedSingleCochainComparison_structureSheaf g
  have h5 : L[g].map (schemeDerivedTensorUnitIso C).inv ≫ Functor.OplaxMonoidal.η L[g] =
      (derivedPullbackStructureSheafIso g).hom ≫ (schemeDerivedTensorUnitIso C').inv := by
    rw [← h3, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have h6 : (single[C', 0]).map (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) V M ≫
        (𝟙 _ ⊗ₘ a)) ≫ (single[C', 0]).map ev' =
      (single[C', 0]).map ((Scheme.Modules.pullback g).map ev) ≫
        (single[C', 0]).map (Scheme.Modules.pullbackObjUnitIso g).hom := by
    rw [← Functor.map_comp, ← Functor.map_comp, Category.assoc, hev]
  rw [← h4, Category.assoc] at h5
  rw [← reassoc_of% h1, reassoc_of% h6, Functor.map_comp, Functor.map_comp, Category.assoc,
    Category.assoc, h5, reassoc_of% h2]

end HodgeAtoms
