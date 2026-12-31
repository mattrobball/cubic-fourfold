module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.child3
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.child2.sheaf_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.child2.quasicoherent_transport
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.smooth_surjective_pullback_reflects_zero
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.representable_flat_induces_ringed_topos_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.scheme_line_projection_formula_public.smallSheafModuleDerivedCategory_dm_derived_base_change_compa
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image_adjunction_public.moduleDirectImageAdjunction
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category_public.dmStackQcohDerivedCategory
import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExtensionByZero

public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.reflect
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.smooth_surjective_pullback_reflects_zero.geometric_stalks_detect_zero_module
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.child2.homology_commute
public noncomputable section

open CategoryTheory CategoryTheory.Limits Pretriangulated AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans ZeroObject
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
universe u
attribute [local instance] smallEtaleHasDerivedCategory
attribute [local instance 2000] SheafOfModules.instAbelian
set_option backward.isDefEq.respectTransparency false

/-- If an arrow is monic on all cohomology groups, endomorphisms fixing its
image under a functor commuting with cohomology via an exact functor are invertible. -/
theorem rigidOfHomologyMono
    {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [HasDerivedCategory C] [HasDerivedCategory D]
    (L : DerivedCategory C ⥤ DerivedCategory D)
    (F : C ⥤ D) [PreservesFiniteLimits F]
    (e : ∀ n : ℤ, L ⋙ DerivedCategory.homologyFunctor D n ≅
      DerivedCategory.homologyFunctor C n ⋙ F)
    {W V : DerivedCategory C} (g : W ⟶ V)
    (hm : ∀ n : ℤ, Mono ((DerivedCategory.homologyFunctor C n).map g))
    (v : L.obj W ⟶ L.obj W) (hv : v ≫ L.map g = L.map g) : IsIso v := by
  apply (DerivedCategory.isIso_iff D v).mpr
  intro n
  let H := DerivedCategory.homologyFunctor D n
  have h : Mono (H.map (L.map g)) := by
    have hn : H.map (L.map g) ≫ (e n).hom.app V =
        (e n).hom.app W ≫ F.map ((DerivedCategory.homologyFunctor C n).map g) :=
      (e n).hom.naturality g
    have := hm n
    exact mono_of_mono_fac hn
  have hh : H.map v = 𝟙 _ := by
    rw [← cancel_mono (H.map (L.map g)), ← H.map_comp, hv, Category.id_comp]
  change IsIso (H.map v)
  rw [hh]
  infer_instance

/-- For a representable flat map, the pullbacks of two jointly injective
cohomology maps detect invertibility of endomorphisms fixing both projections. -/
theorem dmPullbackFibreRigid
    {S T : StackInGroupoids.{u}} (g : StackInGroupoids.Hom T S)
    (hS : IsDeligneMumford S) (hT : IsDeligneMumford T)
    (hflat : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) g)
    {W E B : DerivedCategory (DifferentialStackModules S)}
    (i : W ⟶ E) (a : W ⟶ B)
    (hm : ∀ n : ℤ, Mono ((DerivedCategory.homologyFunctor _ n).map (biprod.lift i a))) :
    let L := dmStackDerivedPullback g hS hT
    ∀ v : L.obj W ⟶ L.obj W, v ≫ L.map i = L.map i → v ≫ L.map a = L.map a → IsIso v := by
  intro L v hi ha
  let R := structureSheafCommRing S.toSchPseudofunctor
  let O := structureSheafCommRing T.toSchPseudofunctor
  let φ := inducedEtaleRingedToposMorphism g hS hT
  let _ := Classical.choose (Sheaf.moduleDirectImageAdjunction R O φ)
  let F := Sheaf.modulePullback R O φ
  let _ : F.Additive := Classical.choose (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R O φ)
  have hexact := (Sheaf.modulePullback_preserves_flat R O φ).2
    (representableFlat_induces_ringedToposFlat g hS hT hflat)
  let _ : PreservesFiniteLimits F := hexact.1
  let _ : PreservesFiniteColimits F := hexact.2
  have hstructures := Sheaf.ringedToposTotalLeftPullback_structures R O φ
  obtain ⟨hshift, htri⟩ := hstructures.1
  let _ : L.CommShift ℤ := hshift
  let _ : L.IsTriangulated := htri
  obtain ⟨hiso, _⟩ := hstructures.2.2
  let h₀ := @asIso _ _ _ _ _ hiso
  let h : L ≅ F.mapDerivedCategory := h₀.symm
  refine rigidOfHomologyMono L F (fun n =>
    CategoryTheory.Functor.isoWhiskerRight h (DerivedCategory.homologyFunctor _ n) ≪≫ (homology_mapDerivedCategory F n).choose) (biprod.lift i a) hm v ?_
  rw [biprod.lift_eq, L.map_add, L.map_comp, L.map_comp, Preadditive.comp_add,
    ← Category.assoc, hi, ← Category.assoc v, ha]

end HodgeAtoms.Stack
