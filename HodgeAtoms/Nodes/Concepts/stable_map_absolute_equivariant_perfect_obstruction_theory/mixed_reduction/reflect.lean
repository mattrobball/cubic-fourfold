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

/-- A representable smooth surjection of Deligne–Mumford stacks detects
isomorphisms on the entire derived category of modules. Flatness identifies
all cohomology of the cone with its ordinary pullback, and vanishing is
detected at geometric stalks even for modules without quasi-coherence. -/
theorem smoothSurjectivePullbackReflectsIso
    {S T : StackInGroupoids.{u}} (g : StackInGroupoids.Hom T S)
    (hS : IsDeligneMumford S) (hT : IsDeligneMumford T)
    (hrep : IsRepresentableWith (fun _ _ _ => True) g)
    (hsurj : SmoothSurjectiveDMStackHom hT hS g)
    {A B : DerivedCategory (DifferentialStackModules S)}
    (e : A ⟶ B) (hIso : IsIso ((dmStackDerivedPullback g hS hT).map e)) : IsIso e := by
  have hs := ((smoothSurjectiveDMStackHom_representable_agreement hT hS g hrep).mp hsurj).2.1
  have hflat : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) g := by
    refine ⟨hs.1, hs.2.1, ?_⟩
    intro U t
    obtain ⟨P, π, hp⟩ := hs.2.2 U t
    let _ := hp
    exact ⟨P, π, inferInstance⟩
  let R := structureSheafCommRing S.toSchPseudofunctor
  let O := structureSheafCommRing T.toSchPseudofunctor
  let φ := inducedEtaleRingedToposMorphism g hS hT
  let _ := Classical.choose (Sheaf.moduleDirectImageAdjunction R O φ)
  let F := Sheaf.modulePullback R O φ
  let L := dmStackDerivedPullback g hS hT
  have hexact := (Sheaf.modulePullback_preserves_flat R O φ).2
    (representableFlat_induces_ringedToposFlat g hS hT hflat)
  let _ : PreservesFiniteLimits F := hexact.1
  let _ : PreservesFiniteColimits F := hexact.2
  have hstructures := Sheaf.ringedToposTotalLeftPullback_structures R O φ
  obtain ⟨hshift, htri⟩ := hstructures.1
  let _ : L.CommShift ℤ := hshift
  let _ : L.IsTriangulated := htri
  obtain ⟨C, i, j, htriC⟩ := distinguished_cocone_triangle e
  let D := Triangle.mk e i j
  have hLC : IsZero (L.obj C) :=
    (L.mapTriangle.obj D).isZero₃_of_isIso₁ (L.map_distinguished D htriC) hIso
  obtain ⟨_, hhom⟩ := hstructures.2.2
  let P := DerivedCategory.Q.objPreimage C
  let c : DerivedCategory.Q.obj P ≅ C := DerivedCategory.Q.objObjPreimageIso C
  have hz (n : ℤ) : IsZero ((DerivedCategory.homologyFunctor _ n).obj C) := by
    obtain ⟨α, _⟩ := hhom P n
    let β := (DerivedCategory.homologyFunctor _ n).mapIso (L.mapIso c)
    let ρ := (DerivedCategory.homologyFunctorFactors (SheafOfModules.{u + 1} (ringCatSheaf R)) n).app P
    let γ := F.mapIso ((DerivedCategory.homologyFunctor _ n).mapIso c)
    let η := β.symm ≪≫ α ≪≫ F.mapIso ρ.symm ≪≫ γ
    exact geometricStalks_detectZeroModule _
      (smoothSurjectivePullbackZero_allModules hS hT g hsurj _
        ((Functor.map_isZero _ hLC).of_iso η.symm))
  let z : (0 : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf R))) ⟶ C := 0
  have : IsIso z := (DerivedCategory.isIso_iff (SheafOfModules.{u + 1} (ringCatSheaf R)) z).2 fun n =>
    (Functor.map_isZero _ (isZero_zero _)).isIso (hz n) _
  exact (D.isZero₃_iff_isIso₁ htriC).1 ((isZero_zero _).of_iso (asIso z).symm)

end HodgeAtoms.Stack
