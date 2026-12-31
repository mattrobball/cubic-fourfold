module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dm_stack_dual_complex_public.DmStackDualComplex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_monoidal_closed
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dm_stack_dual_complex_public.DmStackDualComplex.eq_comp.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures

public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_closed_immersion_criterion.slice_top_cohomology_pullback
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dm_stack_dual_obstruction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.derived_dual_bottom

import StacksFrontier.Algebra.Homology.ProjectiveDimension

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack Pretriangulated

namespace HodgeAtoms

set_option quotPrecheck false in
local notation "FlatTopology(" F ", " site ")" =>
  (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
    (StackBigFlatSite.siteTopology site)

set_option quotPrecheck false in
local notation "Modules(" R ")" => SheafOfModules.{1} (ringCatSheaf R)

set_option quotPrecheck false in
local notation "EtaleRing(" F ", " hF ", " hStk ")" =>
  structureSheafCommRing ((StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)

set_option quotPrecheck false in
local notation "FlatRing(" site ")" => StackBigFlatSite.structureSheafAsSmall.{0, 1, 1} site


set_option backward.isDefEq.respectTransparency false in
/-- For a cone in degrees at most −2 the degree-one obstruction lands
in the ordinary dual of the pullback of its top cohomology. -/
theorem dmStackDual_obstruction_sequence
    {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (site : @StackBigFlatSite S F (fun T => hF (op T)))
    [GrothendieckTopology.HasSheafCompose FlatTopology(F, site) (forget₂ CommRingCat.{1} RingCat.{1})]
    [HasSheafify FlatTopology(F, site) AddCommGrpCat.{1}]
    [GrothendieckTopology.WEqualsLocallyBijective FlatTopology(F, site) AddCommGrpCat.{1}]
    [HasDerivedCategory.{1} Modules(EtaleRing(F, hF, hStk))]
    [HasDerivedCategory.{1} Modules(FlatRing(site))]
    [HasDerivedCategory.{1} (Sheaf FlatTopology(F, site) AddCommGrpCat.{1})]
    (hDM : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (v : Sheaf.RingedToposMorphism EtaleRing(F, hF, hStk) FlatRing(site))
    (T : Triangle (DerivedCategory.{1} Modules(EtaleRing(F, hF, hStk))))
    (hT : T ∈ distTriang _) (hZ : DerivedCategory.IsLE T.obj₃ (-2)) :
    letI := derived_monoidal_structure (FlatRing(site))
    let dual := DmStackDualComplex F hF hStk site hDM v
      (HodgeAtoms.derivedSheafMonoidalClosedData (FlatRing(site)))
    let H := DerivedCategory.homologyFunctor Modules(FlatRing(site)) 1
    let M := (Sheaf.modulePullback EtaleRing(F, hF, hStk) FlatRing(site) v).obj
      ((DerivedCategory.homologyFunctor Modules(EtaleRing(F, hF, hStk)) (-2)).obj T.obj₃)
    ∃ ι : H.obj (dual.obj (op (T.obj₃⟦(-1 : ℤ)⟧))) ≅ (ihom M).obj (𝟙_ _),
      ∃ w, (ShortComplex.mk (H.map (dual.map T.mor₁.op))
        (H.map (dual.map T.invRotate.mor₁.op) ≫ ι.hom) w).Exact := by
  let := derived_monoidal_structure (FlatRing(site))
  let := HodgeAtoms.derivedSheafMonoidalClosedData (FlatRing(site))
  intro dual H M
  obtain ⟨w, hex⟩ := dmStackDual_obstruction_exact F hF hStk site hDM v T hT 1
  have hi : Nonempty (H.obj (dual.obj (op (T.obj₃⟦(-1 : ℤ)⟧))) ≅ (ihom M).obj (𝟙_ _)) := by
    have hdual : dual =
        (Sheaf.ringedToposTotalLeftPullback EtaleRing(F, hF, hStk) FlatRing(site) v).op ⋙
          (MonoidalClosed.internalHom.flip).obj (𝟙_ _) :=
      DmStackDualComplex_eq_comp F hF hStk site hDM v _
    have hL := Sheaf.ringedToposTotalLeftPullback_structures EtaleRing(F, hF, hStk) FlatRing(site) v
    let Z := T.obj₃
    have hz : Z.IsLE (-2) := hZ
    let G := DerivedCategory.homologyFunctor Modules(FlatRing(site)) (-1)
    let L := Sheaf.ringedToposTotalLeftPullback EtaleRing(F, hF, hStk) FlatRing(site) v
    have hshift : (Z⟦(-1 : ℤ)⟧).IsLE (-1) :=
      DerivedCategory.TStructure.t.isLE_shift Z (-2) (-1) (-1) (by omega)
    let K := L.obj (Z⟦(-1 : ℤ)⟧)
    have hK : K.IsLE (-1) := hL.2.1 (-1) _ hshift
    let σ : (DerivedCategory.homologyFunctor Modules(EtaleRing(F, hF, hStk)) (-1)).obj
          (Z⟦(-1 : ℤ)⟧) ≅
        (DerivedCategory.homologyFunctor Modules(EtaleRing(F, hF, hStk)) (-2)).obj Z :=
      ((DerivedCategory.homologyFunctor Modules(EtaleRing(F, hF, hStk)) 0).shiftIso
        (-1) (-1) (-2) (by omega)).app Z
    let ι : G.obj K ≅ M :=
      Sheaf.ringedToposTotalLeftPullback_homologyIso EtaleRing(F, hF, hStk) FlatRing(site)
        v (-1) (Z⟦(-1 : ℤ)⟧) ≪≫
        (Sheaf.modulePullback EtaleRing(F, hF, hStk) FlatRing(site) v).mapIso σ
    obtain ⟨cmp⟩ := derivedDual_bottom_iso (FlatRing(site)) K (-1)
      (HodgeAtoms.derivedSheafMonoidalClosedData (FlatRing(site)))
    let d := MonoidalClosed.internalHom.flip.obj (𝟙_ Modules(FlatRing(site)))
    rw [hdual]
    exact ⟨cmp ≪≫ d.mapIso ι.symm.op⟩
  obtain ⟨ι⟩ := hi
  have hw : H.map (dual.map T.mor₁.op) ≫
      (H.map (dual.map T.invRotate.mor₁.op) ≫ ι.hom) = 0 := by
    rw [← Category.assoc, w, zero_comp]
  exact ⟨ι, hw, Stacks.StacksDraft.ProjectiveDimension.exact_of_comp_mono hex hw⟩

end HodgeAtoms
