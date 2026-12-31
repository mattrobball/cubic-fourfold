module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dm_stack_dual_complex_public.DmStackDualComplex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.single_dual
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dm_stack_dual_complex_public.DmStackDualComplex.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_square3.module_pullback_preserves_finite_locally_free
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.derived_reduction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_hom_obstruction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_closed_immersion_criterion_dual_cohomology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dm_stack_dual_complex_public.DmStackDualComplex.eq_comp.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures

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
/-- The dual of a finite locally free module in degree zero has no cohomology in degree one. -/
theorem isZero_dmStackDual_of_bundle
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
    (hDM : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (v : Sheaf.RingedToposMorphism EtaleRing(F, hF, hStk) FlatRing(site))
    (P : DerivedCategory.{1} Modules(EtaleRing(F, hF, hStk)))
    (V : Modules(EtaleRing(F, hF, hStk)))
    (hV : SheafOfModules.isFiniteLocallyFree (ringCatSheaf EtaleRing(F, hF, hStk)) V)
    (e : P ≅ (DerivedCategory.singleFunctor Modules(EtaleRing(F, hF, hStk)) 0).obj V) :
    letI := derived_monoidal_structure (FlatRing(site))
    IsZero ((DerivedCategory.homologyFunctor Modules(FlatRing(site)) 1).obj
      ((DmStackDualComplex F hF hStk site hDM v
        (HodgeAtoms.derivedSheafMonoidalClosedData (FlatRing(site)))).obj (op P))) := by
  let := derived_monoidal_structure (FlatRing(site))
  let := HodgeAtoms.derivedSheafMonoidalClosedData (FlatRing(site))
  let L := Sheaf.ringedToposTotalLeftPullback EtaleRing(F, hF, hStk) FlatRing(site) v
  let D := (MonoidalClosed.internalHom.flip).obj
    (𝟙_ (DerivedCategory.{1} Modules(FlatRing(site))))
  let V' := (Sheaf.modulePullback EtaleRing(F, hF, hStk) FlatRing(site) v).obj V
  have hV' : SheafOfModules.isFiniteLocallyFree (ringCatSheaf FlatRing(site)) V' := by
    exact modulePullback_preserves_isFiniteLocallyFree _ _ v V hV
  obtain ⟨a⟩ := nonempty_totalLeftPullback_single_iso_of_finiteLocallyFree v V hV 0
  obtain ⟨b⟩ := ringedSiteSingleDualIso (FlatRing(site)) V' hV'
  let c : D.obj (op (L.obj P)) ≅
      (DerivedCategory.singleFunctor Modules(FlatRing(site)) 0).obj ((ihom V').obj (𝟙_ _)) :=
    D.mapIso (L.mapIso e ≪≫ a).symm.op ≪≫ b
  rw [DmStackDualComplex_obj]
  exact IsZero.of_iso (DerivedCategory.isZero_of_isLE _ 0 1 (by decide))
    ((DerivedCategory.homologyFunctor Modules(FlatRing(site)) 1).mapIso c)

set_option backward.isDefEq.respectTransparency false in
/-- The dual turns a distinguished triangle into an exact sequence on cohomology in each degree. -/
theorem dmStackDual_triangle_exact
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
    (hDM : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (v : Sheaf.RingedToposMorphism EtaleRing(F, hF, hStk) FlatRing(site))
    (T : Triangle (DerivedCategory.{1} Modules(EtaleRing(F, hF, hStk))))
    (hT : T ∈ distTriang _) (i : ℤ) :
    letI := derived_monoidal_structure (FlatRing(site))
    let dual := DmStackDualComplex F hF hStk site hDM v
      (HodgeAtoms.derivedSheafMonoidalClosedData (FlatRing(site)))
    let H := DerivedCategory.homologyFunctor Modules(FlatRing(site)) i
    ∃ w, (ShortComplex.mk (H.map (dual.map T.mor₂.op)) (H.map (dual.map T.mor₁.op)) w).Exact := by
  let := derived_monoidal_structure (FlatRing(site))
  let := derived_symmetric_monoidal_tensor (FlatRing(site))
  let := HodgeAtoms.derivedSheafMonoidalClosedData (FlatRing(site))
  intro dual H
  have hdual : dual =
      (Sheaf.ringedToposTotalLeftPullback EtaleRing(F, hF, hStk) FlatRing(site) v).op ⋙
        (MonoidalClosed.internalHom.flip).obj (𝟙_ _) :=
    DmStackDualComplex_eq_comp F hF hStk site hDM v _
  have hL := Sheaf.ringedToposTotalLeftPullback_structures EtaleRing(F, hF, hStk) FlatRing(site) v
  have hTri : ∃ _ : (Sheaf.ringedToposTotalLeftPullback EtaleRing(F, hF, hStk)
        FlatRing(site) v).CommShift ℤ,
      (Sheaf.ringedToposTotalLeftPullback EtaleRing(F, hF, hStk)
        FlatRing(site) v).IsTriangulated := hL.1
  obtain ⟨_, _⟩ := hTri
  let L := Sheaf.ringedToposTotalLeftPullback EtaleRing(F, hF, hStk) FlatRing(site) v
  have hLT := L.map_distinguished _ hT
  obtain ⟨e, he⟩ := exists_dualHom_equiv (D := DerivedCategory.{1} Modules(FlatRing(site)))
  rw [hdual]
  exact dualHom_homology_exact ((MonoidalClosed.internalHom.flip).obj (𝟙_ _)) e he
    (L.mapTriangle.obj T) hLT i

set_option backward.isDefEq.respectTransparency false in
/-- If the first term of a distinguished triangle is a finite locally free module in degree zero,
the dual of its second map is onto on cohomology in degree one. -/
theorem epi_dmStackDual_of_bundle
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
    (hDM : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (v : Sheaf.RingedToposMorphism EtaleRing(F, hF, hStk) FlatRing(site))
    (V : Modules(EtaleRing(F, hF, hStk)))
    (hV : SheafOfModules.isFiniteLocallyFree (ringCatSheaf EtaleRing(F, hF, hStk)) V)
    (T : Triangle (DerivedCategory.{1} Modules(EtaleRing(F, hF, hStk))))
    (hT : T ∈ distTriang _)
    (e : T.obj₁ ≅ (DerivedCategory.singleFunctor Modules(EtaleRing(F, hF, hStk)) 0).obj V) :
    letI := derived_monoidal_structure (FlatRing(site))
    Epi ((DerivedCategory.homologyFunctor Modules(FlatRing(site)) 1).map
      ((DmStackDualComplex F hF hStk site hDM v
        (HodgeAtoms.derivedSheafMonoidalClosedData (FlatRing(site)))).map T.mor₂.op)) := by
  let := derived_monoidal_structure (FlatRing(site))
  obtain ⟨w, ex⟩ := dmStackDual_triangle_exact F hF hStk site hDM v T hT 1
  have hz := isZero_dmStackDual_of_bundle F hF hStk site hDM v _ V hV e
  exact ex.epi_f (hz.eq_of_tgt _ _)

end HodgeAtoms
