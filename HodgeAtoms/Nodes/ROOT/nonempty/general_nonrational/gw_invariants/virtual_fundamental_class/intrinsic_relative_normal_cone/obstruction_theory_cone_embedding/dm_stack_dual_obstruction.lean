module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dm_stack_dual_complex_public.DmStackDualComplex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_monoidal_closed
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_closed_immersion_criterion_dual_cohomology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dm_stack_dual_complex_public.DmStackDualComplex.eq_comp.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures

public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_hom_obstruction

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_obstruction_test
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_closed_immersion_criterion.slice_top_cohomology_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dm_stack_dual_rhom_plus_bounded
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
/-- The obstruction to lifting along the dual of the first arrow is measured
by the dual of the connecting arrow of the inverse rotation. -/
theorem dmStackDual_obstruction_exact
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
    (hT : T ∈ distTriang _) (i : ℤ) :
    letI := derived_monoidal_structure (FlatRing(site))
    let dual := DmStackDualComplex F hF hStk site hDM v
      (HodgeAtoms.derivedSheafMonoidalClosedData (FlatRing(site)))
    let H := DerivedCategory.homologyFunctor Modules(FlatRing(site)) i
    ∃ w, (ShortComplex.mk (H.map (dual.map T.mor₁.op))
      (H.map (dual.map T.invRotate.mor₁.op)) w).Exact := by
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
  have hLT := L.map_distinguished _ (inv_rot_of_distTriang T hT)
  obtain ⟨e, he⟩ := exists_dualHom_equiv (D := DerivedCategory.{1} Modules(FlatRing(site)))
  rw [hdual]
  exact dualHom_homology_exact ((MonoidalClosed.internalHom.flip).obj (𝟙_ _)) e he
    (L.mapTriangle.obj T.invRotate) hLT i


set_option backward.isDefEq.respectTransparency false in
/-- Maps into the obstruction sheaf correspond naturally to maps out of
the ordinary pullback of the top cohomology of the cone. -/
theorem dmStackDual_obstruction_test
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
    (Z : DerivedCategory.{1} Modules(EtaleRing(F, hF, hStk))) (hZ : DerivedCategory.IsLE Z (-2)) :
    letI := derived_monoidal_structure (FlatRing(site))
    letI := HodgeAtoms.derivedSheafMonoidalClosedData (FlatRing(site))
    let D := (MonoidalClosed.internalHom.flip).obj
      (𝟙_ (DerivedCategory.{1} Modules(FlatRing(site))))
    let dual := DmStackDualComplex F hF hStk site hDM v
      (HodgeAtoms.derivedSheafMonoidalClosedData (FlatRing(site)))
    let H := DerivedCategory.homologyFunctor Modules(FlatRing(site)) 1
    let G := DerivedCategory.homologyFunctor Modules(FlatRing(site)) (-1)
    let M := (Sheaf.modulePullback EtaleRing(F, hF, hStk) FlatRing(site) v).obj
      ((DerivedCategory.homologyFunctor Modules(EtaleRing(F, hF, hStk)) (-2)).obj Z)
    ∃ E : ∀ Y : DerivedCategory.{1} Modules(FlatRing(site)), DerivedCategory.IsLE Y 1 →
        (M ⟶ G.obj (D.obj (op Y))) ≃ (H.obj Y ⟶ H.obj (dual.obj (op (Z⟦(-1 : ℤ)⟧)))),
      (∀ Y hY, E Y hY 0 = 0) ∧
      ∀ Y Y' hY hY' (g : Y ⟶ Y') (x : M ⟶ G.obj (D.obj (op Y'))),
        E Y hY (x ≫ G.map (D.map g.op)) = H.map g ≫ E Y' hY' x := by
  let := derived_monoidal_structure (FlatRing(site))
  let := derived_symmetric_monoidal_tensor (FlatRing(site))
  let := HodgeAtoms.derivedSheafMonoidalClosedData (FlatRing(site))
  intro D dual H G M
  have hdual : dual =
      (Sheaf.ringedToposTotalLeftPullback EtaleRing(F, hF, hStk) FlatRing(site) v).op ⋙
        (MonoidalClosed.internalHom.flip).obj (𝟙_ _) :=
    DmStackDualComplex_eq_comp F hF hStk site hDM v _
  have hL := Sheaf.ringedToposTotalLeftPullback_structures EtaleRing(F, hF, hStk) FlatRing(site) v
  have hbound : ∀ (n : ℤ) (Y : DerivedCategory.{1} Modules(FlatRing(site))), Y.IsLE n →
      (((MonoidalClosed.internalHom.flip).obj (𝟙_ _)).obj (op Y)).IsGE (-n) := by
    intro n Y hY
    have h1 := dmStackDualRHomBounded (FlatRing(site)) n Y hY
    obtain ⟨e⟩ := nonempty_iso_dualHom_of_monoidalClosed
      (derivedSheafMonoidalClosed (FlatRing(site))).some
      (HodgeAtoms.derivedSheafMonoidalClosedData (FlatRing(site))) Y
    exact DerivedCategory.TStructure.t.isGE_of_iso e (-n)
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
  obtain ⟨e, he⟩ := exists_dualHom_equiv (D := DerivedCategory.{1} Modules(FlatRing(site)))
  obtain ⟨E, ez, en⟩ := dualHom_obstruction_test D e he hbound K 1 hK
  rw [hdual]
  refine ⟨fun Y hY => (ι.symm.homCongr (Iso.refl (G.obj (D.obj (op Y))))).trans (E Y hY),
    ?_, ?_⟩
  · intro Y hY
    simp only [Equiv.trans_apply, Iso.homCongr_apply, zero_comp, comp_zero]
    exact ez Y hY
  · intro Y Y' hY hY' g x
    simp only [Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_hom, Category.comp_id]
    rw [← Category.assoc]
    exact en Y Y' hY hY' g (ι.hom ≫ x)

end HodgeAtoms
