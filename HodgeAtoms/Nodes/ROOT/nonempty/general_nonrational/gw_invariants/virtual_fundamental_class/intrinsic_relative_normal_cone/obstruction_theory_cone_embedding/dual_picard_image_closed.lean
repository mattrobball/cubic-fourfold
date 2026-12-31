module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dm_stack_dual_picard
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_complex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_monoidal_closed
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_map_assignment
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_data
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.CategoryTheory.EssentialImage
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_closed_immersion_criterion_dual_map_cohomology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_closed_immersion_criterion_diagram_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_closed_immersion_criterion.slice_top_cohomology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dm_stack_dual_obstruction_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.derived_picard_image_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.ihom_closed_locus

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)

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

/-- The inverse image of the essential image of the dual Picard map on every
test object of the big flat site is represented by a closed subscheme. -/
theorem dualPicard_image_closed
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
    [∀ U : AsSmall.{1} F.CoGrothendieck,
      HasWeakSheafify ((FlatTopology(F, site)).over U) (Type 1)]
    [∀ U : AsSmall.{1} F.CoGrothendieck,
      ((FlatTopology(F, site)).over U).WEqualsLocallyBijective (Type 1)]
    (hDM : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (v : Sheaf.RingedToposMorphism EtaleRing(F, hF, hStk) FlatRing(site))
    (A : DerivedCategory.{1} Modules(EtaleRing(F, hF, hStk)))
    (hA : PerfectAmplitudeComplex (StackOver.ofSlice F hF hStk).X hDM A)
    (B : DerivedCategory.{1} Modules(EtaleRing(F, hF, hStk)))
    (hBle : ∀ i : ℤ, 0 < i →
      IsZero ((DerivedCategory.homologyFunctor Modules(EtaleRing(F, hF, hStk)) i).obj B))
    (hBqc : ∀ i : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf EtaleRing(F, hF, hStk))
      ((DerivedCategory.homologyFunctor Modules(EtaleRing(F, hF, hStk)) i).obj B))
    (f : A ⟶ B)
    (h0 : IsIso ((DerivedCategory.homologyFunctor Modules(EtaleRing(F, hF, hStk)) 0).map f))
    (hm1 : Epi ((DerivedCategory.homologyFunctor Modules(EtaleRing(F, hF, hStk)) (-1)).map f))
    (H : CochainComplex (Sheaf FlatTopology(F, site) AddCommGrpCat.{1}) ℤ →
      PicardStackDiagram (AsSmall.{1} F.CoGrothendieck)ᵒᵖ)
    (h : ∀ K, (H K).Transition)
    (hH : H = derivedPicardDiagram FlatTopology(F, site))
    (G : PicardStackDiagram.LocalizedMaps H h
      (DerivedCategory.Q (C := Sheaf FlatTopology(F, site) AddCommGrpCat.{1})).obj)
    (chain : ∀ {K L}, (K ⟶ L) → (H K).Hom (H L) (h K) (h L))
    (hG : IsDerivedPicardAssignment FlatTopology(F, site)
      (transportedGoodTruncationArrow (A := Sheaf FlatTopology(F, site) AddCommGrpCat.{1})
        (@Preadditive.preadditiveHasZeroMorphisms _ _
          (inferInstance : Abelian
            (Sheaf FlatTopology(F, site) AddCommGrpCat.{1})).toPreadditive))
      (DerivedCategory.Q (C := Sheaf FlatTopology(F, site) AddCommGrpCat.{1})) H h (@G) (@chain)) :
    let dual := DmStackDualComplex F hF hStk site hDM v
      (HodgeAtoms.derivedSheafMonoidalClosedData (FlatRing(site)))
    let forgetAb := SheafOfModules.toSheaf (ringCatSheaf (FlatRing(site)))
    let Q := DerivedCategory.Q (C := Sheaf FlatTopology(F, site) AddCommGrpCat.{1})
    let A' := forgetAb.mapDerivedCategory.obj (dual.obj (op A))
    let B' := forgetAb.mapDerivedCategory.obj (dual.obj (op B))
    let f' := (Q.objObjPreimageIso B').hom ≫ forgetAb.mapDerivedCategory.map (dual.map f.op) ≫
      (Q.objObjPreimageIso A').inv
    ∀ α : dmStackDualPicard F hF hStk site hDM v B ⟶ dmStackDualPicard F hF hStk site hDM v A,
      HEq α (@G (Q.objPreimage B') (Q.objPreimage A') f').toStrongTrans →
      ∀ (U : AsSmall.{1} F.CoGrothendieck) (y : (dmStackDualPicard F hF hStk site hDM v A).obj ⟨op U⟩),
        ∃ (Z : Scheme.{0}) (ζ : Z ⟶ (AsSmall.down.obj U).base.left), IsClosedImmersion ζ ∧
          ∀ (V : AsSmall.{1} F.CoGrothendieck) (r : V ⟶ U),
            (α.app ⟨op V⟩).toFunctor.essImage
              (((dmStackDualPicard F hF hStk site hDM v A).map r.op.toLoc).toFunctor.obj y) ↔
              ∃ b : (AsSmall.down.obj V).base.left ⟶ Z, b ≫ ζ = (AsSmall.down.map r).base.left := by
  intro dual forgetAb Q A' B' f' α hα
  obtain ⟨hiso, hmono⟩ := dualPicardCriterionDualMapCohomology F hF hStk site hDM v A hA B hBle
    f h0 hm1
  have h0' : IsIso ((DerivedCategory.homologyFunctor
      (Sheaf FlatTopology(F, site) AddCommGrpCat.{1}) 0).map f') := by
    have : IsIso ((DerivedCategory.homologyFunctor
        (Sheaf FlatTopology(F, site) AddCommGrpCat.{1}) 0).map
        (forgetAb.mapDerivedCategory.map (dual.map f.op))) := hiso
    simp only [f', Functor.map_comp]
    infer_instance
  have h1' : Mono ((DerivedCategory.homologyFunctor
      (Sheaf FlatTopology(F, site) AddCommGrpCat.{1}) 1).map f') := by
    have : Mono ((DerivedCategory.homologyFunctor
        (Sheaf FlatTopology(F, site) AddCommGrpCat.{1}) 1).map
        (forgetAb.mapDerivedCategory.map (dual.map f.op))) := hmono
    simp only [f', Functor.map_comp]
    infer_instance
  have hPA : dmStackDualPicard F hF hStk site hDM v A = (H (Q.objPreimage A')).diagram :=
    dualPicardCriterionDiagramEq F hF hStk site hDM v A H hH
  have hPB : dmStackDualPicard F hF hStk site hDM v B = (H (Q.objPreimage B')).diagram :=
    dualPicardCriterionDiagramEq F hF hStk site hDM v B H hH
  have key : ∀ (PB PA : Pseudofunctor (LocallyDiscrete (AsSmall.{1} F.CoGrothendieck)ᵒᵖ)
        Cat.{1, 2}), PB = (H (Q.objPreimage B')).diagram → PA = (H (Q.objPreimage A')).diagram →
      ∀ β : PB ⟶ PA, HEq β (@G (Q.objPreimage B') (Q.objPreimage A') f').toStrongTrans →
      ∀ (U : AsSmall.{1} F.CoGrothendieck) (y : PA.obj ⟨op U⟩),
        ∃ (Z : Scheme.{0}) (ζ : Z ⟶ (AsSmall.down.obj U).base.left), IsClosedImmersion ζ ∧
          ∀ (V : AsSmall.{1} F.CoGrothendieck) (r : V ⟶ U),
            (β.app ⟨op V⟩).toFunctor.essImage
              ((PA.map r.op.toLoc).toFunctor.obj y) ↔
              ∃ b : (AsSmall.down.obj V).base.left ⟶ Z, b ≫ ζ = (AsSmall.down.map r).base.left := by
    intro PB PA e₁ e₂ β hβ
    subst e₁ e₂
    obtain rfl := eq_of_heq hβ
    intro U y
    obtain ⟨z, hz⟩ := derivedPicardMap_image_class FlatTopology(F, site) H h
      (@G) (@chain) hG f' h0' h1' U y
    obtain ⟨N, hN, o, ho⟩ := dmStackDual_obstruction_sections F hF hStk site hDM v A hA
      B hBle hBqc f h0 hm1
    have : N.IsQuasicoherent := hN
    obtain ⟨d⟩ := ringedToposModulePullback_localGeneratorsData
      EtaleRing(F, hF, hStk) FlatRing(site) v N
    let _ : ∀ T : Over S, IsGroupoid (F.obj ⟨op T⟩) := fun T => hF (op T)
    obtain ⟨Z, ζ, hζ, htest⟩ := bigFlat_dual_section_zero_locus F site U
      ((Sheaf.modulePullback EtaleRing(F, hF, hStk) FlatRing(site) v).obj N) d
      (o.hom.app (op U) z)
    refine ⟨Z, ζ, hζ, fun V r => (hz V r).trans ((ho V _).symm.trans ?_)⟩
    exact (iff_of_eq (congrArg (fun a => a = 0)
      (ConcreteCategory.congr_hom (o.hom.naturality r.op) z))).trans (htest V r)
  exact key _ _ hPB hPA α hα

end HodgeAtoms
