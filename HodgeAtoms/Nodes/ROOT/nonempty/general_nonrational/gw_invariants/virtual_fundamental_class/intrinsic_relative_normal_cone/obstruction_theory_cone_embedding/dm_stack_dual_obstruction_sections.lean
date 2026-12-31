module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dm_stack_dual_complex_public.DmStackDualComplex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_complex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_monoidal_closed
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dm_stack_dual_obstruction_sequence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.derived_representative_obstruction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.obstruction_cone_hminus2_qc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_closed_immersion_criterion_dual_map_cohomology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_closed_immersion_criterion_dual_cohomology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_qc_bounded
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
/-- The obstruction to lifting a degree-one class through the chosen representatives
of the dual map takes values in the ordinary dual of a pulled-back quasi-coherent module. -/
theorem dmStackDual_obstruction_sections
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
    (A : DerivedCategory.{1} Modules(EtaleRing(F, hF, hStk)))
    (hA : PerfectAmplitudeComplex (StackOver.ofSlice F hF hStk).X hDM A)
    (B : DerivedCategory.{1} Modules(EtaleRing(F, hF, hStk)))
    (hBle : ∀ i : ℤ, 0 < i →
      IsZero ((DerivedCategory.homologyFunctor Modules(EtaleRing(F, hF, hStk)) i).obj B))
    (hBqc : ∀ i : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf EtaleRing(F, hF, hStk))
      ((DerivedCategory.homologyFunctor Modules(EtaleRing(F, hF, hStk)) i).obj B))
    (f : A ⟶ B)
    (h0 : IsIso ((DerivedCategory.homologyFunctor Modules(EtaleRing(F, hF, hStk)) 0).map f))
    (hm1 : Epi ((DerivedCategory.homologyFunctor Modules(EtaleRing(F, hF, hStk)) (-1)).map f)) :
    letI := derived_monoidal_structure (FlatRing(site))
    let dual := DmStackDualComplex F hF hStk site hDM v
      (HodgeAtoms.derivedSheafMonoidalClosedData (FlatRing(site)))
    let forgetAb := SheafOfModules.toSheaf (ringCatSheaf (FlatRing(site)))
    let DB := forgetAb.mapDerivedCategory.obj (dual.obj (op B))
    let DA := forgetAb.mapDerivedCategory.obj (dual.obj (op A))
    let Q := DerivedCategory.Q (C := Sheaf FlatTopology(F, site) AddCommGrpCat.{1})
    let H := DerivedCategory.homologyFunctor (Sheaf FlatTopology(F, site) AddCommGrpCat.{1}) 1
    let d := H.map ((Q.objObjPreimageIso DB).hom ≫
      forgetAb.mapDerivedCategory.map (dual.map f.op) ≫ (Q.objObjPreimageIso DA).inv)
    ∃ N : Modules(EtaleRing(F, hF, hStk)),
      SheafOfModules.isQuasicoherent (ringCatSheaf EtaleRing(F, hF, hStk)) N ∧
      ∃ o : H.obj (Q.obj (Q.objPreimage DA)) ⟶ forgetAb.obj
        ((ihom ((Sheaf.modulePullback EtaleRing(F, hF, hStk) FlatRing(site) v).obj N)).obj (𝟙_ _)),
        ∀ (U : AsSmall.{1} (Pseudofunctor.CoGrothendieck F))
          (z : (H.obj (Q.obj (Q.objPreimage DA))).obj.obj (op U)),
          o.hom.app (op U) z = 0 ↔ ∃ a, d.hom.app (op U) a = z := by
  let := derived_monoidal_structure (FlatRing(site))
  let := HodgeAtoms.derivedSheafMonoidalClosedData (FlatRing(site))
  intro dual forgetAb DB DA Q H d
  obtain ⟨Z, g, h, hT⟩ := distinguished_cocone_triangle f
  have hAle : ∀ i : ℤ, 0 < i →
      IsZero ((DerivedCategory.homologyFunctor Modules(EtaleRing(F, hF, hStk)) i).obj A) :=
    fun i hi => (perfectAmplitudeComplex_qc_bounded hDM A hA).2 i (by omega) (by omega)
  have hZ := isLE_neg_two_cone f g h hT hAle hBle h0 hm1
  have hqc := obstructionConeHMinus2_isQuasicoherent hDM A B Z hA hBqc f g h hT
  obtain ⟨ι, w, hex⟩ := dmStackDual_obstruction_sequence F hF hStk site hDM v
    (Triangle.mk f g h) hT hZ
  have hm := (dualPicardCriterionDualMapCohomology F hF hStk site hDM v
    A hA B hBle f h0 hm1).2
  let G := DerivedCategory.homologyFunctor Modules(FlatRing(site)) 1
  let p := G.map (dual.map (Triangle.mk f g h).invRotate.mor₁.op) ≫ ι.hom
  let e := forgetAb.mapDerivedCategoryCompHomologyFunctorIso 1
  refine ⟨_, hqc, H.map (Q.objObjPreimageIso DA).hom ≫
    e.hom.app (dual.obj (op A)) ≫ forgetAb.map p, ?_⟩
  exact derivedRepresentative_obstruction_sections forgetAb (dual.map f.op) 1 p w hex hm

end HodgeAtoms
