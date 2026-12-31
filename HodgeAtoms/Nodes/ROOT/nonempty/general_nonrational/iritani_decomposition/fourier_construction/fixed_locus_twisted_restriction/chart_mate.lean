module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_for_composite
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.relative_cotangent_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_section
import HodgeAtoms.Nodes.def.chow.virtual_localization.induced_normal_cone_embedding_public.schemeStackMapCompIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.relative_cotangent_base_change.api

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.uncut_cech

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.site_data.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.site_identity
public section
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] _root_.Child1 cechSiteHasDerivedCategory
local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "Str" a:arg => SimplicialSpaceEtaleSite.structureSheaf a
/-- Align two smooth cotangent corrections on the same prestable atlas
and identify the augmented comparison over its identity. -/
theorem bigJFixed_chart_mate
    {C C' D D' : Type 1}
    [SmallCategory C] [SmallCategory C'] [SmallCategory D] [SmallCategory D']
    {J : GrothendieckTopology C} {J' : GrothendieckTopology C'}
    {K : GrothendieckTopology D} {K' : GrothendieckTopology D'}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    [HasWeakSheafify J AddCommGrpCat.{1}] [J.WEqualsLocallyBijective AddCommGrpCat.{1}]
    [J'.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    [HasWeakSheafify J' AddCommGrpCat.{1}] [J'.WEqualsLocallyBijective AddCommGrpCat.{1}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    [HasWeakSheafify K AddCommGrpCat.{1}] [K.WEqualsLocallyBijective AddCommGrpCat.{1}]
    [K'.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    [HasWeakSheafify K' AddCommGrpCat.{1}] [K'.WEqualsLocallyBijective AddCommGrpCat.{1}]
    {R : Sheaf J CommRingCat.{1}} {R' : Sheaf J' CommRingCat.{1}}
    {B : Sheaf K CommRingCat.{1}} {B' : Sheaf K' CommRingCat.{1}}
    (ε : RingedToposMorphism R B) (ε' : RingedToposMorphism R' B')
    (η : RingedToposMorphism R R')
    (p : RingedToposMorphism B B')
    (w : RingedToposMorphism.Iso (ε.comp p) (η.comp ε'))
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf R))]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf R'))]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf B))]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf B'))]


    {Z : StackInGroupoids.{0}} {S : Scheme.{0}}
    (h : StackInGroupoids.Hom Z (schemeStack S))
    (hB : IsAlgebraicStack Z) (hS : IsAlgebraicStack (schemeStack S))
    (a a' : SmoothAtlas Z.toSchPseudofunctor) (ha : a' = a)
    (b b' : SmoothAtlas (schemeStack S).toSchPseudofunctor)
    (hb : b = schemeStackSmoothAtlas S) (hb' : b' = schemeStackSmoothAtlas S)
    (k : a.U ⟶ b.U) (k' : a'.U ⟶ b'.U)
    (e : ofPresheafHom (yoneda.map k) ≫ b.map ≅ a.map ≫ h)
    (e' : ofPresheafHom (yoneda.map k') ≫ b'.map ≅ a'.map ≫ h)

    (q : representedSmoothCech Z hB a' ⟶ representedSmoothCech Z hB a)
    (hq : q = eqToHom (congrArg (representedSmoothCech Z hB) ha))
    (F : RingedToposMorphism (Str (representedSmoothCech Z hB a)) B)
    (F' : RingedToposMorphism (Str (representedSmoothCech Z hB a')) B')
    (d : RingedToposMorphism.Iso (F.comp p) ((Ringed q).comp F'))
    (K₀ : DerivedCategory (SheafOfModules.{1} (ringCatSheaf R)))
    (L₀ : DerivedCategory (SheafOfModules.{1} (ringCatSheaf R')))
    (α : (unboundedTotalDirectImage ε).obj (ringedToposCotangentComplex.{1} F) ⟶ K₀⟦(1 : ℤ)⟧)
    (β : (unboundedTotalDirectImage ε').obj (ringedToposCotangentComplex.{1} F') ⟶ L₀⟦(1 : ℤ)⟧)

    (hα : BigJFixedSiteBoundary (Ringed (smoothAtlasCechMap h hB hS b a k e)).structureMap F ε
      (DerivedCategory.Q.map (smoothRelativeCotangentOnCech.toCotangent h hB hS b a k e)) α)
    (hβ : BigJFixedSiteBoundary (Ringed (smoothAtlasCechMap h hB hS b' a' k' e')).structureMap F' ε'
      (DerivedCategory.Q.map (smoothRelativeCotangentOnCech.toCotangent h hB hS b' a' k' e')) β) :
    let L := DerivedCategory.Q.obj (smoothRelativeCotangentOnCech h hB hS b a k e)
    let L' := DerivedCategory.Q.obj (smoothRelativeCotangentOnCech h hB hS b' a' k' e')
    let A := (derivedPullbackDirectImageAdjunction.{1} R B ε).derivedAdj
    let A' := (derivedPullbackDirectImageAdjunction.{1} R' B' ε').derivedAdj

    let U := ringedToposTotalLeftPullback R B ε
    let V := ringedToposTotalLeftPullback R' B' ε'
    let W := ringedToposTotalLeftPullback B B' p
    let v := A'.counit.app (ringedToposCotangentComplex.{1} F')
    let m := ringedToposCotangentBaseChange.{1} F F' (Ringed q) p d

    let u := A.counit.app (ringedToposCotangentComplex.{1} F)
    ∀ (_ : IsIso u) (_ : IsIso v)
      (_ : IsIso (A.counit.app (((ringedToposTotalLeftPullback _ B F).obj L)⟦(1 : ℤ)⟧)))
      (_ : IsIso (A'.counit.app (((ringedToposTotalLeftPullback _ B' F').obj L')⟦(1 : ℤ)⟧))),
    ∃ i : W.obj (U.obj (K₀⟦(1 : ℤ)⟧)) ≅ V.obj (L₀⟦(1 : ℤ)⟧),
      W.map (U.map α) ≫ i.hom = W.map u ≫ m ≫ inv v ≫ V.map β := by
  subst q
  subst a'
  have hbb := hb'.trans hb.symm
  clear hb'
  subst b'
  have hk : k = k' := by
    obtain ⟨A,hA,hM,hE⟩ := schemeStackSmoothAtlas_spec S
    have ab := hb.trans hE.symm
    clear hb hE
    subst b
    rcases A with ⟨U,m,_,_⟩
    dsimp only at hA hM
    subst U
    have hm := eq_of_heq hM
    subst m
    dsimp only at k k' e e' ⊢
    let z := e ≪≫ e'.symm
    have l := (z.hom.as.app ⟨Opposite.op a.U⟩).toNatTrans.app
      (ULift.up (Discrete.mk (𝟙 a.U)))
    have he : (𝟙 a.U ≫ k : a.U ⟶ S) = 𝟙 a.U ≫ k' := Discrete.eq_of_hom l
    simpa using he
  subst k'
  have he : e = e' := Iso.ext ((subsingleton_strongTrans_hom_schemeStack _ _).elim _ _)
  subst e'

  obtain ⟨iq⟩ := bigJFixed_site_identity (representedSmoothCech Z hB a)
  exact bigJFixed_site_mate ε ε' η p _ F F' w d iq _ _ K₀ L₀ α β hα hβ
end HodgeAtoms.Stack
