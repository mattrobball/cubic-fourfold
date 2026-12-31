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
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ringed_source.api
public section
open CategoryTheory.Pretriangulated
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
/-- Transport the full source triangle across two atlases over the same
base. The absolute comparison is required after identifying their charts. -/
theorem bigJFixed_chart_source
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
      (DerivedCategory.Q.map (smoothRelativeCotangentOnCech.toCotangent h hB hS b' a' k' e')) β)
    {P P' JX : DerivedCategory (SheafOfModules.{1} (ringCatSheaf R))}
    {JY : DerivedCategory (SheafOfModules.{1} (ringCatSheaf R'))}
    (x : K₀ ⟶ JX) (y : L₀ ⟶ JY) (r : P ⟶ JX)
    (z : P' ⟶ (unboundedTotalDirectImage ε).obj (ringedToposCotangentComplex.{1} F))
    (o : P ⟶ P') (v : K₀⟦(1 : ℤ)⟧ ⟶ P⟦(1 : ℤ)⟧)
    (ht : Triangle.mk o (z ≫ α) v ∈ distTriang _)
    (hv : v ≫ r⟦(1 : ℤ)⟧' = -x⟦(1 : ℤ)⟧') :
    let L := DerivedCategory.Q.obj (smoothRelativeCotangentOnCech h hB hS b a k e)
    let L' := DerivedCategory.Q.obj (smoothRelativeCotangentOnCech h hB hS b' a' k' e')
    let A := (derivedPullbackDirectImageAdjunction.{1} R B ε).derivedAdj
    let A' := (derivedPullbackDirectImageAdjunction.{1} R' B' ε').derivedAdj

    let H := ringedToposTotalLeftPullback R R' η
    let t := Ringed (smoothAtlasCechMap h hB hS b a k e)
    let t' := Ringed (smoothAtlasCechMap h hB hS b' a' k' e')
    let T := Str (representedSmoothCech Z hB a)
    let T₀ := Str (representedSmoothCech (schemeStack S) hS b)
    let T₀' := Str (representedSmoothCech (schemeStack S) hS b')
    let D₀ := ringedToposTotalLeftPullback T B F
    let D₁ := ringedToposTotalLeftPullback _ B' F'
    let R₀ := unboundedTotalDirectImage ε
    let R₁ := unboundedTotalDirectImage ε'
    let c := DerivedCategory.Q.map (smoothRelativeCotangentOnCech.toCotangent h hB hS b a k e)
    let c' := DerivedCategory.Q.map (smoothRelativeCotangentOnCech.toCotangent h hB hS b' a' k' e')
    let i := RingedToposMorphism.inverseImageCompositionComparison t.geometric F.geometric
    let i' := RingedToposMorphism.inverseImageCompositionComparison t'.geometric F'.geometric
    let κ := ringedToposCotangentMap t.structureMap (t.comp F).structureMap F (i.inv.app T₀)
      (by exact (CategoryTheory.Iso.inv_hom_id_app_assoc i T₀ _).symm)
    let κ' := ringedToposCotangentMap t'.structureMap (t'.comp F').structureMap F' (i'.inv.app T₀')
      (by exact (CategoryTheory.Iso.inv_hom_id_app_assoc i' T₀' _).symm)
    let m := ringedToposCotangentDescendedMap ε ε' η p (Ringed q) F F' w d
    ∀ (l : JX ≅ R₀.obj (ringedToposCotangentComplex.{1} (t.comp F)))
      (l' : JY ≅ R₁.obj (ringedToposCotangentComplex.{1} (t'.comp F')))
      (n : H.obj JX ⟶ JY)
      (_ : IsIso (A'.unit.app (H.obj P))) (_ : IsIso (A'.unit.app (H.obj P')))
      (_ : IsIso (A.counit.app ((D₀.obj L)⟦(1 : ℤ)⟧)))
      (hx : K₀ = R₀.obj (D₀.obj L)) (hy : L₀ = R₁.obj (D₁.obj L')),
      x ≫ l.hom = eqToHom hx ≫ R₀.map (D₀.map c ≫ κ) →
      y ≫ l'.hom = eqToHom hy ≫ R₁.map (D₁.map c' ≫ κ') →
      (∀ (F₂ : RingedToposMorphism T B') (q₂ : RingedToposMorphism T T)
        (d₂ : RingedToposMorphism.Iso (F.comp p) (q₂.comp F₂))
        (l₂ : JY ⟶ R₁.obj (ringedToposCotangentComplex.{1} (t.comp F₂))),
        HEq F' F₂ → HEq (Ringed q) q₂ → HEq d d₂ → HEq l'.hom l₂ →
        ∃ iq : RingedToposMorphism.Iso q₂ (RingedToposMorphism.id _),
          let σ := ringedToposIsoSymm (d₂.trans ((ringedToposCompWhiskerFirstIso iq F₂).trans
            (RingedToposMorphism.leftUnitor F₂)))
          let δ := (RingedToposMorphism.associator t F p).trans
            (ringedToposIsoSymm ((RingedToposMorphism.leftUnitor (t.comp F₂)).trans
              (ringedToposCompWhiskerSecondIso t σ)))
          n ≫ l₂ = H.map l.hom ≫ ringedToposCotangentDescendedMap ε ε' η p
            (RingedToposMorphism.id T₀) (t.comp F) (t.comp F₂) w δ) →
      ∃ j : L₀⟦(1 : ℤ)⟧ ⟶ (H.obj P)⟦(1 : ℤ)⟧,
        Triangle.mk (H.map o) ((H.map z ≫ m) ≫ β) j ∈ distTriang _ ∧
        j ≫ (H.map r ≫ n)⟦(1 : ℤ)⟧' = -y⟦(1 : ℤ)⟧' := by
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

  intro L L' A A' H t t' T T₀ T₀' D₀ D₁ R₀ R₁ c c' i i' κ κ' m l l' n hP hP' hM hx hy h₁ h₂ hn
  obtain ⟨iq,hq⟩ := hn F' _ d l'.hom HEq.rfl HEq.rfl HEq.rfl HEq.rfl
  obtain ⟨j,hj,he⟩ := bigJFixed_ringed_source ε ε' η p _ F F' w d iq t c K₀ L₀ α β hα hβ
    l l' x y r z o v ht hv hP hP' hM hx hy h₁ h₂
  refine ⟨j,hj,?_⟩
  dsimp only at hq
  rw [← Category.assoc (H.map l.hom), ← hq, Category.assoc n, l'.hom_inv_id, Category.comp_id] at he
  exact he
end HodgeAtoms.Stack
