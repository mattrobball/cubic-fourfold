module

import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.vertex_aug

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.lisse_etale_relative_cotangent_public.representedSmoothCech
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquareGenerators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.simplicial_space_etale_site_reindex
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_site.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_site
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_base_change
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_equalizer_locus
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.simplicial_space_etale_site_reindex
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_etale_augmentation_restrictions
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.isEtaleSpaceHom_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquareLocalFactor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquareAtlasTriangle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composite_section_pair_locally_injective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composite_section_pair_naturality.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composite_section_pair_postcomposition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_section_pair_fibre_chart

import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquareLiftPasting
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.doubling.DoubleCechAgrees
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.doubling.DoubleCechAgrees
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.semi_simplex_double
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.section_restrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square.lift_identification
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.homotopy_reindex_square_components.api
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition.homOfStrongTrans_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.degreeRestrictionSectionPair.api

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory Bicategory Opposite Limits
open AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u v w uI vI
universe u₁ v₁ w₁

private theorem doubleCechNatTrans_ext_of_representables {C : Type w₁} [Category.{w₁} C]
    (J : GrothendieckTopology C) {D : Type u₁} [Category.{v₁} D]
    [HasWeakSheafify J (Type w₁)] {L L' : Sheaf J (Type w₁) ⥤ D}
    {R : D ⥤ Sheaf J (Type w₁)} (adj : L ⊣ R) (φ ψ : L ⟶ L')
    (h : ∀ V : C, φ.app ((presheafToSheaf J (Type w₁)).obj (yoneda.obj V)) =
      ψ.app ((presheafToSheaf J (Type w₁)).obj (yoneda.obj V))) : φ = ψ := by
  ext F
  apply (adj.homEquiv _ _).injective
  have key : ∀ (V : C) (f : (presheafToSheaf J (Type w₁)).obj (yoneda.obj V) ⟶ F),
      f ≫ adj.homEquiv _ _ (φ.app F) = f ≫ adj.homEquiv _ _ (ψ.app F) := by
    intro V f
    rw [← Adjunction.homEquiv_naturality_left, ← Adjunction.homEquiv_naturality_left,
      φ.naturality, ψ.naturality, h]
  apply ObjectProperty.hom_ext
  ext V x
  let a := sheafificationAdjunction J (Type w₁)
  let f := (a.homEquiv (yoneda.obj V.unop) F).symm (yonedaEquiv.symm x)
  have hf : a.homEquiv (yoneda.obj V.unop) F f = yonedaEquiv.symm x := Equiv.apply_symm_apply _ _
  have hk := congrArg (fun m => yonedaEquiv (a.homEquiv _ _ m)) (key V.unop f)
  simp only [Adjunction.homEquiv_naturality_right, hf] at hk
  simpa [yonedaEquiv] using hk

section Square

variable {X : StackInGroupoids.{u}} (hX : IsAlgebraicStack X)
  (a : SmoothAtlas X.toSchPseudofunctor)
  (G : SemiSimplexCategory ⥤ SemiSimplexCategory)

attribute [local instance] CategoryTheory.uliftCategory
open SimplicialSpaceEtaleSite (pullbackFunctor pullbackObj reindexFunctor)
local notation "Dg" => representedSmoothCech X hX a
local notation "TotalSite" => SimplicialSpaceEtaleSite (G.op ⋙ Dg)
local notation "Etale" => AlgebraicSpaceEtaleObject X.toSchPseudofunctor
local notation "IdX" => (𝟙 X.toSchPseudofunctor)
local notation "IdRep" => (stackIdentity_isRepresentable X)
set_option quotPrecheck false in
local notation "SquareProjection" p:arg U:arg =>
  (show (SimplicialSpaceEtaleSite.pullbackObj p U).obj.left ⟶ (U).obj.left from
    ObjectProperty.homMk (pullback.snd ((p).app (U).obj.right).hom (U).obj.hom.hom))
set_option quotPrecheck false in
local notation "LocusAt(" V ", " k ", " l ", " T ", " x ")" =>
  (∃ h : (k).liftedMap.hom.app (T) (x) = (l).liftedMap.hom.app (T) (x),
    ((((k).comparison.symm ≪≫ (l).comparison).hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨x⟩⟩) =
      ((V).v.app ⟨T⟩).toFunctor.map (Pseudofunctor.ofPresheaf.homMk (X := T) h))

set_option backward.isDefEq.respectTransparency false in
private theorem doubleCech_equalize_lifts
    (p : Dg ⟶ G.op ⋙ Dg)
    {U : TotalSite} {V : Etale} {B : SimplicialSpaceEtaleSite Dg}
    (r : B ⟶ (pullbackFunctor p).obj U)
    (k l : relativeCechEtaleLift hX IdX IdRep a ((reindexFunctor G Dg).obj U) V)
    (he : ∀ (T : Scheme.{u}ᵒᵖ) (x : B.obj.left.obj.obj T)
      (z : ((reindexFunctor G Dg).obj U).obj.left.obj.obj T),
      HEq z ((r.hom.left ≫ SquareProjection p U).hom.app T x) →
        LocusAt(V, k, l, T, z)) :
    ∃ (U₀ : TotalSite) (j : U₀ ⟶ U) (r₀ : B ⟶ (pullbackFunctor p).obj U₀),
      r₀ ≫ (pullbackFunctor p).map j = r ∧
      (relativeCechEtalePullbackRepresentable hX IdX IdRep a V).map
        ((reindexFunctor G Dg).map j).op k =
      (relativeCechEtalePullbackRepresentable hX IdX IdRep a V).map
        ((reindexFunctor G Dg).map j).op l := by
  obtain ⟨Z, i, hi, hz, huniv⟩ := chartEqualizerLocus V k.liftedMap l.liftedMap
    (k.comparison.symm ≪≫ l.comparison)
  obtain ⟨g, hg, -⟩ := huniv (r.hom.left ≫ SquareProjection p U)
    (fun T x => he T x _ HEq.rfl)
  let U₀ : TotalSite := ⟨⟨Z, U.obj.right, i ≫ U.obj.hom⟩,
    isEtaleSpaceHom_comp i U.obj.hom hi U.property⟩
  let j : U₀ ⟶ U := ObjectProperty.homMk
    { left := i, right := 𝟙 U.obj.right
      w := by
        rw [Functor.id_map, CategoryTheory.Functor.map_id, Category.comp_id]; rfl }
  let π := (p.app U.obj.right).hom
  let t := r.hom.left.hom ≫ pullback.fst π U.obj.hom.hom
  have hgi : g.hom ≫ i.hom = r.hom.left.hom ≫ pullback.snd π U.obj.hom.hom :=
    congrArg InducedCategory.Hom.hom hg
  have ht : t ≫ π = g.hom ≫ (i.hom ≫ U.obj.hom.hom) := by
    rw [← Category.assoc g.hom, hgi, Category.assoc, pullback.condition]
    exact (Category.assoc _ _ _).symm
  let r₀ : B ⟶ (pullbackFunctor p).obj U₀ := ObjectProperty.homMk
    { left := ObjectProperty.homMk (pullback.lift t g.hom ht)
      right := r.hom.right
      w := by
        apply ObjectProperty.hom_ext
        exact (pullback.lift_fst t g.hom ht).trans (congrArg InducedCategory.Hom.hom r.hom.w) }
  refine ⟨U₀, j, r₀, ?_, liftLocusRestrict hX IdX IdRep a ((reindexFunctor G Dg).map j) k l hz⟩
  let u := SimplicialSpaceEtaleSite.pullbackFunctor p
  apply ObjectProperty.hom_ext
  apply CommaMorphism.ext
  · apply ObjectProperty.hom_ext
    change r₀.hom.left.hom ≫ (u.map j).hom.left.hom = r.hom.left.hom
    apply pullback.hom_ext
    · have hj : (u.map j).hom.left.hom ≫ pullback.fst π U.obj.hom.hom =
          pullback.fst π U₀.obj.hom.hom := by
        have hw : (u.map j).hom.left ≫ ((pullbackFunctor p).obj U).obj.hom =
            ((pullbackFunctor p).obj U₀).obj.hom ≫ (Dg).map (𝟙 U.obj.right) := (u.map j).hom.w
        have hmap := (Dg).map_id U.obj.right
        exact congrArg InducedCategory.Hom.hom (hw.trans
          ((congrArg (((pullbackFunctor p).obj U₀).obj.hom ≫ ·) hmap).trans (Category.comp_id _)))
      rw [Category.assoc]
      refine (congrArg (r₀.hom.left.hom ≫ ·) hj).trans ?_
      exact pullback.lift_fst t g.hom ht
    · rw [Category.assoc, SimplicialSpaceEtaleSite.pullbackFunctor_map_left_snd p j,
        ← Category.assoc]
      exact (congrArg (· ≫ i.hom) (pullback.lift_snd t g.hom ht)).trans hgi
  · exact Category.comp_id r.hom.right


local notation "AugNat" => relativeCechEtaleAugmentationNaturality hX IdX IdRep a
local notation "Lift" => relativeCechEtalePullbackRepresentable hX IdX IdRep a

set_option backward.isDefEq.respectTransparency false in
private theorem repeatedVertex_locus
    {U B : SimplicialSpaceEtaleSite Dg} {V : Etale} (r s : B ⟶ U)
    (k : relativeCechEtaleLift hX IdX IdRep a U V)
    (T : Scheme.{u}ᵒᵖ) (x : B.obj.left.obj.obj T)
    (he : r.hom.left.hom.app T x = s.hom.left.hom.app T x)
    (hc : HEq (((AugNat r).hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨x⟩⟩)
      (((AugNat s).hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨x⟩⟩)) :
    LocusAt(V, (Lift V).map r.op k, (Lift V).map s.op k, T, x) := by
  let l := (Lift V).map r.op k
  let m := (Lift V).map s.op k
  let A := relativeCechEtaleObjectAugmentation hX IdX IdRep a U
  let B' := relativeCechEtaleObjectAugmentation hX IdX IdRep a B
  have comp (y z : U.obj.left.obj.obj T) (e : y = z)
      (p : (B'.app ⟨T⟩).toFunctor.obj ⟨⟨x⟩⟩ ⟶ (A.app ⟨T⟩).toFunctor.obj ⟨⟨y⟩⟩)
      (q : (B'.app ⟨T⟩).toFunctor.obj ⟨⟨x⟩⟩ ⟶ (A.app ⟨T⟩).toFunctor.obj ⟨⟨z⟩⟩)
      (hpq : HEq p q) :
      HEq (p ≫ (k.comparison.hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨y⟩⟩)
        (q ≫ (k.comparison.hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨z⟩⟩) := by
    subst z
    rw [eq_of_heq hpq]
  have h := (heq_of_eq (relativeCechEtaleLiftRestrict_app hX IdX IdRep a r (AugNat r) k ⟨T⟩ x)).trans
    ((comp _ _ he _ _ hc).trans
      (heq_of_eq (relativeCechEtaleLiftRestrict_app hX IdX IdRep a s (AugNat s) k ⟨T⟩ x).symm))
  refine (liftLocusPoint V T (l.liftedMap.hom.app T x) (m.liftedMap.hom.app T x) (𝟙 _)
    ((l.comparison.hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨x⟩⟩)
    ((l.comparison.inv.as.app ⟨T⟩).toNatTrans.app ⟨⟨x⟩⟩)
    ((m.comparison.hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨x⟩⟩)
    (congrArg (fun g => (g.as.app ⟨T⟩).toNatTrans.app ⟨⟨x⟩⟩) l.comparison.inv_hom_id)).mpr
      ⟨congrArg (k.liftedMap.hom.app T) he, ?_⟩
  rw [Category.id_comp, Category.id_comp]
  exact h

local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)


set_option backward.isDefEq.respectTransparency false in
private theorem doubleCech_left_eq {U : SimplicialSpaceEtaleSite Dg}
    {W : SimplicialSpaceEtaleSite (semiSimplexDoubleFunctor.op ⋙ Dg)}
    (δ : Dg ⟶ semiSimplexDoubleFunctor.op ⋙ Dg) (s : U ⟶ (pullbackFunctor δ).obj W) :
    ∀ {τ : semiSimplexDoubleFunctor.op ⋙ Dg ⟶ Dg}
        {θ : 𝟭 SemiSimplexCategory ⟶ semiSimplexDoubleFunctor}
        (hτ : ∀ n, τ.app n = (representedSmoothCech X hX a).map (θ.app n.unop).op)
        (m : W ⟶ (pullbackFunctor τ).obj U)
        (c : pullbackFunctor τ ⋙ pullbackFunctor δ ≅ 𝟭 (SimplicialSpaceEtaleSite Dg))
        (hc : ∀ E, (c.hom.app E).hom.right = 𝟙 E.obj.right ∧
          (c.hom.app E).hom.left.hom =
            pullback.snd (δ.app E.obj.right).hom ((pullbackFunctor τ).obj E).obj.hom.hom ≫
              pullback.snd (τ.app E.obj.right).hom E.obj.hom.hom)
        (hs : s ≫ (pullbackFunctor δ).map m = c.inv.app U)
        (μ : (reindexFunctor semiSimplexDoubleFunctor Dg).obj W ⟶ U)
        (hμ : μ = (reindexFunctor semiSimplexDoubleFunctor Dg).map m ≫
          (SimplicialSpaceEtaleSite.pullbackReindexSquareNatTrans semiSimplexDoubleFunctor Dg
            θ τ hτ).app U)
        (T : Scheme.{u}ᵒᵖ) (x : U.obj.left.obj.obj T)
        (z : ((reindexFunctor semiSimplexDoubleFunctor Dg).obj W).obj.left.obj.obj T)
        (hz : HEq z ((s.hom.left ≫ SquareProjection δ W).hom.app T x)),
        μ.hom.left.hom.app T z = x := by
      intro τ θ hτ m c hc hs μ hμ T x z hz
      have hz' : z = (s.hom.left ≫ SquareProjection δ W).hom.app T x := eq_of_heq hz
      have hleftμ : μ.hom.left.hom =
          (m.hom.left ≫ SimplicialSpaceEtaleSite.pullbackProj τ U).hom := by
        rw [hμ]
        exact congrArg (fun q => q.hom)
          (eq_of_heq (SimplicialSpaceEtaleSite.reindexSquare_comp_hom_left
            semiSimplexDoubleFunctor Dg θ τ hτ m))
      have hsapp : ((pullbackFunctor δ).map m).hom.left.hom.app T (s.hom.left.hom.app T x) =
          (c.inv.app U).hom.left.hom.app T x :=
        congrArg (fun q => q.app T x) (congrArg (fun q => q.hom.left.hom) hs)
      calc μ.hom.left.hom.app T z
          = (pullback.snd (τ.app U.obj.right).hom U.obj.hom.hom).app T
              (m.hom.left.hom.app T z) := by
            rw [SimplicialSpaceEtaleSite.pullbackProj_def] at hleftμ
            exact congrArg (fun q => q.app T z) hleftμ
        _ = (pullback.snd (τ.app U.obj.right).hom U.obj.hom.hom).app T
              (m.hom.left.hom.app T
                ((pullback.snd (δ.app W.obj.right).hom W.obj.hom.hom).app T
                  (s.hom.left.hom.app T x))) :=
            congrArg (fun t => (pullback.snd (τ.app U.obj.right).hom U.obj.hom.hom).app T
              (m.hom.left.hom.app T t)) hz'
        _ = (pullback.snd (τ.app U.obj.right).hom U.obj.hom.hom).app T
              ((pullback.snd (δ.app U.obj.right).hom ((pullbackFunctor τ).obj U).obj.hom.hom).app T
                (((pullbackFunctor δ).map m).hom.left.hom.app T (s.hom.left.hom.app T x))) :=
            congrArg (fun t => (pullback.snd (τ.app U.obj.right).hom U.obj.hom.hom).app T t)
              (congrArg (fun q => q.app T (s.hom.left.hom.app T x))
                (SimplicialSpaceEtaleSite.pullbackFunctor_map_left_snd δ m).symm)
        _ = (c.hom.app U).hom.left.hom.app T
              (((pullbackFunctor δ).map m).hom.left.hom.app T (s.hom.left.hom.app T x)) :=
            congrArg (fun q => q.app T
              (((pullbackFunctor δ).map m).hom.left.hom.app T (s.hom.left.hom.app T x)))
              (hc U).2.symm
        _ = (c.hom.app U).hom.left.hom.app T ((c.inv.app U).hom.left.hom.app T x) :=
            congrArg _ hsapp
        _ = x :=
            congrArg (fun q => q.app T x)
              (congrArg (fun q => q.hom.left.hom) (Iso.inv_hom_id_app c U))

set_option backward.isDefEq.respectTransparency false in
private theorem doubleCech_right_vertex {U : SimplicialSpaceEtaleSite Dg}
    {W : SimplicialSpaceEtaleSite (semiSimplexDoubleFunctor.op ⋙ Dg)} :
    ∀ {τ : semiSimplexDoubleFunctor.op ⋙ Dg ⟶ Dg}
        {θ : 𝟭 SemiSimplexCategory ⟶ semiSimplexDoubleFunctor}
        (hτ : ∀ n, τ.app n = (representedSmoothCech X hX a).map (θ.app n.unop).op)
        (hθ : ∀ i, Prod.fst ((semiSimplexDoubleIdx W.obj.right.unop).symm
          (semiSimplexVertexMap (θ.app W.obj.right.unop) i)) = i)
        (m : W ⟶ (pullbackFunctor τ).obj U)
        (μ : (reindexFunctor semiSimplexDoubleFunctor Dg).obj W ⟶ U)
        (hμ : μ = (reindexFunctor semiSimplexDoubleFunctor Dg).map m ≫
          (SimplicialSpaceEtaleSite.pullbackReindexSquareNatTrans semiSimplexDoubleFunctor Dg
            θ τ hτ).app U),
        (Prod.fst ∘ ⇑(semiSimplexDoubleIdx W.obj.right.unop).symm) ∘
            semiSimplexVertexMap μ.hom.right.unop =
          semiSimplexVertexMap m.hom.right.unop := by
      intro τ θ hτ hθ m μ hμ
      have hμr : μ.hom.right.unop = m.hom.right.unop ≫ θ.app W.obj.right.unop := by
        rw [hμ]
        have h := congrArg Quiver.Hom.unop
          (eq_of_heq (SimplicialSpaceEtaleSite.reindexSquare_comp_hom_right
            semiSimplexDoubleFunctor Dg θ τ hτ m))
        exact h
      have hvcomp : ∀ {X Y Z : SemiSimplexCategory} (a : X ⟶ Y) (b : Y ⟶ Z)
          (i : Fin (X.len + 1)),
          semiSimplexVertexMap (a ≫ b) i = semiSimplexVertexMap b (semiSimplexVertexMap a i) :=
        fun a b i => CategoryTheory.Functor.map_comp_apply
          (SemiSimplexCategory.toSimplexCategory ⋙ forget SimplexCategory) a b i
      funext i
      show Prod.fst ((semiSimplexDoubleIdx W.obj.right.unop).symm
        (semiSimplexVertexMap μ.hom.right.unop i)) = semiSimplexVertexMap m.hom.right.unop i
      rw [hμr, hvcomp]
      exact hθ _

set_option backward.isDefEq.respectTransparency false in
private theorem doubleCech_right_eq {U : SimplicialSpaceEtaleSite Dg}
    {W : SimplicialSpaceEtaleSite (semiSimplexDoubleFunctor.op ⋙ Dg)}
    (δ : Dg ⟶ semiSimplexDoubleFunctor.op ⋙ Dg) (s : U ⟶ (pullbackFunctor δ).obj W) :
    ∀ {τ : semiSimplexDoubleFunctor.op ⋙ Dg ⟶ Dg}
        (m : W ⟶ (pullbackFunctor τ).obj U)
        (c : pullbackFunctor τ ⋙ pullbackFunctor δ ≅ 𝟭 (SimplicialSpaceEtaleSite Dg))
        (hc : ∀ E, (c.hom.app E).hom.right = 𝟙 E.obj.right ∧
          (c.hom.app E).hom.left.hom =
            pullback.snd (δ.app E.obj.right).hom ((pullbackFunctor τ).obj E).obj.hom.hom ≫
              pullback.snd (τ.app E.obj.right).hom E.obj.hom.hom)
        (hs : s ≫ (pullbackFunctor δ).map m = c.inv.app U),
        s.hom.right ≫ m.hom.right = 𝟙 U.obj.right := by
      intro τ m c hc hs
      have h2 : (c.inv.app U).hom.right = 𝟙 U.obj.right :=
        (Category.comp_id _).symm.trans
          ((congrArg (fun q => (c.inv.app U).hom.right ≫ q) (hc U).1.symm).trans
            (congrArg (fun q => q.hom.right) (Iso.inv_hom_id_app c U)))
      have h3 : s.hom.right ≫ m.hom.right = s.hom.right ≫ ((pullbackFunctor δ).map m).hom.right :=
        congrArg (fun q => s.hom.right ≫ q) (pullbackFunctor_map_right δ m).symm
      exact h3.trans ((congrArg (fun q => q.hom.right) hs).trans h2)


set_option backward.isDefEq.respectTransparency false in
private theorem doubleCech_right_unop {U : SimplicialSpaceEtaleSite Dg}
    {W : SimplicialSpaceEtaleSite (semiSimplexDoubleFunctor.op ⋙ Dg)}
    (δ : Dg ⟶ semiSimplexDoubleFunctor.op ⋙ Dg) (s : U ⟶ (pullbackFunctor δ).obj W)
    {τ₁ τ₂ : semiSimplexDoubleFunctor.op ⋙ Dg ⟶ Dg}
    (m₁ : W ⟶ (pullbackFunctor τ₁).obj U) (m₂ : W ⟶ (pullbackFunctor τ₂).obj U)
    (c₁ : pullbackFunctor τ₁ ⋙ pullbackFunctor δ ≅ 𝟭 (SimplicialSpaceEtaleSite Dg))
    (c₂ : pullbackFunctor τ₂ ⋙ pullbackFunctor δ ≅ 𝟭 (SimplicialSpaceEtaleSite Dg))
    (hc₁ : ∀ E, (c₁.hom.app E).hom.right = 𝟙 E.obj.right ∧
      (c₁.hom.app E).hom.left.hom =
        pullback.snd (δ.app E.obj.right).hom ((pullbackFunctor τ₁).obj E).obj.hom.hom ≫
          pullback.snd (τ₁.app E.obj.right).hom E.obj.hom.hom)
    (hc₂ : ∀ E, (c₂.hom.app E).hom.right = 𝟙 E.obj.right ∧
      (c₂.hom.app E).hom.left.hom =
        pullback.snd (δ.app E.obj.right).hom ((pullbackFunctor τ₂).obj E).obj.hom.hom ≫
          pullback.snd (τ₂.app E.obj.right).hom E.obj.hom.hom)
    (hs₁ : s ≫ (pullbackFunctor δ).map m₁ = c₁.inv.app U)
    (hs₂ : s ≫ (pullbackFunctor δ).map m₂ = c₂.inv.app U) :
    m₁.hom.right.unop = m₂.hom.right.unop := by
  have e₁ := congrArg Quiver.Hom.unop (doubleCech_right_eq hX a δ s m₁ c₁ hc₁ hs₁)
  have e₂ := congrArg Quiver.Hom.unop (doubleCech_right_eq hX a δ s m₂ c₂ hc₂ hs₂)
  exact (cancel_mono s.hom.right.unop).1 (e₁.trans e₂.symm)

set_option backward.isDefEq.respectTransparency false in
private theorem doubleCech_augmentation_heq {U : SimplicialSpaceEtaleSite Dg}
    {W : SimplicialSpaceEtaleSite (semiSimplexDoubleFunctor.op ⋙ Dg)}
    (δ : Dg ⟶ semiSimplexDoubleFunctor.op ⋙ Dg) (s : U ⟶ (pullbackFunctor δ).obj W)
    (hδ : ∀ n, (δ.app n).hom = homOfStrongTrans
      (((relativeCechAlgebraicSpaceModels hX IdX IdRep a n).1.2).inv ≫
        relativeCechReindex.{u+1,u,u,u+1} (Prod.fst ∘ (semiSimplexDoubleIdx n.unop).symm) IdX a.map ≫
        ((relativeCechAlgebraicSpaceModels hX IdX IdRep a
          (semiSimplexDoubleFunctor.op.obj n)).1.2).hom))
    (μ₁ μ₂ : (reindexFunctor semiSimplexDoubleFunctor Dg).obj W ⟶ U)
    (T : Scheme.{u}ᵒᵖ) (x : U.obj.left.obj.obj T)
    (z : ((reindexFunctor semiSimplexDoubleFunctor Dg).obj W).obj.left.obj.obj T)
    (hz : HEq z ((s.hom.left ≫ SquareProjection δ W).hom.app T x))
    (hleft : μ₁.hom.left.hom.app T z = μ₂.hom.left.hom.app T z)
    (hqeq : (Prod.fst ∘ ⇑(semiSimplexDoubleIdx W.obj.right.unop).symm) ∘
        semiSimplexVertexMap μ₁.hom.right.unop =
      (Prod.fst ∘ ⇑(semiSimplexDoubleIdx W.obj.right.unop).symm) ∘
        semiSimplexVertexMap μ₂.hom.right.unop) :
    HEq (((AugNat μ₁).hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨z⟩⟩)
      (((AugNat μ₂).hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨z⟩⟩) := by
  have hz' : z = (s.hom.left ≫ SquareProjection δ W).hom.app T x := eq_of_heq hz
  let Bd := (reindexFunctor semiSimplexDoubleFunctor Dg).obj W
  let q : Fin (Bd.obj.right.unop.len + 1) → Fin (W.obj.right.unop.len + 1) :=
    Prod.fst ∘ ⇑(semiSimplexDoubleIdx W.obj.right.unop).symm
  let y : ((representedSmoothCech X hX a).obj W.obj.right).obj.obj T :=
    (s.hom.left.hom ≫ pullback.fst (δ.app W.obj.right).hom W.obj.hom.hom).app T x
  let w : (relativeCechLevel.{u+1,u,u,u+1} (Fin (W.obj.right.unop.len + 1)) IdX a.map).obj ⟨T⟩ :=
    (((relativeCechAlgebraicSpaceModels hX IdX IdRep a W.obj.right).1.2.inv).app ⟨T⟩).toFunctor.obj ⟨⟨y⟩⟩
  let Edouble := (relativeCechAlgebraicSpaceModels hX IdX IdRep a Bd.obj.right).1.2
  have hpoint : (δ.app W.obj.right).hom.app T y = Bd.obj.hom.hom.app T z := by
    rw [hz']
    exact congrArg (fun q => q.app T (s.hom.left.hom.app T x))
      (Limits.pullback.condition (f := (δ.app W.obj.right).hom) (g := W.obj.hom.hom))
  have h1 : (δ.app W.obj.right).hom.app T y =
      Pseudofunctor.ofPresheaf.objEquiv T
        ((((relativeCechAlgebraicSpaceModels hX IdX IdRep a
          (semiSimplexDoubleFunctor.op.obj W.obj.right)).1.2.hom).app ⟨T⟩).toFunctor.obj
          (((relativeCechReindex.{u+1,u,u,u+1} q IdX a.map).app ⟨T⟩).toFunctor.obj w)) :=
    (congrFun (congrArg (fun m => m.app T) (hδ W.obj.right)) y).trans
      (homOfStrongTrans_app _ T y)
  have hobj : ((Edouble.hom).app ⟨T⟩).toFunctor.obj
        (((relativeCechReindex.{u+1,u,u,u+1} q IdX a.map).app ⟨T⟩).toFunctor.obj w) =
      ⟨⟨Bd.obj.hom.hom.app T z⟩⟩ :=
    ((Equiv.symm_apply_eq _).2 (hpoint.symm.trans h1)).symm
  let d0 : ((relativeCechReindex.{u+1,u,u,u+1} q IdX a.map).app ⟨T⟩).toFunctor.obj w ≅
      ((Edouble.inv).app ⟨T⟩).toFunctor.obj
        (((Edouble.hom).app ⟨T⟩).toFunctor.obj
          (((relativeCechReindex.{u+1,u,u,u+1} q IdX a.map).app ⟨T⟩).toFunctor.obj w)) :=
    { hom := (Edouble.unit.hom.as.app ⟨T⟩).toNatTrans.app _
      inv := (Edouble.unit.inv.as.app ⟨T⟩).toNatTrans.app _
      hom_inv_id := by
        exact congrArg (fun η => (η.as.app ⟨T⟩).toNatTrans.app
          (((relativeCechReindex.{u+1,u,u,u+1} q IdX a.map).app ⟨T⟩).toFunctor.obj w))
          Edouble.unit.hom_inv_id
      inv_hom_id := by
        exact congrArg (fun η => (η.as.app ⟨T⟩).toNatTrans.app
          (((relativeCechReindex.{u+1,u,u,u+1} q IdX a.map).app ⟨T⟩).toFunctor.obj w))
          Edouble.unit.inv_hom_id }
  let d : ((relativeCechReindex.{u+1,u,u,u+1} q IdX a.map).app ⟨T⟩).toFunctor.obj w ≅
      (((relativeCechAlgebraicSpaceModels hX IdX IdRep a Bd.obj.right).1.2.inv).app ⟨T⟩).toFunctor.obj
        ⟨⟨Bd.obj.hom.hom.app T z⟩⟩ :=
    d0 ≪≫ eqToIso (congrArg ((Edouble.inv).app ⟨T⟩).toFunctor.obj hobj)
  exact repeatedVertex_augmentation hX a μ₁ μ₂ T z hleft q hqeq w d

set_option backward.isDefEq.respectTransparency false in
theorem doubleCech_augmentation_agree_of_models
    (hDM : IsDeligneMumford X)
    (δ : Dg ⟶ semiSimplexDoubleFunctor.op ⋙ Dg)
    (hp : δ ≫ semiSimplexDoubleMap₁ Dg = 𝟙 Dg)
    (hq : δ ≫ semiSimplexDoubleMap₂ Dg = 𝟙 Dg)
    (hδ : ∀ n, (δ.app n).hom = homOfStrongTrans
      (((relativeCechAlgebraicSpaceModels hX IdX IdRep a n).1.2).inv ≫
        relativeCechReindex.{u+1,u,u,u+1} (Prod.fst ∘ (semiSimplexDoubleIdx n.unop).symm) IdX a.map ≫
        ((relativeCechAlgebraicSpaceModels hX IdX IdRep a
          (semiSimplexDoubleFunctor.op.obj n)).1.2).hom)) :
    DoubleCechAgrees Dg δ hp hq (relativeCotangentAugmentation hX IdX IdRep a hDM) := by
  let c₁ := (exists_ringed_retraction_canonical (semiSimplexDoubleMap₁ Dg) δ hp).choose
  let e₁ := (exists_ringed_retraction_canonical (semiSimplexDoubleMap₁ Dg) δ hp).choose_spec.choose
  have hc₁ := (exists_ringed_retraction_canonical (semiSimplexDoubleMap₁ Dg) δ hp).choose_spec.choose_spec.1
  have he₁ := (exists_ringed_retraction_canonical (semiSimplexDoubleMap₁ Dg) δ hp).choose_spec.choose_spec.2
  let c₂ := (exists_ringed_retraction_canonical (semiSimplexDoubleMap₂ Dg) δ hq).choose
  let e₂ := (exists_ringed_retraction_canonical (semiSimplexDoubleMap₂ Dg) δ hq).choose_spec.choose
  have hc₂ := (exists_ringed_retraction_canonical (semiSimplexDoubleMap₂ Dg) δ hq).choose_spec.choose_spec.1
  have he₂ := (exists_ringed_retraction_canonical (semiSimplexDoubleMap₂ Dg) δ hq).choose_spec.choose_spec.2
  unfold DoubleCechAgrees
  show (relativeCotangentAugmentation hX IdX IdRep a hDM).geometric.L.whiskerLeft
        (e₁.toGeometricIso.alpha.inv ≫
          Functor.whiskerRight (SimplicialSpaceEtaleSite.reindexEtaNatTrans semiSimplexDoubleFunctor Dg
            semiSimplexDoubleTheta₁ (semiSimplexDoubleMap₁ Dg) (semiSimplexDoubleMap₁_app Dg))
            (Ringed δ).geometric.L) =
      (relativeCotangentAugmentation hX IdX IdRep a hDM).geometric.L.whiskerLeft
        (e₂.toGeometricIso.alpha.inv ≫
          Functor.whiskerRight (SimplicialSpaceEtaleSite.reindexEtaNatTrans semiSimplexDoubleFunctor Dg
            semiSimplexDoubleTheta₂ (semiSimplexDoubleMap₂ Dg) (semiSimplexDoubleMap₂_app Dg))
            (Ringed δ).geometric.L)
  refine doubleCechNatTrans_ext_of_representables (etaleTopology X.toSchPseudofunctor)
    (((relativeCotangentAugmentation hX IdX IdRep a hDM).comp
      (Sheaf.RingedToposMorphism.id (SimplicialSpaceEtaleSite.structureSheaf Dg))).geometric.adj) _ _ fun V => ?_
  let A' : Sheaf (SimplicialSpaceEtaleSite.topology Dg) (Type (u + 1)) :=
    (relativeCotangentAugmentation hX IdX IdRep a hDM).geometric.L.obj
      ((presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj (yoneda.obj V))
  let ident := relativeCechLiftIdentification hX IdX IdRep a hDM V
  apply ObjectProperty.hom_ext
  ext ⟨U⟩ x
  obtain ⟨k, rfl⟩ : ∃ k, ident.inv.app (op U) k = x :=
    ⟨ident.hom.app (op U) x, by
      exact congrArg (fun m => m.app (op U) x) ident.hom_inv_id⟩
  show ((e₁.toGeometricIso.alpha.inv.app A' ≫ (Ringed δ).geometric.L.map
        ((SimplicialSpaceEtaleSite.reindexEtaNatTrans semiSimplexDoubleFunctor Dg
          semiSimplexDoubleTheta₁ (semiSimplexDoubleMap₁ Dg) (semiSimplexDoubleMap₁_app Dg)).app A')).hom.app
          (op U) (ident.inv.app (op U) k)) =
      ((e₂.toGeometricIso.alpha.inv.app A' ≫ (Ringed δ).geometric.L.map
        ((SimplicialSpaceEtaleSite.reindexEtaNatTrans semiSimplexDoubleFunctor Dg
          semiSimplexDoubleTheta₂ (semiSimplexDoubleMap₂ Dg) (semiSimplexDoubleMap₂_app Dg)).app A')).hom.app
          (op U) (ident.inv.app (op U) k))
  obtain ⟨W, s, m₁, m₂, hs₁, hs₂⟩ :=
    reindexSection_common_refinement δ (c₁.inv.app U) (c₂.inv.app U)
  let μ₁ : (reindexFunctor semiSimplexDoubleFunctor Dg).obj W ⟶ U :=
    (reindexFunctor semiSimplexDoubleFunctor Dg).map m₁ ≫
      (SimplicialSpaceEtaleSite.pullbackReindexSquareNatTrans semiSimplexDoubleFunctor Dg
        semiSimplexDoubleTheta₁ (semiSimplexDoubleMap₁ Dg) (semiSimplexDoubleMap₁_app Dg)).app U
  let μ₂ : (reindexFunctor semiSimplexDoubleFunctor Dg).obj W ⟶ U :=
    (reindexFunctor semiSimplexDoubleFunctor Dg).map m₂ ≫
      (SimplicialSpaceEtaleSite.pullbackReindexSquareNatTrans semiSimplexDoubleFunctor Dg
        semiSimplexDoubleTheta₂ (semiSimplexDoubleMap₂ Dg) (semiSimplexDoubleMap₂_app Dg)).app U
  have he_point : ∀ (T : Scheme.{u}ᵒᵖ) (x : U.obj.left.obj.obj T)
      (z : ((reindexFunctor semiSimplexDoubleFunctor Dg).obj W).obj.left.obj.obj T),
      HEq z ((s.hom.left ≫ SquareProjection δ W).hom.app T x) →
        LocusAt(V, (Lift V).map μ₁.op k, (Lift V).map μ₂.op k, T, z) := by
    intro T x z hz
    have hleft : μ₁.hom.left.hom.app T z = μ₂.hom.left.hom.app T z :=
      (doubleCech_left_eq hX a δ s (semiSimplexDoubleMap₁_app Dg) m₁ c₁ hc₁ hs₁ μ₁ rfl T x z hz).trans
        (doubleCech_left_eq hX a δ s (semiSimplexDoubleMap₂_app Dg) m₂ c₂ hc₂ hs₂ μ₂ rfl T x z hz).symm
    have hmright : m₁.hom.right.unop = m₂.hom.right.unop :=
      doubleCech_right_unop hX a δ s m₁ m₂ c₁ c₂ hc₁ hc₂ hs₁ hs₂
    have hθ₁ : ∀ i, Prod.fst ((semiSimplexDoubleIdx W.obj.right.unop).symm
        (semiSimplexVertexMap (semiSimplexDoubleTheta₁.app W.obj.right.unop) i)) = i :=
      fun i => congrArg Prod.fst (congrFun (semiSimplexDoubleIdx_symm_theta₁ W.obj.right.unop) i)
    have hθ₂ : ∀ i, Prod.fst ((semiSimplexDoubleIdx W.obj.right.unop).symm
        (semiSimplexVertexMap (semiSimplexDoubleTheta₂.app W.obj.right.unop) i)) = i :=
      fun i => congrArg Prod.fst (congrFun (semiSimplexDoubleIdx_symm_theta₂ W.obj.right.unop) i)
    have hqeq : (Prod.fst ∘ ⇑(semiSimplexDoubleIdx W.obj.right.unop).symm) ∘
          semiSimplexVertexMap μ₁.hom.right.unop =
        (Prod.fst ∘ ⇑(semiSimplexDoubleIdx W.obj.right.unop).symm) ∘
          semiSimplexVertexMap μ₂.hom.right.unop := by
      have e₁ := doubleCech_right_vertex hX a (semiSimplexDoubleMap₁_app Dg) hθ₁ m₁ μ₁ rfl
      have e₂ := doubleCech_right_vertex hX a (semiSimplexDoubleMap₂_app Dg) hθ₂ m₂ μ₂ rfl
      exact e₁.trans ((congrArg semiSimplexVertexMap hmright).trans e₂.symm)
    have hc : HEq (((AugNat μ₁).hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨z⟩⟩)
        (((AugNat μ₂).hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨z⟩⟩) :=
      doubleCech_augmentation_heq hX a δ s hδ μ₁ μ₂ T x z hz hleft hqeq
    exact repeatedVertex_locus hX a μ₁ μ₂ k T z hleft hc
  obtain ⟨W₀, j, s₀, hs₀, hlift⟩ := doubleCech_equalize_lifts hX a semiSimplexDoubleFunctor δ s
    ((Lift V).map μ₁.op k) ((Lift V).map μ₂.op k) he_point
  have hs₁' : s₀ ≫ (pullbackFunctor δ).map (j ≫ m₁) = c₁.inv.app U := by
    rw [Functor.map_comp, ← Category.assoc, hs₀]
    exact hs₁
  have hs₂' : s₀ ≫ (pullbackFunctor δ).map (j ≫ m₂) = c₂.inv.app U := by
    rw [Functor.map_comp, ← Category.assoc, hs₀]
    exact hs₂
  rw [reindexSection_restrict semiSimplexDoubleFunctor semiSimplexDoubleTheta₁
    (semiSimplexDoubleMap₁ Dg) (semiSimplexDoubleMap₁_app Dg) δ c₁ e₁ he₁ A' U _ s₀ (j ≫ m₁) hs₁']
  rw [reindexSection_restrict semiSimplexDoubleFunctor semiSimplexDoubleTheta₂
    (semiSimplexDoubleMap₂ Dg) (semiSimplexDoubleMap₂_app Dg) δ c₂ e₂ he₂ A' U _ s₀ (j ≫ m₂) hs₂']
  have hA : A'.obj.map (((reindexFunctor semiSimplexDoubleFunctor Dg).map (j ≫ m₁) ≫
        (SimplicialSpaceEtaleSite.pullbackReindexSquareNatTrans semiSimplexDoubleFunctor Dg
          semiSimplexDoubleTheta₁ (semiSimplexDoubleMap₁ Dg) (semiSimplexDoubleMap₁_app Dg)).app U).op)
        (ident.inv.app (op U) k) =
      A'.obj.map (((reindexFunctor semiSimplexDoubleFunctor Dg).map (j ≫ m₂) ≫
        (SimplicialSpaceEtaleSite.pullbackReindexSquareNatTrans semiSimplexDoubleFunctor Dg
          semiSimplexDoubleTheta₂ (semiSimplexDoubleMap₂ Dg) (semiSimplexDoubleMap₂_app Dg)).app U).op)
        (ident.inv.app (op U) k) := by
    have hnat : ∀ {W' U' : SimplicialSpaceEtaleSite Dg} (f : W' ⟶ U') (t : (Lift V).obj (op U')),
        A'.obj.map f.op (ident.inv.app (op U') t) =
          ident.inv.app (op W') ((Lift V).map f.op t) :=
      fun f t => (ident.inv.naturality_apply f.op t).symm
    have hμ₁ : (reindexFunctor semiSimplexDoubleFunctor Dg).map (j ≫ m₁) ≫
          (SimplicialSpaceEtaleSite.pullbackReindexSquareNatTrans semiSimplexDoubleFunctor Dg
            semiSimplexDoubleTheta₁ (semiSimplexDoubleMap₁ Dg) (semiSimplexDoubleMap₁_app Dg)).app U =
        (reindexFunctor semiSimplexDoubleFunctor Dg).map j ≫ μ₁ := by
      show (reindexFunctor semiSimplexDoubleFunctor Dg).map (j ≫ m₁) ≫
          (SimplicialSpaceEtaleSite.pullbackReindexSquareNatTrans semiSimplexDoubleFunctor Dg
            semiSimplexDoubleTheta₁ (semiSimplexDoubleMap₁ Dg) (semiSimplexDoubleMap₁_app Dg)).app U =
        (reindexFunctor semiSimplexDoubleFunctor Dg).map j ≫
          ((reindexFunctor semiSimplexDoubleFunctor Dg).map m₁ ≫
            (SimplicialSpaceEtaleSite.pullbackReindexSquareNatTrans semiSimplexDoubleFunctor Dg
              semiSimplexDoubleTheta₁ (semiSimplexDoubleMap₁ Dg) (semiSimplexDoubleMap₁_app Dg)).app U)
      rw [Functor.map_comp, Category.assoc]
    have hμ₂ : (reindexFunctor semiSimplexDoubleFunctor Dg).map (j ≫ m₂) ≫
          (SimplicialSpaceEtaleSite.pullbackReindexSquareNatTrans semiSimplexDoubleFunctor Dg
            semiSimplexDoubleTheta₂ (semiSimplexDoubleMap₂ Dg) (semiSimplexDoubleMap₂_app Dg)).app U =
        (reindexFunctor semiSimplexDoubleFunctor Dg).map j ≫ μ₂ := by
      show (reindexFunctor semiSimplexDoubleFunctor Dg).map (j ≫ m₂) ≫
          (SimplicialSpaceEtaleSite.pullbackReindexSquareNatTrans semiSimplexDoubleFunctor Dg
            semiSimplexDoubleTheta₂ (semiSimplexDoubleMap₂ Dg) (semiSimplexDoubleMap₂_app Dg)).app U =
        (reindexFunctor semiSimplexDoubleFunctor Dg).map j ≫
          ((reindexFunctor semiSimplexDoubleFunctor Dg).map m₂ ≫
            (SimplicialSpaceEtaleSite.pullbackReindexSquareNatTrans semiSimplexDoubleFunctor Dg
              semiSimplexDoubleTheta₂ (semiSimplexDoubleMap₂ Dg) (semiSimplexDoubleMap₂_app Dg)).app U)
      rw [Functor.map_comp, Category.assoc]
    calc A'.obj.map (((reindexFunctor semiSimplexDoubleFunctor Dg).map (j ≫ m₁) ≫
            (SimplicialSpaceEtaleSite.pullbackReindexSquareNatTrans semiSimplexDoubleFunctor Dg
              semiSimplexDoubleTheta₁ (semiSimplexDoubleMap₁ Dg) (semiSimplexDoubleMap₁_app Dg)).app U).op)
          (ident.inv.app (op U) k)
        = A'.obj.map ((reindexFunctor semiSimplexDoubleFunctor Dg).map j).op
            (A'.obj.map μ₁.op (ident.inv.app (op U) k)) := by
          rw [hμ₁]
          exact CategoryTheory.Functor.map_comp_apply _ _ _ _
      _ = A'.obj.map ((reindexFunctor semiSimplexDoubleFunctor Dg).map j).op
            (ident.inv.app (op ((reindexFunctor semiSimplexDoubleFunctor Dg).obj W))
              ((Lift V).map μ₁.op k)) :=
          congrArg _ (hnat μ₁ k)
      _ = ident.inv.app (op ((reindexFunctor semiSimplexDoubleFunctor Dg).obj W₀))
            ((Lift V).map ((reindexFunctor semiSimplexDoubleFunctor Dg).map j).op
              ((Lift V).map μ₁.op k)) :=
          hnat ((reindexFunctor semiSimplexDoubleFunctor Dg).map j) ((Lift V).map μ₁.op k)
      _ = ident.inv.app (op ((reindexFunctor semiSimplexDoubleFunctor Dg).obj W₀))
            ((Lift V).map ((reindexFunctor semiSimplexDoubleFunctor Dg).map j).op
              ((Lift V).map μ₂.op k)) :=
          congrArg _ hlift
      _ = A'.obj.map ((reindexFunctor semiSimplexDoubleFunctor Dg).map j).op
            (ident.inv.app (op ((reindexFunctor semiSimplexDoubleFunctor Dg).obj W))
              ((Lift V).map μ₂.op k)) :=
          (hnat ((reindexFunctor semiSimplexDoubleFunctor Dg).map j) ((Lift V).map μ₂.op k)).symm
      _ = A'.obj.map ((reindexFunctor semiSimplexDoubleFunctor Dg).map j).op
            (A'.obj.map μ₂.op (ident.inv.app (op U) k)) :=
          congrArg _ (hnat μ₂ k).symm
      _ = A'.obj.map (((reindexFunctor semiSimplexDoubleFunctor Dg).map (j ≫ m₂) ≫
            (SimplicialSpaceEtaleSite.pullbackReindexSquareNatTrans semiSimplexDoubleFunctor Dg
              semiSimplexDoubleTheta₂ (semiSimplexDoubleMap₂ Dg) (semiSimplexDoubleMap₂_app Dg)).app U).op)
          (ident.inv.app (op U) k) := by
          rw [hμ₂]
          exact (CategoryTheory.Functor.map_comp_apply _ _ _ _).symm
  refine congrArg (fun z => ((Ringed δ).geometric.L.obj
      ((SimplicialSpaceEtaleSite.simplicialSpaceEtaleSiteReindexRinged semiSimplexDoubleFunctor Dg).geometric.L.obj A')).obj.map s₀.op
    (((Ringed δ).geometric.adj.unit.app
      ((SimplicialSpaceEtaleSite.simplicialSpaceEtaleSiteReindexRinged semiSimplexDoubleFunctor Dg).geometric.L.obj A')).hom.app
        (op W₀) (((SimplicialSpaceEtaleSite.simplicialSpaceEtaleSiteReindexInverseImageIso
          semiSimplexDoubleFunctor Dg).inv.app A').hom.app (op W₀) z))) hA

end Square
end HodgeAtoms.Stack
