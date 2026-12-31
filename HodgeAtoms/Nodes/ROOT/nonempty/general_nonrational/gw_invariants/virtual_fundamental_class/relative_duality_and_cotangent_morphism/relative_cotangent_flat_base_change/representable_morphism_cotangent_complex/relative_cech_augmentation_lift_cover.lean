module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_covering_public.degreeInclusion.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_descent_object
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_etale_augmentation
public import HodgeAtoms.Nodes.def.stack_layer.alg_space_pullback
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.degreeInclusionCocontinuous
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_sieve_mem_of_point_surj
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_lifts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_site.api
import HodgeAtoms.Nodes.def.stack_layer.of_alg_space.api
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_hom_is_etale
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.etale_precoverage_stable_base_change.points_lift_of_presheaf_isPullback
import Mathlib.CategoryTheory.Bicategory.Basic

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Limits Opposite AlgebraicGeometry
  CategoryTheory.Pseudofunctor
  TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

/-- A single chart pullback of a split lift is compatible with the relative Čech
augmentation. -/
private theorem relativeCechAugmentation_liftLocalCompat
    {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (F : StackInGroupoids.Hom X S) (hF : IsRepresentableWith (fun _ _ _ => True) F)
    (a : SmoothAtlas S.toSchPseudofunctor) (_hX : IsDeligneMumford X) :
    let D := strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) F a.map)
      (fun n => (relativeCechAlgebraicSpaceModels hS F hF a n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hS F hF a n).1.2)
    let Total := SimplicialSpaceEtaleSite D
    let deg (Z : Total) :=
      SimplicialSpaceEtaleSite.degreeInclusion D (ObjectProperty.FullSubcategory.obj Z).right
    ∀ {W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} {Z : Total}
      (p : relativeCechEtaleLift hS F hF a Z W)
      (σ : W.V ⟶ (ObjectProperty.FullSubcategory.obj Z).left)
      (_ : σ ≫ p.liftedMap = 𝟙 W.V)
      {B : AlgebraicSpaceEtaleObject
        (ofAlgSpace (D.obj (ObjectProperty.FullSubcategory.obj Z).right)).toSchPseudofunctor}
      (kTotal : (deg Z).obj B ⟶ Z)
      (kφ : B.V ⟶ (ObjectProperty.FullSubcategory.obj Z).left)
      (_ : kTotal.hom.left = kφ)
      {Y : Total} (_ : (deg Z).obj B ⟶ Y),
      let P : AlgSpace := ⟨pullback σ.hom kφ.hom,
        isAlgebraicSpace_pullback σ.hom kφ.hom W.V.property B.V.property
          (ObjectProperty.FullSubcategory.obj Z).left.property⟩
      let pW : P ⟶ W.V := ObjectProperty.homMk (pullback.fst σ.hom kφ.hom)
      ∃ s : P ⟶ (ObjectProperty.FullSubcategory.obj Y).left, Nonempty ((ofPresheafHom s.hom ≫
        relativeCechEtaleObjectAugmentation hS F hF a Y) ≅
        (ofPresheafHom pW.hom ≫ W.v)) := by
  classical
  intro D Total deg W Z p σ hs B kTotal kφ hleft Y r P pW
  let pB : P ⟶ B.V := ObjectProperty.homMk (pullback.snd σ.hom kφ.hom)
  have hB : (ObjectProperty.FullSubcategory.obj ((deg Z).obj B)).left = B.V := by
    simpa only [SimplicialSpaceEtaleSite.obj_eq] using
      SimplicialSpaceEtaleSite.degreeInclusion_obj_space (Y := D)
        (ObjectProperty.FullSubcategory.obj Z).right B
  refine ⟨pB ≫ eqToHom hB.symm ≫ r.hom.left, ?_⟩
  cases hB
  have hpb : IsPullback pW.hom pB.hom σ.hom kφ.hom :=
    IsPullback.of_hasPullback _ _
  let liftB := relativeCechEtaleLiftRestrict hS F hF a kTotal
    (relativeCechEtaleAugmentationNaturality hS F hF a kTotal)
    ⟨p.liftedMap, p.comparison⟩
  have hpbw : pW ≫ σ = pB ≫ kφ := by
    apply ObjectProperty.hom_ext
    exact hpb.w
  have hproj : pB ≫ liftB.1 = pW := by
    change pB ≫ (kTotal.hom.left ≫ p.liftedMap) = pW
    rw [hleft]
    calc
      pB ≫ (kφ ≫ p.liftedMap) = (pB ≫ kφ) ≫ p.liftedMap := by
        simp only [Category.assoc]
      _ = (pW ≫ σ) ≫ p.liftedMap := by rw [← hpbw]
      _ = pW := by rw [Category.assoc, hs, Category.comp_id]
  let η := relativeCechEtaleAugmentationNaturality hS F hF a r
  let hchain :
      ofPresheafHom (pB ≫ r.hom.left).hom ≫
          relativeCechEtaleObjectAugmentation hS F hF a Y ≅
        ofPresheafHom pW.hom ≫ W.v :=
    whiskerRightIso
        (show ofPresheafHom (pB.hom ≫ r.hom.left.hom) ≅
            ofPresheafHom pB.hom ≫ ofPresheafHom r.hom.left.hom from
          CategoryTheory.Pseudofunctor.ofPresheafMapComp.{u + 1} pB.hom r.hom.left.hom)
        (relativeCechEtaleObjectAugmentation hS F hF a Y) ≪≫
      associator _ _ _ ≪≫
      whiskerLeftIso (ofPresheafHom pB.hom) η.symm ≪≫
      whiskerLeftIso (ofPresheafHom pB.hom) liftB.2 ≪≫
      (associator _ _ _).symm ≪≫
      whiskerRightIso
        (show ofPresheafHom (pB.hom ≫ liftB.1.hom) ≅
            ofPresheafHom pB.hom ≫ ofPresheafHom liftB.1.hom from
          CategoryTheory.Pseudofunctor.ofPresheafMapComp.{u + 1} pB.hom liftB.1.hom).symm W.v ≪≫
      whiskerRightIso
        (eqToIso (congrArg (fun q : P ⟶ W.V => ofPresheafHom q.hom) hproj)) W.v
  exact ⟨hchain⟩

/-- Pointwise form of the étale-local lift of a cover of the total Čech étale site: around
every point of an étale space over `X`, there is an étale refinement mapping into a member
of the cover, compatibly with the Čech augmentation. -/
private theorem relativeCechAugmentation_liftPoint
    {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (F : StackInGroupoids.Hom X S) (hF : IsRepresentableWith (fun _ _ _ => True) F)
    (a : SmoothAtlas S.toSchPseudofunctor) (hX : IsDeligneMumford X)
    (L : Type (u + 1)) (Y : L → SimplicialSpaceEtaleSite
      (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) F a.map)
        (fun n => (relativeCechAlgebraicSpaceModels hS F hF a n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hS F hF a n).1.2)))
    (hY : (SimplicialSpaceEtaleSite.topology _).CoversTop Y)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (x : Points V.V.obj) :
    ∃ (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (f : W ⟶ V) (j : L)
      (s : W.V ⟶ (ObjectProperty.FullSubcategory.obj (Y j)).left),
      (∃ y : Points W.V.obj, Points.map (EtaleSiteHom.φ f).hom y = x) ∧
      Nonempty ((HodgeAtoms.Stack.ofPresheafHom s.hom ≫
        relativeCechEtaleObjectAugmentation hS F hF a (Y j)) ≅ W.v) := by
  classical
  let D := strictifyRepresentedDiagram
    (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) F a.map)
    (fun n => (relativeCechAlgebraicSpaceModels hS F hF a n).1.1)
    (fun n => (relativeCechAlgebraicSpaceModels hS F hF a n).1.2)
  let Total := SimplicialSpaceEtaleSite D
  obtain ⟨T, hT, hlocal⟩ := relativeCechSplitLifts hS F hF a hX V
  obtain ⟨W, f, hf, w, hw⟩ := etaleTopology_pointSurj_of_mem X hX hT x
  obtain ⟨Z, E, p, d₀, d₁, σ, hZ, hE, hfactor, hequal, hpb, hs⟩ := hlocal f hf
  let levelChart : AlgebraicSpaceEtaleObject
      (ofAlgSpace (D.obj (ObjectProperty.FullSubcategory.obj Z).right)).toSchPseudofunctor :=
    let hprop : IsEtaleSpaceHom (ObjectProperty.FullSubcategory.obj Z).hom := by
      rw [← SimplicialSpaceEtaleSite.obj_eq Z]
      exact SimplicialSpaceEtaleSite.property Z
    ⟨(ObjectProperty.FullSubcategory.obj Z).left,
      ofPresheafHom (ObjectProperty.FullSubcategory.obj Z).hom.hom,
      (isEtaleSpaceHom_iff _).1 hprop⟩
  let deg := SimplicialSpaceEtaleSite.degreeInclusion D
    (ObjectProperty.FullSubcategory.obj Z).right
  let degIso : deg.obj levelChart ≅ Z :=
    eqToIso (SimplicialSpaceEtaleSite.degreeInclusion_obj_of_total Z)
  let refinements : Sieve levelChart :=
    ((Sieve.ofObjects Y Z).pullback degIso.hom).functorPullback deg
  have hrefinements : refinements ∈ etaleTopology
        (ofAlgSpace (D.obj (ObjectProperty.FullSubcategory.obj Z).right)).toSchPseudofunctor
        levelChart := by
    apply (degreeInclusion_isCocontinuous D
      (ObjectProperty.FullSubcategory.obj Z).right).cover_lift
    exact (SimplicialSpaceEtaleSite.topology D).pullback_stable degIso.hom (hY Z)
  let y := Points.map σ.hom w
  obtain ⟨B, k, hk, b, hb⟩ :=
    etaleTopology_pointSurj_of_mem
      (ofAlgSpace (D.obj (ObjectProperty.FullSubcategory.obj Z).right))
      (algebraicSpace_isDeligneMumford (D.obj (ObjectProperty.FullSubcategory.obj Z).right))
      hrefinements y
  have hmem : (Sieve.ofObjects Y Z) (deg.map k ≫ degIso.hom) := hk
  obtain ⟨l, ⟨r⟩⟩ := (Sieve.mem_ofObjects_iff Y _).mp hmem
  let kφ := EtaleSiteHom.φ k
  let P : AlgSpace := ⟨pullback σ.hom kφ.hom,
    isAlgebraicSpace_pullback σ.hom kφ.hom W.V.property B.V.property
      (ObjectProperty.FullSubcategory.obj Z).left.property⟩
  let pW : P ⟶ W.V := ObjectProperty.homMk (pullback.fst σ.hom kφ.hom)
  let pB : P ⟶ B.V := ObjectProperty.homMk (pullback.snd σ.hom kφ.hom)
  have hpbP : IsPullback pW.hom pB.hom σ.hom kφ.hom := IsPullback.of_hasPullback _ _
  have hpW : IsEtaleSpaceHom pW :=
    isEtaleSpaceHom_of_isPullback_fst pW pB σ kφ hpbP
      (etaleSiteHom_isEtale (ofAlgSpace (D.obj (ObjectProperty.FullSubcategory.obj Z).right))
        (algebraicSpace_isDeligneMumford (D.obj (ObjectProperty.FullSubcategory.obj Z).right)) k)
  obtain ⟨z, hz⟩ := points_lift_of_presheaf_isPullback hpbP w b hb.symm
  let kTotal : deg.obj B ⟶ Z := deg.map k ≫ degIso.hom
  have hleft : kTotal.hom.left = kφ := by
    cases (SimplicialSpaceEtaleSite.degreeInclusion_obj_of_total Z)
    rfl
  obtain ⟨s, hchain⟩ := relativeCechAugmentation_liftLocalCompat hS F hF a hX p σ hs kTotal kφ hleft r
  let W' : AlgebraicSpaceEtaleObject X.toSchPseudofunctor :=
    ⟨P, ofPresheafHom pW.hom ≫ W.v,
      compositionRepresentableEtale _ _ ((isEtaleSpaceHom_iff _).1 hpW) W.isEtale⟩
  let mW : W' ⟶ W := ⟨pW, Iso.refl _⟩
  refine ⟨W', mW ≫ f, l, s, ⟨z, ?_⟩, ?_⟩
  · calc
      Points.map (EtaleSiteHom.φ (mW ≫ f)).hom z =
          Points.map (EtaleSiteHom.φ f).hom (Points.map pW.hom z) := by
            exact pointsMap_comp pW.hom (EtaleSiteHom.φ f).hom z
      _ = Points.map (EtaleSiteHom.φ f).hom w := by rw [hz]
      _ = x := hw
  · exact hchain

/-- Étale-local lifts of a cover of the total Čech étale site to members of the
cover: after refining the small étale site of `X`, every chart lifts to the
smooth atlas and then, through the degree-zero part of the given cover, to a
member of that cover. -/
@[blueprint "relative_cech_augmentation_lift_cover"]
theorem relativeCechAugmentation_liftCover
    {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (F : StackInGroupoids.Hom X S) (hF : IsRepresentableWith (fun _ _ _ => True) F)
    (a : SmoothAtlas S.toSchPseudofunctor) (hX : IsDeligneMumford X)
    (L : Type (u + 1)) (Y : L → SimplicialSpaceEtaleSite
      (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) F a.map)
        (fun n => (relativeCechAlgebraicSpaceModels hS F hF a n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hS F hF a n).1.2)))
    (hY : (SimplicialSpaceEtaleSite.topology _).CoversTop Y) :
    ∃ (I : Type (u + 1)) (U : I → AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
      (_ : (etaleTopology X.toSchPseudofunctor).CoversTop U) (j : I → L)
      (s : ∀ i, (U i).V ⟶ (Y (j i)).obj.left),
      ∀ i, Nonempty ((HodgeAtoms.Stack.ofPresheafHom (s i).hom ≫
        relativeCechEtaleObjectAugmentation hS F hF a (Y (j i))) ≅
        (U i).v) := by
  classical
  have hpt := fun (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (x : Points V.V.obj) =>
    relativeCechAugmentation_liftPoint hS F hF a hX L Y hY V x
  choose W f j s hxy using hpt
  refine ⟨Σ V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor, Points V.V.obj,
    fun i => W i.1 i.2, ?_, fun i => j i.1 i.2, fun i => s i.1 i.2,
    fun i => (hxy i.1 i.2).2⟩
  intro V
  refine etaleTopology_sieve_mem_of_pointSurj
    (fun {_W} g _ => etaleSiteHom_isEtale X hX g) ?_
  intro x
  refine ⟨W V x, f V x, ?_, (hxy V x).1⟩
  rw [Sieve.mem_ofObjects_iff]
  exact ⟨⟨V, x⟩, ⟨𝟙 _⟩⟩

end HodgeAtoms.Stack
