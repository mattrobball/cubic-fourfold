module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartSliceModules
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_etale_ring_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.api
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.scheme_etale_hom_ext
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.behrend_fantechi_open_restriction_datum.etale_postcomp_pullback_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.qcqs_algebraic_space_agreement
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_product
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_fst_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_is_algebraic_space
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_precoverage_has_isos
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_precoverage_has_pullbacks
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_precoverage_stable_base_change
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_precoverage_stable_composition
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_hom_is_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_presheaf_is_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Restriction

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.augmentation_locality_open_cover.open_cover_detects_isIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.disjoint
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

attribute [local instance] CategoryTheory.uliftCategory
attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory

local notation "EtaleRing" X:arg => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)

set_option backward.isDefEq.respectTransparency false

private theorem schemeEtaleObj_cover {Y : Scheme.{u}} (hY : IsDeligneMumford (schemeStack Y))
    {ι : Type*} (V : ι → Y.Opens) (hCover : ∀ y : Y, ∃ i, y ∈ V i)
    (U : AlgebraicSpaceEtaleObject (schemeStack Y).toSchPseudofunctor) :
    Sieve.ofObjects (fun i => schemeEtaleObj Y (V i).ι) U ∈
      etaleTopology (schemeStack Y).toSchPseudofunctor U := by
    let J_Y := etaleTopology (schemeStack Y).toSchPseudofunctor
    let gOpen : ∀ i, StackInGroupoids.Hom (schemeStack (V i).toScheme) (schemeStack Y) :=
      fun i => HodgeAtoms.schemeStackMap (V i).ι
    have hgOpen : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (gOpen i) :=
      fun i => schemeStackMap_representableEtale (V i).ι
    let Z : ι → AlgebraicSpaceEtaleObject (schemeStack Y).toSchPseudofunctor := fun i =>
      ⟨AlgSpace.ofScheme.obj (V i).toScheme, gOpen i, hgOpen i⟩
    have hW_alg : ∀ i, IsAlgebraicSpace (chartFibrePresheaf U (Z i)) := fun i =>
      chartFibrePresheaf_isAlgebraicSpace (schemeStack Y) hY U (Z i)
    have hW_et : ∀ i, IsRepresentableWith (HoldsViaSome @Etale)
        (show (ofAlgSpace ⟨chartFibrePresheaf U (Z i), hW_alg i⟩).toSchPseudofunctor ⟶
          (schemeStack Y).toSchPseudofunctor from
          HodgeAtoms.Stack.ofPresheafHom (chartFibreFst U (Z i)) ≫ U.v) := fun i =>
      compositionRepresentableEtale (HodgeAtoms.Stack.ofPresheafHom (chartFibreFst U (Z i))) U.v ((isEtaleSpaceHom_iff _).1 (chartFibreFst_isEtale U (Z i) (hW_alg i))) U.isEtale
    let Uopen : ι → AlgebraicSpaceEtaleObject (schemeStack Y).toSchPseudofunctor := fun i =>
      chartFibreObject (hW_alg i) (hW_et i)
    let p₁ : ∀ i, Uopen i ⟶ U := fun i => chartFibreProj₁ (hW_alg i) (hW_et i)
    let p₂ : ∀ i, Uopen i ⟶ Z i := fun i => chartFibreProj₂ (hW_alg i) (hW_et i)
    let R : Presieve U := fun W f => ∃ i : ι, ∃ e : W = Uopen i, f = eqToHom e ≫ p₁ i
    have hR : R ∈ (etalePrecoverage (schemeStack Y).toSchPseudofunctor).coverings U := by
      refine ⟨?_, ?_⟩
      · rintro W f ⟨i, rfl, rfl⟩
        rw [eqToHom_refl, Category.id_comp]
        exact chartFibreFst_isEtale U (Z i) (hW_alg i)
      · intro x
        induction x using Points.ind with
        | mk a =>
          obtain ⟨K, hK, ⟨eS⟩⟩ := a.isSpecOfField
          let _ : Field K := hK.toField
          let k₀ : Spec K := IsLocalRing.closedPoint K
          let s₀ : a.S := eS.inv k₀
          let u : a.S ⟶ Y := ((U.v.app ⟨op a.S⟩).toFunctor.obj (ULift.up (Discrete.mk a.x))).down.as
          obtain ⟨i, hi⟩ := hCover (u s₀)
          have hSpecSub : ∀ p q : Spec K, p = q := fun p q => by
            apply PrimeSpectrum.ext
            exact (Ideal.eq_bot_of_prime p.asIdeal).trans (Ideal.eq_bot_of_prime q.asIdeal).symm
          have hrange : Set.range u ⊆ Set.range (V i).ι := by
            rw [Scheme.Opens.range_ι]
            rintro _ ⟨s, rfl⟩
            have hs : s = s₀ := by
              have h1 : eS.hom s = k₀ := hSpecSub (eS.hom s) k₀
              have h2 := congrArg eS.inv.base h1
              change (eS.hom ≫ eS.inv).base s = s₀ at h2
              simpa using h2
            rw [hs]; exact hi
          let v : a.S ⟶ (V i).toScheme := IsOpenImmersion.lift (V i).ι u hrange
          have hv : v ≫ (V i).ι = u := IsOpenImmersion.lift_fac (V i).ι u hrange
          have hobj : (U.v.app ⟨op a.S⟩).toFunctor.obj (ULift.up (Discrete.mk a.x)) =
              ((Z i).v.app ⟨op a.S⟩).toFunctor.obj (ULift.up (Discrete.mk v)) := by
            rcases h : (U.v.app ⟨op a.S⟩).toFunctor.obj (ULift.up (Discrete.mk a.x)) with ⟨⟨u'⟩⟩
            have hu' : u = u' := by
              dsimp only [u]; rw [h]
            have : u' = v ≫ (V i).ι := hu'.symm.trans hv.symm
            rw [this]; rfl
          let ptFibre : (chartFibrePresheaf U (Z i)).obj (op a.S) :=
            ⟨Discrete.mk a.x, Discrete.mk v, eqToIso hobj⟩
          refine ⟨Uopen i, p₁ i, ⟨i, rfl, (Category.id_comp _).symm⟩,
            Points.mk ⟨a.S, a.isSpecOfField, ptFibre⟩, ?_⟩
          rw [Points.map_mk]
          rfl
    let S : Sieve U := Sieve.generate R
    have hS : S ∈ J_Y U := Precoverage.generate_mem_toGrothendieck hR
    apply J_Y.superset_covering _ hS
    intro A f hf
    obtain ⟨W, hWA, r, hr, -⟩ := hf
    obtain ⟨i, rfl, -⟩ := hr
    exact ⟨i, ⟨hWA ≫ p₂ i⟩⟩

private theorem schemeEtaleObj_subsingleton {Y : Scheme.{u}} (V : Y.Opens)
    (U : AlgebraicSpaceEtaleObject (schemeStack Y).toSchPseudofunctor) :
    Subsingleton (U ⟶ schemeEtaleObj Y V.ι) := by
  refine ⟨fun f g => schemeEtaleHom_ext Y f g ?_⟩
  apply ObjectProperty.hom_ext
  ext T x
  apply (cancel_mono V.ι).mp
  exact (hom_eq (yoneda.obj Y) (f.α T x).hom).symm.trans
    (hom_eq (yoneda.obj Y) (g.α T x).hom)

private theorem disjoint_schemeEtaleObj {Y : Scheme.{u}} (V W : Y.Opens)
    (hd : ∀ y : Y, y ∈ V → y ∈ W → False)
    (U : AlgebraicSpaceEtaleObject (schemeStack Y).toSchPseudofunctor)
    (f : U ⟶ schemeEtaleObj Y V.ι) (g : U ⟶ schemeEtaleObj Y W.ι) :
    (⊥ : Sieve U) ∈ etaleTopology (schemeStack Y).toSchPseudofunctor U := by
  rw [← Sieve.generate_bot]
  suffices h : (⊥ : Presieve U) ∈ (etalePrecoverage (schemeStack Y).toSchPseudofunctor).coverings U from
    Precoverage.generate_mem_toGrothendieck h
  refine ⟨fun _ _ h => False.elim h, ?_⟩
  intro x
  induction x using Points.ind with
  | mk a =>
    obtain ⟨K, hK, ⟨e⟩⟩ := a.isSpecOfField
    let _ : Field K := hK.toField
    let t := e.inv (IsLocalRing.closedPoint K)
    let v : a.S ⟶ V.toScheme := f.φ.hom.app (op a.S) a.x
    let w : a.S ⟶ W.toScheme := g.φ.hom.app (op a.S) a.x
    have h : v ≫ V.ι = w ≫ W.ι :=
      (hom_eq (yoneda.obj Y) (f.α (op a.S) a.x).hom).symm.trans
        (hom_eq (yoneda.obj Y) (g.α (op a.S) a.x).hom)
    exfalso
    apply hd ((v ≫ V.ι) t)
    · exact (v t).property
    · rw [h]
      exact (w t).property

private theorem bijective_map_of_natIso {C : Type*} [Category* C] {I : Type*}
    {D E : I → Type*} [∀ i, Category* (D i)] [∀ i, Category* (E i)]
    (F : ∀ i, C ⥤ D i) (G : ∀ i, D i ⥤ E i) [∀ i, (G i).IsEquivalence]
    (H : ∀ i, C ⥤ E i) (e : ∀ i, H i ≅ F i ⋙ G i) (M N : C)
    (h : Function.Bijective (fun f : M ⟶ N => fun i => (F i).map f)) :
    Function.Bijective (fun f : M ⟶ N => fun i => (H i).map f) := by
  let a := fun i => (Functor.FullyFaithful.ofFullyFaithful (G i)).homEquiv
    (X := (F i).obj M) (Y := (F i).obj N)
  let b := fun i => ((e i).symm.app M).homCongr ((e i).symm.app N)
  let k := Equiv.piCongrRight (fun i => (a i).trans (b i))
  have he : (fun f : M ⟶ N => fun i => (H i).map f) =
      k ∘ (fun f : M ⟶ N => fun i => (F i).map f) := by
    funext f i
    change (H i).map f = (e i).hom.app M ≫ (F i ⋙ G i).map f ≫ (e i).inv.app N
    rw [← (e i).hom.naturality_assoc, Iso.hom_inv_id_app, Category.comp_id]
  rw [he]
  exact k.bijective.comp h

/-- Restriction of étale module sheaves to a disjoint open cover induces
a bijection on Hom sets to the product of the local Hom sets. -/
theorem modulePullback_bijective_disjointOpenCover {Y : Scheme.{0}}
    (hY : IsDeligneMumford (schemeStack Y)) {I : Type} (V : I → Y.Opens)
    (hc : ∀ y : Y, ∃ i, y ∈ V i) (hd : ∀ i j, i ≠ j → ∀ y : Y, y ∈ V i → y ∈ V j → False)
    (hv : ∀ i, IsDeligneMumford (schemeStack (V i).toScheme))
    (M N : SheafOfModules.{1} (ringCatSheaf (EtaleRing (schemeStack Y)))) :
    Function.Bijective (fun f : M ⟶ N => fun i => (Sheaf.modulePullback.{1}
      (EtaleRing (schemeStack Y)) (EtaleRing (schemeStack (V i).toScheme))
      (inducedEtaleRingedToposMorphism
        (HodgeAtoms.schemeStackMap (V i).ι) hY (hv i))).map f) := by
  let U := fun i => schemeEtaleObj Y (V i).ι
  have h := linearHom_bijective_of_disjoint_objects U (schemeEtaleObj_cover hY V hc)
    (fun W i => schemeEtaleObj_subsingleton (V i) W)
    (fun W i j hij => disjoint_schemeEtaleObj (V i) (V j) (hd i j hij) W) M N
  have : ∀ i, (normalChartSliceModules hY (U i)).IsEquivalence :=
    fun i => normalChartSliceModules_isEquivalence _ hY (U i)
  exact bijective_map_of_natIso _ (fun i => normalChartSliceModules hY (U i))
    (fun i => Sheaf.modulePullback.{1} _ _ (inducedEtaleRingedToposMorphism
      (HodgeAtoms.schemeStackMap (V i).ι) hY (hv i)))
    (fun i => (modulePullback_open_sliceTransport hY (V i) (hv i)).some) M N h

end HodgeAtoms.Stack
