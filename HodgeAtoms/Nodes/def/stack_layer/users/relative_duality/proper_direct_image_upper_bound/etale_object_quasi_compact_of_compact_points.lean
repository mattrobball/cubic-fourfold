module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_topology
public import StacksFrontier.CategoryTheory.Sites.QuasiCompact
import StacksFrontier.CategoryTheory.Sites.QuasiCompact.CoveringSetOfObjects
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_hom_is_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_sieve_mem_of_point_surj
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_private.helpers_0
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.isEtaleSpaceHom_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_etale_comparison_public.schemeYoneda_morphism_isEtale_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.child1_2
import HodgeAtoms.Nodes.def.stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.scheme_point_injective
import StacksFrontier.AlgebraicGeometry.Artin.ContractionEtaleDescent

public section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- An object of the small étale site of a Deligne--Mumford stack, whose algebraic space is the
algebraic space of a compact scheme, is a quasi-compact object of the étale topology
(Stacks 090H). -/
@[blueprint "etale_object_quasi_compact_of_compact_points"]
theorem etaleObject_isQuasiCompactObject_of_compactScheme
    (X : StackInGroupoids.{u}) (hX : IsDeligneMumford X)
    (Q : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (A : Scheme.{u}) (hA : CompactSpace A)
    (e : Q.V ≅ AlgSpace.ofScheme.obj A) :
    (Stacks.CategoryTheory.GrothendieckTopology.IsQuasiCompactObject (etaleTopology X.toSchPseudofunctor)) Q := by
  classical
  refine Stacks.CategoryTheory.GrothendieckTopology.isQuasiCompactObject_of_exists_finite_refinement fun 𝒰 h𝒰 => ?_
  have hisoEtale : ∀ {B C : AlgSpace.{u}} (i : B ≅ C), IsEtaleSpaceHom i.hom :=
    fun {B C} i => by
      refine isEtaleSpaceHom_of_isPullback i.hom (fun T t => ?_)
      refine ⟨yoneda.obj T, IsAlgebraicSpace.yoneda_obj T, t ≫ i.inv.hom,
        yoneda.map (𝟙 T), IsPullback.of_vert_isIso ⟨by simp [Category.assoc]⟩, ?_⟩
      exact (holdsViaSome_etale_iff_scheme_etale_component (𝟙 T)).2
        (inferInstance : Etale (𝟙 T))
  have hschemePtSurj : ∀ (T : Scheme.{u}) (pt : Points (yoneda.obj T)),
      ∃ x : T, schemePoint T x = pt := fun T pt => by
    refine Points.ind (fun fp => ?_) pt
    obtain ⟨K, hK, ⟨eK⟩⟩ := fp.isSpecOfField
    let _ := hK.toField
    let s0 : fp.S := eK.inv (⟨⊥, inferInstance⟩ : PrimeSpectrum K)
    let φ : fp.S ⟶ T := fp.x
    refine ⟨φ s0, Points.sound ⟨Spec (fp.S.residueField s0),
      ⟨fp.S.residueField s0, Field.toIsField _, ⟨Iso.refl _⟩⟩,
      Spec.map (φ.residueFieldMap s0), fp.S.fromSpecResidueField s0, ?_⟩⟩
    exact Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField φ s0
  have hCoverPt : ∀ x : A,
      ∃ (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (fw : W ⟶ Q)
        (Z : Scheme.{u}) (a : yoneda.obj Z ⟶ W.V.obj) (_ha : EtaleAtlas a)
        (g : Z ⟶ A),
        𝒰.sieve₀ fw ∧ Etale g ∧ a ≫ fw.φ.hom ≫ e.hom.hom = yoneda.map g ∧
          x ∈ Set.range g := by
    intro x
    let px : Points Q.V.obj := Points.map e.inv.hom (schemePoint A x)
    obtain ⟨W, fw, hfS, y, hy⟩ := etaleTopology_pointSurj_of_mem X hX h𝒰 px
    obtain ⟨Z, a, ha⟩ := W.V.property.exists_etaleAtlas
    let aHom : AlgSpace.ofScheme.obj Z ⟶ W.V := ObjectProperty.homMk a
    have haEtale : IsEtaleSpaceHom aHom := isEtaleSpaceHom_of_etaleAtlas aHom ha
    have hfEtale : IsEtaleSpaceHom fw.φ := etaleSiteHom_isEtale X hX fw
    have hcompEtale : IsEtaleSpaceHom (aHom ≫ fw.φ ≫ e.hom) :=
      isEtaleSpaceHom_comp aHom (fw.φ ≫ e.hom) haEtale
        (isEtaleSpaceHom_comp fw.φ e.hom hfEtale (hisoEtale e))
    let g : Z ⟶ A := yoneda.preimage (a ≫ fw.φ.hom ≫ e.hom.hom)
    have hg_map : yoneda.map g = a ≫ fw.φ.hom ≫ e.hom.hom := yoneda.map_preimage _
    have hgEtale : Etale g := by
      have h1 : AlgSpace.ofScheme.map g = aHom ≫ fw.φ ≫ e.hom := by
        apply ObjectProperty.hom_ext
        exact hg_map
      rw [← h1] at hcompEtale
      exact (schemeYoneda_morphism_isEtale_iff A Z g).2 hcompEtale
    obtain ⟨q, hq⟩ := exists_points_lift_of_isPullback
      (IsPullback.of_id_fst (f := 𝟙 W.V.obj)) ha y y (by simp)
    obtain ⟨z, hz⟩ := hschemePtSurj Z q
    have hgz : g z = x := by
      apply schemePoint_injective A
      rw [← schemePoint_map g z, hz, hg_map]
      rw [pointsMap_comp a (fw.φ.hom ≫ e.hom.hom) q]
      have hq' : Points.map a q = y := by
        simpa only [Category.comp_id] using hq
      rw [hq', pointsMap_comp fw.φ.hom e.hom.hom y, hy]
      change Points.map e.hom.hom (Points.map e.inv.hom (schemePoint A x)) = schemePoint A x
      have hinv : e.inv.hom ≫ e.hom.hom = 𝟙 _ := by simp
      rw [← pointsMap_comp e.inv.hom e.hom.hom, hinv, pointsMap_id]
    exact ⟨W, fw, Z, a, ha, g, hfS, hgEtale, hg_map.symm, ⟨z, hgz⟩⟩
  choose Wc fc Zc ac hac gc hSf hgE hgmap hx using hCoverPt
  have hOpen : ∀ x : A, IsOpen (Set.range (gc x)) :=
    fun x => (Stacks.AlgebraicGeometry.isOpenMap_of_etale (gc x) (hgE x)).isOpen_range
  have hUniv : (Set.univ : Set A) ⊆ ⋃ x : A, Set.range (gc x) := by
    intro x _
    exact Set.mem_iUnion.mpr ⟨x, hx x⟩
  obtain ⟨t, ht⟩ := (@isCompact_univ A _ hA).elim_finite_subcover
    (fun x : A => Set.range (gc x)) hOpen hUniv
  let ι := {x : A // x ∈ t}
  have hfac : ∀ i : ι, ∃ (j : 𝒰.I₀) (φ : Wc i.1 ⟶ 𝒰.X j), fc i.1 = φ ≫ 𝒰.f j := by
    intro i
    exact (Sieve.mem_ofArrows_iff 𝒰.X 𝒰.f (fc i.1)).1 (hSf i.1)
  choose j₀ φ₀ hφ₀ using hfac
  let 𝒱 : PreZeroHypercover.{u + 1, u + 1, u + 1} Q :=
    { I₀ := ULift.{u + 1} ι
      X := fun i => Wc i.down.1
      f := fun i => fc i.down.1 }
  refine ⟨𝒱,
    { s₀ := fun i => j₀ i.down
      h₀ := fun i => φ₀ i.down
      w₀ := fun i => (hφ₀ i.down).symm },
    etaleTopology_sieve_mem_of_pointSurj
      (fun _ f _ => etaleSiteHom_isEtale X hX f)
      (fun pt => by
        obtain ⟨x, hxpt⟩ := hschemePtSurj A (Points.map e.hom.hom pt)
        have hxmem : x ∈ ⋃ a ∈ t, Set.range (gc a) := ht (Set.mem_univ x)
        obtain ⟨b, hb, z, hz⟩ := by simpa only [Set.mem_iUnion] using hxmem
        let i : 𝒱.I₀ := ⟨⟨b, hb⟩⟩
        refine ⟨Wc b, fc b, 𝒱.sieve₀_f i,
          Points.map (ac b) (schemePoint (Zc b) z), ?_⟩
        have hga : ac b ≫ (fc b).φ.hom ≫ e.hom.hom = yoneda.map (gc b) := hgmap b
        have himg : Points.map e.hom.hom
            (Points.map (fc b).φ.hom (Points.map (ac b) (schemePoint (Zc b) z))) =
            Points.map e.hom.hom pt := by
          rw [← pointsMap_comp (fc b).φ.hom e.hom.hom,
            ← pointsMap_comp (ac b) ((fc b).φ.hom ≫ e.hom.hom), hga, schemePoint_map, hz, hxpt]
        have hinv : e.hom.hom ≫ e.inv.hom = 𝟙 Q.V.obj := by simp
        have hcancel := congrArg (Points.map e.inv.hom) himg
        simpa only [← pointsMap_comp, Category.assoc, hinv, Category.comp_id, pointsMap_id]
          using hcancel),
    inferInstance⟩

end HodgeAtoms.Stack
