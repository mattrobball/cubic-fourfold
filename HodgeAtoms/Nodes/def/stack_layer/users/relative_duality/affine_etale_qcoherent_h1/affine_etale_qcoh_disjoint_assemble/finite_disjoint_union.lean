module

import Mathlib.Algebra.Category.ModuleCat.Sheaf
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_sheaf
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_topology
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_space_hom_of_stack_maps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_sieve_mem_of_point_surj
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.presentation_disjoint_cover
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_etale_comparison_public.schemeYoneda_morphism_isEtale_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.iso_isEtaleSpaceHom
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.isEtaleSpaceHom_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.OpenImmersion

public section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- A finite family of affine étale objects in the slice admits an affine étale cover by
monomorphisms whose distinct overlaps are covered by the empty sieve. -/
theorem affineEtale_finiteDisjointUnion (X : SchPseudofunctor.{u})
    (U : AlgebraicSpaceEtaleObject X) (A : Scheme.{u}) (e : U.V ≅ AlgSpace.ofScheme.obj A)
    (n : ℕ) (W' : Fin n → Over U) (haff : ∀ k, IsAffineEtaleObject (W' k).left) :
    ∃ (V : Over U) (ι : ∀ k, W' k ⟶ V), IsAffineEtaleObject V.left ∧
      Sieve.ofArrows W' ι ∈ ((etaleTopology X).over U) V ∧ (∀ k, Mono (ι k)) ∧
      ∀ (k l : Fin n) {Z : Over U} (a : Z ⟶ W' k) (b : Z ⟶ W' l),
        a ≫ ι k = b ≫ ι l → k ≠ l → (⊥ : Sieve Z) ∈ ((etaleTopology X).over U) Z := by
  classical
  -- Presentations of the affine charts by affine schemes.
  have hex : ∀ k, ∃ A' : Scheme.{u}, IsAffine A' ∧
      Nonempty ((W' k).left.V ≅ AlgSpace.ofScheme.obj A') := haff
  choose Ak hAk hek using hex
  have hek' : ∀ k, (W' k).left.V ≅ AlgSpace.ofScheme.obj (Ak k) :=
    fun k => Classical.choice (hek k)
  haveI : ∀ k, IsAffine (Ak k) := hAk
  -- The structure maps to `U`, transported to scheme maps `A k ⟶ A`.
  let φ' : ∀ k, (W' k).left.V ⟶ U.V := fun k => EtaleSiteHom.φ (W' k).hom
  have hφ'et : ∀ k, IsEtaleSpaceHom (φ' k) := fun k =>
    isEtaleSpaceHom_of_stackMaps_repEtale _ _ _ (W' k).hom.iso
      (W' k).left.isEtale U.isEtale
  let gk : ∀ k, AlgSpace.ofScheme.obj (Ak k) ⟶ AlgSpace.ofScheme.obj A :=
    fun k => (hek' k).inv ≫ φ' k ≫ e.hom
  have hgket : ∀ k, IsEtaleSpaceHom (gk k) := fun k => by
    show IsEtaleSpaceHom (((hek' k).inv ≫ φ' k) ≫ e.hom)
    exact isEtaleSpaceHom_comp _ _ (isEtaleSpaceHom_comp _ _
      (iso_isEtaleSpaceHom (hek' k).symm) (hφ'et k)) (iso_isEtaleSpaceHom e)
  let fk : ∀ k, Ak k ⟶ A := fun k => yoneda.preimage (gk k).hom
  have hfk : ∀ k, AlgSpace.ofScheme.map (fk k) = gk k := fun k => by
    apply ObjectProperty.hom_ext
    simp only [fk, AlgSpace.ofScheme_map_hom]
    exact yoneda.map_preimage _
  have hfet : ∀ k, Etale (fk k) := fun k => by
    rw [schemeYoneda_morphism_isEtale_iff A (Ak k) (fk k), hfk k]
    exact hgket k
  -- The coproduct chart: the scheme coproduct `∐ A k` over `U`.
  let desc : (∐ Ak) ⟶ A := Limits.Sigma.desc fk
  have hdescet : Etale desc := by
    haveI : IsZariskiLocalAtSource @Etale.{u} :=
      HasRingHomProperty.instIsZariskiLocalAtSource (P := @Etale)
    refine IsZariskiLocalAtSource.of_openCover (sigmaOpenCover Ak) fun (i : Fin n) => ?_
    have hcomp : (sigmaOpenCover Ak).f i ≫ desc = fk i := by
      rw [sigmaOpenCover_f Ak i]
      exact Limits.Sigma.ι_comp_desc fk i
    rw [hcomp]
    exact hfet i
  let toU : AlgSpace.ofScheme.obj (∐ Ak) ⟶ U.V :=
    AlgSpace.ofScheme.map desc ≫ e.inv
  have htoUet : IsEtaleSpaceHom toU :=
    isEtaleSpaceHom_comp _ _ ((schemeYoneda_morphism_isEtale_iff A (∐ Ak) desc).1 hdescet)
      (iso_isEtaleSpaceHom e.symm)
  let Vobj : AlgebraicSpaceEtaleObject X :=
    ⟨AlgSpace.ofScheme.obj (∐ Ak),
      (CategoryTheory.Pseudofunctor.ofPresheafMap toU.hom ≫ U.v :
        (ofAlgSpace (AlgSpace.ofScheme.obj (∐ Ak))).toSchPseudofunctor ⟶ X),
      compositionRepresentableEtale _ _ ((isEtaleSpaceHom_iff _).1 htoUet) U.isEtale⟩
  let Vhom : Vobj ⟶ U := ⟨toU, Iso.refl _⟩
  let V : Over U := Over.mk Vhom
  have hVaff : IsAffineEtaleObject V.left := ⟨∐ Ak, inferInstance, ⟨Iso.refl _⟩⟩
  have hcomp : ∀ k, (hek' k).hom ≫ AlgSpace.ofScheme.map (Limits.Sigma.ι Ak k) ≫ toU = φ' k :=
    fun k => by
      have h1 : AlgSpace.ofScheme.map (Limits.Sigma.ι Ak k) ≫ toU = gk k ≫ e.inv := by
        show AlgSpace.ofScheme.map (Limits.Sigma.ι Ak k) ≫
            (AlgSpace.ofScheme.map desc ≫ e.inv) = gk k ≫ e.inv
        rw [← Category.assoc, ← AlgSpace.ofScheme.map_comp, Limits.Sigma.ι_comp_desc, hfk k]
      rw [h1]
      show (hek' k).hom ≫ (gk k ≫ e.inv) = φ' k
      simp [gk, Category.assoc]
  -- The legs of the coproduct chart.
  let φleg : ∀ k, (W' k).left.V ⟶ AlgSpace.ofScheme.obj (∐ Ak) :=
    fun k => (hek' k).hom ≫ AlgSpace.ofScheme.map (Limits.Sigma.ι Ak k)
  have hφcomp : ∀ k, φleg k ≫ toU = φ' k := fun k => hcomp k
  have θ : ∀ k, @Iso ((ofAlgSpace (W' k).left.V).toSchPseudofunctor ⟶
      (ofAlgSpace U.V).toSchPseudofunctor) _
      (CategoryTheory.Pseudofunctor.ofPresheafMap (φleg k).hom ≫
        CategoryTheory.Pseudofunctor.ofPresheafMap toU.hom)
      (CategoryTheory.Pseudofunctor.ofPresheafMap (φ' k).hom) := fun k => by
    have h2 : (φleg k).hom ≫ toU.hom = (φ' k).hom :=
      congrArg (fun f : (W' k).left.V ⟶ U.V => f.hom) (hφcomp k)
    rw [← h2]
    exact (CategoryTheory.Pseudofunctor.ofPresheafMapComp (φleg k).hom toU.hom).symm
  let iso_k : ∀ k, @Iso ((ofAlgSpace (W' k).left.V).toSchPseudofunctor ⟶ X) _
      (W' k).left.v
      (CategoryTheory.Pseudofunctor.ofPresheafMap (φleg k).hom ≫ Vobj.v) := fun k => by
    have step1 : @Iso ((ofAlgSpace (W' k).left.V).toSchPseudofunctor ⟶ X) _
        (W' k).left.v
        (CategoryTheory.Pseudofunctor.ofPresheafMap (φ' k).hom ≫ U.v) := (W' k).hom.iso
    have step2 : @Iso ((ofAlgSpace (W' k).left.V).toSchPseudofunctor ⟶ X) _
        (CategoryTheory.Pseudofunctor.ofPresheafMap (φ' k).hom ≫ U.v)
        ((CategoryTheory.Pseudofunctor.ofPresheafMap (φleg k).hom ≫
          CategoryTheory.Pseudofunctor.ofPresheafMap toU.hom) ≫ U.v) :=
      @Bicategory.whiskerRightIso _ _ ((ofAlgSpace (W' k).left.V).toSchPseudofunctor)
        ((ofAlgSpace U.V).toSchPseudofunctor) X
        (CategoryTheory.Pseudofunctor.ofPresheafMap (φ' k).hom)
        (CategoryTheory.Pseudofunctor.ofPresheafMap (φleg k).hom ≫
          CategoryTheory.Pseudofunctor.ofPresheafMap toU.hom) (θ k).symm U.v
    have step3 : @Iso ((ofAlgSpace (W' k).left.V).toSchPseudofunctor ⟶ X) _
        ((CategoryTheory.Pseudofunctor.ofPresheafMap (φleg k).hom ≫
          CategoryTheory.Pseudofunctor.ofPresheafMap toU.hom) ≫ U.v)
        (CategoryTheory.Pseudofunctor.ofPresheafMap (φleg k).hom ≫ Vobj.v) :=
      Bicategory.associator _ _ _
    exact step1 ≪≫ step2 ≪≫ step3
  have comp_α_hom : ∀ {A B C : AlgebraicSpaceEtaleObject X}
      (f : A ⟶ B) (g : B ⟶ C) (T : Scheme.{u}ᵒᵖ) (x : A.V.obj.obj T),
      (EtaleSiteHom.α (f ≫ g) T x).hom =
        (EtaleSiteHom.α f T x).hom ≫
          (EtaleSiteHom.α g T ((EtaleSiteHom.φ f).hom.app T x)).hom := by
    intro A B C f g T x
    change (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
      (f ≫ g).iso ⟨T⟩)).hom.app (ULift.up (Discrete.mk x)) = _
    rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
    rfl
  have α_eq_app : ∀ {A B : AlgebraicSpaceEtaleObject X} (f : A ⟶ B)
      (T : Scheme.{u}ᵒᵖ) (x : A.V.obj.obj T),
      (EtaleSiteHom.α f T x).hom =
        (f.iso.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x)) :=
    fun f T x => congrArg (fun m => m.toNatTrans.app (ULift.up (Discrete.mk x)))
      (Pseudofunctor.StrongTrans.isoApp_hom f.iso ⟨T⟩)
  let αleg : ∀ k, (W' k).left ⟶ Vobj := fun k => ⟨φleg k, iso_k k⟩
  let ι : ∀ k, W' k ⟶ V := fun k => Over.homMk (αleg k) (by
    apply EtaleSiteHom.ext_α (hφcomp k)
    intro T x
    have hVhom : (EtaleSiteHom.α V.hom T
        ((EtaleSiteHom.φ (αleg k)).hom.app T x)).hom = 𝟙 _ := by
      change (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
        V.hom.iso ⟨T⟩)).hom.app _ = _
      rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
      rfl
    rw [comp_α_hom, α_eq_app (αleg k) T x, α_eq_app ((W' k).hom) T x, hVhom]
    erw [Category.comp_id]
    simp only [αleg, iso_k, Iso.trans_hom, Cat.Hom₂.comp_app]
    erw [Cat.Hom₂.comp_app]
    erw [Cat.Hom₂.comp_app]
    have hC : ((@Bicategory.associator _ _
        ((ofAlgSpace (W' k).left.V).toSchPseudofunctor)
        ((ofAlgSpace (AlgSpace.ofScheme.obj (∐ Ak))).toSchPseudofunctor)
        ((ofAlgSpace U.V).toSchPseudofunctor) X
        (CategoryTheory.Pseudofunctor.ofPresheafMap (φleg k).hom)
        (CategoryTheory.Pseudofunctor.ofPresheafMap toU.hom) U.v).hom.as.app ⟨T⟩).toNatTrans.app
        (ULift.up (Discrete.mk x)) = 𝟙 _ := rfl
    erw [hC]
    erw [Category.comp_id]
    have disc_map_heq : ∀ {V₀ : AlgebraicSpaceEtaleObject X} (T : Scheme.{u}ᵒᵖ)
        {y₁ y₂ : V₀.V.obj.obj T}
        (e : (ULift.up (Discrete.mk y₁) : (ofAlgSpace V₀.V).toSchPseudofunctor.obj ⟨T⟩) ⟶
          ULift.up (Discrete.mk y₂))
        {O : X.obj ⟨T⟩}
        (r : O ⟶ (V₀.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk y₁))),
        r ≫ (V₀.v.app ⟨T⟩).toFunctor.map e ≍ r := by
      intro V₀ T y₁ y₂ e O r
      have h : y₁ = y₂ := Discrete.eq_of_hom e
      subst h
      have he : e = 𝟙 _ := Subsingleton.elim _ _
      rw [he]
      erw [CategoryTheory.Functor.map_id, Category.comp_id]
    exact disc_map_heq T _ _)
  -- The legs are monomorphisms.
  have hmono_left : ∀ k, Mono (αleg k) := by
    intro k
    have hφmono : Mono (φleg k) := by
      haveI : Mono (Limits.Sigma.ι Ak k) := by
        haveI : IsOpenImmersion (Limits.Sigma.ι Ak k) := inferInstance
        infer_instance
      have hmapmono : Mono (AlgSpace.ofScheme.map (Limits.Sigma.ι Ak k)) := by
        constructor
        intro Z a b hab
        apply ObjectProperty.hom_ext
        ext T x
        apply (inferInstance : Mono (Limits.Sigma.ι Ak k)).right_cancellation
        have h := congrArg (fun f : Z.obj ⟶ (AlgSpace.ofScheme.obj (∐ Ak)).obj =>
          f.app T x) (congrArg (fun f : Z ⟶ AlgSpace.ofScheme.obj (∐ Ak) => f.hom) hab)
        exact h
      show Mono ((hek' k).hom ≫ AlgSpace.ofScheme.map (Limits.Sigma.ι Ak k))
      constructor
      intro Z a b hab
      apply (inferInstance : Mono (hek' k).hom).right_cancellation
      apply hmapmono.right_cancellation
      simpa [Category.assoc] using hab
    constructor
    intro Z a b hab
    obtain ⟨φa, isoa⟩ := a
    obtain ⟨φb, isob⟩ := b
    have hφ : φa = φb := by
      apply hφmono.right_cancellation
      exact congrArg EtaleSiteHom.φ hab
    subst hφ
    refine EtaleSiteHom.ext_α rfl ?_
    intro T x
    apply heq_of_eq
    apply (cancel_mono ((αleg k).α T (φa.hom.app T x)).hom).mp
    have e1 : (EtaleSiteHom.α ((⟨φa, isoa⟩ : Z ⟶ (W' k).left) ≫ αleg k) T x).hom ≍
        (EtaleSiteHom.α ((⟨φa, isob⟩ : Z ⟶ (W' k).left) ≫ αleg k) T x).hom := by
      rw [hab]
    have c1 := comp_α_hom (⟨φa, isoa⟩ : Z ⟶ (W' k).left) (αleg k) T x
    have c2 := comp_α_hom (⟨φa, isob⟩ : Z ⟶ (W' k).left) (αleg k) T x
    exact eq_of_heq ((heq_of_eq c1).symm.trans (e1.trans (heq_of_eq c2)))
  have hmono : ∀ k, Mono (ι k) := by
    intro k
    constructor
    intro Z g₁ g₂ h
    obtain ⟨l₁, w₁⟩ := g₁
    obtain ⟨l₂, w₂⟩ := g₂
    congr 1
    · exact (hmono_left k).right_cancellation l₁ l₂ (congrArg Over.Hom.left h)
    · exact Subsingleton.elim _ _
  -- The legs cover the coproduct chart.
  have hVcov : Sieve.ofArrows W' ι ∈ ((etaleTopology X).over U) V := by
    have hbase : Sieve.ofArrows (fun k => (W' k).left) (fun k => (ι k).left) ∈
        etaleTopology X V.left := by
      apply etaleTopology_sieve_mem_of_pointSurj
      · intro A0 f hf
        exact isEtaleSpaceHom_of_stackMaps_repEtale _ _ _ f.iso A0.isEtale Vobj.isEtale
      · intro x
        obtain ⟨a, rfl⟩ := Points.exists_rep x
        haveI : Subsingleton a.S := (isSpecOfField_subsingleton a.isSpecOfField).1
        haveI : Nonempty a.S := (isSpecOfField_subsingleton a.isSpecOfField).2
        obtain ⟨t0⟩ : Nonempty a.S := inferInstance
        let g : a.S ⟶ ∐ Ak := a.x
        have hx : g t0 ∈ (⊤ : (∐ Ak).Opens) := trivial
        rw [← Scheme.OpenCover.iSup_opensRange (sigmaOpenCover Ak)] at hx
        obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
        simp only [sigmaOpenCover_f, Scheme.Hom.mem_opensRange] at hk
        obtain ⟨y0, hy0⟩ := hk
        have hrange : Set.range ⇑g ⊆ Set.range ⇑(Limits.Sigma.ι Ak k) := by
          rintro _ ⟨t, rfl⟩
          have ht : t = t0 := Subsingleton.elim _ _
          rw [ht]
          exact ⟨y0, hy0⟩
        let ĝ : a.S ⟶ Ak k := IsOpenImmersion.lift (Limits.Sigma.ι Ak k) g hrange
        have hĝ : ĝ ≫ Limits.Sigma.ι Ak k = g := IsOpenImmersion.lift_fac _ _ _
        refine ⟨(W' k).left, αleg k, Sieve.ofArrows_mk _ _ k,
          Points.mk ⟨a.S, a.isSpecOfField, (hek' k).inv.hom.app (op a.S) ĝ⟩, ?_⟩
        rw [Points.map_mk]
        apply Points.sound
        refine ⟨a.S, a.isSpecOfField, 𝟙 a.S, 𝟙 a.S, ?_⟩
        simp only [CategoryTheory.op_id, Functor.map_id]
        have e2 : (hek' k).hom.hom.app (op a.S) ((hek' k).inv.hom.app (op a.S) ĝ) = ĝ :=
          congrArg (fun f : AlgSpace.ofScheme.obj (Ak k) ⟶ AlgSpace.ofScheme.obj (Ak k) =>
            f.hom.app (op a.S) ĝ) (hek' k).inv_hom_id
        have stepA : (φleg k).hom.app (op a.S) ((hek' k).inv.hom.app (op a.S) ĝ) =
            (yoneda.map (Limits.Sigma.ι Ak k)).app (op a.S) ĝ := by
          have h1 : (φleg k).hom.app (op a.S) ((hek' k).inv.hom.app (op a.S) ĝ) =
              (yoneda.map (Limits.Sigma.ι Ak k)).app (op a.S)
                ((hek' k).hom.hom.app (op a.S) ((hek' k).inv.hom.app (op a.S) ĝ)) := rfl
          rw [h1, e2]
        have stepB : (yoneda.map (Limits.Sigma.ι Ak k)).app (op a.S) ĝ = a.x := hĝ
        exact stepA.trans stepB
    change Sieve.overEquiv V (Sieve.ofArrows W' ι) ∈ etaleTopology X V.left
    rwa [Sieve.overEquiv_ofArrows]
  -- Distinct legs are disjoint.
  have hdisj : ∀ (k l : Fin n) {Z : Over U} (a : Z ⟶ W' k) (b : Z ⟶ W' l),
      a ≫ ι k = b ≫ ι l → k ≠ l → (⊥ : Sieve Z) ∈ ((etaleTopology X).over U) Z := by
    intro k l Z a b hab hkl
    rw [GrothendieckTopology.mem_over_iff]
    refine (etaleTopology X).superset_covering
      (by rintro _ _ ⟨_, _, _, h, _⟩; exact False.elim h)
      (Precoverage.generate_mem_toGrothendieck (R := (⊥ : Presieve Z.left)) ?_)
    refine ⟨fun _ _ h => False.elim h, fun x => False.elim ?_⟩
    obtain ⟨pt, rfl⟩ := Points.exists_rep x
    haveI : Nonempty pt.S := (isSpecOfField_subsingleton pt.isSpecOfField).2
    obtain ⟨t0⟩ : Nonempty pt.S := inferInstance
    let ma : pt.S ⟶ Ak k := (hek' k).hom.hom.app _ ((EtaleSiteHom.φ a.left).hom.app _ pt.x)
    let mb : pt.S ⟶ Ak l := (hek' l).hom.hom.app _ ((EtaleSiteHom.φ b.left).hom.app _ pt.x)
    have hφeq : (EtaleSiteHom.φ a.left).hom ≫ (φleg k).hom =
        (EtaleSiteHom.φ b.left).hom ≫ (φleg l).hom :=
      congrArg (fun f : Z ⟶ V => (EtaleSiteHom.φ f.left).hom) hab
    have hma : ma ≫ Limits.Sigma.ι Ak k = mb ≫ Limits.Sigma.ι Ak l := by
      have helem := congrArg (fun f => f.app (op pt.S) pt.x) hφeq
      simp only [NatTrans.comp_app] at helem
      exact helem
    have hpt : (ma ≫ Limits.Sigma.ι Ak k) t0 = (mb ≫ Limits.Sigma.ι Ak l) t0 :=
      congrArg (fun f : pt.S ⟶ ∐ Ak => f t0) hma
    have hmemk : (ma ≫ Limits.Sigma.ι Ak k) t0 ∈ (Limits.Sigma.ι Ak k).opensRange :=
      Scheme.Hom.mem_opensRange.2 ⟨ma t0, rfl⟩
    have hmeml : (ma ≫ Limits.Sigma.ι Ak k) t0 ∈ (Limits.Sigma.ι Ak l).opensRange := by
      rw [hpt]
      exact Scheme.Hom.mem_opensRange.2 ⟨mb t0, rfl⟩
    have hd := disjoint_opensRange_sigmaι Ak k l hkl
    have hle := disjoint_iff_inf_le.1 hd
    have hmem : (ma ≫ Limits.Sigma.ι Ak k) t0 ∈
        (Limits.Sigma.ι Ak k).opensRange ⊓ (Limits.Sigma.ι Ak l).opensRange :=
      ⟨hmemk, hmeml⟩
    simpa using hle hmem
  exact ⟨V, ι, hVaff, hVcov, hmono, hdisj⟩

end HodgeAtoms.Stack
