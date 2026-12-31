module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence.bicategoricalEquivalence_hom_app_obj
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition_public.mapNatTransHomOfStrongTransIso
import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.finite_simultaneous_subproduct_refinement.smooth_yoneda_preimage_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces_local_factorization.invariant_affine_presentation_pullback_presheaf_scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso.space_rep_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import Mathlib.AlgebraicGeometry.Sites.Representability
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.isEtaleSpaceHom_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.iso_isEtaleSpaceHom
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.child1_2
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_private.helpers_0
import StacksFrontier.AlgebraicGeometry.Spaces.AffineBaseChangeLocal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence

public section

open CategoryTheory Bicategory Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A representing space is the presheaf pullback of its two projections: the first
projection (as a presheaf map) and the base projection form a pullback square over the two
maps to the target stack. -/
theorem spaceRep_isPullback {A B : AlgSpace.{u}} {T : Scheme.{u}}
    (m : (ofAlgSpace A).toSchPseudofunctor ⟶ (ofAlgSpace B).toSchPseudofunctor)
    (t : (schemeStack T).toSchPseudofunctor ⟶ (ofAlgSpace B).toSchPseudofunctor)
    (R : SpaceRep m t) :
    IsPullback (homOfStrongTrans (R.bicategoricalEquivalence.hom ≫
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} m t)) R.toBase
      (homOfStrongTrans m) (homOfStrongTrans t) := by
  have hfst : ∀ (b : Scheme.{u}ᵒᵖ) (x : R.space.obj b),
      (homOfStrongTrans (R.bicategoricalEquivalence.hom ≫
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} m t)).app b x =
      Pseudofunctor.ofPresheaf.objEquiv (P := A.obj) b ((R.equiv b).obj
        (ULift.up (Discrete.mk x))).fst := by
    intro b x
    show Pseudofunctor.ofPresheaf.objEquiv (P := A.obj) b
        (((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} m t).app ⟨b⟩).toFunctor.obj
          ((R.bicategoricalEquivalence.hom.app ⟨b⟩).toFunctor.obj
            (ULift.up (Discrete.mk x)))) = _
    rw [SpaceRep.bicategoricalEquivalence_hom_app_obj]
    rfl
  have htoBase : ∀ (b : Scheme.{u}ᵒᵖ) (x : R.space.obj b),
      R.toBase.app b x =
      Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b ((R.equiv b).obj
        (ULift.up (Discrete.mk x))).snd := by
    intro b x
    rw [SpaceRep.toBase_app, SpaceRep.objOf_eq]
  have hw : homOfStrongTrans (R.bicategoricalEquivalence.hom ≫
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} m t) ≫ homOfStrongTrans m =
      R.toBase ≫ homOfStrongTrans t := by
    apply Pseudofunctor.eq_of_ofPresheafMap_modification
    exact (Pseudofunctor.ofPresheafMapComp
        (homOfStrongTrans (R.bicategoricalEquivalence.hom ≫
          TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} m t)) (homOfStrongTrans m) ≪≫
      Bicategory.whiskerRightIso (mapNatTransHomOfStrongTransIso
        (R.bicategoricalEquivalence.hom ≫
          TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} m t))
        (HodgeAtoms.Stack.ofPresheafHom (homOfStrongTrans m)) ≪≫
      Bicategory.whiskerLeftIso _ (mapNatTransHomOfStrongTransIso m) ≪≫
      Bicategory.associator _ _ _ ≪≫
      Bicategory.whiskerLeftIso R.bicategoricalEquivalence.hom
        (TauCeti.Stack.twoFiberProduct.iso m t) ≪≫
      (Bicategory.associator _ _ _).symm ≪≫
      Bicategory.whiskerRightIso R.bicategoricalEquivalenceToBase t ≪≫
      Bicategory.whiskerLeftIso (HodgeAtoms.Stack.ofPresheafHom R.toBase)
        (mapNatTransHomOfStrongTransIso t).symm ≪≫
      (Pseudofunctor.ofPresheafMapComp R.toBase (homOfStrongTrans t)).symm).hom.as
  apply Stacks.CategoryTheory.isPullback_of_existsUnique_app hw
  intro b x2 x3 hpt
  haveI := R.isEquivalence b
  let θ : (m.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk x2)) ≅
      (t.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk x3)) :=
    eqToIso ((Pseudofunctor.ofPresheaf.objEquiv (P := B.obj) b).injective hpt)
  let c : CategoricalPullback (m.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
    ⟨ULift.up (Discrete.mk x2), ULift.up (Discrete.mk x3), θ⟩
  let z0 : R.space.obj b :=
    Pseudofunctor.ofPresheaf.objEquiv (P := R.space) b
      ((R.equiv b).asEquivalence.inverse.obj c)
  have e0 : (R.equiv b).obj (ULift.up (Discrete.mk z0)) ≅ c :=
    (R.equiv b).asEquivalence.counitIso.app c
  refine ⟨z0, ⟨?_, ?_⟩, ?_⟩
  · rw [hfst]
    exact Pseudofunctor.ofPresheaf.eq_of_hom e0.hom.fst
  · rw [htoBase]
    exact Pseudofunctor.ofPresheaf.eq_of_hom e0.hom.snd
  · rintro z ⟨hz1, hz2⟩
    have hfsteq : ((R.equiv b).obj (ULift.up (Discrete.mk z))).fst =
        ULift.up (Discrete.mk x2) :=
      (Pseudofunctor.ofPresheaf.objEquiv (P := A.obj) b).injective
        (by rw [← hfst b z]; exact hz1)
    have hsndeq : ((R.equiv b).obj (ULift.up (Discrete.mk z))).snd =
        ULift.up (Discrete.mk x3) :=
      (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b).injective
        (by rw [← htoBase b z]; exact hz2)
    have iso1 : (R.equiv b).obj (ULift.up (Discrete.mk z)) ≅ c :=
      CategoricalPullback.mkIso (eqToIso hfsteq) (eqToIso hsndeq) (Subsingleton.elim _ _)
    exact Pseudofunctor.ofPresheaf.eq_of_hom
      ((R.equiv b).preimageIso (iso1 ≪≫ e0.symm)).hom


/-- A morphism from a scheme to an algebraic space that is étale as a morphism of algebraic
spaces has étale base changes along morphisms from schemes: the base change along a scheme
point is represented by the representing space of the fibre product, which here is a scheme
by representability of the diagonal, and its projection to the test scheme is étale on some
presentation, hence étale. -/
theorem presheafEtale_of_isEtaleSpaceHom_ofScheme {V : Scheme.{u}} {X : AlgSpace.{u}}
    (φ : AlgSpace.ofScheme.obj V ⟶ X) (hφ : IsEtaleSpaceHom φ) :
    MorphismProperty.presheaf @Etale φ.hom := by
  haveI : MorphismProperty.RespectsIso (@Etale : MorphismProperty Scheme.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have hrep := (isEtaleSpaceHom_iff φ).mp hφ
  have holdsViaSome_comp_isoHom : ∀ {P : MorphismProperty Scheme.{u}}
      {F F' : SchemePresheaf.{u}} (e : F ≅ F') {T : Scheme.{u}} (q : F ⟶ yoneda.obj T),
      HoldsViaSome P (e.inv ≫ q) ↔ HoldsViaSome P q := by
    intro P F F' e T q
    constructor
    · intro h
      obtain ⟨π, hπ⟩ := (holdsViaSome_iff_exists _).mp h
      refine ⟨⟨π.U, π.a ≫ e.inv, π.isEtaleAtlas.comp_iso e.symm⟩, ?_⟩
      have heq : (π.a ≫ e.inv) ≫ q = π.a ≫ (e.inv ≫ q) := by simp [Category.assoc]
      rw [heq]
      exact hπ
    · intro h
      obtain ⟨π, hπ⟩ := (holdsViaSome_iff_exists _).mp h
      refine ⟨⟨π.U, π.a ≫ e.hom, π.isEtaleAtlas.comp_iso e⟩, ?_⟩
      have heq : (π.a ≫ e.hom) ≫ (e.inv ≫ q) = π.a ≫ q := by simp [Category.assoc]
      rw [heq]
      exact hπ
  have hhom : ∀ {A B : AlgSpace.{u}} (ψ : A.obj ⟶ B.obj),
      homOfStrongTrans (HodgeAtoms.Stack.ofPresheafHom ψ) = ψ := by
    intro A B ψ
    ext b x
    rfl
  apply MorphismProperty.relative.of_exists
  intro Z g
  obtain ⟨R, hR⟩ := hrep.2.2 Z (HodgeAtoms.Stack.ofPresheafHom g)
  have hhom2 : homOfStrongTrans
      (show (ofAlgSpace (AlgSpace.ofScheme.obj V)).toSchPseudofunctor ⟶
        (ofAlgSpace X).toSchPseudofunctor from
        CategoryTheory.Pseudofunctor.ofPresheafMap φ.hom) = φ.hom := by
    ext b x
    rfl
  have hD := spaceRep_isPullback
    (show (ofAlgSpace (AlgSpace.ofScheme.obj V)).toSchPseudofunctor ⟶
      (ofAlgSpace X).toSchPseudofunctor from
      CategoryTheory.Pseudofunctor.ofPresheafMap φ.hom)
    (HodgeAtoms.Stack.ofPresheafHom g) R
  have hhom_g : homOfStrongTrans (HodgeAtoms.Stack.ofPresheafHom g) = g := by
    ext b x
    rfl
  rw [hhom2, hhom_g] at hD
  obtain ⟨W, wV, wZ, hwW, huniqW⟩ :=
    presentationPullbackPresheafScheme (X := V) (Y := Z) X φ.hom g
  have hW : IsPullback (yoneda.map wV) (yoneda.map wZ) φ.hom g := by
    refine Stacks.CategoryTheory.isPullback_of_existsUnique_app hwW ?_
    intro b x2 x3 hpt
    obtain ⟨t, ht, htuniq⟩ := huniqW b.unop x2 x3 (by simpa using hpt)
    refine ⟨t, ⟨?_, ?_⟩, ?_⟩
    · simpa [yoneda_map_app] using ht.1
    · simpa [yoneda_map_app] using ht.2
    · intro t' ht'
      exact htuniq t' ⟨by simpa [yoneda_map_app] using ht'.1,
        by simpa [yoneda_map_app] using ht'.2⟩
  set e : R.space ≅ yoneda.obj W := hD.isoPullback ≪≫ hW.isoPullback.symm with hedef
  have he_snd : e.hom ≫ yoneda.map wZ = R.toBase := by
    have hinv_snd : hW.isoPullback.inv ≫ yoneda.map wZ = pullback.snd φ.hom g := by
      have h2 := congrArg (fun x => hW.isoPullback.inv ≫ x) hW.isoPullback_hom_snd.symm
      rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp] at h2
      exact h2
    calc e.hom ≫ yoneda.map wZ
        = hD.isoPullback.hom ≫ hW.isoPullback.inv ≫ yoneda.map wZ := rfl
      _ = hD.isoPullback.hom ≫ pullback.snd φ.hom g :=
          congrArg (fun x => hD.isoPullback.hom ≫ x) hinv_snd
      _ = R.toBase := hD.isoPullback_hom_snd
  have hHV : HoldsViaSome @Etale (yoneda.map wZ) := by
    have h1 : yoneda.map wZ = e.inv ≫ R.toBase := by
      rw [← he_snd, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    rw [h1]
    exact (holdsViaSome_comp_isoHom e R.toBase).mpr hR
  exact ⟨W, yoneda.map wV, wZ, hW,
    (holdsViaSome_etale_iff_scheme_etale_component wZ).mp hHV⟩

/-- A morphism of algebraic spaces whose base changes along morphisms from schemes are
étale morphisms of schemes is étale as a morphism of algebraic spaces. -/
theorem isEtaleSpaceHom_of_presheafEtale {A B : AlgSpace.{u}} (φ : A ⟶ B)
    (h : MorphismProperty.presheaf @Etale φ.hom) : IsEtaleSpaceHom φ := by
  apply isEtaleSpaceHom_of_isPullback φ
  intro T t
  have rep : yoneda.relativelyRepresentable φ.hom := h.rep
  have hpb := rep.isPullback t
  refine ⟨yoneda.obj (rep.pullback t), IsAlgebraicSpace.yoneda_obj _, rep.fst t,
    yoneda.map (rep.snd t), hpb, ?_⟩
  refine (holdsViaSome_iff_exists _).mpr
    ⟨⟨rep.pullback t, 𝟙 (yoneda.obj (rep.pullback t)),
      EtaleAtlas.of_isIso (𝟙 (yoneda.obj (rep.pullback t)))⟩, ?_⟩
  have hprop : Etale (rep.snd t) := h.2 t (rep.fst t) (rep.snd t) hpb
  have hpremap : yoneda.preimage (yoneda.map (rep.snd t)) = rep.snd t := by
    have h1 : yoneda.preimage (yoneda.map (rep.snd t)) =
        yonedaEquiv (yoneda.map (rep.snd t)) := by
      rw [← yonedaEquiv_yoneda_map (yoneda.preimage (yoneda.map (rep.snd t))),
        Functor.map_preimage]
    rw [h1, yonedaEquiv_yoneda_map]
  simpa only [Category.id_comp, hpremap] using hprop

/-- Let `X` be an algebraic space, `K` a finite set, `ρ k : X → Z k` representable smooth maps to
stacks, and `q' k : h_{Q k} → Z k` representable étale maps from schemes. Then the fibre product
`Y` of the `X ×_{Z k} Q k` over `X` is an algebraic space with a map `π : Y → X` that is étale
as a morphism of algebraic spaces, smooth
maps `pr k : Y → h_{Q k}` and 2-isomorphisms `pr k ≫ q' k ≅ π ≫ ρ k`; and every scheme `T` with a
map `t0 : h_T → X`, maps `a k : h_T → h_{Q k}` and 2-isomorphisms `a k ≫ q' k ≅ t0 ≫ ρ k` has a lift
`τ : h_T → Y` with `τ ≫ π = t0` and `τ ≫ pr k = a k`. -/
@[blueprint "etale_fibre_cover"]
theorem etaleFibreCover
    {X : AlgSpace.{u}} {K : Type u} [Finite K] {Z : K → SchPseudofunctor.{u}}
    (ρ : ∀ k, (ofAlgSpace X).toSchPseudofunctor ⟶ Z k)
    (hρ : ∀ k, IsRepresentableWith (HoldsViaSome @Smooth) (ρ k))
    {Q : K → Scheme.{u}}
    (q' : ∀ k, (schemeStack (Q k)).toSchPseudofunctor ⟶ Z k)
    (hq' : ∀ k, IsRepresentableWith (HoldsViaSome @Etale) (q' k)) :
    ∃ (Y : AlgSpace.{u}) (π : Y.obj ⟶ X.obj) (pr : ∀ k, Y.obj ⟶ yoneda.obj (Q k)),
      IsEtaleSpaceHom (ObjectProperty.homMk π) ∧
      (∀ k, HoldsViaSome @Smooth (pr k)) ∧
      (∀ k, Nonempty
        ((show (ofAlgSpace Y).toSchPseudofunctor ⟶ (schemeStack (Q k)).toSchPseudofunctor from
            HodgeAtoms.Stack.ofPresheafHom (pr k)) ≫ q' k ≅
          (show (ofAlgSpace Y).toSchPseudofunctor ⟶ (ofAlgSpace X).toSchPseudofunctor from
            HodgeAtoms.Stack.ofPresheafHom π) ≫ ρ k)) ∧
      ∀ (T : Scheme.{u}) (t0 : yoneda.obj T ⟶ X.obj) (a : ∀ k, yoneda.obj T ⟶ yoneda.obj (Q k)),
        (∀ k, Nonempty
          ((show (schemeStack T).toSchPseudofunctor ⟶ (schemeStack (Q k)).toSchPseudofunctor from
              HodgeAtoms.Stack.ofPresheafHom (a k)) ≫ q' k ≅
            (show (schemeStack T).toSchPseudofunctor ⟶ (ofAlgSpace X).toSchPseudofunctor from
              HodgeAtoms.Stack.ofPresheafHom t0) ≫ ρ k)) →
        ∃ τ : yoneda.obj T ⟶ Y.obj, τ ≫ π = t0 ∧ ∀ k, τ ≫ pr k = a k := by
  classical
  -- Smoothness on an étale presentation survives precomposition with an étale morphism of
  -- algebraic spaces.
  have smooth_comp_etale : ∀ {G F : SchemePresheaf.{u}} (hG : IsAlgebraicSpace G)
      (hF : IsAlgebraicSpace F)
      (g : G ⟶ F)
      (hg : IsEtaleSpaceHom
        (show (⟨G, hG⟩ : AlgSpace.{u}) ⟶ ⟨F, hF⟩ from ObjectProperty.homMk g)) {T : Scheme.{u}}
      (q : F ⟶ yoneda.obj T) (hq : HoldsViaSome @Smooth q),
      HoldsViaSome @Smooth (g ≫ q) := by
    intro G F hG hF g hg T q hq
    obtain ⟨U, a, ha⟩ := hG.exists_etaleAtlas
    refine (holdsViaSome_iff_exists _).mpr ⟨⟨U, a, ha⟩, ?_⟩
    have hφ : IsEtaleSpaceHom
        ((show AlgSpace.ofScheme.obj U ⟶ ⟨G, hG⟩ from ObjectProperty.homMk a) ≫
          (show (⟨G, hG⟩ : AlgSpace.{u}) ⟶ ⟨F, hF⟩ from ObjectProperty.homMk g)) :=
      isEtaleSpaceHom_comp _ _ (isEtaleSpaceHom_of_etaleAtlas _ ha) hg
    have hag : MorphismProperty.presheaf @Etale (a ≫ g) :=
      presheafEtale_of_isEtaleSpaceHom_ofScheme _ hφ
    have heq : a ≫ (g ≫ q) = (a ≫ g) ≫ q := (Category.assoc a g q).symm
    rw [heq]
    exact smooth_yonedaPreimage_comp q hq (a ≫ g) hag
  -- Pasting of 2-isomorphisms along presheaf maps.
  have pasteIso : ∀ {A B C D : SchemePresheaf.{u}} {Z : SchPseudofunctor.{u}}
      (α : A ⟶ B) (β : B ⟶ C) (δ : B ⟶ D) (ε : A ⟶ D) (_ : α ≫ δ = ε)
      (q : Pseudofunctor.ofPresheaf.{u + 1} C ⟶ Z) (ρ : Pseudofunctor.ofPresheaf.{u + 1} D ⟶ Z),
      Nonempty (HodgeAtoms.Stack.ofPresheafHom β ≫ q ≅ HodgeAtoms.Stack.ofPresheafHom δ ≫ ρ) →
      Nonempty (HodgeAtoms.Stack.ofPresheafHom (α ≫ β) ≫ q ≅
        HodgeAtoms.Stack.ofPresheafHom ε ≫ ρ) := by
    intro A B C D Z α β δ ε hε q ρ ⟨e⟩
    exact ⟨Bicategory.whiskerRightIso (Pseudofunctor.ofPresheafMapComp α β) q ≪≫
      Bicategory.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso _ e ≪≫
      (Bicategory.associator _ _ _).symm ≪≫
      Bicategory.whiskerRightIso (Pseudofunctor.ofPresheafMapComp α δ).symm ρ ≪≫
      eqToIso (by rw [hε])⟩
  -- One factor: the representing space of `A ×_Z h_Q`, with its two projections.
  have single : ∀ {A : AlgSpace.{u}} {Zk : SchPseudofunctor.{u}}
      (ρk : (ofAlgSpace A).toSchPseudofunctor ⟶ Zk)
      (hρk : IsRepresentableWith (HoldsViaSome @Smooth) ρk)
      {Qk : Scheme.{u}} (qk : (schemeStack Qk).toSchPseudofunctor ⟶ Zk)
      (hqk : IsRepresentableWith (HoldsViaSome @Etale) qk),
      ∃ (Yk : AlgSpace.{u}) (πk : Yk.obj ⟶ A.obj) (prk : Yk.obj ⟶ yoneda.obj Qk),
        IsEtaleSpaceHom (ObjectProperty.homMk πk : Yk ⟶ A) ∧ HoldsViaSome @Smooth prk ∧
        Nonempty ((show (ofAlgSpace Yk).toSchPseudofunctor ⟶
              (schemeStack Qk).toSchPseudofunctor from
              HodgeAtoms.Stack.ofPresheafHom prk) ≫ qk ≅
            (show (ofAlgSpace Yk).toSchPseudofunctor ⟶ (ofAlgSpace A).toSchPseudofunctor from
              HodgeAtoms.Stack.ofPresheafHom πk) ≫ ρk) ∧
        ∀ (T : Scheme.{u}) (t0 : yoneda.obj T ⟶ A.obj) (a : yoneda.obj T ⟶ yoneda.obj Qk),
          Nonempty ((show (schemeStack T).toSchPseudofunctor ⟶
                (schemeStack Qk).toSchPseudofunctor from
                HodgeAtoms.Stack.ofPresheafHom a) ≫ qk ≅
              (show (schemeStack T).toSchPseudofunctor ⟶ (ofAlgSpace A).toSchPseudofunctor from
                HodgeAtoms.Stack.ofPresheafHom t0) ≫ ρk) →
          ∃ τ : yoneda.obj T ⟶ Yk.obj, τ ≫ πk = t0 ∧ τ ≫ prk = a := by
    intro A Zk ρk hρk Qk qk hqk
    obtain ⟨R, hRsm⟩ := hρk.2.2 Qk qk
    let Yk : AlgSpace.{u} := ⟨R.space, R.isAlgebraicSpace⟩
    let πk : R.space ⟶ A.obj := homOfStrongTrans
      (R.bicategoricalEquivalence.hom ≫
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ρk qk)
    refine ⟨Yk, πk, R.toBase, ?_, hRsm, ?_, ?_⟩
    · have hrep_stack : IsRepresentableWith (HoldsViaSome @Etale)
          (R.bicategoricalEquivalence.hom ≫
            TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ρk qk) :=
        SpaceRep.firstProjection_isRepresentableWith R hρk.1 hqk
      have hrepπ : IsRepresentableWith (HoldsViaSome @Etale)
          (HodgeAtoms.Stack.ofPresheafHom πk) :=
        isRepresentableWith_of_iso (mapNatTransHomOfStrongTransIso _).symm hrep_stack
      exact (isEtaleSpaceHom_iff _).mpr hrepπ
    · exact ⟨Bicategory.whiskerRightIso R.bicategoricalEquivalenceToBase.symm qk ≪≫
        Bicategory.associator _ _ _ ≪≫
        Bicategory.whiskerLeftIso _ (TauCeti.Stack.twoFiberProduct.iso ρk qk).symm ≪≫
        (Bicategory.associator _ _ _).symm ≪≫
        Bicategory.whiskerRightIso (mapNatTransHomOfStrongTransIso _).symm ρk⟩
    · intro T t0 a ⟨e⟩
      let L := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} ρk qk
        (HodgeAtoms.Stack.ofPresheafHom t0) (HodgeAtoms.Stack.ofPresheafHom a) e.symm
      let τstack := L ≫ R.bicategoricalEquivalence.inv
      let τ : yoneda.obj T ⟶ R.space := homOfStrongTrans τstack
      refine ⟨τ, ?_, ?_⟩
      · apply Pseudofunctor.eq_of_ofPresheafMap_modification
        exact (Pseudofunctor.ofPresheafMapComp τ πk ≪≫
          Bicategory.whiskerRightIso (mapNatTransHomOfStrongTransIso τstack)
            (HodgeAtoms.Stack.ofPresheafHom πk) ≪≫
          Bicategory.whiskerLeftIso τstack (mapNatTransHomOfStrongTransIso
            (R.bicategoricalEquivalence.hom ≫
              TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ρk qk)) ≪≫
          Bicategory.associator _ _ _ ≪≫
          Bicategory.whiskerLeftIso _ (Bicategory.associator _ _ _).symm ≪≫
          Bicategory.whiskerLeftIso _
            (Bicategory.whiskerRightIso R.bicategoricalEquivalence.counit _) ≪≫
          Bicategory.whiskerLeftIso _ (Bicategory.leftUnitor _) ≪≫
          TauCeti.Stack.twoFiberProduct.liftCompFst ρk qk
            (HodgeAtoms.Stack.ofPresheafHom t0) (HodgeAtoms.Stack.ofPresheafHom a) e.symm).hom.as
      · apply Pseudofunctor.eq_of_ofPresheafMap_modification
        exact (Pseudofunctor.ofPresheafMapComp τ R.toBase ≪≫
          Bicategory.whiskerRightIso (mapNatTransHomOfStrongTransIso τstack)
            (HodgeAtoms.Stack.ofPresheafHom R.toBase) ≪≫
          Bicategory.whiskerLeftIso τstack R.bicategoricalEquivalenceToBase.symm ≪≫
          Bicategory.associator _ _ _ ≪≫
          Bicategory.whiskerLeftIso _ (Bicategory.associator _ _ _).symm ≪≫
          Bicategory.whiskerLeftIso _
            (Bicategory.whiskerRightIso R.bicategoricalEquivalence.counit _) ≪≫
          Bicategory.whiskerLeftIso _ (Bicategory.leftUnitor _) ≪≫
          TauCeti.Stack.twoFiberProduct.liftCompSnd ρk qk
            (HodgeAtoms.Stack.ofPresheafHom t0) (HodgeAtoms.Stack.ofPresheafHom a) e.symm).hom.as
  -- Finite fibre product over `X`, by induction on a finset of indices.
  have key : ∀ s : Finset K, ∃ (Y : AlgSpace.{u}) (π : Y.obj ⟶ X.obj)
      (pr : ∀ k, k ∈ s → (Y.obj ⟶ yoneda.obj (Q k))),
      IsEtaleSpaceHom (ObjectProperty.homMk π) ∧
      (∀ k (hk : k ∈ s), HoldsViaSome @Smooth (pr k hk)) ∧
      (∀ k (hk : k ∈ s), Nonempty
        ((show (ofAlgSpace Y).toSchPseudofunctor ⟶ (schemeStack (Q k)).toSchPseudofunctor from
            HodgeAtoms.Stack.ofPresheafHom (pr k hk)) ≫ q' k ≅
          (show (ofAlgSpace Y).toSchPseudofunctor ⟶ (ofAlgSpace X).toSchPseudofunctor from
            HodgeAtoms.Stack.ofPresheafHom π) ≫ ρ k)) ∧
      ∀ (T : Scheme.{u}) (t0 : yoneda.obj T ⟶ X.obj) (a : ∀ k, yoneda.obj T ⟶ yoneda.obj (Q k)),
        (∀ k, k ∈ s → Nonempty
          ((show (schemeStack T).toSchPseudofunctor ⟶ (schemeStack (Q k)).toSchPseudofunctor from
              HodgeAtoms.Stack.ofPresheafHom (a k)) ≫ q' k ≅
            (show (schemeStack T).toSchPseudofunctor ⟶ (ofAlgSpace X).toSchPseudofunctor from
              HodgeAtoms.Stack.ofPresheafHom t0) ≫ ρ k)) →
        ∃ τ : yoneda.obj T ⟶ Y.obj, τ ≫ π = t0 ∧ ∀ k (hk : k ∈ s), τ ≫ pr k hk = a k := by
    intro s
    refine Finset.induction ?_ ?_ s
    · refine ⟨X, 𝟙 X.obj, fun k hk => (Finset.notMem_empty k hk).elim, ?_, ?_, ?_, ?_⟩
      · have hid : (ObjectProperty.homMk (𝟙 X.obj) : X ⟶ X) = 𝟙 X := by
          apply ObjectProperty.hom_ext
          rfl
        rw [hid]
        exact iso_isEtaleSpaceHom (Iso.refl X)
      · intro k hk
        exact (Finset.notMem_empty k hk).elim
      · intro k hk
        exact (Finset.notMem_empty k hk).elim
      · intro T t0 a hiso
        exact ⟨t0, by simp, fun k hk => (Finset.notMem_empty k hk).elim⟩
    · intro a s has ih
      obtain ⟨Y', π', pr', hπ', hpr', hiso', hlift'⟩ := ih
      obtain ⟨Y0, π0, pr0, hπ0, hpr0, hiso0, hlift0⟩ :=
        single (ρ a) (hρ a) (q' a) (hq' a)
      let Y : AlgSpace.{u} := ⟨pullback π' π0,
        isAlgebraicSpace_pullback π' π0 Y'.property Y0.property X.property⟩
      let π : Y.obj ⟶ X.obj := pullback.fst π' π0 ≫ π'
      let pr : ∀ k, k ∈ insert a s → (Y.obj ⟶ yoneda.obj (Q k)) := fun k hk =>
        if h : k = a then h.symm ▸ (pullback.snd π' π0 ≫ pr0)
        else pullback.fst π' π0 ≫ pr' k ((Finset.mem_insert.mp hk).resolve_left h)
      have pr_a : ∀ hk : a ∈ insert a s, pr a hk = pullback.snd π' π0 ≫ pr0 := by
        intro hk
        show (if h : a = a then h.symm ▸ (pullback.snd π' π0 ≫ pr0) else _) = _
        rw [dif_pos rfl]
      have pr_of_mem : ∀ {k : K} (hk : k ∈ insert a s) (hk2 : k ∈ s) (hka : k ≠ a),
          pr k hk = pullback.fst π' π0 ≫ pr' k hk2 := by
        intro k hk hk2 hka
        show (if h : k = a then _ else pullback.fst π' π0 ≫
          pr' k ((Finset.mem_insert.mp hk).resolve_left h)) = _
        rw [dif_neg hka]
      have hfst_et : IsEtaleSpaceHom
          (ObjectProperty.homMk (pullback.fst π' π0) : Y ⟶ Y') :=
        isEtaleSpaceHom_of_isPullback_fst _ _ _ _ (IsPullback.of_hasPullback π' π0) hπ0
      have hsnd_et : IsEtaleSpaceHom
          (ObjectProperty.homMk (pullback.snd π' π0) : Y ⟶ Y0) :=
        isEtaleSpaceHom_of_isPullback_fst _ _ _ _ (IsPullback.of_hasPullback π' π0).flip hπ'
      refine ⟨Y, π, pr, ?_, ?_, ?_, ?_⟩
      · have hπcomp : (ObjectProperty.homMk π : Y ⟶ X) =
            ObjectProperty.homMk (pullback.fst π' π0) ≫ ObjectProperty.homMk π' := by
          apply ObjectProperty.hom_ext
          rfl
        rw [hπcomp]
        exact isEtaleSpaceHom_comp _ _ hfst_et hπ'
      · intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hk2
        · rw [pr_a hk]
          exact smooth_comp_etale
            (isAlgebraicSpace_pullback π' π0 Y'.property Y0.property X.property)
            Y0.property (pullback.snd π' π0) hsnd_et pr0 hpr0
        · rw [pr_of_mem hk hk2 (fun h => has (h ▸ hk2))]
          exact smooth_comp_etale
            (isAlgebraicSpace_pullback π' π0 Y'.property Y0.property X.property)
            Y'.property (pullback.fst π' π0) hfst_et (pr' k hk2) (hpr' k hk2)
      · intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hk2
        · rw [pr_a hk]
          exact pasteIso (pullback.snd π' π0) pr0 π0 π pullback.condition.symm
            (q' k) (ρ k) hiso0
        · rw [pr_of_mem hk hk2 (fun h => has (h ▸ hk2))]
          exact pasteIso (pullback.fst π' π0) (pr' k hk2) π' π rfl (q' k) (ρ k)
            (hiso' k hk2)
      · intro T t0 a' hiso
        obtain ⟨τ', hτ'π, hτ'pr⟩ := hlift' T t0 a'
          (fun k hk2 => hiso k (Finset.mem_insert_of_mem hk2))
        obtain ⟨τ0, hτ0π, hτ0pr⟩ := hlift0 T t0 (a' a)
          (hiso a (Finset.mem_insert_self a s))
        refine ⟨pullback.lift τ' τ0 (by rw [hτ'π, hτ0π]), ?_, ?_⟩
        · show pullback.lift τ' τ0 _ ≫ (pullback.fst π' π0 ≫ π') = t0
          rw [← Category.assoc, pullback.lift_fst]
          exact hτ'π
        · intro k hk
          rcases Finset.mem_insert.mp hk with rfl | hk2
          · rw [pr_a hk]
            show pullback.lift τ' τ0 _ ≫ (pullback.snd π' π0 ≫ pr0) = a' k
            rw [← Category.assoc, pullback.lift_snd]
            exact hτ0pr
          · rw [pr_of_mem hk hk2 (fun h => has (h ▸ hk2))]
            show pullback.lift τ' τ0 _ ≫ (pullback.fst π' π0 ≫ pr' k hk2) = a' k
            rw [← Category.assoc, pullback.lift_fst]
            exact hτ'pr k hk2
  letI : Fintype K := Fintype.ofFinite K
  obtain ⟨Y, π, pr, hπ, hpr, hiso, hlift⟩ := key Finset.univ
  refine ⟨Y, π, fun k => pr k (Finset.mem_univ k), hπ,
    fun k => hpr k (Finset.mem_univ k), fun k => hiso k (Finset.mem_univ k), ?_⟩
  intro T t0 a hiso
  obtain ⟨τ, hτπ, hτpr⟩ := hlift T t0 a (fun k _ => hiso k)
  exact ⟨τ, hτπ, fun k => hτpr k (Finset.mem_univ k)⟩

end HodgeAtoms.Stack
