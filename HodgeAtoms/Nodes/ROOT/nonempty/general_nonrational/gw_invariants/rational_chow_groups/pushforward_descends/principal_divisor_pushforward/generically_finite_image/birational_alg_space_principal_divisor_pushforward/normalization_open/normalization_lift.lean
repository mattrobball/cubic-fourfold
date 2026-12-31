module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Field.Defs
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks

import Mathlib.AlgebraicGeometry.Normalization
import TauCeti.AlgebraicGeometry.Normalization.IsIso
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Scheme.Normal
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
import HodgeAtoms.Nodes.«def».chow.chow_proper_flat_positive_push.representable_proper_dm_morphism
import HodgeAtoms.Nodes.«def».stack_layer.proper_space_hom.api.of_iso
import HodgeAtoms.Nodes.«def».stack_layer.proper_stack_hom.api
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_closed.spaceRep_fibFactor
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.lift_field_point
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.map_ofObj
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.range_isOpen
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.lift_comp_inclusion
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr.source_dimension_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum.finite_presheaf_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum.normal_etale_chart
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.etale_atlas_points_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.stack_nfd_independent_normalization.scheme_normalization_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comm_iso


@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

private lemma subDisc {F : SchemePresheaf.{u}} {b : Scheme.{u}ᵒᵖ}
    {x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F).obj ⟨b⟩}
    (p q : x ⟶ y) : p = q := by
  rcases p with ⟨p⟩; rcases q with ⟨q⟩; rfl

private lemma eqOfDiscHom {F : SchemePresheaf.{u}} {b : Scheme.{u}ᵒᵖ}
    {x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F).obj ⟨b⟩}
    (h : x ⟶ y) : x = y := by
  rcases x with ⟨⟨x⟩⟩; rcases y with ⟨⟨y⟩⟩
  cases h with | mk h => cases h; rfl

/-- Transparent version of `Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e a)`. -/
private noncomputable def strongTrans_isoApp {F G : SchPseudofunctor.{u}}
    {f g : F ⟶ G} (e : f ≅ g) (a : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    (f.app a).toFunctor ≅ (g.app a).toFunctor :=
  NatIso.ofComponents
    (fun x =>
      { hom := (e.hom.as.app a).toNatTrans.app x
        inv := (e.inv.as.app a).toNatTrans.app x
        hom_inv_id := congrArg (fun m => (m.as.app a).toNatTrans.app x) e.hom_inv_id
        inv_hom_id := congrArg (fun m => (m.as.app a).toNatTrans.app x) e.inv_hom_id })
    (fun {_ _} k => (e.hom.as.app a).toNatTrans.naturality k)

/-- Build a `Bicategory.Equivalence` from an isomorphism of presheaves `e : yoneda.obj V ≅ Z`. -/
private noncomputable def bicatEquivOfPresheafIso {V : Scheme.{u}} {Z : SchemePresheaf.{u}}
    (e : yoneda.obj V ≅ Z) :
    Bicategory.Equivalence (schemeStack V).toSchPseudofunctor
      (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} Z) := by
  let mV : (schemeStack V).toSchPseudofunctor ⟶
      CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} Z :=
    HodgeAtoms.Stack.ofPresheafHom e.hom
  have hmV_eqv : ∀ a : LocallyDiscrete Scheme.{u}ᵒᵖ, (mV.app a).toFunctor.IsEquivalence := by
    intro ⟨b⟩
    let e_b : (yoneda.obj V).obj b ≃ Z.obj b := (e.app b).toEquiv
    exact
      { faithful := ⟨fun {_ _} _ _ _ => subDisc _ _⟩
        full := ⟨fun {x y} k => by
          obtain ⟨⟨px⟩⟩ := x; obtain ⟨⟨py⟩⟩ := y
          have hpxy : px = py := e_b.injective (hom_eq Z (T := b.unop) k)
          subst hpxy; exact ⟨𝟙 _, subDisc _ _⟩⟩
        essSurj := ⟨fun y => by
          obtain ⟨⟨py⟩⟩ := y
          refine ⟨⟨⟨e_b.symm py⟩⟩, ⟨eqToIso ?_⟩⟩
          exact congrArg (fun z => (⟨⟨z⟩⟩ : ULift.{u + 1} (Discrete (Z.obj b))))
            (e_b.apply_symm_apply py)⟩ }
  exact Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence mV

/-- For a closed substack `W` of `X` with `W.objects.prop = ⊤`, the lift of `𝟙 X` into `W`
is a fiberwise equivalence (and hence representable étale). -/
private lemma closedSubstackTop_lift_id_isEquiv {X : StackInGroupoids.{u}}
    (W : ClosedSubstack X) (hW : W.objects.prop = ⊤) :
    letI : W.objects.IsClosedUnderMapObj := W.isClosedUnderMapObj
    let idW : StackInGroupoids.Hom X W.toStack :=
      W.lift (𝟙 X.toSchPseudofunctor) (fun _ _ => by rw [hW]; trivial)
    (∀ b : Scheme.{u}ᵒᵖ, (idW.app ⟨b⟩).toFunctor.IsEquivalence) ∧
    (∀ b : Scheme.{u}ᵒᵖ, (W.objects.ι.app ⟨b⟩).toFunctor.IsEquivalence) := by
  intro idW
  let P := W.objects
  have : P.IsClosedUnderMapObj := W.isClosedUnderMapObj
  have hInc : ∀ b : Scheme.{u}ᵒᵖ, (W.objects.ι.app ⟨b⟩).toFunctor.IsEquivalence := by
    intro b
    have hff := (P.prop ⟨b⟩).fullyFaithfulι
    exact
      { faithful := hff.faithful
        full := hff.full
        essSurj := ⟨fun y => ⟨⟨y, by rw [hW]; trivial⟩, ⟨Iso.refl y⟩⟩⟩ }
  have hId : ∀ b : Scheme.{u}ᵒᵖ, (idW.app ⟨b⟩).toFunctor.IsEquivalence := by
    intro b
    let ιb : (W.toStack.toSchPseudofunctor.obj ⟨b⟩) ⥤ (X.toSchPseudofunctor.obj ⟨b⟩) :=
      (W.objects.ι.app ⟨b⟩).toFunctor
    have hInc' : ιb.IsEquivalence := hInc b
    let e : (idW.app ⟨b⟩).toFunctor ⋙ ιb ≅ 𝟭 _ :=
      NatIso.ofComponents (fun x => Iso.refl x)
        (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)
    exact @Functor.isEquivalence_of_comp_right _ _ _ _ _ _ (idW.app ⟨b⟩).toFunctor
      ιb hInc' (Functor.isEquivalence_of_iso e.symm)
  exact ⟨hId, hInc⟩

/-- A fiberwise equivalence `h : h_S ⟶ G` is representable étale (every base change by `t : h_T ⟶ G`
is represented by `T` with `𝟙 T`). -/
private lemma representableEtale_of_isFiberwiseEquiv {S : Scheme.{u}} {G : StackInGroupoids.{u}}
    (h : StackInGroupoids.Hom (schemeStack S) G)
    (hh : ∀ b : Scheme.{u}ᵒᵖ, (h.app ⟨b⟩).toFunctor.IsEquivalence) :
    IsRepresentableWith (HoldsViaSome @Etale) h := by
  refine ⟨(schemeStack S).isGroupoid, G.isGroupoid, ?_⟩
  intro T t
  have : ∀ b : Scheme.{u}ᵒᵖ, (h.app ⟨b⟩).toFunctor.IsEquivalence := hh
  let equivF (b : Scheme.{u}ᵒᵖ) :
      ((schemeStack T).toSchPseudofunctor.obj ⟨b⟩) ⥤
        CategoricalPullback (h.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
    { obj := fun x =>
        { fst := (h.app ⟨b⟩).toFunctor.objPreimage ((t.app ⟨b⟩).toFunctor.obj x)
          snd := x
          iso := (h.app ⟨b⟩).toFunctor.objObjPreimageIso ((t.app ⟨b⟩).toFunctor.obj x) }
      map := fun {x y} k => by
        obtain rfl := eqOfDiscHom k
        exact 𝟙 _
      map_id := fun _ => rfl
      map_comp := fun {x y z} k₁ k₂ => by
        obtain rfl := eqOfDiscHom k₁
        obtain rfl := eqOfDiscHom k₂
        simp }
  have hequiv : ∀ b : Scheme.{u}ᵒᵖ, (equivF b).IsEquivalence := by
    intro b
    refine
      { faithful := ⟨fun {_ _} _ _ _ => subDisc _ _⟩
        full := ⟨fun {x y} k => by
          obtain rfl := eqOfDiscHom k.snd
          refine ⟨𝟙 x, ?_⟩
          apply CategoricalPullback.hom_ext
          · apply (h.app ⟨b⟩).toFunctor.map_injective
            have hw : (h.app ⟨b⟩).toFunctor.map k.fst ≫ ((equivF b).obj x).iso.hom =
                ((equivF b).obj x).iso.hom := by
              have h1 : (h.app ⟨b⟩).toFunctor.map k.fst ≫ ((equivF b).obj x).iso.hom =
                  ((equivF b).obj x).iso.hom ≫ (t.app ⟨b⟩).toFunctor.map k.snd := k.w
              have h2 : k.snd = 𝟙 x := subDisc k.snd (𝟙 x)
              rw [h2, CategoryTheory.Functor.map_id, Category.comp_id] at h1
              exact h1
            have hcancel := (cancel_mono ((equivF b).obj x).iso.hom).mp
              (hw.trans (Category.id_comp _).symm)
            exact hcancel.trans (CategoryTheory.Functor.map_id _ _).symm
          · exact subDisc _ _⟩
        essSurj := ⟨fun c => by
          refine ⟨c.snd, ⟨CategoricalPullback.mkIso
            ((h.app ⟨b⟩).toFunctor.preimageIso
              (((equivF b).obj c.snd).iso ≪≫ c.iso.symm))
            (Iso.refl c.snd) ?_⟩⟩
          change (h.app ⟨b⟩).toFunctor.map
              ((h.app ⟨b⟩).toFunctor.preimageIso (((equivF b).obj c.snd).iso ≪≫ c.iso.symm)).hom ≫
            c.iso.hom = ((equivF b).obj c.snd).iso.hom ≫ (t.app ⟨b⟩).toFunctor.map (𝟙 c.snd)
          rw [Functor.preimageIso_hom, Functor.map_preimage, Iso.trans_hom, Iso.symm_hom,
            Category.assoc, Iso.inv_hom_id, Category.comp_id,
            CategoryTheory.Functor.map_id, Category.comp_id]⟩ }
  let R : SpaceRep h t :=
    { space := yoneda.obj T
      isAlgebraicSpace := IsAlgebraicSpace.yoneda_obj T
      equiv := equivF
      isEquivalence := hequiv
      naturality := fun {b b'} m =>
        NatIso.ofComponents
          (fun x =>
            let tNat := (Cat.Hom.toNatIso (t.naturality m.toLoc)).app x
            let hNat := (Cat.Hom.toNatIso (h.naturality m.toLoc)).app ((equivF b).obj x).fst
            let isoFst := (h.app ⟨b'⟩).toFunctor.preimageIso
              (((equivF b').obj (((schemeStack T).toSchPseudofunctor.map
                  m.toLoc).toFunctor.obj x)).iso ≪≫
                tNat ≪≫
                (G.toSchPseudofunctor.map m.toLoc).toFunctor.mapIso ((equivF b).obj x).iso.symm ≪≫
                hNat.symm)
            CategoricalPullback.mkIso isoFst (Iso.refl _) (by
              have h1 := twoFibreProduct_map_obj_iso_hom.{u, u + 1} h t m ((equivF b).obj x)
              change (h.app ⟨b'⟩).toFunctor.map isoFst.hom ≫
                  (((TauCeti.Stack.twoFiberProduct.{u + 1, u} h t).map m.toLoc).toFunctor.obj
                    ((equivF b).obj x)).iso.hom =
                ((equivF b').obj _).iso.hom ≫ (t.app ⟨b'⟩).toFunctor.map (𝟙 _)
              rw [h1, Functor.preimageIso_hom, Functor.map_preimage, CategoryTheory.Functor.map_id,
                Category.comp_id]
              dsimp only [Iso.trans_hom, Iso.symm_hom, hNat, tNat]
              erw [Category.assoc, Category.assoc, Category.assoc,
                ← Category.assoc ((Cat.Hom.toNatIso (h.naturality m.toLoc)).inv.app _),
                (Cat.Hom.toNatIso (h.naturality m.toLoc)).inv_hom_id_app, Category.id_comp,
                ← Category.assoc ((G.toSchPseudofunctor.map m.toLoc).toFunctor.map _),
                ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
                Category.id_comp, (Cat.Hom.toNatIso (t.naturality m.toLoc)).hom_inv_id_app x,
                Category.comp_id]))
          (fun {x y} k => by
            obtain rfl := eqOfDiscHom k
            have hk : k = 𝟙 x := subDisc k (𝟙 x)
            subst hk
            have hL : ((((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).map m.toLoc).toFunctor ⋙
                equivF b').map (𝟙 x)) = 𝟙 _ := CategoryTheory.Functor.map_id _ _
            have hR : ((equivF b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} h t m).map (𝟙 x)) = 𝟙 _ :=
              CategoryTheory.Functor.map_id _ _
            erw [hL, hR]
            exact (Category.id_comp _).trans (Category.comp_id _).symm) }
  have hToBase : R.toBase = 𝟙 (yoneda.obj T) := by
    ext b x; rfl
  refine ⟨R, ⟨⟨T, 𝟙 (yoneda.obj T), EtaleAtlas.of_isIso _⟩, ?_⟩⟩
  rw [Category.id_comp, hToBase]
  have : yoneda.preimage (𝟙 (yoneda.obj T)) = 𝟙 T := by
    apply yoneda.map_injective; simp
  rw [this]
  infer_instance

/-- Given a normal integral scheme `S` and a finite morphism `π : P ⟶ S` which is an isomorphism
over a nonempty open `O ⊆ S`, `π` admits a global section `σ : S ⟶ P` (`σ ≫ π = 𝟙 S`).
Proved via TauCeti's relative normalization recognition theorem. -/
@[blueprint "HodgeAtoms.Stack.exists_section_of_normal_finite_birational"]
lemma exists_section_of_normal_finite_birational {S P : Scheme.{u}}
    [IsIntegral S] [IsNormalScheme S]
    (π : P ⟶ S) [IsFinite π] (O : S.Opens) (hOne : (O : Set S).Nonempty)
    [IsIso (π ∣_ O)] :
    ∃ σ : S ⟶ P, σ ≫ π = 𝟙 S := by
  have hη : genericPoint S ∈ O := by
    by_contra hnot
    have hcl : closure {genericPoint S} ⊆ (O : Set S)ᶜ :=
      closure_minimal (Set.singleton_subset_iff.mpr hnot) O.isOpen.isClosed_compl
    rw [genericPoint_spec S] at hcl
    obtain ⟨x, hx⟩ := hOne
    exact hcl (Set.mem_univ x) hx
  let fη : Spec S.functionField ⟶ S := S.fromSpecStalk (genericPoint S)
  have hRange : Set.range fη ⊆ Set.range O.ι := by
    rintro _ ⟨x, rfl⟩
    have hx : fη x = genericPoint S := by
      have hcl : x = IsLocalRing.closedPoint (S.presheaf.stalk (genericPoint S)) := by
        apply PrimeSpectrum.ext
        have h1 : x.asIdeal = ⊥ :=
          (Ideal.eq_bot_or_top x.asIdeal).resolve_right x.isPrime.ne_top
        have h2 : (IsLocalRing.closedPoint (S.presheaf.stalk (genericPoint S))).asIdeal = ⊥ :=
          (Ideal.eq_bot_or_top _).resolve_right
            (IsLocalRing.closedPoint (S.presheaf.stalk (genericPoint S))).isPrime.ne_top
        exact h1.trans h2.symm
      rw [hcl]
      exact Scheme.fromSpecStalk_closedPoint
    exact ⟨⟨genericPoint S, hη⟩, hx.symm⟩
  let gη : Spec S.functionField ⟶ O.toScheme := IsOpenImmersion.lift O.ι fη hRange
  have hgη : gη ≫ O.ι = fη := IsOpenImmersion.lift_fac O.ι fη hRange
  let γ : Spec S.functionField ⟶ P := gη ≫ inv (π ∣_ O) ≫ (π ⁻¹ᵁ O).ι
  have hγ : fη = γ ≫ π := by
    dsimp only [γ]
    rw [Category.assoc, Category.assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc, hgη]
  have hIsoNorm : IsIso fη.fromNormalization := by
    rw [← MorphismProperty.isomorphisms.iff,
      IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := .isomorphisms _) _ (iSup_affineOpens_eq_top S)]
    intro Ω
    by_cases hΩne : (Ω.1 : Set S).Nonempty
    · have : Nonempty Ω.1 := hΩne.to_subtype
      have : IsDomain Γ(S, Ω.1) := IsIntegral.component_integral (X := S) Ω.1
      have : IsIntegrallyClosed Γ(S, Ω.1) :=
        IsNormalScheme.isIntegrallyClosed_of_isAffineOpen Ω.2
      exact TauCeti.AlgebraicGeometry.isIso_morphismRestrict_fromNormalization_of_isIntegrallyClosed Ω.2
    · change IsIso (fη.fromNormalization ∣_ Ω.1)
      have : IsEmpty Ω.1.toScheme := ⟨fun x => hΩne ⟨x.1, x.2⟩⟩
      have : IsEmpty (fη.fromNormalization ⁻¹ᵁ Ω.1).toScheme :=
        ⟨fun x => hΩne ⟨((fη.fromNormalization ∣_ Ω.1) x).1, ((fη.fromNormalization ∣_ Ω.1) x).2⟩⟩
      exact ⟨⟨(AlgebraicGeometry.isInitialOfIsEmpty (X := Ω.1.toScheme)).to _,
        (AlgebraicGeometry.isInitialOfIsEmpty (X := (fη.fromNormalization ⁻¹ᵁ Ω.1).toScheme)).hom_ext _ _,
        (AlgebraicGeometry.isInitialOfIsEmpty (X := Ω.1.toScheme)).hom_ext _ _⟩⟩
  refine ⟨inv fη.fromNormalization ≫ fη.normalizationDesc γ π hγ, ?_⟩
  rw [Category.assoc, Scheme.Hom.normalizationDesc_comp, IsIso.inv_hom_id]

/-- Pull back the birational open of a normalization datum along any morphism `q : h_U ⟶ W`.
Does NOT assume `q` is étale; produces `O : U.Opens` (`ι : V₀ ⟶ U`, `IsOpenImmersion ι`,
`O = ι.opensRange`), the point preimage equality `hkey`, and `IsIso (fV ∣_ O)`. -/
@[blueprint "HodgeAtoms.Stack.normalization_base_change_birational_open"]
lemma normalization_base_change_birational_open {B : Scheme.{u}}
    [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    {X : StackOver B} {W : IntegralClosedSubstack X}
    (ν : normalizationDatum X W) {U V : Scheme.{u}}
    (q : StackInGroupoids.Hom (schemeStack U) W.W.toStack)
    (R : SpaceRep ν.nu.left q) (eV : yoneda.obj V ≅ R.space)
    (fV : V ⟶ U) (hfV : yoneda.map fV = eV.hom ≫ R.toBase) :
    let f_dense := Classical.choose (points_map_continuous (Y := W.W.toStack) ν.birationalOpenMap.left)
    ∃ (V₀ : Scheme.{u}) (ι : V₀ ⟶ U) (_ : IsOpenImmersion ι),
      StackPoints.ofScheme q ⁻¹' Set.range f_dense = Set.range ι ∧
      IsIso (fV ∣_ ι.opensRange) := by
  classical
  let jBir : StackInGroupoids.Hom ν.birationalOpen.X W.W.toStack := ν.birationalOpenMap.left
  let nuMap : StackInGroupoids.Hom ν.source.X W.W.toStack := ν.nu.left
  obtain ⟨Ro, V₀, eo, hι_open⟩ := ν.birationalOpenImmersion.2.2.2.2.2.2.2.2 U q
  let ι : V₀ ⟶ U := yoneda.preimage (eo.inv ≫ Ro.toBase)
  have : IsOpenImmersion ι := hι_open
  let O : U.Opens := ι.opensRange
  let f_dense :=
    Classical.choose (points_map_continuous (Y := W.W.toStack) ν.birationalOpenMap.left)
  have hf_pt :=
    (Classical.choose_spec (points_map_continuous (Y := W.W.toStack)
      ν.birationalOpenMap.left)).2
  have hkey : StackPoints.ofScheme q ⁻¹' Set.range f_dense = Set.range ι := by
    have hgen := points_map_ofObj jBir f_dense hf_pt
    have hlift := representableOpenImmersion_lift_field_point jBir
      ν.birationalOpenImmersion.2.2.2.2.2.2 f_dense hf_pt
    have ofObj_iso : ∀ {T : Scheme.{u}} {z z' : W.W.toStack.toSchPseudofunctor.obj ⟨op T⟩}
        (_ : z ≅ z') (s : T), StackPoints.ofObj z s = StackPoints.ofObj z' s := by
      intro T z z' i s
      apply Quot.sound
      exact ⟨Spec (T.residueField s), ⟨T.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        𝟙 _, 𝟙 _, ⟨(W.W.toStack.toSchPseudofunctor.map
          (𝟙 (Spec (T.residueField s))).op.toLoc).toFunctor.mapIso
          ((W.W.toStack.toSchPseudofunctor.map
            (T.fromSpecResidueField s).op.toLoc).toFunctor.mapIso i)⟩⟩
    have mapComp : ∀ {A C T : Scheme.{u}} (g₁ : A ⟶ C) (g₂ : C ⟶ T)
        (z : W.W.toStack.toSchPseudofunctor.obj ⟨op T⟩),
        (W.W.toStack.toSchPseudofunctor.map g₁.op.toLoc).toFunctor.obj
            ((W.W.toStack.toSchPseudofunctor.map g₂.op.toLoc).toFunctor.obj z) ≅
          (W.W.toStack.toSchPseudofunctor.map (g₁ ≫ g₂).op.toLoc).toFunctor.obj z :=
      fun g₁ g₂ z =>
        ((Cat.Hom.toNatIso (W.W.toStack.toSchPseudofunctor.mapComp g₂.op.toLoc g₁.op.toLoc)).app z).symm
    have ofObj_map : ∀ {A T : Scheme.{u}} (g : A ⟶ T)
        (z : W.W.toStack.toSchPseudofunctor.obj ⟨op T⟩) (a : A),
        StackPoints.ofObj ((W.W.toStack.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj z) a =
          StackPoints.ofObj z (g a) := by
      intro A T g z a
      apply Quot.sound
      refine ⟨Spec (A.residueField a), ⟨A.residueField a, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        𝟙 _, Spec.map (g.residueFieldMap a), ⟨?_⟩⟩
      exact (Cat.Hom.toNatIso (W.W.toStack.toSchPseudofunctor.mapId _)).app _ ≪≫
        mapComp _ _ _ ≪≫
        eqToIso (by rw [Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]) ≪≫
        (mapComp _ _ _).symm
    have discIso : ∀ {A : Scheme.{u}}
        {M N : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).obj ⟨op A⟩},
        pt (yoneda.obj U) M = pt (yoneda.obj U) N → (M ≅ N) := fun h =>
      ⟨homOfEq (yoneda.obj U) h, homOfEq (yoneda.obj U) h.symm, Subsingleton.elim _ _,
        Subsingleton.elim _ _⟩
    have pnat : ∀ {A : Scheme.{u}} (g : A ⟶ U),
        (q.app ⟨op A⟩).toFunctor.obj (show ULift.{u + 1} (Discrete (A ⟶ U)) from ⟨⟨g⟩⟩) ≅
          (W.W.toStack.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
            ((q.app ⟨op U⟩).toFunctor.obj (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)) :=
      fun g => (q.app _).toFunctor.mapIso (discIso (by exact Category.comp_id g)) ≪≫
        (Cat.Hom.toNatIso (q.naturality g.op.toLoc)).app _
    have hιapp : ∀ {A : Scheme.{u}} (x : Ro.space.obj (op A)),
        eo.hom.app (op A) x ≫ ι = Ro.toBase.app (op A) x := by
      intro A x
      rw [show eo.hom.app (op A) x ≫ ι = (yoneda.map ι).app (op A) (eo.hom.app (op A) x) from rfl,
        Functor.map_preimage]
      simp
    ext s
    constructor
    · rintro ⟨ξ, hξ⟩
      let c := U.fromSpecResidueField s
      let b : Scheme.{u}ᵒᵖ := op (Spec (U.residueField s))
      let wObj : W.W.toStack.toSchPseudofunctor.obj ⟨op (Spec (U.residueField s))⟩ :=
        (W.W.toStack.toSchPseudofunctor.map c.op.toLoc).toFunctor.obj
          ((q.app ⟨op U⟩).toFunctor.obj (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩))
      obtain ⟨x, ⟨hx⟩⟩ := hlift (U.residueField s) wObj ⟨ξ, hξ⟩
      let P : CategoricalPullback (jBir.app ⟨b⟩).toFunctor (q.app ⟨b⟩).toFunctor :=
        ⟨x, (show ULift.{u + 1} (Discrete (Spec (U.residueField s) ⟶ U)) from ⟨⟨c⟩⟩),
          hx ≪≫ (pnat c).symm⟩
      have := Ro.isEquivalence b
      let r0 := (Ro.equiv b).objPreimage P
      have hr : Ro.toBase.app b r0.down.as = c :=
        hom_eq (yoneda.obj U) ((Ro.equiv b).objObjPreimageIso P).hom.snd
      let g : Spec (U.residueField s) ⟶ V₀ := eo.hom.app b r0.down.as
      refine ⟨g (IsLocalRing.closedPoint _), ?_⟩
      have hc : g ≫ ι = c := (hιapp _).trans hr
      rw [show ι (g (IsLocalRing.closedPoint _)) = (g ≫ ι) (IsLocalRing.closedPoint _) from rfl, hc]
      exact Scheme.fromSpecResidueField_apply _ _
    · rintro ⟨v, rfl⟩
      let b : Scheme.{u}ᵒᵖ := op V₀
      let r0 : Ro.space.obj b := eo.inv.app b (𝟙 V₀)
      let P := Ro.objOf r0
      have hsnd : pt (yoneda.obj U) P.snd = pt (yoneda.obj U)
          (show (schemeStack U).toSchPseudofunctor.obj ⟨op V₀⟩ from
            (show ULift.{u + 1} (Discrete (V₀ ⟶ U)) from ⟨⟨ι⟩⟩)) := by
        have h2 : eo.hom.app b r0 = 𝟙 V₀ := by
          simp only [r0]
          rw [← ConcreteCategory.comp_apply, Iso.inv_hom_id_app]
          rfl
        have := hιapp r0
        rw [h2, Category.id_comp] at this
        exact this.symm
      refine ⟨StackPoints.ofObj (X := ν.birationalOpen.X) P.fst v, ?_⟩
      rw [hgen V₀ P.fst v,
        ofObj_iso (P.iso ≪≫ (q.app ⟨b⟩).toFunctor.mapIso (discIso hsnd) ≪≫ pnat ι) v,
        ofObj_map]
      rfl
  have hIsoO : IsIso (fV ∣_ O) := by
    have hIsoYon : IsIso (yoneda.map (fV ∣_ O)) := by
      have : ∀ b : Scheme.{u}ᵒᵖ, IsIso ((yoneda.map (fV ∣_ O)).app b) := by
        intro b
        rw [isIso_iff_bijective]
        have hLiftO : ∀ (s : b.unop ⟶ O.toScheme),
            ∃ s₀ : b.unop ⟶ V₀, s₀ ≫ ι = s ≫ O.ι := by
          intro s
          refine ⟨IsOpenImmersion.lift ι (s ≫ O.ι) (by
            rintro _ ⟨x, rfl⟩
            exact (s x).2), IsOpenImmersion.lift_fac _ _ _⟩
        have hToBase_V : ∀ (t : b.unop ⟶ V),
            R.toBase.app b (eV.hom.app b t) = t ≫ fV := by
          intro t
          have h1 := congrFun (congrArg (fun η => η.app b) hfV) t
          simpa using h1.symm
        have hToBase_O : ∀ (s₀ : b.unop ⟶ V₀),
            Ro.toBase.app b (eo.inv.app b s₀) = s₀ ≫ ι := by
          intro s₀
          have h1 : (eo.inv ≫ Ro.toBase).app b s₀ = (yoneda.map ι).app b s₀ :=
            congrFun (congrArg (fun η => η.app b)
              (yoneda.map_preimage (eo.inv ≫ Ro.toBase)).symm) s₀
          simpa using h1
        constructor
        · intro (t₁ : b.unop ⟶ (fV ⁻¹ᵁ O).toScheme) (t₂ : b.unop ⟶ (fV ⁻¹ᵁ O).toScheme) ht
          let s : b.unop ⟶ O.toScheme := t₁ ≫ (fV ∣_ O)
          obtain ⟨s₀, hs₀⟩ := hLiftO s
          let vObj := Ro.objOf (eo.inv.app b s₀)
          have hvSnd : pt (yoneda.obj U) vObj.snd = s ≫ O.ι :=
            (hToBase_O s₀).trans hs₀
          let p₁ := R.objOf (eV.hom.app b (t₁ ≫ (fV ⁻¹ᵁ O).ι))
          let p₂ := R.objOf (eV.hom.app b (t₂ ≫ (fV ⁻¹ᵁ O).ι))
          have hp₁Snd : pt (yoneda.obj U) p₁.snd = s ≫ O.ι := by
            change R.toBase.app b (eV.hom.app b (t₁ ≫ (fV ⁻¹ᵁ O).ι)) = s ≫ O.ι
            rw [hToBase_V, Category.assoc, ← morphismRestrict_ι]
            rfl
          have hp₂Snd : pt (yoneda.obj U) p₂.snd = s ≫ O.ι := by
            change R.toBase.app b (eV.hom.app b (t₂ ≫ (fV ⁻¹ᵁ O).ι)) = s ≫ O.ι
            rw [hToBase_V, Category.assoc, ← morphismRestrict_ι, ← Category.assoc]
            exact congrArg (· ≫ O.ι) ht.symm
          have hSndIso₁ : p₁.snd ≅ vObj.snd :=
            ⟨homOfEq (yoneda.obj U) (hp₁Snd.trans hvSnd.symm),
             homOfEq (yoneda.obj U) (hvSnd.trans hp₁Snd.symm),
             Discrete.hom_eq, Discrete.hom_eq⟩
          have hSndIso₂ : p₂.snd ≅ vObj.snd :=
            ⟨homOfEq (yoneda.obj U) (hp₂Snd.trans hvSnd.symm),
             homOfEq (yoneda.obj U) (hvSnd.trans hp₂Snd.symm),
             Discrete.hom_eq, Discrete.hom_eq⟩
          let c₁ : CategoricalPullback (nuMap.app ⟨b⟩).toFunctor (jBir.app ⟨b⟩).toFunctor :=
            ⟨p₁.fst, vObj.fst, p₁.iso ≪≫ (q.app ⟨b⟩).toFunctor.mapIso hSndIso₁ ≪≫ vObj.iso.symm⟩
          let c₂ : CategoricalPullback (nuMap.app ⟨b⟩).toFunctor (jBir.app ⟨b⟩).toFunctor :=
            ⟨p₂.fst, vObj.fst, p₂.iso ≪≫ (q.app ⟨b⟩).toFunctor.mapIso hSndIso₂ ≪≫ vObj.iso.symm⟩
          let Snd := ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} nuMap jBir).app ⟨b⟩).toFunctor
          have : Snd.IsEquivalence :=
            (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mp
              ν.birationalProjectionEquivalence b.unop
          let γIso : c₁ ≅ c₂ := Snd.preimageIso (Iso.refl vObj.fst)
          have hγSnd : γIso.hom.snd = 𝟙 vObj.fst := by
            change Snd.map γIso.hom = (Iso.refl vObj.fst).hom
            exact Snd.map_preimage _
          have hγW : (nuMap.app ⟨b⟩).toFunctor.map γIso.hom.fst ≫ c₂.iso.hom = c₁.iso.hom := by
            have hw := γIso.hom.w
            rw [hγSnd, CategoryTheory.Functor.map_id, Category.comp_id] at hw
            exact hw
          have hpIso : p₁ ≅ p₂ := CategoricalPullback.mkIso
            ((CategoricalPullback.π₁ (nuMap.app ⟨b⟩).toFunctor (jBir.app ⟨b⟩).toFunctor).mapIso γIso)
            (hSndIso₁ ≪≫ hSndIso₂.symm) (by
              change (nuMap.app ⟨b⟩).toFunctor.map γIso.hom.fst ≫ p₂.iso.hom =
                p₁.iso.hom ≫ (q.app ⟨b⟩).toFunctor.map (hSndIso₁.hom ≫ hSndIso₂.inv)
              apply (cancel_mono ((q.app ⟨b⟩).toFunctor.map hSndIso₂.hom)).1
              have hR : (p₁.iso.hom ≫ (q.app ⟨b⟩).toFunctor.map (hSndIso₁.hom ≫ hSndIso₂.inv)) ≫
                  (q.app ⟨b⟩).toFunctor.map hSndIso₂.hom =
                  p₁.iso.hom ≫ (q.app ⟨b⟩).toFunctor.map hSndIso₁.hom := by
                erw [Category.assoc, ← (q.app ⟨b⟩).toFunctor.map_comp, Category.assoc,
                  Iso.inv_hom_id, Category.comp_id]
              erw [hR]
              apply (cancel_mono vObj.iso.inv).1
              dsimp only [c₁, c₂, Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.mapIso_hom] at hγW
              erw [Category.assoc, Category.assoc, Category.assoc]
              exact hγW)
          have hptEq : eV.hom.app b (t₁ ≫ (fV ⁻¹ᵁ O).ι) = eV.hom.app b (t₂ ≫ (fV ⁻¹ᵁ O).ι) := by
            have := R.pointOf_eq_iff.2 ⟨hpIso⟩
            rwa [R.pointOf_objOf, R.pointOf_objOf] at this
          have hcompEq : t₁ ≫ (fV ⁻¹ᵁ O).ι = t₂ ≫ (fV ⁻¹ᵁ O).ι :=
            (ConcreteCategory.bijective_of_isIso (eV.hom.app b)).1 hptEq
          exact (cancel_mono (fV ⁻¹ᵁ O).ι).1 hcompEq
        · intro (s : b.unop ⟶ O.toScheme)
          obtain ⟨s₀, hs₀⟩ := hLiftO s
          let vObj := Ro.objOf (eo.inv.app b s₀)
          have hvSnd : pt (yoneda.obj U) vObj.snd = s ≫ O.ι :=
            (hToBase_O s₀).trans hs₀
          let Snd := ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} nuMap jBir).app ⟨b⟩).toFunctor
          have : Snd.IsEquivalence :=
            (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mp
              ν.birationalProjectionEquivalence b.unop
          let c := Snd.objPreimage vObj.fst
          let hcIso : c.snd ≅ vObj.fst := Snd.objObjPreimageIso vObj.fst
          let pObj : CategoricalPullback (nuMap.app ⟨b⟩).toFunctor (q.app ⟨b⟩).toFunctor :=
            ⟨c.fst, vObj.snd,
              c.iso ≪≫ (jBir.app ⟨b⟩).toFunctor.mapIso hcIso ≪≫ vObj.iso⟩
          let tV : b.unop ⟶ V := eV.inv.app b (R.pointOf pObj)
          have htVfV : tV ≫ fV = s ≫ O.ι := by
            rw [← hToBase_V tV]
            have hinv : eV.hom.app b tV = R.pointOf pObj := by
              simp only [tV]
              rw [← ConcreteCategory.comp_apply, Iso.inv_hom_id_app]
              rfl
            rw [hinv]
            obtain ⟨ep⟩ := R.pointOf_eq_iff.1 (R.pointOf_objOf (R.pointOf pObj))
            exact (hom_eq (yoneda.obj U) ep.hom.snd).trans hvSnd
          have htV_mem : Set.range tV ⊆ Set.range (fV ⁻¹ᵁ O).ι := by
            rintro _ ⟨x, rfl⟩
            have hx : fV (tV x) = O.ι (s x) := by
              rw [← Scheme.Hom.comp_apply, htVfV, Scheme.Hom.comp_apply]
            exact ⟨⟨tV x, by show fV (tV x) ∈ O; rw [hx]; exact (s x).2⟩, rfl⟩
          let t : b.unop ⟶ (fV ⁻¹ᵁ O).toScheme :=
            IsOpenImmersion.lift (fV ⁻¹ᵁ O).ι tV htV_mem
          have ht_ι : t ≫ (fV ⁻¹ᵁ O).ι = tV := IsOpenImmersion.lift_fac _ _ _
          refine ⟨t, ?_⟩
          change t ≫ (fV ∣_ O) = s
          apply (cancel_mono O.ι).1
          rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, ht_ι, htVfV]
      exact NatIso.isIso_of_isIso_app _
    exact isIso_of_fully_faithful yoneda (fV ∣_ O)
  exact ⟨V₀, ι, hι_open, hkey, hIsoO⟩

/-- When `q : h_U ⟶ W` is representable étale and `fV : V ⟶ U` is finite, `V` is normal and
the birational open `O ⊆ U` is dense in `U` with dense preimage in `V`. -/
private lemma normalization_base_change_etale_open {B : Scheme.{u}}
    [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    {X : StackOver B} {W : IntegralClosedSubstack X}
    (ν : normalizationDatum X W) {U V : Scheme.{u}}
    (q : StackInGroupoids.Hom (schemeStack U) W.W.toStack)
    (hq : IsRepresentableWith (HoldsViaSome @Etale) q)
    (R : SpaceRep ν.nu.left q) (eV : yoneda.obj V ≅ R.space)
    (fV : V ⟶ U) (hfV : yoneda.map fV = eV.hom ≫ R.toBase) [IsFinite fV] :
    IsNormalScheme V ∧
    ∃ O : U.Opens, Dense (O : Set U) ∧ Dense (fV ⁻¹ᵁ O : Set V) ∧ IsIso (fV ∣_ O) := by
  classical
  have representableFlatLfp : ∀ {Z : StackInGroupoids.{u}} {T : Scheme.{u}}
      (t : StackInGroupoids.Hom (schemeStack T) Z),
      IsRepresentableWith (HoldsViaSome @Etale) t →
      IsRepresentableWith
        (HoldsViaSome (fun {V₁ V₂ : Scheme.{u}} (f : V₁ ⟶ V₂) =>
          Flat f ∧ LocallyOfFinitePresentation f)) t := by
    intro Z T t ht
    rcases ht with ⟨hSource, hTarget, hRepresentations⟩
    refine ⟨hSource, hTarget, fun S p => ?_⟩
    obtain ⟨R₀, π, hπ⟩ := hRepresentations S p
    exact ⟨R₀, ⟨π, (Etale.iff_flat_and_formallyUnramified.mp hπ).1,
      (Etale.iff_flat_and_formallyUnramified.mp hπ).2.2⟩⟩
  let eB := bicatEquivOfPresheafIso eV
  have hfstEt : IsRepresentableWith (HoldsViaSome @Etale)
      (R.bicategoricalEquivalence.hom.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ν.nu.left q)) :=
    R.firstProjection_isRepresentableWith ν.source.X.isGroupoid hq
  let qV : StackInGroupoids.Hom (schemeStack V) ν.source.X :=
    eB.hom.vcomp (R.bicategoricalEquivalence.hom.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ν.nu.left q))
  have hqV_et : IsRepresentableWith (HoldsViaSome @Etale) qV :=
    IsRepresentableWith.comp_equivalence eB hfstEt
  have hNormV : IsNormalScheme V := ν.normal_etale_chart V qV hqV_et
  obtain ⟨V₀, ι, hι_open, hkey, hIsoO⟩ :=
    normalization_base_change_birational_open ν q R eV fV hfV
  have : IsOpenImmersion ι := hι_open
  let O : U.Opens := ι.opensRange
  let f_dense :=
    Classical.choose (points_map_continuous (Y := W.W.toStack) ν.birationalOpenMap.left)
  have hf_pt :=
    (Classical.choose_spec (points_map_continuous (Y := W.W.toStack)
      ν.birationalOpenMap.left)).2
  have hf_dense := ν.birationalDense
  have hDenseO : Dense (O : Set U) := by
    let _ : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology W.W.toStack
    have hq_open : IsOpenMap (StackPoints.ofScheme q) :=
      etaleAtlas_isOpenMap q (representableFlatLfp q hq)
    rw [dense_iff_inter_open]
    intro A hA hAne
    obtain ⟨_, ⟨a, haA, haEq⟩, ⟨v, hvEq⟩⟩ :=
      hf_dense.inter_open_nonempty _ (hq_open A hA) (hAne.image _)
    have haO : a ∈ Set.range ι := by
      rw [← hkey]; exact ⟨v, hvEq.trans haEq.symm⟩
    exact ⟨a, haA, haO⟩
  have hDensePre : Dense (fV ⁻¹ᵁ O : Set V) := by
    let _ : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology W.W.toStack
    let _ : TopologicalSpace (dmFiniteTypeProperStacks.points ν.source.X) :=
      dmFiniteTypeProperStacks.pointsTopology ν.source.X
    let nuMap : StackInGroupoids.Hom ν.source.X W.W.toStack := ν.nu.left
    let jBir : StackInGroupoids.Hom ν.birationalOpen.X W.W.toStack := ν.birationalOpenMap.left
    obtain ⟨g_ν, hg_cont, hg_pt⟩ := points_map_continuous nuMap
    have hgqV : ∀ v : V, g_ν (StackPoints.ofScheme qV v) = StackPoints.ofScheme q (fV v) := by
      intro v
      change g_ν (dmFiniteTypeProperStacks.pointOfScheme ν.source.X V qV v) =
        StackPoints.ofScheme q (fV v)
      rw [hg_pt V qV v]
      let cV := R.objOf (eV.hom.app (op V) (𝟙 V))
      have hcV_snd : pt (yoneda.obj U) cV.snd = fV := by
        have h1 := congrFun (congrArg (fun η => η.app (op V)) hfV.symm) (𝟙 V)
        exact h1.trans (Category.id_comp fV)
      have hIsoV : ((qV.vcomp nuMap).app ⟨op V⟩).toFunctor.obj
            (show ULift.{u + 1} (Discrete (V ⟶ V)) from ⟨⟨𝟙 V⟩⟩) ≅
          (W.W.toStack.toSchPseudofunctor.map fV.op.toLoc).toFunctor.obj
            ((q.app ⟨op U⟩).toFunctor.obj
              (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)) := by
        have hdisc : cV.snd ≅
            (show ULift.{u + 1} (Discrete (V ⟶ U)) from ⟨⟨fV⟩⟩) :=
          ⟨homOfEq (yoneda.obj U) hcV_snd, homOfEq (yoneda.obj U) hcV_snd.symm,
            Discrete.hom_eq, Discrete.hom_eq⟩
        have hnat : (q.app ⟨op V⟩).toFunctor.obj
            (show ULift.{u + 1} (Discrete (V ⟶ U)) from ⟨⟨fV⟩⟩) ≅
            (W.W.toStack.toSchPseudofunctor.map fV.op.toLoc).toFunctor.obj
              ((q.app ⟨op U⟩).toFunctor.obj
                (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)) :=
          (q.app _).toFunctor.mapIso
            (eqToIso (congrArg (fun r => (⟨⟨r⟩⟩ : ULift.{u + 1} (Discrete (V ⟶ U))))
              (Category.comp_id fV).symm)) ≪≫
            (Cat.Hom.toNatIso (q.naturality fV.op.toLoc)).app
              (show (schemeStack U).toSchPseudofunctor.obj ⟨op U⟩ from ⟨⟨𝟙 U⟩⟩)
        exact cV.iso ≪≫ (q.app ⟨op V⟩).toFunctor.mapIso hdisc ≪≫ hnat
      apply Quot.sound
      refine ⟨Spec (V.residueField v), ⟨V.residueField v, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        𝟙 _, Spec.map (fV.residueFieldMap v), ⟨?_⟩⟩
      let G := W.W.toStack.toSchPseudofunctor
      have hSpecComm : fV.op.toLoc ≫ (V.fromSpecResidueField v).op.toLoc =
          (U.fromSpecResidueField (fV v)).op.toLoc ≫ (Spec.map (fV.residueFieldMap v)).op.toLoc := by
        change Quiver.Hom.toLoc (V.fromSpecResidueField v ≫ fV).op =
          Quiver.Hom.toLoc (Spec.map (fV.residueFieldMap v) ≫ U.fromSpecResidueField (fV v)).op
        rw [Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
      exact (Cat.Hom.toNatIso (G.mapId _)).app _ ≪≫
        (G.map (V.fromSpecResidueField v).op.toLoc).toFunctor.mapIso hIsoV ≪≫
        ((Cat.Hom.toNatIso (G.mapComp fV.op.toLoc (V.fromSpecResidueField v).op.toLoc)).app _).symm ≪≫
        eqToIso (congrArg (fun m => (G.map m).toFunctor.obj
          ((q.app ⟨op U⟩).toFunctor.obj
            (show (schemeStack U).toSchPseudofunctor.obj ⟨op U⟩ from
              (⟨⟨𝟙 U⟩⟩ : ULift.{u + 1} (Discrete (U ⟶ U)))))) hSpecComm) ≪≫
        (Cat.Hom.toNatIso (G.mapComp (U.fromSpecResidueField (fV v)).op.toLoc
          (Spec.map (fV.residueFieldMap v)).op.toLoc)).app _
    have hOpenRange : IsOpen (Set.range f_dense) :=
      representableOpenImmersion_points_range_isOpen jBir
        ν.birationalOpenImmersion.2.2.2.2.2.2 f_dense hf_pt
    have hOpenPre : IsOpen (g_ν ⁻¹' Set.range f_dense) := hOpenRange.preimage hg_cont
    have hPreNe : (g_ν ⁻¹' Set.range f_dense).Nonempty := by
      have hWne : Nonempty (dmFiniteTypeProperStacks.points W.W.toStack) := W.irreducible.toNonempty
      obtain ⟨wpt⟩ := hWne
      obtain ⟨_, -, ⟨vpt, rfl⟩⟩ := hf_dense.inter_open_nonempty Set.univ isOpen_univ ⟨wpt, trivial⟩
      induction vpt using Quot.ind with
      | _ a =>
      let Snd := ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} nuMap jBir).app ⟨op a.S⟩).toFunctor
      have : Snd.IsEquivalence :=
        (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mp
          ν.birationalProjectionEquivalence a.S
      let c := Snd.objPreimage a.x
      have hcIso : c.snd ≅ a.x := Snd.objObjPreimageIso a.x
      refine ⟨Quot.mk _ ⟨a.S, a.isSpecOfField, c.fst⟩, Quot.mk _ a, ?_⟩
      have hgen1 := points_map_ofObj jBir f_dense hf_pt
      have hgen2 := points_map_ofObj nuMap g_ν hg_pt
      obtain ⟨L, hL, ⟨eL⟩⟩ := a.isSpecOfField
      let _ : Field L := hL.toField
      let ptS : a.S := eL.inv (IsLocalRing.closedPoint L)
      have hptS_eq : ∀ {Z : StackInGroupoids.{u}}
          (z : Z.toSchPseudofunctor.obj ⟨op a.S⟩),
          StackPoints.ofObj z ptS = Quot.mk _ ⟨a.S, ⟨L, hL, ⟨eL⟩⟩, z⟩ := by
        intro Z z
        apply Quot.sound
        refine ⟨Spec (a.S.residueField ptS),
          ⟨a.S.residueField ptS, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          𝟙 _, a.S.fromSpecResidueField ptS, ⟨?_⟩⟩
        exact (Cat.Hom.toNatIso (Z.toSchPseudofunctor.mapId _)).app _
      have hEqPt : g_ν (Quot.mk _ ⟨a.S, ⟨L, hL, ⟨eL⟩⟩, c.fst⟩) =
          f_dense (Quot.mk _ ⟨a.S, ⟨L, hL, ⟨eL⟩⟩, a.x⟩) := by
        erw [← hptS_eq c.fst, ← hptS_eq a.x, hgen1, hgen2]
        apply Quot.sound
        exact ⟨Spec (a.S.residueField ptS),
          ⟨a.S.residueField ptS, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          𝟙 _, 𝟙 _, ⟨(W.W.toStack.toSchPseudofunctor.map
            (𝟙 (Spec (a.S.residueField ptS))).op.toLoc).toFunctor.mapIso
            ((W.W.toStack.toSchPseudofunctor.map
              (a.S.fromSpecResidueField ptS).op.toLoc).toFunctor.mapIso
              (c.iso ≪≫ (jBir.app ⟨op a.S⟩).toFunctor.mapIso hcIso))⟩⟩
      exact hEqPt.symm
    have hPreIrred : PreirreducibleSpace (dmFiniteTypeProperStacks.points ν.source.X) := by
      let incWhole : StackInGroupoids.Hom ν.sourceWhole.W.toStack ν.source.X :=
        (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left
      obtain ⟨h_inc, h_inc_cont, h_inc_pt⟩ := points_map_continuous incWhole
      have hSurj : Function.Surjective h_inc := by
        refine Quot.ind fun a => ?_
        have hmem : ν.sourceWhole.W.objects.prop ⟨op a.S⟩ a.x := by
          rw [ν.source_is_whole]; trivial
        let aW : ν.sourceWhole.W.toStack.toSchPseudofunctor.obj ⟨op a.S⟩ := ⟨a.x, hmem⟩
        refine ⟨Quot.mk _ ⟨a.S, a.isSpecOfField, aW⟩, ?_⟩
        obtain ⟨L, hL, ⟨eL⟩⟩ := a.isSpecOfField
        let _ : Field L := hL.toField
        let ptS : a.S := eL.inv (IsLocalRing.closedPoint L)
        have hptS_eq : ∀ {Z : StackInGroupoids.{u}}
            (z : Z.toSchPseudofunctor.obj ⟨op a.S⟩),
            StackPoints.ofObj z ptS = Quot.mk _ ⟨a.S, a.isSpecOfField, z⟩ := by
          intro Z z
          apply Quot.sound
          refine ⟨Spec (a.S.residueField ptS),
            ⟨a.S.residueField ptS, Field.toIsField _, ⟨Iso.refl _⟩⟩,
            𝟙 _, a.S.fromSpecResidueField ptS, ⟨?_⟩⟩
          exact (Cat.Hom.toNatIso (Z.toSchPseudofunctor.mapId _)).app _
        rw [← hptS_eq (Z := ν.sourceWhole.W.toStack) aW,
          points_map_ofObj incWhole h_inc h_inc_pt]
        exact hptS_eq (Z := ν.source.X) a.x
      let _ : TopologicalSpace (dmFiniteTypeProperStacks.points ν.sourceWhole.W.toStack) :=
        dmFiniteTypeProperStacks.pointsTopology ν.sourceWhole.W.toStack
      have : IrreducibleSpace (dmFiniteTypeProperStacks.points ν.sourceWhole.W.toStack) :=
        ν.sourceWhole.irreducible
      exact ⟨by
        rw [← hSurj.range_eq, ← Set.image_univ]
        exact IsPreirreducible.image PreirreducibleSpace.isPreirreducible_univ
          h_inc h_inc_cont.continuousOn⟩
    have hqV_open : IsOpenMap (StackPoints.ofScheme qV) :=
      etaleAtlas_isOpenMap qV (representableFlatLfp qV hqV_et)
    rw [dense_iff_inter_open]
    intro A hA hAne
    have hImgNe : (Set.univ ∩ (StackPoints.ofScheme qV '' A)).Nonempty := by
      rw [Set.univ_inter]; exact hAne.image _
    have hPreNe' : (Set.univ ∩ (g_ν ⁻¹' Set.range f_dense)).Nonempty := by
      rw [Set.univ_inter]; exact hPreNe
    obtain ⟨wPt, -, ⟨a, haA, haEq⟩, haPre⟩ :=
      hPreIrred.isPreirreducible_univ (StackPoints.ofScheme qV '' A)
        (g_ν ⁻¹' Set.range f_dense) (hqV_open A hA) hOpenPre hImgNe hPreNe'
    have haO : fV a ∈ O := by
      change fV a ∈ Set.range ι
      rw [← hkey]
      show StackPoints.ofScheme q (fV a) ∈ Set.range f_dense
      rw [← hgqV a]
      change g_ν (StackPoints.ofScheme qV a) ∈ Set.range f_dense
      rw [haEq]; exact haPre
    exact ⟨a, haA, haO⟩
  exact ⟨hNormV, O, hDenseO, hDensePre, hIsoO⟩

/-- For a pullback square of presheaves `Q ⟶ S`, `Q ⟶ T` over an algebraic space `F`, build a
`SpaceRep` of the corresponding `ofPresheafHom` morphisms with `.space = yoneda.obj Q`,
`.toSource = yoneda.map qS`, and `.toBase = yoneda.map qT`. -/
private noncomputable def spaceRepOfPresheafPullback {F : SchemePresheaf.{u}}
    {S T Q : Scheme.{u}} {hS : yoneda.obj S ⟶ F} {hT : yoneda.obj T ⟶ F}
    (qS : Q ⟶ S) (qT : Q ⟶ T)
    (hpb : IsPullback (yoneda.map qS) (yoneda.map qT) hS hT) :
    SpaceRep (HodgeAtoms.Stack.ofPresheafHom hS) (HodgeAtoms.Stack.ofPresheafHom hT) := by
  have hcomm : ∀ (b : Scheme.{u}ᵒᵖ) (x : b.unop ⟶ Q),
      hS.app b (x ≫ qS) = hT.app b (x ≫ qT) := by
    intro b x
    have h := congrFun (congrArg (fun η => η.app b) hpb.w) x
    exact h
  let equivF (b : Scheme.{u}ᵒᵖ) :
      ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj Q)).obj ⟨b⟩) ⥤
        CategoricalPullback
          ((HodgeAtoms.Stack.ofPresheafHom hS).app ⟨b⟩).toFunctor
          ((HodgeAtoms.Stack.ofPresheafHom hT).app ⟨b⟩).toFunctor :=
    { obj := fun x =>
        { fst := ⟨⟨x.down.as ≫ qS⟩⟩
          snd := ⟨⟨x.down.as ≫ qT⟩⟩
          iso := eqToIso (congrArg (fun z => (⟨⟨z⟩⟩ : ULift.{u + 1} (Discrete (F.obj b))))
            (hcomm b x.down.as)) }
      map := fun {x y} k => by
        obtain rfl := eqOfDiscHom k
        exact 𝟙 _
      map_id := fun _ => rfl
      map_comp := fun {x y z} k₁ k₂ => by
        obtain rfl := eqOfDiscHom k₁
        obtain rfl := eqOfDiscHom k₂
        simp }
  have hequiv : ∀ b : Scheme.{u}ᵒᵖ, (equivF b).IsEquivalence := by
    intro b
    refine
      { faithful := ⟨fun {_ _} _ _ _ => subDisc _ _⟩
        full := ⟨fun {x y} k => by
          have hS_eq : x.down.as ≫ qS = y.down.as ≫ qS := hom_eq (yoneda.obj S) k.fst
          have hT_eq : x.down.as ≫ qT = y.down.as ≫ qT := hom_eq (yoneda.obj T) k.snd
          have hxy : x.down.as = y.down.as := by
            apply yoneda.map_injective
            apply hpb.hom_ext
            · simp [← Functor.map_comp, hS_eq]
            · simp [← Functor.map_comp, hT_eq]
          have hxy' : x = y := by
            rcases x with ⟨⟨x⟩⟩; rcases y with ⟨⟨y⟩⟩
            exact congrArg (fun z => (⟨⟨z⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ Q)))) hxy
          subst hxy'
          exact ⟨𝟙 x, CategoricalPullback.hom_ext (subDisc _ _) (subDisc _ _)⟩⟩
        essSurj := ⟨fun c => by
          have hc : hS.app b c.fst.down.as = hT.app b c.snd.down.as :=
            hom_eq F c.iso.hom
          have hsq : yoneda.map c.fst.down.as ≫ hS = yoneda.map c.snd.down.as ≫ hT :=
            yonedaEquiv.injective (by simpa [yonedaEquiv] using hc)
          let u : b.unop ⟶ Q := yoneda.preimage (hpb.lift (yoneda.map c.fst.down.as)
            (yoneda.map c.snd.down.as) hsq)
          have huS : u ≫ qS = c.fst.down.as := by
            apply yoneda.map_injective
            rw [Functor.map_comp, yoneda.map_preimage, hpb.lift_fst]
          have huT : u ≫ qT = c.snd.down.as := by
            apply yoneda.map_injective
            rw [Functor.map_comp, yoneda.map_preimage, hpb.lift_snd]
          refine ⟨⟨⟨u⟩⟩, ⟨CategoricalPullback.mkIso
            (eqToIso (congrArg (fun z => (⟨⟨z⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ S)))) huS))
            (eqToIso (congrArg (fun z => (⟨⟨z⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ T)))) huT))
            (subDisc _ _)⟩⟩⟩ }
  exact
    { space := yoneda.obj Q
      isAlgebraicSpace := IsAlgebraicSpace.yoneda_obj Q
      equiv := equivF
      isEquivalence := hequiv
      naturality := fun {b b'} m =>
        NatIso.ofComponents
          (fun x => CategoricalPullback.mkIso
            (eqToIso (congrArg (fun z => (⟨⟨z⟩⟩ : ULift.{u + 1} (Discrete (b'.unop ⟶ S))))
              (Category.assoc m.unop x.down.as qS)))
            (eqToIso (congrArg (fun z => (⟨⟨z⟩⟩ : ULift.{u + 1} (Discrete (b'.unop ⟶ T))))
              (Category.assoc m.unop x.down.as qT)))
            (subDisc _ _))
          (fun {x y} k => by
            obtain rfl := eqOfDiscHom k
            exact CategoricalPullback.hom_ext (subDisc _ _) (subDisc _ _)) }

/-- Transport a `SpaceRep` along an equality of source morphisms, keeping `.space` and `.toBase`
definitionally unchanged. -/
private noncomputable def spaceRepOfEq {F G : SchPseudofunctor.{u}}
    {f₁ f₂ : F ⟶ G} (hf : f₁ = f₂) {T : Scheme.{u}}
    {t : (schemeStack T).toSchPseudofunctor ⟶ G} (R : SpaceRep f₁ t) : SpaceRep f₂ t := by
  subst hf; exact R

private lemma spaceRepOfEq_space {F G : SchPseudofunctor.{u}}
    {f₁ f₂ : F ⟶ G} (hf : f₁ = f₂) {T : Scheme.{u}}
    {t : (schemeStack T).toSchPseudofunctor ⟶ G} (R : SpaceRep f₁ t) :
    (spaceRepOfEq hf R).space = R.space := by
  cases hf; rfl

private noncomputable abbrev schMap {U V : Scheme.{u}} (f : U ⟶ V) :
    (schemeStack U).toSchPseudofunctor ⟶ (schemeStack V).toSchPseudofunctor :=
  HodgeAtoms.schemeStackMap f

private lemma spaceRepOfEq_toBase {F G : SchPseudofunctor.{u}}
    {f₁ f₂ : F ⟶ G} (hf : f₁ = f₂) {T : Scheme.{u}}
    {t : (schemeStack T).toSchPseudofunctor ⟶ G} (R : SpaceRep f₁ t) :
    (eqToIso (spaceRepOfEq_space hf R).symm).hom ≫ (spaceRepOfEq hf R).toBase = R.toBase := by
  cases hf; exact Category.id_comp _

/-- In an algebraic space `M` separated over `Spec K`, the base change `Q_T = S ×_M T ⟶ T` of a
proper morphism `h : S ⟶ M` (with `S ↘ Spec K` separated, LFT, QC) along any `tM : h_T ⟶ M` is a
proper morphism of schemes. -/
private lemma algSpace_pullback_isProper {K : Type u} [Field K]
    (S : Scheme.{u}) [S.Over (Spec (.of K))]
    [IsSeparated (S ↘ Spec (.of K))]
    [LocallyOfFiniteType (S ↘ Spec (.of K))]
    [QuasiCompact (S ↘ Spec (.of K))]
    (M : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (hS : IsDeligneMumford
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))))).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))))) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))))))
    (hM : IsDeligneMumford (StackOver.ofAlgSpace M).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M))
    (h : Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))) ⟶ M)
    (hStack : StackOver.Hom
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K)))))
      (StackOver.ofAlgSpace M))
    (hh_eq : hStack.left = HodgeAtoms.Stack.ofPresheafHom h.left.hom)
    (hh_proper : IsProperMorphismDMStacks hS hM hStack)
    {T Q : Scheme.{u}} (tM : yoneda.obj T ⟶ M.left.obj)
    (qS : Q ⟶ S) (qT : Q ⟶ T)
    (hpb : IsPullback (yoneda.map qS) (yoneda.map qT) h.left.hom tM) :
    IsProper qT := by
  let hM_hom : yoneda.obj S ⟶ M.left.obj := h.left.hom
  let mHom : M.left.obj ⟶ yoneda.obj (Spec (.of K)) := M.hom.hom
  let tK : T ⟶ Spec (.of K) := yoneda.preimage (tM ≫ mHom)
  have htK : yoneda.map tK = tM ≫ mHom := yoneda.map_preimage _
  have hhw : hM_hom ≫ mHom = yoneda.map (S ↘ Spec (.of K)) :=
    congrArg (fun k => k.hom) (Over.w h)
  have hpb' : IsPullback (yoneda.map qS) (yoneda.map qT) hM_hom tM := hpb
  have hq_K : qS ≫ (S ↘ Spec (.of K)) = qT ≫ tK := by
    apply yoneda.map_injective
    rw [Functor.map_comp, Functor.map_comp, htK, ← hhw, ← Category.assoc, hpb'.w, Category.assoc]
  let ST := Limits.pullback (S ↘ Spec (.of K)) tK
  let ιQ : Q ⟶ ST := pullback.lift qS qT hq_K
  have hιQ_fst : ιQ ≫ pullback.fst (S ↘ Spec (.of K)) tK = qS := pullback.lift_fst _ _ _
  have hιQ_snd : ιQ ≫ pullback.snd (S ↘ Spec (.of K)) tK = qT := pullback.lift_snd _ _ _
  -- Step 1: `ιQ : Q ⟶ ST` is proper, via `hM.2.1` on `(pr₁ ≫ h, pr₂ ≫ tM)`.
  have hιQ_proper : IsProper ιQ := by
    let aM : yoneda.obj ST ⟶ M.left.obj := yoneda.map (pullback.fst (S ↘ Spec (.of K)) tK) ≫ hM_hom
    let bM : yoneda.obj ST ⟶ M.left.obj := yoneda.map (pullback.snd (S ↘ Spec (.of K)) tK) ≫ tM
    let aST : StackInGroupoids.Hom (schemeStack ST) (StackOver.ofAlgSpace M).X :=
      HodgeAtoms.Stack.ofPresheafHom aM
    let bST : StackInGroupoids.Hom (schemeStack ST) (StackOver.ofAlgSpace M).X :=
      HodgeAtoms.Stack.ofPresheafHom bM
    have hstr_eq : (StackOver.ofAlgSpace M).str ((aST.app (.mk (op ST))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (ST ⟶ ST)) from ⟨⟨𝟙 ST⟩⟩)) =
        (StackOver.ofAlgSpace M).str ((bST.app (.mk (op ST))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (ST ⟶ ST)) from ⟨⟨𝟙 ST⟩⟩)) := by
      have ha : aM ≫ mHom = yoneda.map (pullback.fst (S ↘ Spec (.of K)) tK ≫ (S ↘ Spec (.of K))) := by
        dsimp only [aM]; rw [Category.assoc, hhw, ← Functor.map_comp]
      have hb : bM ≫ mHom = yoneda.map (pullback.snd (S ↘ Spec (.of K)) tK ≫ tK) := by
        dsimp only [bM]; rw [Category.assoc, ← htK, ← Functor.map_comp]
      have hab : aM ≫ mHom = bM ≫ mHom := by
        rw [ha, hb, pullback.condition]
      exact congrFun (congrArg (fun η => η.app (op ST)) hab) (𝟙 ST)
    have hrepA : yoneda.relativelyRepresentable aM :=
      M.left.property.representableDiagonal.relativelyRepresentable aM
    obtain ⟨PST, f2, f1, hpbST⟩ := hrepA bM
    let f1' : PST ⟶ ST := yoneda.preimage f1
    have hf1' : yoneda.map f1' = f1 := yoneda.map_preimage f1
    have hpbST' : IsPullback (yoneda.map f1') (yoneda.map f2) aM bM := hf1'.symm ▸ hpbST
    let RST : SpaceRep aST bST := spaceRepOfPresheafPullback f1' f2 hpbST'
    have hRST_prop : IsProperHom RST.isomToBase := hM.2.1.2 ST aST bST hstr_eq RST
    have hRST_src : RST.toSource = yoneda.map f1' := by ext b x; rfl
    have hRST_base : RST.toBase = yoneda.map f2 := by ext b x; rfl
    have hιQ_ab : yoneda.map ιQ ≫ aM = yoneda.map ιQ ≫ bM := by
      dsimp only [aM, bM]
      rw [← Category.assoc, ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
        hιQ_fst, hιQ_snd, hpb'.w]
    let liftQ : yoneda.obj Q ⟶ RST.space :=
      hpbST'.lift (yoneda.map ιQ) (yoneda.map ιQ) hιQ_ab
    have hlift_fst : liftQ ≫ yoneda.map f1' = yoneda.map ιQ := hpbST'.lift_fst _ _ _
    have hlift_snd : liftQ ≫ yoneda.map f2 = yoneda.map ιQ := hpbST'.lift_snd _ _ _
    have hliftQ_eq : liftQ ≫ RST.toSource = liftQ ≫ RST.toBase := by
      rw [hRST_src, hRST_base, hlift_fst, hlift_snd]
    let φ : yoneda.obj Q ⟶ RST.isomSpace := equalizer.lift liftQ hliftQ_eq
    have hφ_base : φ ≫ RST.isomToBase = yoneda.map ιQ := by
      change equalizer.lift liftQ hliftQ_eq ≫ (equalizer.ι RST.toSource RST.toBase ≫ RST.toBase) = _
      rw [← Category.assoc, equalizer.lift_ι, hRST_base, hlift_snd]
    let ψ_ST : RST.isomSpace ⟶ yoneda.obj ST := RST.isomToBase
    have hψ_ab : ψ_ST ≫ aM = ψ_ST ≫ bM := by
      let eqI : RST.isomSpace ⟶ yoneda.obj PST := equalizer.ι RST.toSource RST.toBase
      have heq_src : eqI ≫ yoneda.map f1' = ψ_ST := by
        change equalizer.ι RST.toSource RST.toBase ≫ yoneda.map f1' =
          equalizer.ι RST.toSource RST.toBase ≫ RST.toBase
        rw [← hRST_src, equalizer.condition]
      have heq_base : eqI ≫ yoneda.map f2 = ψ_ST := by
        change equalizer.ι RST.toSource RST.toBase ≫ yoneda.map f2 =
          equalizer.ι RST.toSource RST.toBase ≫ RST.toBase
        rw [hRST_base]
      calc ψ_ST ≫ aM
          = (eqI ≫ yoneda.map f1') ≫ aM := by rw [← heq_src]
        _ = eqI ≫ (yoneda.map f1' ≫ aM) := Category.assoc _ _ _
        _ = eqI ≫ (yoneda.map f2 ≫ bM) := by rw [hpbST'.w]
        _ = (eqI ≫ yoneda.map f2) ≫ bM := (Category.assoc _ _ _).symm
        _ = ψ_ST ≫ bM := by rw [heq_base]
    let ψ : RST.isomSpace ⟶ yoneda.obj Q :=
      hpb'.lift (ψ_ST ≫ yoneda.map (pullback.fst (S ↘ Spec (.of K)) tK))
        (ψ_ST ≫ yoneda.map (pullback.snd (S ↘ Spec (.of K)) tK)) (by
          simpa only [aM, bM, Category.assoc] using hψ_ab)
    have hψ_ιQ : ψ ≫ yoneda.map ιQ = ψ_ST := by
      have hpb_prod : IsPullback (yoneda.map (pullback.fst (S ↘ Spec (.of K)) tK))
          (yoneda.map (pullback.snd (S ↘ Spec (.of K)) tK))
          (yoneda.map (S ↘ Spec (.of K))) (yoneda.map tK) :=
        (IsPullback.of_hasPullback (S ↘ Spec (.of K)) tK).map yoneda
      apply hpb_prod.hom_ext
      · rw [Category.assoc, ← Functor.map_comp, hιQ_fst, hpb'.lift_fst]
      · rw [Category.assoc, ← Functor.map_comp, hιQ_snd, hpb'.lift_snd]
    have hφψ : φ ≫ ψ = 𝟙 (yoneda.obj Q) := by
      apply hpb'.hom_ext
      · rw [Category.assoc, hpb'.lift_fst, ← Category.assoc, hφ_base, ← Functor.map_comp,
          hιQ_fst, Category.id_comp]
      · rw [Category.assoc, hpb'.lift_snd, ← Category.assoc, hφ_base, ← Functor.map_comp,
          hιQ_snd, Category.id_comp]
    have hψφ : ψ ≫ φ = 𝟙 RST.isomSpace := by
      apply equalizer.hom_ext
      change (ψ ≫ equalizer.lift liftQ hliftQ_eq) ≫ equalizer.ι RST.toSource RST.toBase =
        𝟙 (equalizer RST.toSource RST.toBase) ≫ equalizer.ι RST.toSource RST.toBase
      rw [Category.assoc, equalizer.lift_ι, Category.id_comp]
      apply hpbST'.hom_ext
      · change ψ ≫ (liftQ ≫ yoneda.map f1') = equalizer.ι RST.toSource RST.toBase ≫ yoneda.map f1'
        rw [hlift_fst, hψ_ιQ, ← hRST_src, equalizer.condition]; rfl
      · change ψ ≫ (liftQ ≫ yoneda.map f2) = equalizer.ι RST.toSource RST.toBase ≫ yoneda.map f2
        rw [hlift_snd, hψ_ιQ, ← hRST_base]; rfl
    let eQ : yoneda.obj Q ≅ RST.isomSpace := ⟨φ, ψ, hφψ, hψφ⟩
    have hProperYon : IsProperHom (yoneda.map ιQ) :=
      (isProperHom_iff_of_iso eQ hφ_base).2 hRST_prop
    exact (scheme_agreement ιQ).2.2.2.2.2.2.2.2.mp hProperYon
  -- Step 2: `qT = ιQ ≫ pullback.snd` is separated, LFT, QC.
  have : IsSeparated qT := hιQ_snd ▸ inferInstance
  have : LocallyOfFiniteType qT := hιQ_snd ▸ inferInstance
  have : QuasiCompact qT := hιQ_snd ▸ inferInstance
  -- Step 3: `qT` is universally closed, from `hh_proper.2.2.2` + `spaceRep_fibFactor`.
  have : UniversallyClosed qT := ⟨fun {X' Y'} i₁ i₂ f' hpb' => by
    let hpbT' : IsPullback (yoneda.map (i₁ ≫ qS)) (yoneda.map f')
        h.left.hom (yoneda.map i₂ ≫ tM) := by
      have h1 : IsPullback (yoneda.map i₁) (yoneda.map f') (yoneda.map qT) (yoneda.map i₂) :=
        hpb'.flip.map yoneda
      simpa only [Functor.map_comp] using h1.paste_horiz hpb
    let tM' : (schemeStack Y').toSchPseudofunctor ⟶ (StackOver.ofAlgSpace M).X.toSchPseudofunctor :=
      HodgeAtoms.Stack.ofPresheafHom (yoneda.map i₂ ≫ tM)
    let RT'0 : SpaceRep (HodgeAtoms.Stack.ofPresheafHom h.left.hom) tM' :=
      spaceRepOfPresheafPullback (i₁ ≫ qS) f' hpbT'
    let RT' : SpaceRep (show (StackOver.ofAlgSpace
        (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))))).X.toSchPseudofunctor ⟶
        (StackOver.ofAlgSpace M).X.toSchPseudofunctor from hStack.left) tM' :=
      spaceRepOfEq hh_eq.symm RT'0
    let eRT' : yoneda.obj X' ≅ RT'.space := eqToIso (spaceRepOfEq_space hh_eq.symm RT'0).symm
    have hRT'_base : eRT'.hom ≫ RT'.toBase = yoneda.map f' := by
      exact (spaceRepOfEq_toBase hh_eq.symm RT'0).trans (by ext b x; rfl)
    obtain ⟨ψ, eY', hfac⟩ :=
      spaceRep_fibFactor hStack.left Y' tM' RT' X' eRT' f' hRT'_base
    have hcl := hh_proper.2.2.2 Y' tM'
    change IsClosedMap (Classical.choose (points_map_continuous
      (X := twoFibreProductStack hStack.left tM') (Y := schemeStack Y')
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} hStack.left tM')) :
        StackPoints (twoFibreProductStack hStack.left tM') → StackPoints (schemeStack Y')) at hcl
    rw [hfac] at hcl
    have hcomp : (f' : X' → Y') =
        eY'.symm ∘ (eY' ∘ f' ∘ ψ.symm) ∘ ψ := by ext x; simp
    change IsClosedMap (f' : X' → Y')
    rw [hcomp]
    exact eY'.symm.isClosedMap.comp (hcl.comp ψ.isClosedMap)⟩
  exact ⟨⟩

/-- Step D helper: for any scheme `T` and `t : h_T ⟶ νM.source.X`, the 2-fiber product
`h_S ×_{νM.source} h_T` along `p₀Left` is represented by a scheme `ZT` proper over `T`. -/
private lemma normalization_lift_stepD {K : Type u} [Field K]
    (S : Scheme.{u}) [S.Over (Spec (.of K))]
    [IsSeparated (S ↘ Spec (.of K))]
    [LocallyOfFiniteType (S ↘ Spec (.of K))]
    [QuasiCompact (S ↘ Spec (.of K))]
    (M : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (hS : IsDeligneMumford
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))))).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))))) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))))))
    (hM : IsDeligneMumford (StackOver.ofAlgSpace M).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M))
    (MW : IntegralClosedSubstack (StackOver.ofAlgSpace M))
    (νM : normalizationDatum (StackOver.ofAlgSpace M) MW)
    (h : Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))) ⟶ M)
    (hStack : StackOver.Hom
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K)))))
      (StackOver.ofAlgSpace M))
    (hh_eq : hStack.left = HodgeAtoms.Stack.ofPresheafHom h.left.hom)
    (hh_proper : IsProperMorphismDMStacks hS hM hStack)
    (p₀Left : (schemeStack S).toSchPseudofunctor ⟶ νM.source.X.toSchPseudofunctor)
    (nM : νM.source.toOver ⟶ (StackOver.ofAlgSpace M).toOver)
    (hnM_def : nM = νM.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M) MW.W)
    (hp₀_nM : p₀Left ≫ nM.left ≅ hStack.left)
    (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) νM.source.X) :
    ∃ (R : SpaceRep p₀Left t) (ZT : Scheme.{u}) (eZ : yoneda.obj ZT ≅ R.space),
      IsProper (yoneda.preimage (eZ.hom ≫ R.toBase)) := by
  classical
  subst hnM_def
  let nM : νM.source.toOver ⟶ (StackOver.ofAlgSpace M).toOver :=
    νM.nu ≫ ClosedSubstack.inclusionOver _ MW.W
  -- 1. Pull back `h : S ⟶ M` along `tM : h_T ⟶ M` ⇒ proper `qT : QT ⟶ T`!
  let tM : yoneda.obj T ⟶ M.left.obj :=
    homOfStrongTrans (X := yoneda.obj T) (Y := M.left.obj) (t.vcomp nM.left)
  have hrepH : yoneda.relativelyRepresentable h.left.hom :=
    M.left.property.representableDiagonal.relativelyRepresentable h.left.hom
  obtain ⟨QT, qT, fS, hpbQ0⟩ := hrepH tM
  let qS : QT ⟶ S := yoneda.preimage fS
  have hqS_map : yoneda.map qS = fS := yoneda.map_preimage fS
  have hpbQ : IsPullback (yoneda.map qS) (yoneda.map qT) h.left.hom tM := hqS_map.symm ▸ hpbQ0
  have hqT_proper : IsProper qT :=
    algSpace_pullback_isProper S M hS hM h hStack hh_eq hh_proper tM qS qT hpbQ
  -- 2. Pull back `νM.nu.left` along `t ≫ νM.nu.left` ⇒ finite `πT : PT ⟶ T` with section `τ : T ⟶ PT`!
  let tMW : StackInGroupoids.Hom (schemeStack T) MW.W.toStack := t.vcomp νM.nu.left
  obtain ⟨RT, hRT_fin⟩ := νM.finite.2.2 T tMW
  obtain ⟨PT, ePT, hπT_fin⟩ := (finite_presheaf_iff RT.toBase).mp hRT_fin
  let πT : PT ⟶ T := yoneda.preimage (ePT.hom ≫ RT.toBase)
  have : IsFinite πT := hπT_fin
  have hπT_yon : yoneda.map πT = ePT.hom ≫ RT.toBase := yoneda.map_preimage _
  have hToBase_PT : ∀ (B : Scheme.{u}) (g : B ⟶ PT),
      RT.toBase.app (op B) (ePT.hom.app (op B) g) = g ≫ πT := by
    intro B g
    exact (congrFun (congrArg (fun η => η.app (op B)) hπT_yon) g).symm
  -- Section `τ : T ⟶ PT` corresponding to `(t(𝟙 T), 𝟙 T, refl)`
  let cId : CategoricalPullback (νM.nu.left.app ⟨op T⟩).toFunctor (tMW.app ⟨op T⟩).toFunctor :=
    ⟨(t.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩, ⟨⟨𝟙 T⟩⟩, Iso.refl _⟩
  let τ : T ⟶ PT := ePT.inv.app (op T) (RT.pointOf cId)
  have hτ_sec : τ ≫ πT = 𝟙 T := by
    rw [← hToBase_PT T τ]
    have hinv : ePT.hom.app (op T) τ = RT.pointOf cId := by
      simp only [τ]; rw [← ConcreteCategory.comp_apply, Iso.inv_hom_id_app]; rfl
    rw [hinv]
    obtain ⟨ec⟩ := RT.pointOf_eq_iff.1 (RT.pointOf_objOf (RT.pointOf cId))
    exact hom_eq (yoneda.obj T) ec.hom.snd
  have : AlgebraicGeometry.IsClosedImmersion τ := τ.isClosedImmersion_of_comp_eq_id hτ_sec
  -- Map `ψQ : QT ⟶ PT` over `T` induced by `(qS ≫ p₀Left, qT)`!
  have hQ_compat : ∀ (B : Scheme.{u}) (g : B ⟶ QT),
      ((νM.nu.left.app ⟨op B⟩).toFunctor.obj ((p₀Left.app ⟨op B⟩).toFunctor.obj ⟨⟨g ≫ qS⟩⟩)) ≅
      ((tMW.app ⟨op B⟩).toFunctor.obj ⟨⟨g ≫ qT⟩⟩) := by
    intro B g
    apply (MW.W.objects.prop ⟨op B⟩).fullyFaithfulι.preimageIso
    have h1 := (strongTrans_isoApp hp₀_nM ⟨op B⟩).app ⟨⟨g ≫ qS⟩⟩
    have h2 : ((hStack.left.app ⟨op B⟩).toFunctor.obj ⟨⟨g ≫ qS⟩⟩) =
        ((t.vcomp nM.left).app ⟨op B⟩).toFunctor.obj ⟨⟨g ≫ qT⟩⟩ := by
      have hsq := congrFun (congrArg (fun η => η.app (op B)) hpbQ.w) g
      change ((hStack.left.app ⟨op B⟩).toFunctor.obj ⟨⟨g ≫ qS⟩⟩) =
        ⟨⟨tM.app (op B) (g ≫ qT)⟩⟩
      rw [hh_eq]
      exact congrArg (fun z => (⟨⟨z⟩⟩ : ULift.{u + 1} (Discrete (M.left.obj.obj (op B))))) hsq
    exact h1 ≪≫ eqToIso h2
  let cQ : CategoricalPullback (νM.nu.left.app ⟨op QT⟩).toFunctor (tMW.app ⟨op QT⟩).toFunctor :=
    ⟨(p₀Left.app ⟨op QT⟩).toFunctor.obj ⟨⟨𝟙 QT ≫ qS⟩⟩, ⟨⟨𝟙 QT ≫ qT⟩⟩, hQ_compat QT (𝟙 QT)⟩
  let ψQ : QT ⟶ PT := ePT.inv.app (op QT) (RT.pointOf cQ)
  have hψQ_πT : ψQ ≫ πT = qT := by
    rw [← hToBase_PT QT ψQ]
    have hinv : ePT.hom.app (op QT) ψQ = RT.pointOf cQ := by
      simp only [ψQ]; rw [← ConcreteCategory.comp_apply, Iso.inv_hom_id_app]; rfl
    rw [hinv]
    obtain ⟨ec⟩ := RT.pointOf_eq_iff.1 (RT.pointOf_objOf (RT.pointOf cQ))
    exact (hom_eq (yoneda.obj T) ec.hom.snd).trans (Category.id_comp qT)
  -- 3. `ZT := pullback ψQ τ` with closed immersion `zQ : ZT ⟶ QT` and proper `zT : ZT ⟶ T`!
  let ZT := Limits.pullback ψQ τ
  let zQ : ZT ⟶ QT := pullback.fst ψQ τ
  let zT : ZT ⟶ T := pullback.snd ψQ τ
  have hzT_eq : zQ ≫ qT = zT := by
    rw [← hψQ_πT, ← Category.assoc, pullback.condition, Category.assoc, hτ_sec, Category.comp_id]
  have : AlgebraicGeometry.IsClosedImmersion zQ := inferInstance
  have hzT_proper : IsProper zT := hzT_eq ▸ inferInstance
  -- Helper: naturality of `RT.objOf (ePT.hom.app (op B) (g ≫ ψQ))` and `g ≫ τ`
  have hRT_ψQ : ∀ (B : Scheme.{u}) (g : B ⟶ QT),
      Nonempty (RT.objOf (ePT.hom.app (op B) (g ≫ ψQ)) ≅
        ⟨(p₀Left.app ⟨op B⟩).toFunctor.obj ⟨⟨g ≫ qS⟩⟩, ⟨⟨g ≫ qT⟩⟩, hQ_compat B g⟩) := by
    intro B g
    have hmap : ePT.hom.app (op B) (g ≫ ψQ) = RT.space.map g.op (RT.pointOf cQ) := by
      have h1 : ePT.hom.app (op B) (g ≫ ψQ) = RT.space.map g.op (ePT.hom.app (op QT) ψQ) := by
        simpa [ConcreteCategory.comp_apply] using ConcreteCategory.congr_hom (ePT.hom.naturality g.op) ψQ
      rw [h1]
      have hinv : ePT.hom.app (op QT) ψQ = RT.pointOf cQ := by
        simp only [ψQ]; rw [← ConcreteCategory.comp_apply, Iso.inv_hom_id_app]; rfl
      rw [hinv]
    rw [hmap]
    have hnat : RT.objOf (RT.space.map g.op (RT.pointOf cQ)) ≅
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νM.nu.left tMW g.op).obj
          (RT.objOf (RT.pointOf cQ)) :=
      (RT.naturality g.op).app ⟨⟨RT.pointOf cQ⟩⟩
    obtain ⟨ecQ⟩ := RT.pointOf_eq_iff.1 (RT.pointOf_objOf (RT.pointOf cQ))
    let i1 := hnat ≪≫
      (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νM.nu.left tMW g.op).mapIso ecQ
    let pNat : (p₀Left.app ⟨op B⟩).toFunctor.obj ⟨⟨g ≫ qS⟩⟩ ≅
        (νM.source.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
          ((p₀Left.app ⟨op QT⟩).toFunctor.obj ⟨⟨𝟙 QT ≫ qS⟩⟩) :=
      (p₀Left.app ⟨op B⟩).toFunctor.mapIso
        (eqToIso (congrArg (fun z => (⟨⟨z⟩⟩ : ULift.{u + 1} (Discrete (B ⟶ S))))
          (by simp))) ≪≫
        (Cat.Hom.toNatIso (p₀Left.naturality g.op.toLoc)).app ⟨⟨𝟙 QT ≫ qS⟩⟩
    refine ⟨i1 ≪≫ CategoricalPullback.mkIso pNat.symm
      (eqToIso (congrArg (fun z => (⟨⟨z⟩⟩ : ULift.{u + 1} (Discrete (B ⟶ T))))
        (by change g ≫ 𝟙 QT ≫ qT = g ≫ qT; simp))) ?_⟩
    apply (MW.W.objects.prop ⟨op B⟩).fullyFaithfulι.map_injective
    exact subDisc _ _
  have hRT_τ : ∀ (B : Scheme.{u}) (g : B ⟶ T),
      Nonempty (RT.objOf (ePT.hom.app (op B) (g ≫ τ)) ≅
        ⟨(t.app ⟨op B⟩).toFunctor.obj ⟨⟨g⟩⟩, ⟨⟨g⟩⟩, Iso.refl _⟩) := by
    intro B g
    have hmap : ePT.hom.app (op B) (g ≫ τ) = RT.space.map g.op (RT.pointOf cId) := by
      have h1 : ePT.hom.app (op B) (g ≫ τ) = RT.space.map g.op (ePT.hom.app (op T) τ) := by
        simpa [ConcreteCategory.comp_apply] using ConcreteCategory.congr_hom (ePT.hom.naturality g.op) τ
      rw [h1]
      have hinv : ePT.hom.app (op T) τ = RT.pointOf cId := by
        simp only [τ]; rw [← ConcreteCategory.comp_apply, Iso.inv_hom_id_app]; rfl
      rw [hinv]
    rw [hmap]
    have hnat : RT.objOf (RT.space.map g.op (RT.pointOf cId)) ≅
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νM.nu.left tMW g.op).obj
          (RT.objOf (RT.pointOf cId)) :=
      (RT.naturality g.op).app ⟨⟨RT.pointOf cId⟩⟩
    obtain ⟨ecId⟩ := RT.pointOf_eq_iff.1 (RT.pointOf_objOf (RT.pointOf cId))
    let i1 := hnat ≪≫
      (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νM.nu.left tMW g.op).mapIso ecId
    let tNat : (t.app ⟨op B⟩).toFunctor.obj ⟨⟨g⟩⟩ ≅
        (νM.source.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
          ((t.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩) :=
      (t.app ⟨op B⟩).toFunctor.mapIso
        (eqToIso (congrArg (fun z => (⟨⟨z⟩⟩ : ULift.{u + 1} (Discrete (B ⟶ T))))
          (Category.comp_id g).symm)) ≪≫
        (Cat.Hom.toNatIso (t.naturality g.op.toLoc)).app ⟨⟨𝟙 T⟩⟩
    refine ⟨i1 ≪≫ CategoricalPullback.mkIso tNat.symm
      (eqToIso (congrArg (fun z => (⟨⟨z⟩⟩ : ULift.{u + 1} (Discrete (B ⟶ T))))
        (Category.comp_id g))) ?_⟩
    apply (MW.W.objects.prop ⟨op B⟩).fullyFaithfulι.map_injective
    exact subDisc _ _
  -- 4. Build `RZ : SpaceRep p₀Left t` with `.space = yoneda.obj ZT`, `.toBase = yoneda.map zT`!
  have hthinRT : ∀ (B : Scheme.{u})
      {c₁ c₂ : (TauCeti.Stack.twoFiberProduct.{u + 1, u} νM.nu.left tMW).obj ⟨op B⟩}
      (k₁ k₂ : c₁ ⟶ c₂), k₁ = k₂ := by
    intro B c₁ c₂ k₁ k₂
    have := RT.isEquivalence (op B)
    exact (RT.equiv (op B)).asEquivalence.inverse.map_injective (subDisc _ _)
  have hZ_iso : ∀ (B : Scheme.{u}) (g : B ⟶ ZT),
      ((p₀Left.app ⟨op B⟩).toFunctor.obj ⟨⟨g ≫ zQ ≫ qS⟩⟩) ≅
      ((t.app ⟨op B⟩).toFunctor.obj ⟨⟨g ≫ zT⟩⟩) := by
    intro B g
    have h1 := Classical.choice (hRT_ψQ B (g ≫ zQ))
    have h2 := Classical.choice (hRT_τ B (g ≫ zT))
    have heq : (g ≫ zQ) ≫ ψQ = (g ≫ zT) ≫ τ := by
      rw [Category.assoc, Category.assoc, pullback.condition]
    let e0 : RT.objOf (ePT.hom.app (op B) ((g ≫ zQ) ≫ ψQ)) ≅
        RT.objOf (ePT.hom.app (op B) ((g ≫ zT) ≫ τ)) :=
      eqToIso (congrArg (fun m => RT.objOf (ePT.hom.app (op B) m)) heq)
    have hfst := ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} νM.nu.left tMW).app
      ⟨op B⟩).toFunctor.mapIso (h1.symm ≪≫ e0 ≪≫ h2)
    exact (p₀Left.app ⟨op B⟩).toFunctor.mapIso
      (eqToIso (congrArg (fun z => (⟨⟨z⟩⟩ : ULift.{u + 1} (Discrete (B ⟶ S))))
        (Category.assoc g zQ qS).symm)) ≪≫ hfst
  have hZ_iso_unique : ∀ (B : Scheme.{u}) (g : B ⟶ ZT)
      (k₁ k₂ : ((p₀Left.app ⟨op B⟩).toFunctor.obj ⟨⟨g ≫ zQ ≫ qS⟩⟩) ⟶
        ((t.app ⟨op B⟩).toFunctor.obj ⟨⟨g ≫ zT⟩⟩)), k₁ = k₂ := by
    intro B g k₁ k₂
    let c₁ : (TauCeti.Stack.twoFiberProduct.{u + 1, u} νM.nu.left tMW).obj ⟨op B⟩ :=
      ⟨(p₀Left.app ⟨op B⟩).toFunctor.obj ⟨⟨g ≫ zQ ≫ qS⟩⟩, ⟨⟨g ≫ zT⟩⟩,
        (p₀Left.app ⟨op B⟩).toFunctor.mapIso
          (eqToIso (congrArg (fun z => (⟨⟨z⟩⟩ : ULift.{u + 1} (Discrete (B ⟶ S))))
            (Category.assoc g zQ qS).symm)) |>
          (fun e => (νM.nu.left.app ⟨op B⟩).toFunctor.mapIso e ≪≫
            hQ_compat B (g ≫ zQ) ≪≫
            (tMW.app ⟨op B⟩).toFunctor.mapIso
              (eqToIso (congrArg (fun z => (⟨⟨z⟩⟩ : ULift.{u + 1} (Discrete (B ⟶ T))))
                (by rw [Category.assoc, hzT_eq]))))⟩
    let c₂ : (TauCeti.Stack.twoFiberProduct.{u + 1, u} νM.nu.left tMW).obj ⟨op B⟩ :=
      ⟨(t.app ⟨op B⟩).toFunctor.obj ⟨⟨g ≫ zT⟩⟩, ⟨⟨g ≫ zT⟩⟩, Iso.refl _⟩
    let m₁ : c₁ ⟶ c₂ := ⟨k₁, 𝟙 _, by
      apply (MW.W.objects.prop ⟨op B⟩).fullyFaithfulι.map_injective; exact subDisc _ _⟩
    let m₂ : c₁ ⟶ c₂ := ⟨k₂, 𝟙 _, by
      apply (MW.W.objects.prop ⟨op B⟩).fullyFaithfulι.map_injective; exact subDisc _ _⟩
    exact congrArg CategoricalPullback.Hom.fst (hthinRT B m₁ m₂)
  let equivZ (b : Scheme.{u}ᵒᵖ) :
      ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj ZT)).obj ⟨b⟩) ⥤
        CategoricalPullback (p₀Left.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
    { obj := fun x =>
        { fst := ⟨⟨x.down.as ≫ zQ ≫ qS⟩⟩
          snd := ⟨⟨x.down.as ≫ zT⟩⟩
          iso := hZ_iso b.unop x.down.as }
      map := fun {x y} k => by obtain rfl := eqOfDiscHom k; exact 𝟙 _
      map_id := fun _ => rfl
      map_comp := fun {x y z} k₁ k₂ => by
        obtain rfl := eqOfDiscHom k₁; obtain rfl := eqOfDiscHom k₂; simp }
  have hequivZ : ∀ b : Scheme.{u}ᵒᵖ, (equivZ b).IsEquivalence := by
    intro b
    refine
      { faithful := ⟨fun {_ _} _ _ _ => subDisc _ _⟩
        full := ⟨fun {x y} k => by
          have hS_eq : x.down.as ≫ zQ ≫ qS = y.down.as ≫ zQ ≫ qS :=
            hom_eq (yoneda.obj S) k.fst
          have hT_eq : x.down.as ≫ zT = y.down.as ≫ zT :=
            hom_eq (yoneda.obj T) k.snd
          have hQ_eq : x.down.as ≫ zQ = y.down.as ≫ zQ := by
            apply yoneda.map_injective
            apply hpbQ.hom_ext
            · simp [← Functor.map_comp, Category.assoc, hS_eq]
            · simp [← Functor.map_comp, Category.assoc, hzT_eq, hT_eq]
          have hxy : x.down.as = y.down.as := by
            apply pullback.hom_ext <;> assumption
          have hxy' : x = y := by
            rcases x with ⟨⟨x⟩⟩; rcases y with ⟨⟨y⟩⟩
            exact congrArg (fun z => (⟨⟨z⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ ZT)))) hxy
          subst hxy'
          exact ⟨𝟙 x, CategoricalPullback.hom_ext (subDisc _ _) (subDisc _ _)⟩⟩
        essSurj := ⟨fun c => by
          rcases c with ⟨⟨⟨cf⟩⟩, ⟨⟨cs⟩⟩, ciso⟩
          have hsq : yoneda.map cf ≫ h.left.hom = yoneda.map cs ≫ tM := by
            apply yonedaEquiv.injective
            have h1 := ((strongTrans_isoApp hp₀_nM ⟨b⟩).app ⟨⟨cf⟩⟩).symm ≪≫
              (nM.left.app ⟨b⟩).toFunctor.mapIso ciso
            have h2 := hom_eq M.left.obj h1.hom
            rw [hh_eq] at h2
            change h.left.hom.app b (𝟙 b.unop ≫ cf) = tM.app b (𝟙 b.unop ≫ cs)
            rw [Category.id_comp, Category.id_comp]
            exact h2
          let uQ : b.unop ⟶ QT := yoneda.preimage (hpbQ.lift (yoneda.map cf)
            (yoneda.map cs) hsq)
          have huQ_S : uQ ≫ qS = cf := by
            apply yoneda.map_injective; rw [Functor.map_comp, yoneda.map_preimage, hpbQ.lift_fst]
          have huQ_T : uQ ≫ qT = cs := by
            apply yoneda.map_injective; rw [Functor.map_comp, yoneda.map_preimage, hpbQ.lift_snd]
          have huQ_eq : uQ ≫ ψQ = cs ≫ τ := by
            apply (ConcreteCategory.bijective_of_isIso (ePT.hom.app b)).1
            have h1 := Classical.choice (hRT_ψQ b.unop uQ)
            have h2 := Classical.choice (hRT_τ b.unop cs)
            have h12 : Nonempty (RT.objOf (ePT.hom.app b (uQ ≫ ψQ)) ≅
                RT.objOf (ePT.hom.app b (cs ≫ τ))) := by
              refine ⟨h1 ≪≫ CategoricalPullback.mkIso
                ((p₀Left.app ⟨b⟩).toFunctor.mapIso
                  (eqToIso (congrArg (fun z => (⟨⟨z⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ S))))
                    huQ_S)) ≪≫ ciso)
                (eqToIso (congrArg (fun z => (⟨⟨z⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ T))))
                  huQ_T))
                (by apply (MW.W.objects.prop ⟨b⟩).fullyFaithfulι.map_injective; exact subDisc _ _) ≪≫
                h2.symm⟩
            have := RT.pointOf_eq_iff.2 h12
            rwa [RT.pointOf_objOf, RT.pointOf_objOf] at this
          let uZ : b.unop ⟶ ZT := pullback.lift uQ cs huQ_eq
          have huZ_S : uZ ≫ zQ ≫ qS = cf := by
            rw [← Category.assoc, pullback.lift_fst, huQ_S]
          have huZ_T : uZ ≫ zT = cs := pullback.lift_snd _ _ _
          refine ⟨⟨⟨uZ⟩⟩, ⟨CategoricalPullback.mkIso
            (eqToIso (congrArg (fun z => (⟨⟨z⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ S)))) huZ_S))
            (eqToIso (congrArg (fun z => (⟨⟨z⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ T)))) huZ_T))
            ?_⟩⟩
          let hc1 : (TauCeti.Stack.twoFiberProduct.{u + 1, u} νM.nu.left tMW).obj ⟨b⟩ :=
            ⟨(p₀Left.app ⟨b⟩).toFunctor.obj ⟨⟨uZ ≫ zQ ≫ qS⟩⟩, ⟨⟨cs⟩⟩,
              (νM.nu.left.app ⟨b⟩).toFunctor.mapIso
                ((p₀Left.app ⟨b⟩).toFunctor.mapIso
                  (eqToIso (congrArg (fun z => (⟨⟨z⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ S))))
                    huZ_S)) ≪≫ ciso)⟩
          let hc2 : (TauCeti.Stack.twoFiberProduct.{u + 1, u} νM.nu.left tMW).obj ⟨b⟩ :=
            ⟨(t.app ⟨b⟩).toFunctor.obj ⟨⟨cs⟩⟩, ⟨⟨cs⟩⟩, Iso.refl _⟩
          exact congrArg CategoricalPullback.Hom.fst (hthinRT b.unop
            (c₁ := hc1) (c₂ := hc2)
            ⟨(p₀Left.app ⟨b⟩).toFunctor.map _ ≫ ciso.hom, 𝟙 _, by
              apply (MW.W.objects.prop ⟨b⟩).fullyFaithfulι.map_injective; exact subDisc _ _⟩
            ⟨(hZ_iso b.unop uZ).hom ≫ (t.app ⟨b⟩).toFunctor.map _, 𝟙 _, by
              apply (MW.W.objects.prop ⟨b⟩).fullyFaithfulι.map_injective; exact subDisc _ _⟩)⟩ }
  let RZ : SpaceRep p₀Left t :=
    { space := yoneda.obj ZT
      isAlgebraicSpace := IsAlgebraicSpace.yoneda_obj ZT
      equiv := equivZ
      isEquivalence := hequivZ
      naturality := fun {b b'} m =>
        NatIso.ofComponents
          (fun x => CategoricalPullback.mkIso
            (eqToIso (congrArg (fun z => (⟨⟨z⟩⟩ : ULift.{u + 1} (Discrete (b'.unop ⟶ S))))
              (Category.assoc m.unop x.down.as (zQ ≫ qS))))
            (eqToIso (congrArg (fun z => (⟨⟨z⟩⟩ : ULift.{u + 1} (Discrete (b'.unop ⟶ T))))
              (Category.assoc m.unop x.down.as zT)))
            (by
              let eS := eqToIso (congrArg (fun z => (⟨⟨z⟩⟩ : ULift.{u + 1} (Discrete (b'.unop ⟶ S))))
                (Category.assoc m.unop x.down.as (zQ ≫ qS)))
              let eT := eqToIso (congrArg (fun z => (⟨⟨z⟩⟩ : ULift.{u + 1} (Discrete (b'.unop ⟶ T))))
                (Category.assoc m.unop x.down.as zT))
              let c₁ : (TauCeti.Stack.twoFiberProduct.{u + 1, u} νM.nu.left tMW).obj ⟨b'⟩ :=
                ⟨(p₀Left.app ⟨b'⟩).toFunctor.obj ⟨⟨(m.unop ≫ x.down.as) ≫ zQ ≫ qS⟩⟩,
                 ⟨⟨m.unop ≫ x.down.as ≫ zT⟩⟩,
                 (νM.nu.left.app ⟨b'⟩).toFunctor.mapIso (hZ_iso b'.unop (m.unop ≫ x.down.as)) ≪≫
                   (tMW.app ⟨b'⟩).toFunctor.mapIso eT⟩
              let c₂ : (TauCeti.Stack.twoFiberProduct.{u + 1, u} νM.nu.left tMW).obj ⟨b'⟩ :=
                ⟨(t.app ⟨b'⟩).toFunctor.obj ⟨⟨m.unop ≫ x.down.as ≫ zT⟩⟩,
                 ⟨⟨m.unop ≫ x.down.as ≫ zT⟩⟩, Iso.refl _⟩
              let lhs : c₁.fst ⟶ c₂.fst :=
                (p₀Left.app ⟨b'⟩).toFunctor.map eS.hom ≫
                  ((equivZ b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p₀Left t m).obj x).iso.hom
              let rhs : c₁.fst ⟶ c₂.fst :=
                (hZ_iso b'.unop (m.unop ≫ x.down.as)).hom ≫ (t.app ⟨b'⟩).toFunctor.map eT.hom
              exact congrArg CategoricalPullback.Hom.fst (hthinRT b'.unop (c₁ := c₁) (c₂ := c₂)
                ⟨lhs, 𝟙 _, by apply (MW.W.objects.prop ⟨b'⟩).fullyFaithfulι.map_injective; exact subDisc _ _⟩
                ⟨rhs, 𝟙 _, by apply (MW.W.objects.prop ⟨b'⟩).fullyFaithfulι.map_injective; exact subDisc _ _⟩)))
          (fun {x y} k => by
            obtain rfl := eqOfDiscHom k
            exact CategoricalPullback.hom_ext (subDisc _ _) (subDisc _ _)) }
  have hRZ_base : RZ.toBase = yoneda.map zT := by ext b x; rfl
  have hpreZ : yoneda.preimage ((Iso.refl RZ.space).hom ≫ RZ.toBase) = zT := by
    apply yoneda.map_injective; simp [hRZ_base]; exact Category.id_comp _
  exact ⟨RZ, ZT, Iso.refl _, by rw [hpreZ]; exact hzT_proper⟩

private lemma iso_trans5_cancel {C : Type*} [Category C] {a b c d e f : C}
    (i1 : a ≅ b) (i2 : b ≅ c) (i3 : c ≅ d) (i4 : e ≅ d) (i5 : f ≅ e) :
    (i1 ≪≫ i2 ≪≫ i3 ≪≫ i4.symm ≪≫ i5.symm).hom ≫ i5.hom =
      i1.hom ≫ i2.hom ≫ i3.hom ≫ i4.inv := by
  simp [Category.assoc]

/-- Step E helper: construct the dense scheme open `V ↪ νM.source.X` over which `p` is a
fiberwise equivalence (Goal 6). -/
private lemma normalization_lift_stepE {K : Type u} [Field K]
    (S : Scheme.{u}) [S.Over (Spec (.of K))]
    [IsIntegral S]
    [IsSeparated (S ↘ Spec (.of K))]
    (M : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (SW : IntegralClosedSubstack
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))))))
    (νS : normalizationDatum
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))))) SW)
    (MW : IntegralClosedSubstack (StackOver.ofAlgSpace M))
    (νM : normalizationDatum (StackOver.ofAlgSpace M) MW)
    (h : Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))) ⟶ M)
    (hStack : StackOver.Hom
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K)))))
      (StackOver.ofAlgSpace M))
    (hh_eq : hStack.left = HodgeAtoms.Stack.ofPresheafHom h.left.hom)
    (qM : (schemeStack S).toSchPseudofunctor ⟶ MW.W.toStack.toSchPseudofunctor)
    (hqM_inc : qM.vcomp (MW.W.inclusionOver (StackOver.ofAlgSpace M)).left = hStack.left)
    (RM : SpaceRep νM.nu.left qM)
    (PM : Scheme.{u}) (ePM : yoneda.obj PM ≅ RM.space)
    (πM : PM ⟶ S) (hπM_def : πM = yoneda.preimage (ePM.hom ≫ RM.toBase))
    (OM : S.Opens) [IsIso (πM ∣_ OM)]
    (U : Scheme.{u}) (iU : U ⟶ S) (jU : yoneda.obj U ⟶ M.left.obj)
    (hUne : Nonempty U) [IsOpenImmersion iU]
    (hjU_open : (@IsOpenImmersion).presheaf jU)
    (hijU : yoneda.map iU ≫ h.left.hom = jU)
    (hOM_inter_ne : ((OM ⊓ iU.opensRange : S.Opens) : Set S).Nonempty)
    (p₀Left : (schemeStack S).toSchPseudofunctor ⟶ νM.source.X.toSchPseudofunctor)
    (hp₀_scheme_proper : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) νM.source.X),
      ∃ (R : SpaceRep p₀Left t) (ZT : Scheme.{u}) (eZ : yoneda.obj ZT ≅ R.space),
        IsProper (yoneda.preimage (eZ.hom ≫ R.toBase)))
    (hp₀_nu : p₀Left ≫ νM.nu.left ≅ qM)
    (nM : νM.source.toOver ⟶ (StackOver.ofAlgSpace M).toOver)
    (hnM_def : nM = νM.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M) MW.W)
    (hp₀_nM : p₀Left ≫ nM.left ≅ hStack.left)
    (hp₀_toBase : p₀Left ≫ νM.source.toBase =
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))))).toBase)
    (nS : νS.source.toOver ⟶
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))))).toOver)
    (hnS_eqv : ∀ b : Scheme.{u}ᵒᵖ, (nS.left.app ⟨b⟩).toFunctor.IsEquivalence) :
    let p : StackOver.Hom νS.source νM.source := nS ≫ Over.homMk p₀Left hp₀_toBase
    ∃ (V : Scheme.{u}) (_ : Nonempty V)
      (j : StackInGroupoids.Hom (schemeStack V) νM.source.X),
      representableOpenImmersion _ _ j ∧ DenseRange (StackPoints.ofScheme j) ∧
      ∀ b : Scheme.{u}ᵒᵖ,
        ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left j).app ⟨b⟩).toFunctor.IsEquivalence := by
  intro p
  classical
  subst hnM_def
  let nM : νM.source.toOver ⟶ (StackOver.ofAlgSpace M).toOver :=
    νM.nu ≫ ClosedSubstack.inclusionOver _ MW.W
  let VOpen : S.Opens := OM ⊓ iU.opensRange
  have hVne : Nonempty VOpen.toScheme :=
    let ⟨s, hs⟩ := hOM_inter_ne; ⟨⟨s, hs⟩⟩
  let V : Scheme.{u} := VOpen.toScheme
  let jV : (schemeStack V).toSchPseudofunctor ⟶ νM.source.X.toSchPseudofunctor :=
    schMap VOpen.ι ≫ p₀Left
  -- 1. First show `S ×_M U ≅ U` via clopen nonempty subset of irreducible `W`!
  have hS_birat_iso : ∀ (B : Scheme.{u}) (s : B ⟶ S) (u : B ⟶ U),
      yoneda.map s ≫ h.left.hom = yoneda.map u ≫ jU → s = u ≫ iU := by
    let W := hjU_open.rep.pullback h.left.hom
    let fS_W := hjU_open.rep.fst h.left.hom
    let wU := hjU_open.rep.snd h.left.hom
    have hpbW0 := hjU_open.rep.isPullback h.left.hom
    have hwS_open : IsOpenImmersion wU := hjU_open.property_snd h.left.hom
    -- Wait: `hpbW0` has `IsPullback fS_W (yoneda.map wU) jU h.left.hom`, so `wS : W ⟶ S` is `wU`!
    -- Let's rename cleanly: `wS : W ⟶ S` (`IsOpenImmersion wS`), `wU : W ⟶ U`!
    let wS : W ⟶ S := wU
    let wU' : W ⟶ U := yoneda.preimage fS_W
    have hwU'_map : yoneda.map wU' = fS_W := yoneda.map_preimage fS_W
    have hpbW : IsPullback (yoneda.map wU') (yoneda.map wS) jU h.left.hom := hwU'_map.symm ▸ hpbW0
    have : IsOpenImmersion wS := hwS_open
    have hw_K : wU' ≫ iU ≫ (S ↘ Spec (.of K)) = wS ≫ (S ↘ Spec (.of K)) := by
      apply yoneda.map_injective
      let hM_hom : yoneda.obj S ⟶ M.left.obj := h.left.hom
      let mHom : M.left.obj ⟶ yoneda.obj (Spec (.of K)) := M.hom.hom
      have hhw : hM_hom ≫ mHom = yoneda.map (S ↘ Spec (.of K)) :=
        congrArg (fun k => k.hom) (Over.w h)
      have hijU' : yoneda.map iU ≫ hM_hom = jU := hijU
      have hpbW' : yoneda.map wU' ≫ jU = yoneda.map wS ≫ hM_hom := hpbW.w
      rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, ← hhw,
        ← Category.assoc (yoneda.map iU), hijU', ← Category.assoc, hpbW', Category.assoc]
    have : IsSeparated (wS ≫ (S ↘ Spec (.of K))) := inferInstance
    have : IsSeparated (wU' ≫ iU ≫ (S ↘ Spec (.of K))) := hw_K.symm ▸ inferInstance
    have : IsSeparated wU' := IsSeparated.of_comp wU' (iU ≫ (S ↘ Spec (.of K)))
    let secU : U ⟶ W := yoneda.preimage (hpbW.lift (𝟙 (yoneda.obj U)) (yoneda.map iU)
      (by simp [hijU]))
    have hsecU_wU : secU ≫ wU' = 𝟙 U := by
      apply yoneda.map_injective; rw [Functor.map_comp, yoneda.map_preimage, hpbW.lift_fst]; simp
    have hsecU_wS : secU ≫ wS = iU := by
      apply yoneda.map_injective; rw [Functor.map_comp, yoneda.map_preimage, hpbW.lift_snd]
    have : AlgebraicGeometry.IsClosedImmersion secU := secU.isClosedImmersion_of_comp_eq_id hsecU_wU
    have : IsOpenImmersion (secU ≫ wS) := hsecU_wS.symm ▸ inferInstance
    have : IsOpenImmersion secU := IsOpenImmersion.of_comp secU wS
    have hW_preconn : PreconnectedSpace W := by
      have hWne : Nonempty W := let ⟨u₀⟩ := hUne; ⟨secU u₀⟩
      have hPreIrrW : PreirreducibleSpace W := ⟨fun U₁ U₂ hU₁ hU₂ h1 h2 => by
        have hO1 : IsOpen (wS '' U₁) := wS.isOpenEmbedding.isOpenMap U₁ hU₁
        have hO2 : IsOpen (wS '' U₂) := wS.isOpenEmbedding.isOpenMap U₂ hU₂
        obtain ⟨_, -, ⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, hx12⟩⟩ :=
          PreirreducibleSpace.isPreirreducible_univ (wS '' U₁) (wS '' U₂) hO1 hO2
            (by rw [Set.univ_inter]; exact (h1.mono Set.inter_subset_right).image wS)
            (by rw [Set.univ_inter]; exact (h2.mono Set.inter_subset_right).image wS)
        have : x₁ = x₂ := wS.isOpenEmbedding.injective hx12.symm
        subst this; exact ⟨x₁, trivial, hx₁, hx₂⟩⟩
      have hIrrW : IrreducibleSpace W :=
        { isPreirreducible_univ := hPreIrrW.isPreirreducible_univ, toNonempty := hWne }
      infer_instance
    have hsecU_surj : Function.Surjective secU := by
      have hclopen : IsClopen (Set.range secU) :=
        ⟨secU.isClosedEmbedding.isClosed_range, secU.isOpenEmbedding.isOpen_range⟩
      have hne : (Set.range secU).Nonempty := let ⟨u₀⟩ := hUne; ⟨secU u₀, u₀, rfl⟩
      have huniv : Set.range secU = Set.univ := hclopen.eq_univ hne
      intro w; exact Set.mem_range.mp (huniv.symm ▸ Set.mem_univ w)
    have : IsIso secU :=
      (isIso_iff_isOpenImmersion_and_surjective secU).mpr ⟨inferInstance, ⟨hsecU_surj⟩⟩
    have : IsIso wU' := by
      have : wU' = inv secU := by
        calc wU' = inv secU ≫ (secU ≫ wU') := by rw [IsIso.inv_hom_id_assoc]
          _ = inv secU := by rw [hsecU_wU, Category.comp_id]
      rw [this]; infer_instance
    intro B s u hsu
    let liftW : B ⟶ W := yoneda.preimage (hpbW.lift (yoneda.map u) (yoneda.map s) hsu.symm)
    have hliftW_U : liftW ≫ wU' = u := by
      apply yoneda.map_injective; rw [Functor.map_comp, yoneda.map_preimage, hpbW.lift_fst]
    have hliftW_S : liftW ≫ wS = s := by
      apply yoneda.map_injective; rw [Functor.map_comp, yoneda.map_preimage, hpbW.lift_snd]
    have hliftW_eq : liftW = u ≫ secU := by
      apply (cancel_mono wU').mp
      rw [hliftW_U, Category.assoc, hsecU_wU, Category.comp_id]
    rw [← hliftW_S, hliftW_eq, Category.assoc, hsecU_wS]
  -- 2. Prove `representableOpenImmersion νM.source.X (schemeStack V) jV`!
  -- Over `VOpen ≤ OM`, `VOpen.ι ≫ σ : V ⟶ PM` is an open immersion, and `qPM ∣_ (πM ⁻¹ᵁ VOpen)`
  -- is the base change of `V ⟶ MW.W` (which is a representable open immersion!).
  let kV : V ⟶ U := IsOpenImmersion.lift iU VOpen.ι (by
    rintro _ ⟨⟨s, _, hsU⟩, rfl⟩; exact hsU)
  have hkV_iU : kV ≫ iU = VOpen.ι := IsOpenImmersion.lift_fac _ _ _
  have : IsOpenImmersion (kV ≫ iU) := hkV_iU.symm ▸ inferInstance
  have : IsOpenImmersion kV := IsOpenImmersion.of_comp kV iU
  have hjV_open : representableOpenImmersion νM.source.X.toSchPseudofunctor
      (schemeStack V).toSchPseudofunctor jV := by
    -- Factor `jV` through `qPM : PM ⟶ νM.source.X` via `VOpen.ι ≫ σ : V ⟶ PM`, which is an open
    -- immersion onto `πM ⁻¹ᵁ VOpen`, and identify `twoFiberProduct jV t` directly for every `t`!
    refine ⟨(schemeStack V).isGroupoid, νM.source.X.isGroupoid, fun T t => ?_⟩
    obtain ⟨R₀, ZT, eZ, _⟩ := hp₀_scheme_proper T t
    -- Wait: EVEN CLEANER! Since `VOpen.ι : V ⟶ S` is an open immersion and `jV = VOpen.ι ≫ p₀Left`,
    -- `twoFiberProduct jV t ≅ (twoFiberProduct p₀Left t) ×_S V`!
    -- Even better: for any `t : h_T ⟶ νM.source.X`, pull back `jV ≫ nM.left`?
    -- NO! Directly use `hS_birat_iso` + `πM ∣_ OM` iso!
    -- A `B`-point of `twoFiberProduct jV t` is `(v : B ⟶ V, b : B ⟶ T)` with `p₀Left(v ≫ VOpen.ι) ≅ t(b)`.
    -- Applying `nM.left` gives `(v ≫ kV) ≫ jU = b ≫ tM`!
    -- Wait: since `jV` is an open immersion into `νM.source.X` whose image over `M` is `kV ≫ jU`,
    -- and over `VOpen ≤ OM` the map `νM.nu.left` IS an isomorphism (`πM ∣_ OM` is iso!),
    -- `twoFiberProduct jV t` IS JUST the pullback of `kV ≫ jU : h_V ⟶ M` along `tM : h_T ⟶ M`!!
    let jVM : yoneda.obj V ⟶ M.left.obj := yoneda.map kV ≫ jU
    have hjVM_open : (@IsOpenImmersion).presheaf jVM := by
      have : (@IsOpenImmersion : MorphismProperty Scheme.{u}).IsMultiplicative := inferInstance
      exact MorphismProperty.comp_mem _ (yoneda.map kV) jU
        (MorphismProperty.relative_map_iff.2 inferInstance) hjU_open
    let tM : yoneda.obj T ⟶ M.left.obj :=
      homOfStrongTrans (X := yoneda.obj T) (Y := M.left.obj) (t.vcomp nM.left)
    let W := hjVM_open.rep.pullback tM
    let fV_W := hjVM_open.rep.fst tM
    let fT_W := hjVM_open.rep.snd tM
    have hpbW0 := hjVM_open.rep.isPullback tM
    have hfT_W_open : IsOpenImmersion fT_W := hjVM_open.property_snd tM
    let fV' : W ⟶ V := yoneda.preimage fV_W
    have hfV'_map : yoneda.map fV' = fV_W := yoneda.map_preimage fV_W
    have hpbW : IsPullback (yoneda.map fV') (yoneda.map fT_W) jVM tM := hfV'_map.symm ▸ hpbW0
    -- Lift any `(v : B ⟶ V, b : B ⟶ T)` with `v ≫ jVM = b ≫ tM` to a UNIQUE iso `jV(v) ≅ t(b)`!
    have hUniqueIso : ∀ (B : Scheme.{u}) (v : B ⟶ V) (b : B ⟶ T),
        yoneda.map v ≫ jVM = yoneda.map b ≫ tM →
        ∃ (e : (jV.app ⟨op B⟩).toFunctor.obj ⟨⟨v⟩⟩ ≅ (t.app ⟨op B⟩).toFunctor.obj ⟨⟨b⟩⟩),
          ∀ e' : (jV.app ⟨op B⟩).toFunctor.obj ⟨⟨v⟩⟩ ≅ (t.app ⟨op B⟩).toFunctor.obj ⟨⟨b⟩⟩,
            e'.hom = e.hom := by
      intro B v b hvb
      -- Consider `t(b)` and `jV(v)` in `νM.source.X(B)`: both map to the same object of `MW.W(B)`
      -- (namely `qM(v ≫ VOpen.ι)`), hence give TWO `B`-points of `RM` over `v ≫ VOpen.ι : B ⟶ S`
      -- which factors through `OM` where `πM ∣_ OM` is an isomorphism!
      have hvOM : Set.range (v ≫ VOpen.ι) ⊆ Set.range OM.ι := by
        rintro _ ⟨x, rfl⟩; exact ⟨⟨VOpen.ι (v x), (v x).2.1⟩, rfl⟩
      let vO : B ⟶ OM.toScheme := IsOpenImmersion.lift OM.ι (v ≫ VOpen.ι) hvOM
      have hvO_ι : vO ≫ OM.ι = v ≫ VOpen.ι := IsOpenImmersion.lift_fac _ _ _
      have htb_qM : ((νM.nu.left.app ⟨op B⟩).toFunctor.obj ((t.app ⟨op B⟩).toFunctor.obj ⟨⟨b⟩⟩)) ≅
          ((qM.app ⟨op B⟩).toFunctor.obj ⟨⟨v ≫ VOpen.ι⟩⟩) := by
        apply (MW.W.objects.prop ⟨op B⟩).fullyFaithfulι.preimageIso
        let hM_hom : yoneda.obj S ⟶ M.left.obj := h.left.hom
        have hijU' : yoneda.map iU ≫ hM_hom = jU := hijU
        have h1 : yoneda.map (v ≫ VOpen.ι) ≫ hM_hom = yoneda.map b ≫ tM := by
          rw [← hkV_iU, Functor.map_comp, Category.assoc, Functor.map_comp, Category.assoc, hijU']
          exact hvb
        have h2 := congrFun (congrArg (fun η => η.app (op B)) h1) (𝟙 B)
        have h3 : ((t.vcomp nM.left).app ⟨op B⟩).toFunctor.obj ⟨⟨b⟩⟩ =
            ((qM.vcomp (MW.W.inclusionOver (StackOver.ofAlgSpace M)).left).app ⟨op B⟩).toFunctor.obj
              ⟨⟨v ≫ VOpen.ι⟩⟩ := by
          rw [hqM_inc, hh_eq]
          change (⟨⟨tM.app (op B) b⟩⟩ : ULift.{u + 1} (Discrete (M.left.obj.obj (op B)))) =
            ⟨⟨hM_hom.app (op B) (v ≫ VOpen.ι)⟩⟩
          exact congrArg (fun z => (⟨⟨z⟩⟩ : ULift.{u + 1} (Discrete (M.left.obj.obj (op B)))))
            (by simpa using h2.symm)
        exact eqToIso h3
      let c_t : (TauCeti.Stack.twoFiberProduct.{u + 1, u} νM.nu.left qM).obj ⟨op B⟩ :=
        ⟨(t.app ⟨op B⟩).toFunctor.obj ⟨⟨b⟩⟩, ⟨⟨v ≫ VOpen.ι⟩⟩, htb_qM⟩
      let c_v : (TauCeti.Stack.twoFiberProduct.{u + 1, u} νM.nu.left qM).obj ⟨op B⟩ :=
        ⟨(jV.app ⟨op B⟩).toFunctor.obj ⟨⟨v⟩⟩, ⟨⟨v ≫ VOpen.ι⟩⟩,
          (strongTrans_isoApp hp₀_nu ⟨op B⟩).app ⟨⟨v ≫ VOpen.ι⟩⟩⟩
      let pt_t : B ⟶ PM := ePM.inv.app (op B) (RM.pointOf c_t)
      let pt_v : B ⟶ PM := ePM.inv.app (op B) (RM.pointOf c_v)
      have hToBase_PM : ∀ (g : B ⟶ PM), RM.toBase.app (op B) (ePM.hom.app (op B) g) = g ≫ πM := by
        intro g
        rw [hπM_def]; exact congrFun (congrArg (fun η => η.app (op B))
          (yoneda.map_preimage (ePM.hom ≫ RM.toBase)).symm) g
      have hpt_t_π : pt_t ≫ πM = v ≫ VOpen.ι := by
        rw [← hToBase_PM pt_t]
        have hinv : ePM.hom.app (op B) pt_t = RM.pointOf c_t := by
          simp only [pt_t]; rw [← ConcreteCategory.comp_apply, Iso.inv_hom_id_app]; rfl
        rw [hinv]
        obtain ⟨ec⟩ := RM.pointOf_eq_iff.1 (RM.pointOf_objOf (RM.pointOf c_t))
        exact hom_eq (yoneda.obj S) ec.hom.snd
      have hpt_v_π : pt_v ≫ πM = v ≫ VOpen.ι := by
        rw [← hToBase_PM pt_v]
        have hinv : ePM.hom.app (op B) pt_v = RM.pointOf c_v := by
          simp only [pt_v]; rw [← ConcreteCategory.comp_apply, Iso.inv_hom_id_app]; rfl
        rw [hinv]
        obtain ⟨ec⟩ := RM.pointOf_eq_iff.1 (RM.pointOf_objOf (RM.pointOf c_v))
        exact hom_eq (yoneda.obj S) ec.hom.snd
      have hpt_eq : pt_v = pt_t := by
        have hmem_v : Set.range pt_v ⊆ Set.range (πM ⁻¹ᵁ OM).ι := by
          rintro _ ⟨x, rfl⟩
          have hx : πM (pt_v x) = OM.ι (vO x) := by
            rw [← Scheme.Hom.comp_apply, hpt_v_π, ← hvO_ι, Scheme.Hom.comp_apply]
          exact ⟨⟨pt_v x, by show πM (pt_v x) ∈ OM; rw [hx]; exact (vO x).2⟩, rfl⟩
        have hmem_t : Set.range pt_t ⊆ Set.range (πM ⁻¹ᵁ OM).ι := by
          rintro _ ⟨x, rfl⟩
          have hx : πM (pt_t x) = OM.ι (vO x) := by
            rw [← Scheme.Hom.comp_apply, hpt_t_π, ← hvO_ι, Scheme.Hom.comp_apply]
          exact ⟨⟨pt_t x, by show πM (pt_t x) ∈ OM; rw [hx]; exact (vO x).2⟩, rfl⟩
        let lv := IsOpenImmersion.lift (πM ⁻¹ᵁ OM).ι pt_v hmem_v
        let lt := IsOpenImmersion.lift (πM ⁻¹ᵁ OM).ι pt_t hmem_t
        have hlv : lv ≫ (πM ⁻¹ᵁ OM).ι = pt_v := IsOpenImmersion.lift_fac _ _ _
        have hlt : lt ≫ (πM ⁻¹ᵁ OM).ι = pt_t := IsOpenImmersion.lift_fac _ _ _
        have hll : lv = lt := by
          apply (cancel_mono (πM ∣_ OM)).mp
          apply (cancel_mono OM.ι).mp
          rw [Category.assoc, Category.assoc, morphismRestrict_ι, ← Category.assoc, ← Category.assoc,
            hlv, hlt, hpt_v_π, hpt_t_π]
        rw [← hlv, ← hlt, hll]
      have hc_eq : RM.pointOf c_v = RM.pointOf c_t :=
        (ConcreteCategory.bijective_of_isIso (ePM.inv.app (op B))).1 hpt_eq
      obtain ⟨ec⟩ := RM.pointOf_eq_iff.1 hc_eq
      refine ⟨((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} νM.nu.left qM).app
        ⟨op B⟩).toFunctor.mapIso ec, fun e' => ?_⟩
      have hthinRM : ∀ {x₁ x₂ : (TauCeti.Stack.twoFiberProduct.{u + 1, u} νM.nu.left qM).obj ⟨op B⟩}
          (m₁ m₂ : x₁ ⟶ x₂), m₁ = m₂ := by
        intro x₁ x₂ m₁ m₂
        have := RM.isEquivalence (op B)
        exact (RM.equiv (op B)).asEquivalence.inverse.map_injective (subDisc _ _)
      exact congrArg CategoricalPullback.Hom.fst (hthinRM (x₁ := c_v) (x₂ := c_t)
        ⟨e'.hom, 𝟙 _, by apply (MW.W.objects.prop ⟨op B⟩).fullyFaithfulι.map_injective; exact subDisc _ _⟩
        ⟨ec.hom.fst, 𝟙 _, by apply (MW.W.objects.prop ⟨op B⟩).fullyFaithfulι.map_injective; exact subDisc _ _⟩)
    let equivW (b : Scheme.{u}ᵒᵖ) :
        ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj W)).obj ⟨b⟩) ⥤
          CategoricalPullback (jV.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
      { obj := fun x =>
          { fst := ⟨⟨x.down.as ≫ fV'⟩⟩
            snd := ⟨⟨x.down.as ≫ fT_W⟩⟩
            iso := (hUniqueIso b.unop (x.down.as ≫ fV') (x.down.as ≫ fT_W) (by
              simp only [Functor.map_comp, Category.assoc, hpbW.w])).choose }
        map := fun {x y} k => by obtain rfl := eqOfDiscHom k; exact 𝟙 _
        map_id := fun _ => rfl
        map_comp := fun {x y z} k₁ k₂ => by
          obtain rfl := eqOfDiscHom k₁; obtain rfl := eqOfDiscHom k₂; simp }
    have hequivW : ∀ b : Scheme.{u}ᵒᵖ, (equivW b).IsEquivalence := by
      intro b
      refine
        { faithful := ⟨fun {_ _} _ _ _ => subDisc _ _⟩
          full := ⟨fun {x y} k => by
            have h1 : x.down.as ≫ fV' = y.down.as ≫ fV' := hom_eq (yoneda.obj V) k.fst
            have h2 : x.down.as ≫ fT_W = y.down.as ≫ fT_W := hom_eq (yoneda.obj T) k.snd
            have hxy : x.down.as = y.down.as := by
              apply yoneda.map_injective
              apply hpbW.hom_ext <;> simp [← Functor.map_comp, h1, h2]
            have hxy' : x = y := by
              rcases x with ⟨⟨x⟩⟩; rcases y with ⟨⟨y⟩⟩
              exact congrArg (fun z => (⟨⟨z⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ W)))) hxy
            subst hxy'
            exact ⟨𝟙 x, CategoricalPullback.hom_ext (subDisc _ _) (subDisc _ _)⟩⟩
          essSurj := ⟨fun c => by
            rcases c with ⟨⟨⟨cf⟩⟩, ⟨⟨cs⟩⟩, ciso⟩
            have hsq : yoneda.map cf ≫ jVM = yoneda.map cs ≫ tM := by
              apply yonedaEquiv.injective
              have h1 := ((strongTrans_isoApp hp₀_nM ⟨b⟩).app ⟨⟨cf ≫ VOpen.ι⟩⟩).symm ≪≫
                (nM.left.app ⟨b⟩).toFunctor.mapIso ciso
              have h2 := hom_eq M.left.obj h1.hom
              rw [hh_eq] at h2
              let hM_hom : yoneda.obj S ⟶ M.left.obj := h.left.hom
              have hijU' : yoneda.map iU ≫ hM_hom = jU := hijU
              have h3 : (yoneda.map cf ≫ jVM).app b (𝟙 b.unop) = hM_hom.app b (cf ≫ VOpen.ι) := by
                have hmap : yoneda.map cf ≫ jVM = yoneda.map (cf ≫ VOpen.ι) ≫ hM_hom := by
                  dsimp only [jVM]
                  rw [← hijU', ← Category.assoc, ← Category.assoc, ← Functor.map_comp,
                    ← Functor.map_comp, Category.assoc, hkV_iU]
                rw [hmap]
                change hM_hom.app b (𝟙 b.unop ≫ cf ≫ VOpen.ι) = _
                rw [Category.id_comp]
              change (yoneda.map cf ≫ jVM).app b (𝟙 b.unop) = tM.app b (𝟙 b.unop ≫ cs)
              rw [h3, Category.id_comp]
              exact h2
            let uW : b.unop ⟶ W := yoneda.preimage (hpbW.lift (yoneda.map cf)
              (yoneda.map cs) hsq)
            have hu1 : uW ≫ fV' = cf := by
              apply yoneda.map_injective; rw [Functor.map_comp, yoneda.map_preimage, hpbW.lift_fst]
            have hu2 : uW ≫ fT_W = cs := by
              apply yoneda.map_injective; rw [Functor.map_comp, yoneda.map_preimage, hpbW.lift_snd]
            refine ⟨⟨⟨uW⟩⟩, ⟨CategoricalPullback.mkIso
              (eqToIso (congrArg (fun z => (⟨⟨z⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ V)))) hu1))
              (eqToIso (congrArg (fun z => (⟨⟨z⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ T)))) hu2))
              ?_⟩⟩
            let H := hUniqueIso b.unop (uW ≫ fV') (uW ≫ fT_W)
              (by simp only [Functor.map_comp, Category.assoc, hpbW.w])
            let e1 : (jV.app ⟨b⟩).toFunctor.obj ⟨⟨uW ≫ fV'⟩⟩ ≅
                (t.app ⟨b⟩).toFunctor.obj ⟨⟨uW ≫ fT_W⟩⟩ :=
              (jV.app ⟨b⟩).toFunctor.mapIso
                (eqToIso (congrArg (fun z => (⟨⟨z⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ V)))) hu1)) ≪≫
              ciso ≪≫
              ((t.app ⟨b⟩).toFunctor.mapIso
                (eqToIso (congrArg (fun z => (⟨⟨z⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ T)))) hu2))).symm
            have he1 := H.choose_spec e1
            have hgoal := congrArg (· ≫ (t.app ⟨b⟩).toFunctor.map
              (eqToHom (congrArg (fun z => (⟨⟨z⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ T)))) hu2))) he1
            have he1_simp : e1.hom ≫ (t.app ⟨b⟩).toFunctor.map
                (eqToHom (congrArg (fun z => (⟨⟨z⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ T)))) hu2)) =
                (jV.app ⟨b⟩).toFunctor.map
                  (eqToHom (congrArg (fun z => (⟨⟨z⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ V)))) hu1)) ≫
                ciso.hom := by
              dsimp only [e1, Iso.trans_hom, Iso.symm_hom]
              erw [Category.assoc, Category.assoc, Functor.mapIso_hom, Functor.mapIso_inv,
                ← CategoryTheory.Functor.map_comp, eqToIso.inv, eqToHom_trans, eqToHom_refl,
                CategoryTheory.Functor.map_id, Category.comp_id]
              rfl
            exact he1_simp.symm.trans hgoal⟩ }
    let RW : SpaceRep jV t :=
      { space := yoneda.obj W
        isAlgebraicSpace := IsAlgebraicSpace.yoneda_obj W
        equiv := equivW
        isEquivalence := hequivW
        naturality := fun {b b'} m =>
          NatIso.ofComponents
            (fun x => CategoricalPullback.mkIso
              (eqToIso (congrArg (fun z => (⟨⟨z⟩⟩ : ULift.{u + 1} (Discrete (b'.unop ⟶ V))))
                (Category.assoc m.unop x.down.as fV')))
              (eqToIso (congrArg (fun z => (⟨⟨z⟩⟩ : ULift.{u + 1} (Discrete (b'.unop ⟶ T))))
                (Category.assoc m.unop x.down.as fT_W)))
              (by
                let H := hUniqueIso b'.unop ((m.unop ≫ x.down.as) ≫ fV') ((m.unop ≫ x.down.as) ≫ fT_W)
                  (by simp only [Functor.map_comp, Category.assoc, hpbW.w])
                let tNat := (Cat.Hom.toNatIso (t.naturality m.toLoc)).app ⟨⟨x.down.as ≫ fT_W⟩⟩
                let tEq := (t.app ⟨b'⟩).toFunctor.mapIso
                  (eqToIso (congrArg (fun z => (⟨⟨z⟩⟩ : ULift.{u + 1} (Discrete (b'.unop ⟶ T))))
                    (Category.assoc m.unop x.down.as fT_W)))
                let jNat := (Cat.Hom.toNatIso (jV.naturality m.toLoc)).app ⟨⟨x.down.as ≫ fV'⟩⟩
                let jEq := (jV.app ⟨b'⟩).toFunctor.mapIso
                  (eqToIso (congrArg (fun z => (⟨⟨z⟩⟩ : ULift.{u + 1} (Discrete (b'.unop ⟶ V))))
                    (Category.assoc m.unop x.down.as fV')))
                let eAlt : (jV.app ⟨b'⟩).toFunctor.obj ⟨⟨(m.unop ≫ x.down.as) ≫ fV'⟩⟩ ≅
                    (t.app ⟨b'⟩).toFunctor.obj ⟨⟨(m.unop ≫ x.down.as) ≫ fT_W⟩⟩ :=
                  jEq ≪≫ jNat ≪≫
                    (νM.source.X.toSchPseudofunctor.map m.toLoc).toFunctor.mapIso ((equivW b).obj x).iso ≪≫
                    tNat.symm ≪≫ tEq.symm
                have he := H.choose_spec eAlt
                have h1 := twoFibreProduct_map_obj_iso_hom.{u, u + 1} jV t m ((equivW b).obj x)
                have hgoal := congrArg (· ≫ tEq.hom) he
                change jEq.hom ≫
                    (((TauCeti.Stack.twoFiberProduct.{u + 1, u} jV t).map m.toLoc).toFunctor.obj
                      ((equivW b).obj x)).iso.hom = H.choose.hom ≫ tEq.hom
                rw [h1]
                have heAlt : eAlt.hom ≫ tEq.hom = jEq.hom ≫ jNat.hom ≫
                    (νM.source.X.toSchPseudofunctor.map m.toLoc).toFunctor.map ((equivW b).obj x).iso.hom ≫
                    tNat.inv :=
                  iso_trans5_cancel jEq jNat
                    ((νM.source.X.toSchPseudofunctor.map m.toLoc).toFunctor.mapIso ((equivW b).obj x).iso)
                    tNat tEq
                exact heAlt.symm.trans hgoal))
            (fun {x y} k => by
              obtain rfl := eqOfDiscHom k
              exact CategoricalPullback.hom_ext (subDisc _ _) (subDisc _ _)) }
    refine ⟨RW, W, Iso.refl _, ?_⟩
    have hToBase : RW.toBase = yoneda.map fT_W := by ext b x; rfl
    have hpreW : yoneda.preimage ((Iso.refl RW.space).inv ≫ RW.toBase) = fT_W := by
      apply yoneda.map_injective; simp [hToBase]; exact Category.id_comp _
    rw [hpreW]; exact hfT_W_open
  -- 3. `DenseRange (StackPoints.ofScheme jV)` (nonempty open in irreducible `|νM.source.X|`!)
  have hjV_dense : DenseRange (StackPoints.ofScheme jV) := by
    let _ : TopologicalSpace (dmFiniteTypeProperStacks.points νM.source.X) :=
      dmFiniteTypeProperStacks.pointsTopology νM.source.X
    have hjV_flatLfp : IsRepresentableWith
        (HoldsViaSome (fun {V₁ V₂ : Scheme.{u}} (f : V₁ ⟶ V₂) =>
          Flat f ∧ LocallyOfFinitePresentation f)) jV := by
      rcases hjV_open with ⟨h1, h2, h3⟩
      refine ⟨h1, h2, fun T t => ?_⟩
      obtain ⟨RW, W, eW, hf_open⟩ := h3 T t
      have : IsOpenImmersion (yoneda.preimage (eW.inv ≫ RW.toBase)) := hf_open
      exact ⟨RW, ⟨⟨W, eW.inv, EtaleAtlas.of_isIso _⟩, inferInstance, inferInstance⟩⟩
    have hjV_isOpen : IsOpen (Set.range (StackPoints.ofScheme jV)) := by
      rw [← Set.image_univ]
      exact etaleAtlas_isOpenMap jV hjV_flatLfp Set.univ isOpen_univ
    have hPreIrred : PreirreducibleSpace (dmFiniteTypeProperStacks.points νM.source.X) := by
      let incWhole : StackInGroupoids.Hom νM.sourceWhole.W.toStack νM.source.X :=
        (ClosedSubstack.inclusionOver νM.source νM.sourceWhole.W).left
      obtain ⟨h_inc, h_inc_cont, h_inc_pt⟩ := points_map_continuous incWhole
      have hSurj : Function.Surjective h_inc := by
        refine Quot.ind fun a => ?_
        have hmem : νM.sourceWhole.W.objects.prop ⟨op a.S⟩ a.x := by
          rw [νM.source_is_whole]; trivial
        let aW : νM.sourceWhole.W.toStack.toSchPseudofunctor.obj ⟨op a.S⟩ := ⟨a.x, hmem⟩
        refine ⟨Quot.mk _ ⟨a.S, a.isSpecOfField, aW⟩, ?_⟩
        obtain ⟨L, hL, ⟨eL⟩⟩ := a.isSpecOfField
        let _ : Field L := hL.toField
        let ptS : a.S := eL.inv (IsLocalRing.closedPoint L)
        have hptS_eq : ∀ {Z : StackInGroupoids.{u}}
            (z : Z.toSchPseudofunctor.obj ⟨op a.S⟩),
            StackPoints.ofObj z ptS = Quot.mk _ ⟨a.S, a.isSpecOfField, z⟩ := by
          intro Z z
          apply Quot.sound
          refine ⟨Spec (a.S.residueField ptS),
            ⟨a.S.residueField ptS, Field.toIsField _, ⟨Iso.refl _⟩⟩,
            𝟙 _, a.S.fromSpecResidueField ptS, ⟨?_⟩⟩
          exact (Cat.Hom.toNatIso (Z.toSchPseudofunctor.mapId _)).app _
        rw [← hptS_eq (Z := νM.sourceWhole.W.toStack) aW,
          points_map_ofObj incWhole h_inc h_inc_pt]
        exact hptS_eq (Z := νM.source.X) a.x
      let _ : TopologicalSpace (dmFiniteTypeProperStacks.points νM.sourceWhole.W.toStack) :=
        dmFiniteTypeProperStacks.pointsTopology νM.sourceWhole.W.toStack
      have : IrreducibleSpace (dmFiniteTypeProperStacks.points νM.sourceWhole.W.toStack) :=
        νM.sourceWhole.irreducible
      exact ⟨by
        rw [← hSurj.range_eq, ← Set.image_univ]
        exact IsPreirreducible.image PreirreducibleSpace.isPreirreducible_univ
          h_inc h_inc_cont.continuousOn⟩
    have : Nonempty (StackPoints νM.source.X) :=
      let ⟨v₀⟩ := hVne; ⟨StackPoints.ofScheme jV v₀⟩
    have : PreirreducibleSpace (StackPoints νM.source.X) := hPreIrred
    exact hjV_isOpen.dense (let ⟨v₀⟩ := hVne; ⟨StackPoints.ofScheme jV v₀, v₀, rfl⟩)
  -- 4. `((twoFiberProduct.snd p.left jV).app ⟨b⟩).toFunctor.IsEquivalence`!
  have hSnd_eqv : ∀ b : Scheme.{u}ᵒᵖ,
      ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left jV).app ⟨b⟩).toFunctor.IsEquivalence := by
    intro b
    have := hnS_eqv b
    -- First show `snd` of `CategoricalPullback (p₀Left.app ⟨b⟩) (jV.app ⟨b⟩)` is an equivalence!
    have hSnd0 : ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p₀Left jV).app ⟨b⟩).toFunctor.IsEquivalence := by
      refine
        { faithful := ⟨fun {c₁ c₂} k₁ k₂ hk => by
            exact CategoricalPullback.hom_ext (subDisc _ _) hk⟩
          full := ⟨fun {c₁ c₂} k => by
            have hsnd_eq : c₁.snd = c₂.snd := eqOfDiscHom k
            rcases c₁ with ⟨c1f, s₁, iso₁⟩
            rcases c₂ with ⟨c2f, s₂, iso₂⟩
            dsimp at hsnd_eq
            subst hsnd_eq
            have hs_eq : ∀ c : CategoricalPullback (p₀Left.app ⟨b⟩).toFunctor (jV.app ⟨b⟩).toFunctor,
                c.fst.down.as = c.snd.down.as ≫ VOpen.ι := by
              intro c
              rcases c with ⟨⟨⟨cf⟩⟩, ⟨⟨cs⟩⟩, ciso⟩
              have h1 := ((strongTrans_isoApp hp₀_nM ⟨b⟩).app ⟨⟨cf⟩⟩).symm ≪≫
                (nM.left.app ⟨b⟩).toFunctor.mapIso ciso ≪≫
                (strongTrans_isoApp hp₀_nM ⟨b⟩).app ⟨⟨cs ≫ VOpen.ι⟩⟩
              have h2 := hom_eq M.left.obj h1.hom
              rw [hh_eq] at h2
              let hM_hom : yoneda.obj S ⟶ M.left.obj := h.left.hom
              have hijU' : yoneda.map iU ≫ hM_hom = jU := hijU
              have hsq : yoneda.map cf ≫ h.left.hom = yoneda.map (cs ≫ kV) ≫ jU := by
                apply yonedaEquiv.injective
                have hR : (yoneda.map (cs ≫ kV) ≫ jU).app b (𝟙 b.unop) =
                    hM_hom.app b (cs ≫ VOpen.ι) := by
                  have hmap : yoneda.map (cs ≫ kV) ≫ jU = yoneda.map (cs ≫ VOpen.ι) ≫ hM_hom := by
                    rw [← hijU', ← Category.assoc, ← Functor.map_comp, Category.assoc, hkV_iU]
                  rw [hmap]
                  change hM_hom.app b (𝟙 b.unop ≫ cs ≫ VOpen.ι) = _
                  rw [Category.id_comp]
                change hM_hom.app b (𝟙 b.unop ≫ cf) = (yoneda.map (cs ≫ kV) ≫ jU).app b (𝟙 b.unop)
                rw [Category.id_comp, hR]
                exact h2
              change cf = cs ≫ VOpen.ι
              rw [hS_birat_iso b.unop cf (cs ≫ kV) hsq, Category.assoc, hkV_iU]
            have hfst : c1f = c2f := by
              rcases c1f with ⟨⟨f₁⟩⟩; rcases c2f with ⟨⟨f₂⟩⟩
              have h12 : f₁ = f₂ := (hs_eq ⟨⟨⟨f₁⟩⟩, s₁, iso₁⟩).trans (hs_eq ⟨⟨⟨f₂⟩⟩, s₁, iso₂⟩).symm
              exact congrArg (fun z => (⟨⟨z⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ S)))) h12
            refine ⟨⟨eqToHom hfst, 𝟙 s₁, ?_⟩, subDisc _ _⟩
            -- Uniqueness of morphisms `p₀Left(c1f) ⟶ jV(s₁)` via `RM` over `OM`!
            have hthin : ∀ (x₁ x₂ : (TauCeti.Stack.twoFiberProduct.{u + 1, u} νM.nu.left qM).obj ⟨b⟩)
                (m₁ m₂ : x₁ ⟶ x₂), m₁ = m₂ := by
              intro x₁ x₂ m₁ m₂
              have := RM.isEquivalence b
              exact (RM.equiv b).asEquivalence.inverse.map_injective (subDisc _ _)
            let x₁ : (TauCeti.Stack.twoFiberProduct.{u + 1, u} νM.nu.left qM).obj ⟨b⟩ :=
              ⟨(p₀Left.app ⟨b⟩).toFunctor.obj c1f, c1f,
                (strongTrans_isoApp hp₀_nu ⟨b⟩).app c1f⟩
            let x₂ : (TauCeti.Stack.twoFiberProduct.{u + 1, u} νM.nu.left qM).obj ⟨b⟩ :=
              ⟨(jV.app ⟨b⟩).toFunctor.obj s₁, ⟨⟨s₁.down.as ≫ VOpen.ι⟩⟩,
                (strongTrans_isoApp hp₀_nu ⟨b⟩).app ⟨⟨s₁.down.as ≫ VOpen.ι⟩⟩⟩
            have hx_eq : c1f = ⟨⟨s₁.down.as ≫ VOpen.ι⟩⟩ := by
              have := hs_eq ⟨c1f, s₁, iso₁⟩
              rcases c1f with ⟨⟨f₁⟩⟩
              exact congrArg (fun z => (⟨⟨z⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ S)))) this
            exact congrArg CategoricalPullback.Hom.fst (hthin x₁ x₂
              ⟨(p₀Left.app ⟨b⟩).toFunctor.map (eqToHom hfst) ≫ iso₂.hom, eqToHom hx_eq, by
                apply (MW.W.objects.prop ⟨b⟩).fullyFaithfulι.map_injective; exact subDisc _ _⟩
              ⟨iso₁.hom ≫ (jV.app ⟨b⟩).toFunctor.map (𝟙 s₁), eqToHom hx_eq, by
                apply (MW.W.objects.prop ⟨b⟩).fullyFaithfulι.map_injective; exact subDisc _ _⟩)⟩
          essSurj := ⟨fun v => ⟨⟨⟨⟨v.down.as ≫ VOpen.ι⟩⟩, v, Iso.refl _⟩, ⟨Iso.refl v⟩⟩⟩ }
    -- Now transport `hSnd0` across the fiberwise equivalence `nS.left.app ⟨b⟩`!
    let Φ : (TauCeti.Stack.twoFiberProduct.{u + 1, u} p.left jV).obj ⟨b⟩ ⥤
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} p₀Left jV).obj ⟨b⟩ :=
      { obj := fun c => ⟨(nS.left.app ⟨b⟩).toFunctor.obj c.fst, c.snd, c.iso⟩
        map := fun k => ⟨(nS.left.app ⟨b⟩).toFunctor.map k.fst, k.snd, k.w⟩
        map_id := fun _ => CategoricalPullback.hom_ext (CategoryTheory.Functor.map_id _ _) rfl
        map_comp := fun _ _ => CategoricalPullback.hom_ext (CategoryTheory.Functor.map_comp _ _ _) rfl }
    have hΦ_eqv : Φ.IsEquivalence :=
      { faithful := ⟨fun {c₁ c₂} k₁ k₂ hk => by
          have hfst : ((nS.left.app ⟨b⟩).toFunctor.map k₁.fst) =
              ((nS.left.app ⟨b⟩).toFunctor.map k₂.fst) := congrArg CategoricalPullback.Hom.fst hk
          have hsnd : (Φ.map k₁).snd = (Φ.map k₂).snd := congrArg CategoricalPullback.Hom.snd hk
          exact CategoricalPullback.hom_ext ((nS.left.app ⟨b⟩).toFunctor.map_injective hfst) hsnd⟩
        full := ⟨fun {c₁ c₂} k =>
          ⟨⟨(nS.left.app ⟨b⟩).toFunctor.preimage k.fst, k.snd, by
            change (p₀Left.app ⟨b⟩).toFunctor.map
                ((nS.left.app ⟨b⟩).toFunctor.map ((nS.left.app ⟨b⟩).toFunctor.preimage k.fst)) ≫ _ = _
            erw [Functor.map_preimage]; exact k.w⟩,
           CategoricalPullback.hom_ext (Functor.map_preimage _ _) rfl⟩⟩
        essSurj := ⟨fun c =>
          ⟨⟨(nS.left.app ⟨b⟩).toFunctor.objPreimage c.fst, c.snd,
            (p₀Left.app ⟨b⟩).toFunctor.mapIso
              ((nS.left.app ⟨b⟩).toFunctor.objObjPreimageIso c.fst) ≪≫ c.iso⟩,
           ⟨CategoricalPullback.mkIso ((nS.left.app ⟨b⟩).toFunctor.objObjPreimageIso c.fst)
             (Iso.refl c.snd) (by
               erw [CategoryTheory.Functor.map_id, Category.comp_id]; rfl)⟩⟩⟩ }
    exact @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ hΦ_eqv hSnd0
  exact ⟨V, hVne, jV, hjV_open, hjV_dense, hSnd_eqv⟩

/-- Step A helper: `νS.source ≃ schemeStack S` (Goal 3) and `nS.left` is a fiberwise equivalence. -/
private lemma normalization_lift_stepA {K : Type u} [Field K]
    (S : Scheme.{u}) [S.Over (Spec (.of K))]
    [IsIntegral S] [IsNormalScheme S]
    [IsSeparated (S ↘ Spec (.of K))]
    [LocallyOfFiniteType (S ↘ Spec (.of K))]
    [QuasiCompact (S ↘ Spec (.of K))]
    (SW : IntegralClosedSubstack
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))))))
    (hSW_top : SW.W.objects.prop = ⊤)
    (νS : normalizationDatum
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))))) SW) :
    let nS : νS.source.toOver ⟶
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))))).toOver :=
      νS.nu ≫ ClosedSubstack.inclusionOver _ SW.W
    (∃ e : StackInGroupoids.Hom (schemeStack S) νS.source.X,
      ∀ b : Scheme.{u}ᵒᵖ, (e.app ⟨b⟩).toFunctor.IsEquivalence) ∧
    (∀ b : Scheme.{u}ᵒᵖ, (nS.left.app ⟨b⟩).toFunctor.IsEquivalence) := by
  classical
  intro nS
  have : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian (S ↘ Spec (.of K))
  have hSW_eq := closedSubstackTop_lift_id_isEquiv SW.W hSW_top
  let idSW : StackInGroupoids.Hom (schemeStack S) SW.W.toStack :=
    SW.W.lift (𝟙 (schemeStack S).toSchPseudofunctor) (fun _ _ => by rw [hSW_top]; trivial)
  have hidSW_eqv : ∀ b : Scheme.{u}ᵒᵖ, (idSW.app ⟨b⟩).toFunctor.IsEquivalence := hSW_eq.1
  have hidSW_et : IsRepresentableWith (HoldsViaSome @Etale) idSW :=
    representableEtale_of_isFiberwiseEquiv idSW hidSW_eqv
  obtain ⟨RS, hRS_fin⟩ := νS.finite.2.2 S idSW
  obtain ⟨PS, ePS, hπS_fin⟩ := (finite_presheaf_iff RS.toBase).mp hRS_fin
  let πS : PS ⟶ S := yoneda.preimage (ePS.hom ≫ RS.toBase)
  have : IsFinite πS := hπS_fin
  obtain ⟨hNormPS, OS, hDenseOS, hDensePreS, hIsoOS⟩ :=
    normalization_base_change_etale_open νS idSW hidSW_et RS ePS πS (yoneda.map_preimage _)
  have : IsNormalScheme PS := hNormPS
  have : IsIso (πS ∣_ OS) := hIsoOS
  have : IsIso (𝟙 S ∣_ OS) := by
    have heq : (𝟙 S) ⁻¹ᵁ OS = OS := by ext x; rfl
    refine ⟨⟨IsOpenImmersion.lift ((𝟙 S) ⁻¹ᵁ OS).ι OS.ι (by rw [heq]), ?_, ?_⟩⟩
    · apply (cancel_mono ((𝟙 S) ⁻¹ᵁ OS).ι).mp
      rw [Category.assoc, IsOpenImmersion.lift_fac, morphismRestrict_ι, Category.comp_id, Category.id_comp]
    · apply (cancel_mono OS.ι).mp
      rw [Category.assoc, morphismRestrict_ι, Category.comp_id, IsOpenImmersion.lift_fac, Category.id_comp]
  obtain ⟨isoS, hisoS_eq, _⟩ :=
    scheme_normalization_unique πS (𝟙 S) OS hDensePreS
      (by simpa using hDenseOS)
  have hπS_eq : πS = isoS.hom := by simpa using hisoS_eq.symm
  have : IsIso πS := hπS_eq ▸ inferInstance
  let qPS : (schemeStack PS).toSchPseudofunctor ⟶ νS.source.X.toSchPseudofunctor :=
    HodgeAtoms.Stack.ofPresheafHom ePS.hom ≫ RS.bicategoricalEquivalence.hom ≫
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} νS.nu.left idSW
  let eS : (schemeStack S).toSchPseudofunctor ⟶ νS.source.X.toSchPseudofunctor :=
    schMap isoS.inv ≫ qPS
  have heS_eqv : ∀ b : Scheme.{u}ᵒᵖ, (eS.app ⟨b⟩).toFunctor.IsEquivalence := by
    intro b
    have : ∀ c : Scheme.{u}ᵒᵖ, (idSW.app ⟨c⟩).toFunctor.IsEquivalence := hidSW_eqv
    have hFst_eqv : ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} νS.nu.left idSW).app
        ⟨b⟩).toFunctor.IsEquivalence := by
      let F := (νS.nu.left.app ⟨b⟩).toFunctor
      let G := (idSW.app ⟨b⟩).toFunctor
      have : G.IsEquivalence := hidSW_eqv b
      refine
        { faithful := ⟨fun {c₁ c₂} k₁ k₂ hk => by
            change k₁.fst = k₂.fst at hk
            apply CategoricalPullback.hom_ext hk
            apply G.map_injective
            have h1 := k₁.w; have h2 := k₂.w
            rw [hk] at h1
            exact (cancel_epi c₁.iso.hom).mp (h1.symm.trans h2)⟩
          full := ⟨fun {c₁ c₂} k => by
            let k2 := G.preimage (c₁.iso.inv ≫ F.map k ≫ c₂.iso.hom)
            refine ⟨⟨k, k2, ?_⟩, rfl⟩
            change F.map k ≫ c₂.iso.hom = c₁.iso.hom ≫ G.map k2
            erw [Functor.map_preimage, Iso.hom_inv_id_assoc]; rfl⟩
          essSurj := ⟨fun x =>
            ⟨⟨x, G.objPreimage (F.obj x), (G.objObjPreimageIso (F.obj x)).symm⟩,
              ⟨Iso.refl x⟩⟩⟩ }
    have hRS_eqv : (RS.bicategoricalEquivalence.hom.app ⟨b⟩).toFunctor.IsEquivalence :=
      RS.isEquivalence b
    have hePS_eqv : ((HodgeAtoms.Stack.ofPresheafHom ePS.hom).app ⟨b⟩).toFunctor.IsEquivalence := by
      have : IsIso (ePS.hom.app b) := inferInstance
      let eb := (ePS.app b).toEquiv
      exact
        { faithful := ⟨fun {_ _} _ _ _ => subDisc _ _⟩
          full := ⟨fun {x y} k => by
            obtain ⟨⟨px⟩⟩ := x; obtain ⟨⟨py⟩⟩ := y
            have h := eb.injective (hom_eq RS.space (T := b.unop) k)
            subst h; exact ⟨𝟙 _, subDisc _ _⟩⟩
          essSurj := ⟨fun y => by
            obtain ⟨⟨py⟩⟩ := y
            refine ⟨⟨⟨eb.symm py⟩⟩, ⟨eqToIso ?_⟩⟩
            exact congrArg (fun z => (⟨⟨z⟩⟩ : ULift.{u + 1} (Discrete (RS.space.obj b))))
              (eb.apply_symm_apply py)⟩ }
    have hisoS_eqv : ((schMap isoS.inv).app ⟨b⟩).toFunctor.IsEquivalence := by
      exact
        { faithful := ⟨fun {_ _} _ _ _ => subDisc _ _⟩
          full := ⟨fun {x y} k => by
            obtain ⟨⟨px⟩⟩ := x; obtain ⟨⟨py⟩⟩ := y
            have h : px ≫ isoS.inv = py ≫ isoS.inv := hom_eq (yoneda.obj PS) k
            have h' : px = py := (cancel_mono isoS.inv).mp h
            subst h'; exact ⟨𝟙 _, subDisc _ _⟩⟩
          essSurj := ⟨fun y => by
            obtain ⟨⟨py⟩⟩ := y
            refine ⟨⟨⟨py ≫ isoS.hom⟩⟩, ⟨eqToIso ?_⟩⟩
            exact congrArg (fun z => (⟨⟨z⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ PS))))
              (by simp [Category.assoc])⟩ }
    have h34 : ((RS.bicategoricalEquivalence.hom.app ⟨b⟩).toFunctor ⋙
        ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} νS.nu.left idSW).app ⟨b⟩).toFunctor).IsEquivalence :=
      @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ hRS_eqv hFst_eqv
    have h234 : (((HodgeAtoms.Stack.ofPresheafHom ePS.hom).app ⟨b⟩).toFunctor ⋙
        ((RS.bicategoricalEquivalence.hom.app ⟨b⟩).toFunctor ⋙
          ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} νS.nu.left idSW).app ⟨b⟩).toFunctor)).IsEquivalence :=
      @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ hePS_eqv h34
    exact @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ hisoS_eqv h234
  -- `eS ≫ nS.left ≅ 𝟙 (schemeStack S)` ⇒ `nS.left` is a fiberwise equivalence!
  have hnS_eqv : ∀ b : Scheme.{u}ᵒᵖ, (nS.left.app ⟨b⟩).toFunctor.IsEquivalence := by
    let commS := spaceRep_commIso νS.nu.left idSW RS ePS
    have : SW.W.objects.IsClosedUnderMapObj := SW.W.isClosedUnderMapObj
    intro b
    have := heS_eqv b
    have hcompIso : (eS.app ⟨b⟩).toFunctor ⋙ (nS.left.app ⟨b⟩).toFunctor ≅ 𝟭 _ :=
      NatIso.ofComponents
        (fun x => by
          have h1 := (strongTrans_isoApp commS ⟨b⟩).app ⟨⟨x.down.as ≫ isoS.inv⟩⟩
          have h2 : ((nS.left.app ⟨b⟩).toFunctor.obj ((eS.app ⟨b⟩).toFunctor.obj x)) =
              ((SW.W.objects.ι.app ⟨b⟩).toFunctor.obj
                (((qPS ≫ νS.nu.left).app ⟨b⟩).toFunctor.obj ⟨⟨x.down.as ≫ isoS.inv⟩⟩)) := rfl
          have h3 : ((SW.W.objects.ι.app ⟨b⟩).toFunctor.obj
              (((schMap πS ≫ idSW).app ⟨b⟩).toFunctor.obj
                ⟨⟨x.down.as ≫ isoS.inv⟩⟩)) = x := by
            rcases x with ⟨⟨fx⟩⟩
            change (⟨⟨(fx ≫ isoS.inv) ≫ πS⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ S))) = ⟨⟨fx⟩⟩
            rw [hπS_eq, Category.assoc, isoS.inv_hom_id, Category.comp_id]
          exact eqToIso h2 ≪≫ (SW.W.objects.ι.app ⟨b⟩).toFunctor.mapIso h1 ≪≫ eqToIso h3)
        (fun _ => subDisc _ _)
    have hIdEqv : (𝟭 ((schemeStack S).toSchPseudofunctor.obj ⟨b⟩)).IsEquivalence :=
      { faithful := ⟨fun {_ _ _ _} h => h⟩
        full := ⟨fun {_ _} f => ⟨f, rfl⟩⟩
        essSurj := ⟨fun x => ⟨x, ⟨Iso.refl x⟩⟩⟩ }
    have : ((eS.app ⟨b⟩).toFunctor ⋙ (nS.left.app ⟨b⟩).toFunctor).IsEquivalence :=
      @Functor.isEquivalence_of_iso _ _ _ _ _ _ hcompIso.symm hIdEqv
    exact Functor.isEquivalence_of_comp_left (eS.app ⟨b⟩).toFunctor (nS.left.app ⟨b⟩).toFunctor
  exact ⟨⟨eS, heS_eqv⟩, hnS_eqv⟩

/-- Step B helper: `OM ⊓ iU.opensRange` is nonempty. -/
private lemma normalization_lift_stepB_nonempty {K : Type u} [Field K]
    (S : Scheme.{u}) [S.Over (Spec (.of K))]
    (M : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (MW : IntegralClosedSubstack (StackOver.ofAlgSpace M))
    (νM : normalizationDatum (StackOver.ofAlgSpace M) MW)
    (h : Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))) ⟶ M)
    (hStack : StackOver.Hom
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K)))))
      (StackOver.ofAlgSpace M))
    (hh_eq : hStack.left = HodgeAtoms.Stack.ofPresheafHom h.left.hom)
    (qM : (schemeStack S).toSchPseudofunctor ⟶ MW.W.toStack.toSchPseudofunctor)
    (hqM_inc : qM.vcomp (MW.W.inclusionOver (StackOver.ofAlgSpace M)).left = hStack.left)
    (VM₀ : Scheme.{u}) (ιM : VM₀ ⟶ S) [IsOpenImmersion ιM]
    (hkeyM : StackPoints.ofScheme qM ⁻¹'
      Set.range (Classical.choose (points_map_continuous (Y := MW.W.toStack)
        νM.birationalOpenMap.left)) = Set.range ιM)
    (U : Scheme.{u}) (iU : U ⟶ S) (jU : yoneda.obj U ⟶ M.left.obj)
    (hUne : Nonempty U) [IsOpenImmersion iU]
    (hjU_open : (@IsOpenImmersion).presheaf jU)
    (hijU : yoneda.map iU ≫ h.left.hom = jU) :
    ((ιM.opensRange ⊓ iU.opensRange : S.Opens) : Set S).Nonempty := by
  classical
  let OM : S.Opens := ιM.opensRange
  have hqU_open_rep : representableOpenImmersion MW.W.toStack.toSchPseudofunctor
      (schemeStack U).toSchPseudofunctor (schMap iU ≫ qM) := by
    let qU : (schemeStack U).toSchPseudofunctor ⟶ MW.W.toStack.toSchPseudofunctor :=
      schMap iU ≫ qM
    have hqU_eq : qU.vcomp (MW.W.inclusionOver (StackOver.ofAlgSpace M)).left =
        HodgeAtoms.Stack.ofPresheafHom jU := by
      have h1 : (schMap iU ≫ (show (schemeStack S).toSchPseudofunctor ⟶
            (StackOver.ofAlgSpace M).X.toSchPseudofunctor from hStack.left)) =
          HodgeAtoms.Stack.ofPresheafHom jU := by
        rw [hh_eq, ← hijU]
        exact strongTrans_eq_of_pt fun B x => rfl
      have h2 : (qU ≫ (MW.W.inclusionOver (StackOver.ofAlgSpace M)).left) =
          schMap iU ≫ (qM ≫ (MW.W.inclusionOver (StackOver.ofAlgSpace M)).left) := by
        exact strongTrans_eq_of_pt fun B x => rfl
      change qU ≫ (MW.W.inclusionOver (StackOver.ofAlgSpace M)).left = _
      rw [h2]; change schMap iU ≫ qM.vcomp _ = _
      rw [hqM_inc]; exact h1
    refine ⟨(schemeStack U).isGroupoid, MW.W.toStack.isGroupoid, ?_⟩
    intro T t
    let tM_hom : yoneda.obj T ⟶ M.left.obj :=
      homOfStrongTrans (X := yoneda.obj T) (Y := M.left.obj)
        (t.vcomp (MW.W.inclusionOver (StackOver.ofAlgSpace M)).left)
    let W₀ := hjU_open.rep.pullback tM_hom
    let fU := hjU_open.rep.fst tM_hom
    let fT := hjU_open.rep.snd tM_hom
    have hpbW := hjU_open.rep.isPullback tM_hom
    have hfT_open : IsOpenImmersion fT := hjU_open.property_snd tM_hom
    let fU' : W₀ ⟶ U := yoneda.preimage fU
    have hfU' : yoneda.map fU' = fU := yoneda.map_preimage fU
    have hpbW' : IsPullback (yoneda.map fU') (yoneda.map fT) jU tM_hom := hfU'.symm ▸ hpbW
    have hcommW : ∀ (b : Scheme.{u}ᵒᵖ) (x : b.unop ⟶ W₀),
        ((qU.app ⟨b⟩).toFunctor.obj ⟨⟨x ≫ fU'⟩⟩) ≅ ((t.app ⟨b⟩).toFunctor.obj ⟨⟨x ≫ fT⟩⟩) := by
      intro b x
      apply (MW.W.objects.prop ⟨b⟩).fullyFaithfulι.preimageIso
      have h1 : ((qU.vcomp (MW.W.inclusionOver (StackOver.ofAlgSpace M)).left).app ⟨b⟩).toFunctor.obj
            ⟨⟨x ≫ fU'⟩⟩ =
          ((t.vcomp (MW.W.inclusionOver (StackOver.ofAlgSpace M)).left).app ⟨b⟩).toFunctor.obj
            ⟨⟨x ≫ fT⟩⟩ := by
        rw [hqU_eq]
        have h := congrFun (congrArg (fun η => η.app b) hpbW'.w) x
        exact congrArg (fun z => (⟨⟨z⟩⟩ : ULift.{u + 1} (Discrete (M.left.obj.obj b)))) h
      exact eqToIso h1
    let equivW (b : Scheme.{u}ᵒᵖ) :
        ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj W₀)).obj ⟨b⟩) ⥤
          CategoricalPullback (qU.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
      { obj := fun x =>
          { fst := ⟨⟨x.down.as ≫ fU'⟩⟩
            snd := ⟨⟨x.down.as ≫ fT⟩⟩
            iso := hcommW b x.down.as }
        map := fun {x y} k => by obtain rfl := eqOfDiscHom k; exact 𝟙 _
        map_id := fun _ => rfl
        map_comp := fun {x y z} k₁ k₂ => by
          obtain rfl := eqOfDiscHom k₁; obtain rfl := eqOfDiscHom k₂; simp }
    have hequivW : ∀ b : Scheme.{u}ᵒᵖ, (equivW b).IsEquivalence := by
      intro b
      refine
        { faithful := ⟨fun {_ _} _ _ _ => subDisc _ _⟩
          full := ⟨fun {x y} k => by
            have h1 : x.down.as ≫ fU' = y.down.as ≫ fU' := hom_eq (yoneda.obj U) k.fst
            have h2 : x.down.as ≫ fT = y.down.as ≫ fT := hom_eq (yoneda.obj T) k.snd
            have hxy : x.down.as = y.down.as := by
              apply yoneda.map_injective
              apply hpbW'.hom_ext <;> simp [← Functor.map_comp, h1, h2]
            have hxy' : x = y := by
              rcases x with ⟨⟨x⟩⟩; rcases y with ⟨⟨y⟩⟩
              exact congrArg (fun z => (⟨⟨z⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ W₀)))) hxy
            subst hxy'
            exact ⟨𝟙 x, CategoricalPullback.hom_ext (subDisc _ _) (subDisc _ _)⟩⟩
          essSurj := ⟨fun c => by
            have hc : jU.app b c.fst.down.as = tM_hom.app b c.snd.down.as := by
              have h := (MW.W.objects.prop ⟨b⟩).ι.map c.iso.hom
              have h1 : ((qU.vcomp (MW.W.inclusionOver (StackOver.ofAlgSpace M)).left).app
                  ⟨b⟩).toFunctor.obj c.fst = ⟨⟨jU.app b c.fst.down.as⟩⟩ := by
                rw [hqU_eq]; rfl
              exact hom_eq M.left.obj (eqToHom h1.symm ≫ h)
            have hsq : yoneda.map c.fst.down.as ≫ jU = yoneda.map c.snd.down.as ≫ tM_hom :=
              yonedaEquiv.injective (by simpa [yonedaEquiv] using hc)
            let u : b.unop ⟶ W₀ := yoneda.preimage (hpbW'.lift (yoneda.map c.fst.down.as)
              (yoneda.map c.snd.down.as) hsq)
            have hu1 : u ≫ fU' = c.fst.down.as := by
              apply yoneda.map_injective; rw [Functor.map_comp, yoneda.map_preimage, hpbW'.lift_fst]
            have hu2 : u ≫ fT = c.snd.down.as := by
              apply yoneda.map_injective; rw [Functor.map_comp, yoneda.map_preimage, hpbW'.lift_snd]
            refine ⟨⟨⟨u⟩⟩, ⟨CategoricalPullback.mkIso
              (eqToIso (congrArg (fun z => (⟨⟨z⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ U)))) hu1))
              (eqToIso (congrArg (fun z => (⟨⟨z⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ T)))) hu2))
              ?_⟩⟩
            apply (MW.W.objects.prop ⟨b⟩).fullyFaithfulι.map_injective
            exact subDisc _ _⟩ }
    let RW : SpaceRep qU t :=
      { space := yoneda.obj W₀
        isAlgebraicSpace := IsAlgebraicSpace.yoneda_obj W₀
        equiv := equivW
        isEquivalence := hequivW
        naturality := fun {b b'} m =>
          NatIso.ofComponents
            (fun x => CategoricalPullback.mkIso
              (eqToIso (congrArg (fun z => (⟨⟨z⟩⟩ : ULift.{u + 1} (Discrete (b'.unop ⟶ U))))
                (Category.assoc m.unop x.down.as fU')))
              (eqToIso (congrArg (fun z => (⟨⟨z⟩⟩ : ULift.{u + 1} (Discrete (b'.unop ⟶ T))))
                (Category.assoc m.unop x.down.as fT)))
              (by apply (MW.W.objects.prop ⟨b'⟩).fullyFaithfulι.map_injective; exact subDisc _ _))
            (fun {x y} k => by
              obtain rfl := eqOfDiscHom k
              exact CategoricalPullback.hom_ext (subDisc _ _) (subDisc _ _)) }
    refine ⟨RW, W₀, Iso.refl _, ?_⟩
    have hToBase : RW.toBase = yoneda.map fT := by ext b x; rfl
    have hpre : yoneda.preimage ((Iso.refl RW.space).inv ≫ RW.toBase) = fT := by
      apply yoneda.map_injective; simp [hToBase]; exact Category.id_comp _
    rw [hpre]; exact hfT_open
  have hOM_inter_ne : ((OM ⊓ iU.opensRange : S.Opens) : Set S).Nonempty := by
    let qU : (schemeStack U).toSchPseudofunctor ⟶ MW.W.toStack.toSchPseudofunctor :=
      schMap iU ≫ qM
    have hqU_flatLfp : IsRepresentableWith
        (HoldsViaSome (fun {V₁ V₂ : Scheme.{u}} (f : V₁ ⟶ V₂) =>
          Flat f ∧ LocallyOfFinitePresentation f)) qU := by
      rcases hqU_open_rep with ⟨h1, h2, h3⟩
      refine ⟨h1, h2, fun T t => ?_⟩
      obtain ⟨RW, W₀, eW, hfT_open⟩ := h3 T t
      have : IsOpenImmersion (yoneda.preimage (eW.inv ≫ RW.toBase)) := hfT_open
      refine ⟨RW, ⟨⟨W₀, eW.inv, EtaleAtlas.of_isIso _⟩, ?_⟩⟩
      exact ⟨inferInstance, inferInstance⟩
    let _ : TopologicalSpace (dmFiniteTypeProperStacks.points MW.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology MW.W.toStack
    have hqU_open : IsOpenMap (StackPoints.ofScheme qU) :=
      etaleAtlas_isOpenMap qU hqU_flatLfp
    let f_denseM :=
      Classical.choose (points_map_continuous (Y := MW.W.toStack) νM.birationalOpenMap.left)
    obtain ⟨u₀⟩ := hUne
    obtain ⟨_, ⟨u, -, huEq⟩, ⟨v, hvEq⟩⟩ :=
      νM.birationalDense.inter_open_nonempty _ (hqU_open Set.univ isOpen_univ)
        ⟨StackPoints.ofScheme qU u₀, u₀, trivial, rfl⟩
    have hqU_pt : StackPoints.ofScheme qU u = StackPoints.ofScheme qM (iU u) := by
      apply Quot.sound
      refine ⟨Spec (U.residueField u), ⟨U.residueField u, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        𝟙 _, Spec.map (iU.residueFieldMap u), ⟨?_⟩⟩
      let G := MW.W.toStack.toSchPseudofunctor
      have hSpecComm : iU.op.toLoc ≫ (U.fromSpecResidueField u).op.toLoc =
          (S.fromSpecResidueField (iU u)).op.toLoc ≫ (Spec.map (iU.residueFieldMap u)).op.toLoc := by
        change Quiver.Hom.toLoc (U.fromSpecResidueField u ≫ iU).op =
          Quiver.Hom.toLoc (Spec.map (iU.residueFieldMap u) ≫ S.fromSpecResidueField (iU u)).op
        rw [Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
      have hqNat : (qM.app ⟨op U⟩).toFunctor.obj ⟨⟨iU⟩⟩ ≅
          (G.map iU.op.toLoc).toFunctor.obj ((qM.app ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩) :=
        (qM.app ⟨op U⟩).toFunctor.mapIso
          (eqToIso (congrArg (fun r => (⟨⟨r⟩⟩ : ULift.{u + 1} (Discrete (U ⟶ S))))
            (Category.comp_id iU).symm)) ≪≫
          (Cat.Hom.toNatIso (qM.naturality iU.op.toLoc)).app ⟨⟨𝟙 S⟩⟩
      exact (Cat.Hom.toNatIso (G.mapId _)).app _ ≪≫
        (G.map (U.fromSpecResidueField u).op.toLoc).toFunctor.mapIso hqNat ≪≫
        ((Cat.Hom.toNatIso (G.mapComp iU.op.toLoc (U.fromSpecResidueField u).op.toLoc)).app _).symm ≪≫
        eqToIso (congrArg (fun m => (G.map m).toFunctor.obj
          ((qM.app ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩)) hSpecComm) ≪≫
        (Cat.Hom.toNatIso (G.mapComp (S.fromSpecResidueField (iU u)).op.toLoc
          (Spec.map (iU.residueFieldMap u)).op.toLoc)).app _
    have hiU_mem_OM : iU u ∈ OM := by
      change iU u ∈ Set.range ιM
      rw [← hkeyM]
      exact ⟨v, hvEq.trans (huEq.symm.trans hqU_pt)⟩
    exact ⟨iU u, hiU_mem_OM, u, rfl⟩
  exact hOM_inter_ne

/-- Step B lift helper: construct the opaque lift `(p₀Left, hp₀_nu, hp₀_nM, hp₀_toBase)` from the
global section `σ : S ⟶ PM`. -/
private lemma normalization_lift_stepB_lift {K : Type u} [Field K]
    (S : Scheme.{u}) [S.Over (Spec (.of K))]
    (M : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (MW : IntegralClosedSubstack (StackOver.ofAlgSpace M))
    (νM : normalizationDatum (StackOver.ofAlgSpace M) MW)
    (hStack : StackOver.Hom
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K)))))
      (StackOver.ofAlgSpace M))
    (qM : (schemeStack S).toSchPseudofunctor ⟶ MW.W.toStack.toSchPseudofunctor)
    (hqM_inc : qM.vcomp (MW.W.inclusionOver (StackOver.ofAlgSpace M)).left = hStack.left)
    (RM : SpaceRep νM.nu.left qM)
    (PM : Scheme.{u}) (ePM : yoneda.obj PM ≅ RM.space)
    (σ : S ⟶ PM) (hσ : σ ≫ yoneda.preimage (ePM.hom ≫ RM.toBase) = 𝟙 S)
    (nM : νM.source.toOver ⟶ (StackOver.ofAlgSpace M).toOver)
    (hnM_def : nM = νM.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M) MW.W) :
    ∃ (p₀Left : (schemeStack S).toSchPseudofunctor ⟶ νM.source.X.toSchPseudofunctor)
      (_ : p₀Left ≫ νM.nu.left ≅ qM)
      (_ : p₀Left ≫ nM.left ≅ hStack.left),
      p₀Left ≫ νM.source.toBase =
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))))).toBase := by
  classical
  subst hnM_def
  let XS : StackOver (Spec (.of K)) :=
    StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))))
  let nM : νM.source.toOver ⟶ (StackOver.ofAlgSpace M).toOver :=
    νM.nu ≫ ClosedSubstack.inclusionOver _ MW.W
  let πM : PM ⟶ S := yoneda.preimage (ePM.hom ≫ RM.toBase)
  let qPM : (schemeStack PM).toSchPseudofunctor ⟶ νM.source.X.toSchPseudofunctor :=
    HodgeAtoms.Stack.ofPresheafHom ePM.hom ≫ RM.bicategoricalEquivalence.hom ≫
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} νM.nu.left qM
  let p₀Left : (schemeStack S).toSchPseudofunctor ⟶ νM.source.X.toSchPseudofunctor :=
    schMap σ ≫ qPM
  let commM := spaceRep_commIso νM.nu.left qM RM ePM
  let hp₀_nu : p₀Left ≫ νM.nu.left ≅ qM :=
    (α_ (schMap σ) qPM νM.nu.left) ≪≫
      Bicategory.whiskerLeftIso (schMap σ) commM ≪≫
      (α_ (schMap σ) (schMap πM) qM).symm ≪≫
      Bicategory.whiskerRightIso
        (Pseudofunctor.StrongTrans.isoMk
          (fun ⟨b⟩ => Cat.Hom.isoMk (NatIso.ofComponents
            (fun x => eqToIso (congrArg (fun z => (⟨⟨z⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ S))))
              (by change (x.down.as ≫ σ) ≫ πM = x.down.as; rw [Category.assoc, hσ, Category.comp_id])))
            (fun _ => subDisc _ _)))
          (fun _ => by apply Cat.Hom₂.ext; apply NatTrans.ext; funext _; exact subDisc _ _)) qM ≪≫
      (λ_ qM)
  let hp₀_nM : p₀Left ≫ nM.left ≅ hStack.left :=
    (α_ p₀Left νM.nu.left (MW.W.inclusionOver (StackOver.ofAlgSpace M)).left).symm ≪≫
      Bicategory.whiskerRightIso hp₀_nu (MW.W.inclusionOver (StackOver.ofAlgSpace M)).left ≪≫
      eqToIso hqM_inc
  have hp₀_toBase : p₀Left ≫ νM.source.toBase = XS.toBase := by
    apply strongTrans_eq_of_pt; intro B x
    have h1 := ((strongTrans_isoApp hp₀_nM ⟨op B⟩).app x).hom
    have h2 := ((StackOver.ofAlgSpace M).toBase.app ⟨op B⟩).toFunctor.map h1
    have hL : (νM.source.toBase.app ⟨op B⟩).toFunctor.obj ((p₀Left.app ⟨op B⟩).toFunctor.obj x) =
        ((StackOver.ofAlgSpace M).toBase.app ⟨op B⟩).toFunctor.obj
          ((nM.left.app ⟨op B⟩).toFunctor.obj ((p₀Left.app ⟨op B⟩).toFunctor.obj x)) := by
      have hnM_base : (nM.left : νM.source.X.toSchPseudofunctor ⟶
          (StackOver.ofAlgSpace M).X.toSchPseudofunctor) ≫
          (StackOver.ofAlgSpace M).toBase = νM.source.toBase := Over.w nM
      rw [← hnM_base]; rfl
    have hR : ((StackOver.ofAlgSpace M).toBase.app ⟨op B⟩).toFunctor.obj
          ((hStack.left.app ⟨op B⟩).toFunctor.obj x) = (XS.toBase.app ⟨op B⟩).toFunctor.obj x := by
      have hh_base : (hStack.left : XS.X.toSchPseudofunctor ⟶
          (StackOver.ofAlgSpace M).X.toSchPseudofunctor) ≫
          (StackOver.ofAlgSpace M).toBase = XS.toBase := Over.w hStack
      rw [← hh_base]; rfl
    exact hom_eq (yoneda.obj (Spec (.of K))) (eqToHom hL ≫ h2 ≫ eqToHom hR)
  exact ⟨p₀Left, hp₀_nu, hp₀_nM, hp₀_toBase⟩

private lemma goal2_iso {F G H K : SchPseudofunctor.{u}}
    (f : F ⟶ G) (g : G ⟶ H) (k : H ⟶ K) (h : G ⟶ K) (e : g ≫ k ≅ h) :
    Nonempty ((f ≫ h) ≅ ((f ≫ g) ≫ k)) :=
  ⟨(Bicategory.whiskerLeftIso f e.symm) ≪≫ (α_ f g k).symm⟩

private lemma isRepresentableWith_comp_of_isEquivalence
    {F G H : SchPseudofunctor.{u}} (e : F ⟶ G)
    (he : ∀ b : Scheme.{u}ᵒᵖ, (e.app ⟨b⟩).toFunctor.IsEquivalence)
    {f : G ⟶ H} {P : BaseHomProperty.{u}} (hf : IsRepresentableWith P f) :
    IsRepresentableWith P (e ≫ f) := by
  have : ∀ b : LocallyDiscrete Scheme.{u}ᵒᵖ, (e.app b).toFunctor.IsEquivalence := fun ⟨b⟩ => he b
  let ee : Bicategory.Equivalence F G := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence e
  exact IsRepresentableWith.comp_equivalence ee hf

/-- Lift a proper birational map from a normal scheme to the supplied normalizations. -/
@[blueprint "birational_alg_space.normalization_lift"]
theorem birational_algSpace_normalization_lift {K : Type u} [Field K]
    (S : Scheme.{u}) [S.Over (Spec (.of K))]
    [IsIntegral S] [IsNormalScheme S]
    [IsSeparated (S ↘ Spec (.of K))]
    [LocallyOfFiniteType (S ↘ Spec (.of K))]
    [QuasiCompact (S ↘ Spec (.of K))]
    (M : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (hS : IsDeligneMumford
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))))).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))))) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))))))
    (hM : IsDeligneMumford (StackOver.ofAlgSpace M).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M))
    (SW : IntegralClosedSubstack
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))))))
    (hSW_top : SW.W.objects.prop = ⊤)
    (νS : normalizationDatum
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))))) SW)
    (MW : IntegralClosedSubstack (StackOver.ofAlgSpace M))
    (hMW_top : MW.W.objects.prop = ⊤)
    (νM : normalizationDatum (StackOver.ofAlgSpace M) MW)
    (h : Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))) ⟶ M)
    (hStack : StackOver.Hom
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K)))))
      (StackOver.ofAlgSpace M))
    (hh_eq : hStack.left = HodgeAtoms.Stack.ofPresheafHom h.left.hom)
    (hh_proper : IsProperMorphismDMStacks hS hM hStack)
    (hh_birat : ∃ (U : Scheme.{u}) (i : U ⟶ S) (j : yoneda.obj U ⟶ M.left.obj),
      Nonempty U ∧ IsOpenImmersion i ∧ DenseRange i ∧
      (@IsOpenImmersion).presheaf j ∧ DenseRange (Points.map j) ∧
      yoneda.map i ≫ h.left.hom = j) :
    let hNS : IsDeligneMumford νS.source.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack νS.source ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack νS.source := ⟨νS.sourceWhole.isDeligneMumford, νS.sourceWhole.isSeparated,
      νS.sourceWhole.isFiniteType⟩
    let hNM : IsDeligneMumford νM.source.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack νM.source ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack νM.source := ⟨νM.sourceWhole.isDeligneMumford, νM.sourceWhole.isSeparated,
      νM.sourceWhole.isFiniteType⟩
    let nS : νS.source.toOver ⟶
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))))).toOver :=
      νS.nu ≫ ClosedSubstack.inclusionOver _ SW.W
    let nM : νM.source.toOver ⟶ (StackOver.ofAlgSpace M).toOver :=
      νM.nu ≫ ClosedSubstack.inclusionOver _ MW.W
    ∃ (p : StackOver.Hom νS.source νM.source),
      IsProperMorphismDMStacks hNS hNM p ∧
      Nonempty
        (((show νS.source.X.toSchPseudofunctor ⟶ _ from nS.left) ≫
            (show _ ⟶ (StackOver.ofAlgSpace M).X.toSchPseudofunctor from hStack.left)) ≅
          ((show νS.source.X.toSchPseudofunctor ⟶ _ from p.left) ≫
            (show _ ⟶ (StackOver.ofAlgSpace M).X.toSchPseudofunctor from nM.left))) ∧
      (∃ e : StackInGroupoids.Hom (schemeStack S) νS.source.X,
        ∀ b : Scheme.{u}ᵒᵖ, (e.app ⟨b⟩).toFunctor.IsEquivalence) ∧
      IsRepresentableWith
        (fun Z _ _ => ∃ V : Scheme.{u}, Nonempty (yoneda.obj V ≅ Z)) p.left ∧
      νM.sourceWhole.dimension = MW.dimension ∧
      ∃ (V : Scheme.{u}) (_ : Nonempty V)
        (j : StackInGroupoids.Hom (schemeStack V) νM.source.X),
        representableOpenImmersion _ _ j ∧ DenseRange (StackPoints.ofScheme j) ∧
        ∀ b : Scheme.{u}ᵒᵖ,
          ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left j).app ⟨b⟩).toFunctor.IsEquivalence := by
  classical
  intro hNS hNM nS nM
  let XS : StackOver (Spec (.of K)) :=
    StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))))
  have : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian (S ↘ Spec (.of K))
  -- =========================================================================
  -- Step A: `νS.source ≃ schemeStack S` (Goal 3) and `nS.left` is fiberwise equiv.
  -- =========================================================================
  obtain ⟨⟨eS, heS_eqv⟩, hnS_eqv⟩ := normalization_lift_stepA S SW hSW_top νS
  -- =========================================================================
  -- Step B: Lift `hStack` along `νM` to `p₀ : XS ⟶ νM.source` and set `p := nS ≫ p₀`.
  -- =========================================================================
  let qM : (schemeStack S).toSchPseudofunctor ⟶ MW.W.toStack.toSchPseudofunctor :=
    MW.W.lift hStack.left (fun _ _ => by rw [hMW_top]; trivial)
  have hqM_inc : qM.vcomp (MW.W.inclusionOver (StackOver.ofAlgSpace M)).left = hStack.left :=
    MW.W.lift_comp_inclusion hStack.left (fun _ _ => by rw [hMW_top]; trivial)
  obtain ⟨RM, hRM_fin⟩ := νM.finite.2.2 S qM
  obtain ⟨PM, ePM, hπM_fin⟩ := (finite_presheaf_iff RM.toBase).mp hRM_fin
  let πM : PM ⟶ S := yoneda.preimage (ePM.hom ≫ RM.toBase)
  have : IsFinite πM := hπM_fin
  obtain ⟨VM₀, ιM, hιM_open, hkeyM, hIsoOM⟩ :=
    normalization_base_change_birational_open νM qM RM ePM πM (yoneda.map_preimage _)
  have : IsOpenImmersion ιM := hιM_open
  let OM : S.Opens := ιM.opensRange
  have : IsIso (πM ∣_ OM) := hIsoOM
  -- Show `OM ⊓ i.opensRange` is nonempty using `hh_birat` + `νM.birationalDense`!
  obtain ⟨U, iU, jU, hUne, hiU_open, hiU_dense, hjU_open, hjU_dense, hijU⟩ := hh_birat
  have : IsOpenImmersion iU := hiU_open
  have hOM_inter_ne : ((OM ⊓ iU.opensRange : S.Opens) : Set S).Nonempty :=
    normalization_lift_stepB_nonempty S M MW νM h hStack hh_eq qM hqM_inc VM₀ ιM hkeyM
      U iU jU hUne hjU_open hijU
  have hOM_ne : (OM : Set S).Nonempty :=
    let ⟨s, hs, _⟩ := hOM_inter_ne; ⟨s, hs⟩
  -- Global section `σ : S ⟶ PM` (`σ ≫ πM = 𝟙 S`) via TauCeti relative normalization!
  obtain ⟨σ, hσ⟩ := exists_section_of_normal_finite_birational πM OM hOM_ne
  obtain ⟨p₀Left, hp₀_nu, hp₀_nM, hp₀_toBase⟩ :=
    normalization_lift_stepB_lift S M MW νM hStack qM hqM_inc RM PM ePM σ hσ nM rfl
  let p₀ : StackOver.Hom XS νM.source := Over.homMk p₀Left hp₀_toBase
  let p : StackOver.Hom νS.source νM.source := nS ≫ p₀
  -- =========================================================================
  -- Step C: Goal 2 (`nS ≫ hStack ≅ p ≫ nM`) and Goal 5 (`dimension`)
  -- =========================================================================
  have hGoal2 : Nonempty
      (((show νS.source.X.toSchPseudofunctor ⟶ _ from nS.left) ≫
          (show _ ⟶ (StackOver.ofAlgSpace M).X.toSchPseudofunctor from hStack.left)) ≅
        ((show νS.source.X.toSchPseudofunctor ⟶ _ from p.left) ≫
          (show _ ⟶ (StackOver.ofAlgSpace M).X.toSchPseudofunctor from nM.left))) :=
    goal2_iso
      (show νS.source.X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor from nS.left)
      p₀Left
      (show νM.source.X.toSchPseudofunctor ⟶ (StackOver.ofAlgSpace M).X.toSchPseudofunctor from nM.left)
      (show (schemeStack S).toSchPseudofunctor ⟶ (StackOver.ofAlgSpace M).X.toSchPseudofunctor from hStack.left)
      hp₀_nM
  have hGoal5 : νM.sourceWhole.dimension = MW.dimension :=
    source_dimension_eq (StackOver.ofAlgSpace M) MW νM
  -- =========================================================================
  -- Step D: Representability by schemes (Goal 4) and Properness (Goal 1)
  -- =========================================================================
  have hp₀_scheme_proper : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) νM.source.X),
      ∃ (R : SpaceRep p₀Left t) (ZT : Scheme.{u}) (eZ : yoneda.obj ZT ≅ R.space),
        IsProper (yoneda.preimage (eZ.hom ≫ R.toBase)) :=
    normalization_lift_stepD S M hS hM MW νM h hStack hh_eq hh_proper p₀Left nM rfl hp₀_nM
  -- Transport `hp₀_scheme_proper` along the fiberwise equivalence `nS.left`!
  have hp₀_repScheme : IsRepresentableWith
      (fun Z _ _ => ∃ V : Scheme.{u}, Nonempty (yoneda.obj V ≅ Z)) p₀Left := by
    refine ⟨(schemeStack S).isGroupoid, νM.source.X.isGroupoid, fun T t => ?_⟩
    obtain ⟨R, ZT, eZ, _⟩ := hp₀_scheme_proper T t
    exact ⟨R, ZT, ⟨eZ⟩⟩
  have hGoal4 : IsRepresentableWith
      (fun Z _ _ => ∃ V : Scheme.{u}, Nonempty (yoneda.obj V ≅ Z)) p.left :=
    isRepresentableWith_comp_of_isEquivalence nS.left hnS_eqv hp₀_repScheme
  have hp₀_properStack : IsProperStack p₀Left := by
    rw [IsProperStack.iff_representable]
    refine ⟨(schemeStack S).isGroupoid, νM.source.X.isGroupoid, fun T t => ?_⟩
    obtain ⟨R, ZT, eZ, hProp⟩ := hp₀_scheme_proper T t
    let fZ : ZT ⟶ T := yoneda.preimage (eZ.hom ≫ R.toBase)
    have hfZ : IsProperHom (yoneda.map fZ) := (scheme_agreement fZ).2.2.2.2.2.2.2.2.mpr hProp
    have hR_prop : IsProperHom R.toBase :=
      (isProperHom_iff_of_iso eZ (yoneda.map_preimage (eZ.hom ≫ R.toBase)).symm).1 hfZ
    exact ⟨R, hR_prop⟩
  have hp_properStack : IsProperStack p.left := by
    rw [IsProperStack.iff_representable]
    exact isRepresentableWith_comp_of_isEquivalence nS.left hnS_eqv
      ((IsProperStack.iff_representable p₀Left).mp hp₀_properStack)
  have hGoal1 : IsProperMorphismDMStacks hNS hNM p :=
    representableProperDM_morphism hNS hNM p hp_properStack
  -- =========================================================================
  -- Step E: Goal 6 (Dense scheme open `V ↪ νM.source.X` where `p` is fiberwise equiv)
  -- =========================================================================
  obtain ⟨V, hVne, jV, hjV_open, hjV_dense, hSnd_eqv⟩ :=
    normalization_lift_stepE S M SW νS MW νM h hStack hh_eq qM hqM_inc RM PM ePM πM rfl OM
      U iU jU hUne hjU_open hijU hOM_inter_ne p₀Left hp₀_scheme_proper hp₀_nu nM rfl hp₀_nM hp₀_toBase nS hnS_eqv
  exact ⟨p, hGoal1, hGoal2, ⟨eS, heS_eqv⟩, hGoal4, hGoal5, V, hVne, jV, hjV_open, hjV_dense, hSnd_eqv⟩

end HodgeAtoms.Stack
