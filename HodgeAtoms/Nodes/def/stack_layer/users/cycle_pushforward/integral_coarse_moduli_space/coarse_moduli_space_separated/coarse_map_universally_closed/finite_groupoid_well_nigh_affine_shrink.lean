module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.stabilizer_preserving
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.OpenImmersion
import HodgeAtoms.Nodes.«def».stack_layer.stabilizer_preserving.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_groupoid_atlas_finite
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_groupoid_scheme_data
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_groupoid_point_lift
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces_local_factorization.invariant_affine_open_scheme
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces_local_factorization.invariant_affine_open_substack
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.represented_mono_fibrewise_fully_faithful
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_map_of_scheme_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_of_scheme_eq_of_modification
import StacksFrontier.AlgebraicGeometry.Quot.NumericalSubstackLocus

/-!
# Shrinking a finite groupoid presentation to a well-nigh affine stack

Stacks Project, Lemma 106.13.8 (Tag 0DUE), proof, middle part: given a groupoid presentation
`R0 ⇒ U0` of an algebraic stack `W0` with atlas `a0` flat and locally of finite presentation,
`U0` an open subscheme of an affine scheme, and the projections `s, t : R0 ⟶ U0` of the
representing algebraic space finite, flat, and locally of finite presentation, the fibre
`t(s⁻¹({u'}))` over a point `u'` above the given point is finite, so by Properties,
Lemma 28.30.5 (Tag 01ZY) and Groupoids, Lemma 39.24.1 (Tag 03JE) there is an invariant affine
open `U'' ⊆ U0` containing `u'`; the restricted quotient stack `[U''/R'']` is well-nigh affine
and its map to `X` remains representable by algebraic spaces, etale, and stabilizer-preserving.
-/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

universe u

/-- Given an algebraic stack `W0` presented by a finite groupoid `R0 ⇒ U0` whose atlas
`a0 : h_U0 ⟶ W0` is representable by algebraic spaces that are flat and locally of finite
presentation on some etale presentation and surjective on points, with `U0` an open subscheme
of an affine scheme and the source and target projections `s, t : R0 ⟶ U0` of the representing
algebraic space finite, flat, and locally of finite presentation, and a representable, etale,
stabilizer-preserving morphism `f0 : W0 ⟶ X` and a point `x` of `X` in the range of the points
map of `f0`, there is a well-nigh affine algebraic stack `W` (via an affine scheme `V`) with a
representable, etale, stabilizer-preserving morphism `f : W ⟶ X` still hitting `x`
(Stacks Project, Tag 0DUE, middle part of the proof). -/
@[blueprint "finite_groupoid_well_nigh_affine_shrink"]
theorem wellNighAffineShrink_of_finiteGroupoid (X W0 : StackInGroupoids.{u})
    (hX : IsAlgebraicStack X) (hW0 : IsAlgebraicStack W0)
    (U0 : Scheme.{u})
    (hU0open : ∃ (A : Scheme.{u}) (i : U0 ⟶ A), IsAffine A ∧ IsOpenImmersion i)
    (a0 : StackInGroupoids.Hom (schemeStack U0) W0)
    (ha0flat : IsRepresentableWith
      (HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation)) a0)
    (R0rep : SpaceRep a0 a0) (R0 : Scheme.{u})
    (ε : yoneda.obj R0 ≅ R0rep.space) (s t : R0 ⟶ U0)
    (hs : ε.hom ≫ R0rep.toSource = yoneda.map s)
    (ht : ε.hom ≫ R0rep.toBase = yoneda.map t)
    (hsfin : IsFinite s) (htfin : IsFinite t)
    (hsflat : Flat s) (htflat : Flat t)
    (hslfp : LocallyOfFinitePresentation s) (htlfp : LocallyOfFinitePresentation t)
    (f0 : StackInGroupoids.Hom W0 X)
    (hf0et : IsRepresentableWith (HoldsViaSome @Etale) f0)
    (hf0stab : IsStabilizerPreserving f0)
    (ha0surj : ∀ y : dmFiniteTypeProperStacks.points W0,
      y ∈ Set.range (Classical.choose (stackPoints_map_continuous a0)))
    (x : dmFiniteTypeProperStacks.points X)
    (hx : x ∈ Set.range (Classical.choose (stackPoints_map_continuous f0))) :
    ∃ (W : StackInGroupoids.{u}) (V : Scheme.{u})
      (v : StackInGroupoids.Hom (schemeStack V) W)
      (f : StackInGroupoids.Hom W X),
      IsAlgebraicStack W ∧
      IsAffine V ∧
      IsRepresentableWith
        (fun _ _ q => MorphismProperty.map
          (@IsFinite ⊓ @Flat ⊓ @LocallyOfFinitePresentation ⊓ @Surjective) yoneda q) v ∧
      IsRepresentableWith (HoldsViaSome @Etale) f ∧
      IsStabilizerPreserving f ∧
      x ∈ Set.range (Classical.choose (stackPoints_map_continuous f)) := by
  obtain ⟨A, i, hA, hi⟩ := hU0open
  have hpW' := finiteGroupoid_atlas_finite W0 hW0 U0 a0 ha0flat R0rep R0 ε s t hs ht
    hsfin htfin hsflat htflat hslfp htlfp ha0surj
  obtain ⟨S, G, eU, eR, hfinS, hfinT, hscomp, htcomp, hrep⟩ :=
    finiteGroupoid_scheme_data W0 U0 a0 R0rep R0 ε s t hs ht
      hsfin htfin hsflat htflat hslfp htlfp
  obtain ⟨κ, hκ, z, yκ, hxeq⟩ := finiteGroupoid_point_lift X W0 U0 a0 f0 ha0surj x hx
  haveI := hfinS
  haveI := hfinT
  haveI : IsAffine A := hA
  haveI : IsOpenImmersion i := hi
  haveI : IsSeparated (eU.hom ≫ i) := inferInstance
  haveI : LocallyQuasiFinite (eU.hom ≫ i) := inferInstance
  haveI : LocallyOfFiniteType (eU.hom ≫ i) := inferInstance
  obtain ⟨Wopen, hWaff, hzW, hinv⟩ :=
    wellNighAffine_coarse_among_spaces_factorization_atPoint_pullback_invariantAffine_openScheme
      G (eU.hom ≫ i) hκ (z ≫ eU.inv)
  obtain ⟨z0, hz0⟩ :=
    (Stacks.AlgebraicGeometry.Scheme.Opens.exists_comp_ι_eq_iff_range_subset Wopen (z ≫ eU.inv)).mpr
      (fun x hx => by obtain ⟨θ, hθ⟩ := hx; rw [← hθ]; exact hzW θ)
  have ho : AlgebraicGeometry.IsOpenImmersion (Wopen.ι ≫ eU.hom) := inferInstance
  have hsat : ∀ (T : Scheme.{u}) (u₁ u₂ : T ⟶ U0),
      Nonempty
        ((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map u₁)).vcomp a0).app
            ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T))) ≅
          (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map u₂)).vcomp a0).app
            ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))) →
      ((∃ w : T ⟶ Wopen.toScheme, w ≫ (Wopen.ι ≫ eU.hom) = u₁) ↔
        ∃ w : T ⟶ Wopen.toScheme, w ≫ (Wopen.ι ≫ eU.hom) = u₂) := by
    intro T u₁ u₂ hiso
    have key : ∀ u : T ⟶ U0,
        (∃ w : T ⟶ Wopen.toScheme, w ≫ (Wopen.ι ≫ eU.hom) = u) ↔
          Set.range ⇑(u ≫ eU.inv) ⊆ ↑Wopen := by
      intro u
      rw [← Stacks.AlgebraicGeometry.Scheme.Opens.exists_comp_ι_eq_iff_range_subset Wopen
        (u ≫ eU.inv)]
      constructor
      · rintro ⟨w, hw⟩
        exact ⟨w, by rw [← hw]; simp [Category.assoc]⟩
      · rintro ⟨l, hl⟩
        exact ⟨l, by rw [← Category.assoc, hl]; simp [Category.assoc]⟩
    rw [key u₁, key u₂]
    obtain ⟨wR, hw1, hw2⟩ := hrep T u₁ u₂ hiso
    have hinvsrc : eR.inv ≫ G.source.left = s ≫ eU.inv := by
      apply (CategoryTheory.cancel_mono eU.hom).mp
      calc (eR.inv ≫ G.source.left) ≫ eU.hom
          = eR.inv ≫ (G.source.left ≫ eU.hom) := Category.assoc _ _ _
        _ = eR.inv ≫ (eR.hom ≫ s) := by rw [hscomp]
        _ = s := by simp [Category.assoc]
        _ = (s ≫ eU.inv) ≫ eU.hom := by simp [Category.assoc]
    have hinvtgt : eR.inv ≫ G.target.left = t ≫ eU.inv := by
      apply (CategoryTheory.cancel_mono eU.hom).mp
      calc (eR.inv ≫ G.target.left) ≫ eU.hom
          = eR.inv ≫ (G.target.left ≫ eU.hom) := Category.assoc _ _ _
        _ = eR.inv ≫ (eR.hom ≫ t) := by rw [htcomp]
        _ = t := by simp [Category.assoc]
        _ = (t ≫ eU.inv) ≫ eU.hom := by simp [Category.assoc]
    have hsrc : (wR ≫ eR.inv) ≫ G.source.left = u₁ ≫ eU.inv := by
      rw [Category.assoc, hinvsrc, ← Category.assoc, hw1]
    have htgt : (wR ≫ eR.inv) ≫ G.target.left = u₂ ≫ eU.inv := by
      rw [Category.assoc, hinvtgt, ← Category.assoc, hw2]
    have e1 : ∀ θ : T, (u₁ ≫ eU.inv).base θ = G.source.left.base ((wR ≫ eR.inv).base θ) := by
      intro θ
      rw [← hsrc]
      rfl
    have e2 : ∀ θ : T, (u₂ ≫ eU.inv).base θ = G.target.left.base ((wR ≫ eR.inv).base θ) := by
      intro θ
      rw [← htgt]
      rfl
    constructor
    · intro hsub x hx
      obtain ⟨θ, hθ⟩ := hx
      rw [← hθ, e2 θ]
      exact (hinv ((wR ≫ eR.inv).base θ)).mp (hsub ⟨θ, by rw [e1 θ]⟩)
    · intro hsub x hx
      obtain ⟨θ, hθ⟩ := hx
      rw [← hθ, e1 θ]
      exact (hinv ((wR ≫ eR.inv).base θ)).mpr (hsub ⟨θ, by rw [e2 θ]⟩)
  obtain ⟨W, ι, π0, hcart, hWalg, hιopen, hπ0fin⟩ :=
    wellNighAffine_coarse_among_spaces_factorization_atPoint_pullback_invariantAffine_openSubstack
      W0 hW0 U0 a0 hpW' Wopen.toScheme (Wopen.ι ≫ eU.hom) ho hWaff hsat
  have hιet : IsRepresentableWith (HoldsViaSome @Etale) ι := by
    refine ⟨hιopen.1, hιopen.2.1, fun T t => ?_⟩
    obtain ⟨R, Z, eZ, p, hpe, hpOpen⟩ := hιopen.2.2 T t
    haveI : AlgebraicGeometry.IsOpenImmersion p := hpOpen
    refine ⟨R, ⟨Z, eZ.hom, TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas.of_isIso eZ.hom⟩, ?_⟩
    have hpre : yoneda.preimage (eZ.hom ≫ R.toBase) = p :=
      yoneda.map_injective (by rw [yoneda.map_preimage, hpe])
    show Etale (yoneda.preimage (eZ.hom ≫ R.toBase))
    rw [hpre]
    infer_instance
  have hιstab : IsStabilizerPreserving ι := by
    rw [isStabilizerPreserving_iff]
    intro T x
    have hmono : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) W0),
        ∃ R : SpaceRep ι t, Mono R.toBase := by
      intro T t
      obtain ⟨R, Z, e, p, he, hp⟩ := hιopen.2.2 T t
      refine ⟨R, ?_⟩
      have hbase : R.toBase = e.inv ≫ yoneda.map p := by
        rw [← he, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
      rw [hbase]
      haveI : Mono p := by
        haveI := hp
        infer_instance
      infer_instance
    obtain ⟨hfaith, hfull⟩ := representedMono_fibrewise_fullyFaithful ι hmono T
    haveI := hfaith
    haveI := hfull
    constructor
    · intro α α' h
      exact CategoryTheory.Functor.Faithful.map_injective h
    · intro β
      exact CategoryTheory.Functor.Full.map_surjective β
  have hfstb : IsStabilizerPreserving (ι.vcomp f0) := by
    rw [isStabilizerPreserving_iff]
    intro T x
    exact ((isStabilizerPreserving_iff f0).mp hf0stab T _).comp
      ((isStabilizerPreserving_iff ι).mp hιstab T x)
  have hchoose : ∀ {Y Z : StackInGroupoids.{u}} (φ : StackInGroupoids.Hom Y Z),
      Classical.choose (stackPoints_map_continuous φ) = stackPointsMap φ := by
    intro Y Z φ
    funext q
    induction q using Quot.ind with
    | mk a =>
      obtain ⟨S, hS, x⟩ := a
      rw [stackPointsMap_mk]
      exact (Classical.choose_spec (stackPoints_map_continuous φ)).2 ⟨S, hS, x⟩
  have hofcomp : ∀ {S' T' : Scheme.{u}} {Z : StackInGroupoids.{u}}
      (g : S' ⟶ T') (tch : StackInGroupoids.Hom (schemeStack T') Z) (sv : S'),
      StackPoints.ofScheme ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map g)).vcomp tch) sv =
        StackPoints.ofScheme tch (g.base sv) := by
    intro S' T' Z g tch sv
    let Ks : Scheme.{u} := Spec (S'.residueField sv)
    let cs : Ks ⟶ S' := S'.fromSpecResidueField sv
    let r : Ks ⟶ Spec (T'.residueField (g.base sv)) := Spec.map (g.residueFieldMap sv)
    have hr : r ≫ T'.fromSpecResidueField (g.base sv) = cs ≫ g :=
      g.SpecMap_residueFieldMap_fromSpecResidueField sv
    refine Quot.sound ⟨Ks, ⟨S'.residueField sv, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 Ks, r, ⟨?_⟩⟩
    let ZF := Z.toSchPseudofunctor
    have i1 : (ZF.map (𝟙 Ks).op.toLoc).toFunctor.obj
          ((ZF.map cs.op.toLoc).toFunctor.obj
            ((tch.app ⟨op S'⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 S' ≫ g))))) ≅
        (ZF.map cs.op.toLoc).toFunctor.obj
          ((tch.app ⟨op S'⟩).toFunctor.obj (ULift.up (Discrete.mk g))) :=
      (Cat.Hom.toNatIso (ZF.mapId (.mk (op Ks)))).app _ ≪≫
        (ZF.map cs.op.toLoc).toFunctor.mapIso
          (eqToIso (congrArg (tch.app ⟨op S'⟩).toFunctor.obj
            (congrArg (fun m => ULift.up (Discrete.mk m)) (Category.id_comp g))))
    have htNat : (tch.app ⟨op S'⟩).toFunctor.obj (ULift.up (Discrete.mk g)) ≅
        (ZF.map g.op.toLoc).toFunctor.obj
          ((tch.app ⟨op T'⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T')))) := by
      have hcid : ((schemeStack T').toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
          (ULift.up (Discrete.mk (𝟙 T'))) = ULift.up (Discrete.mk g) := by
        change ULift.up (Discrete.mk (g ≫ 𝟙 T')) = ULift.up (Discrete.mk g)
        rw [Category.comp_id]
      exact eqToIso (congrArg (tch.app ⟨op S'⟩).toFunctor.obj hcid.symm) ≪≫
        (Cat.Hom.toNatIso (tch.naturality g.op.toLoc)).app _
    have i2 : (ZF.map cs.op.toLoc).toFunctor.obj
          ((tch.app ⟨op S'⟩).toFunctor.obj (ULift.up (Discrete.mk g))) ≅
        (ZF.map (cs ≫ g).op.toLoc).toFunctor.obj
          ((tch.app ⟨op T'⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T')))) :=
      (ZF.map cs.op.toLoc).toFunctor.mapIso htNat ≪≫
        ((Cat.Hom.toNatIso (ZF.mapComp g.op.toLoc cs.op.toLoc)).app _).symm
    have i3 : (ZF.map (cs ≫ g).op.toLoc).toFunctor.obj
          ((tch.app ⟨op T'⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T')))) ≅
        (ZF.map r.op.toLoc).toFunctor.obj
          ((ZF.map (T'.fromSpecResidueField (g.base sv)).op.toLoc).toFunctor.obj
            ((tch.app ⟨op T'⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T'))))) :=
      eqToIso (congrArg (fun m : Ks ⟶ T' =>
        (ZF.map m.op.toLoc).toFunctor.obj
          ((tch.app ⟨op T'⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T'))))) hr.symm) ≪≫
        (Cat.Hom.toNatIso (ZF.mapComp (T'.fromSpecResidueField (g.base sv)).op.toLoc r.op.toLoc)).app _
    exact i1 ≪≫ i2 ≪≫ i3
  obtain ⟨cell⟩ := hcart.twoCell
  have hz0' : z0 ≫ Wopen.ι ≫ eU.hom = z := by
    rw [← Category.assoc, hz0, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  refine ⟨W, Wopen.toScheme, π0, ι.vcomp f0, hWalg, hWaff, ?_, ?_, hfstb, ?_⟩
  · refine ⟨hπ0fin.1, hπ0fin.2.1, fun T t => ?_⟩
    obtain ⟨R, Z, e, p, he, h1, h2, h3, h4⟩ := hπ0fin.2.2 T t
    refine ⟨R, Z, T, p, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, ⟨?_⟩⟩
    have hcomm1 : e.hom ≫ R.toBase = yoneda.map p ≫ 𝟙 (yoneda.obj T) := by
      rw [Category.comp_id, he]
    exact CategoryTheory.Arrow.isoMk e (Iso.refl _) hcomm1
  · exact compositionRepresentableEtale ι f0 hιet hf0et
  · refine ⟨show dmFiniteTypeProperStacks.points W from
      StackPoints.ofScheme π0 (z0.base yκ), ?_⟩
    rw [hchoose]
    have step1 : stackPointsMap (ι.vcomp f0)
        (show dmFiniteTypeProperStacks.points W from
          StackPoints.ofScheme π0 (z0.base yκ)) =
        stackPointsMap f0 (show dmFiniteTypeProperStacks.points W0 from
          StackPoints.ofScheme a0 (z.base yκ)) := by
      have hcomp := congrFun (stackPointsMap_comp_of_iso ι f0 (ι.vcomp f0) (Iso.refl _))
        (show dmFiniteTypeProperStacks.points W from StackPoints.ofScheme π0 (z0.base yκ))
      rw [← hcomp]
      show stackPointsMap f0 (stackPointsMap ι _) = _
      congr 1
      have hpt : ((Wopen.ι ≫ eU.hom).base (z0.base yκ)) = z.base yκ := by
        rw [← hz0']
        rfl
      rw [stackPointsMap_ofScheme_comp,
        StackPoints.ofScheme_eq_of_modification cell.hom.as]
      exact (hofcomp (Wopen.ι ≫ eU.hom) a0 (z0.base yκ)).trans (by rw [hpt])
    rw [step1, ← hchoose]
    exact hxeq

end HodgeAtoms.Stack
