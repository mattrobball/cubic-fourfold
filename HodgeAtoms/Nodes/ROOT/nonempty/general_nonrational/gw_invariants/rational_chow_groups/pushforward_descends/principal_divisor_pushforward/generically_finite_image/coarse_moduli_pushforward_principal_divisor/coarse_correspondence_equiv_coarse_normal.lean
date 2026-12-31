module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.stack_function_field_pullback
public import HodgeAtoms.Nodes.def.stack_layer.users.chow_quotient.normalization_pushforward_proper
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.dm_stack_principal_divisor
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.cycle_pushforward_single_spec
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree

import HodgeAtoms.Nodes.«def».stack_layer.nonempty_modification_of_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child4
import Mathlib.AlgebraicGeometry.AffineSpace
import TauCeti.RingTheory.Flat.Pi
import StacksFrontier.RingTheory.IntegrallyClosed.FlatEqualizerNormal
import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.Normal
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.NormalMorphism.BaseFieldExtension
import HodgeAtoms.Nodes.«def».chow.stack_points_topology.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.«def».stack_layer.spaceRep_etalePres_mod
import HodgeAtoms.Nodes.«def».stack_layer.etale_atlas_hom_ext
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_modification_ofAlgSpace
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_surjective
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.repEtale_to_repSmooth
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr.chart_locally_of_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.qcqs_algebraic_space_agreement
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_section_cancellation_public.isRepresentableEtale_of_presheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_inertia_of_separated
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.affine_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.chart_descent.etale_coarse_presentation_cover
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.chart_descent.stack_etale_descent_to_alg_space
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.dense_affine_open.etale_atlas_points_surjective
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.section_pair_smooth_forward_etale_local_split_aux
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.lft_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_of_scheme_eq_of_modification
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.scheme_point_injective

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

open AffineSpace
open Stacks.AlgebraicGeometry (IsNormal isNormal_of_smooth isNormal_of_forall_exists_flat
  isNormalRing_appTop_of_isNormal isNormal_of_isNormalRing_appTop)
attribute [local instance] CategoryTheory.uliftCategory

-- A product of flat algebras over a Noetherian ring is flat, even for an infinite cover.
private theorem coarseNormal_flatPi {P : Type u} [CommRing P] [IsNoetherianRing P]
    {I : Type u} {A : I → Type u} [∀ i, CommRing (A i)]
    (f : ∀ i, P →+* A i) (hf : ∀ i, (f i).Flat) : (RingHom.pi f).Flat := by
  let : ∀ i, Algebra P (A i) := fun i => (f i).toAlgebra
  have : ∀ i, Module.Flat P (A i) := fun i => hf i
  exact RingHom.flat_algebraMap_iff.mpr (Module.Flat.pi_of_isCoherentRing (R := P) (M := A))

-- Testing the quotient on the absolute affine line identifies its ring with the equalizer.
private theorem coarseNormal_affine {U V R : Scheme.{u}}
    [IsAffine U] [IsAffine V] [IsLocallyNoetherian U] [IsLocallyNoetherian V] [IsNormalScheme V]
    (q : V ⟶ U) (s t : R ⟶ V) [Flat s] [Flat t] (heq : s ≫ q = t ≫ q)
    (hdesc : ∀ (D : Scheme.{u}) (f : V ⟶ D), s ≫ f = t ≫ f → ∃! g : U ⟶ D, q ≫ g = f) :
    IsNormalScheme U := by
  have : IsNoetherianRing Γ(V, ⊤) := IsLocallyNoetherian.component_noetherian
    (X := V) ⟨⊤, isAffineOpen_top V⟩
  have : IsNoetherianRing Γ(U, ⊤) := IsLocallyNoetherian.component_noetherian
    (X := U) ⟨⊤, isAffineOpen_top U⟩
  let C := R.affineOpenCover.openCover
  let A : C.I₀ → Type u := fun i => Γ(C.X i, ⊤)
  let : ∀ i, CommRing (A i) := fun i => inferInstanceAs (CommRing Γ(C.X i, ⊤))
  let ρ (a : R ⟶ V) : Γ(V, ⊤) →+* (∀ i, A i) :=
    RingHom.pi fun i => (C.f i ≫ a).appTop.hom
  have hflat (a : R ⟶ V) [Flat a] : (ρ a).Flat := by
    apply coarseNormal_flatPi (A := A) (fun i => (C.f i ≫ a).appTop.hom)
    intro i
    have : IsAffine (C.X i) := inferInstanceAs (IsAffine (Spec _))
    have : IsOpenImmersion (C.f i) := C.map_prop i
    exact (C.f i ≫ a).flat_appTop
  let E := (ρ s).eqLocus (ρ t)
  have hm (x : Γ(U, ⊤)) : q.appTop.hom x ∈ E := by
    show ρ s (q.appTop.hom x) = ρ t (q.appTop.hom x)
    funext i
    exact congrArg (fun k : C.X i ⟶ U => k.appTop x)
      (show (C.f i ≫ s) ≫ q = (C.f i ≫ t) ≫ q by rw [Category.assoc, heq, Category.assoc])
  let φ : Γ(U, ⊤) →+* E := q.appTop.hom.codRestrict E hm
  let N := ULift.{u} Unit
  let D : Scheme.{u} := Spec (CommRingCat.of (MvPolynomial N (ULift.{u} ℤ)))
  let e (X : Scheme.{u}) : (X ⟶ D) ≃ (N → Γ(X, ⊤)) := toSpecMvPolyIntEquiv N
  have nat {X Y : Scheme.{u}} (a : X ⟶ Y) (b : Y ⟶ D) (i : N) :
      e X (a ≫ b) i = a.appTop (e Y b i) := toSpecMvPolyIntEquiv_comp N a b i
  have hbij : Function.Bijective φ := by
    constructor
    · intro x y h
      let f := (e U).symm (fun _ => x)
      let g := (e U).symm (fun _ => y)
      have hfg : q ≫ f = q ≫ g := by
        apply (e V).injective
        funext i
        rw [nat, nat]
        simp only [f, g, Equiv.apply_symm_apply]
        exact congrArg Subtype.val h
      have h' := hdesc D (q ≫ g) (by rw [← Category.assoc, heq, Category.assoc])
      have h'' : f = g := h'.unique hfg rfl
      simpa only [f, g, Equiv.apply_symm_apply] using
        congrArg (fun k => e U k ⟨()⟩) h''
    · intro x
      let f := (e V).symm (fun _ => x.val)
      have hinv : s ≫ f = t ≫ f := by
        apply C.hom_ext
        intro i
        rw [← Category.assoc, ← Category.assoc]
        apply (e (C.X i)).injective
        funext j
        rw [nat, nat]
        simp only [f, Equiv.apply_symm_apply]
        exact congrFun (show ρ s x.val = ρ t x.val from x.property) i
      obtain ⟨g, hg, -⟩ := hdesc D f hinv
      refine ⟨e U g ⟨()⟩, Subtype.ext ?_⟩
      show q.appTop (e U g ⟨()⟩) = x.val
      rw [← nat, hg]
      exact congrFun ((e V).apply_symm_apply (fun _ => x.val)) ⟨()⟩
  let iso : Γ(U, ⊤) ≃+* E := RingEquiv.ofBijective φ hbij
  have : IsNoetherianRing E := isNoetherianRing_of_ringEquiv _ iso
  have hVmin : (minimalPrimes Γ(V, ⊤)).Finite :=
    Ideal.finite_minimalPrimes_of_isNoetherianRing Γ(V, ⊤) ⊥
  have hEmin : (minimalPrimes E).Finite := Ideal.finite_minimalPrimes_of_isNoetherianRing E ⊥
  have : IsNormal V := ⟨fun _ => inferInstance, fun _ => inferInstance⟩
  suffices h : IsNormal U from ⟨fun x => h.stalk_isDomain x, fun x => h.stalk_normal x⟩
  exact isNormal_of_isNormalRing_appTop (Stacks.IsNormalRing.congr iso.symm
    (Stacks.IsNormalRing.eqLocus_of_flat (ρ s) (ρ t) (hflat s) (hflat t)
      (isNormalRing_appTop_of_isNormal V) hVmin hEmin))

-- An étale presentation of the overlap is smooth over the first chart as well.
private theorem coarseNormal_smooth {W : StackInGroupoids.{u}} {V U : Scheme.{u}}
    {a : StackInGroupoids.Hom (schemeStack V) W}
    {b : StackInGroupoids.Hom (schemeStack U) W}
    (R : SpaceRep a b) (π : EtalePresentation R.space)
    (hb : IsRepresentableWith (HoldsViaSome @Etale) b) :
    Smooth (yoneda.preimage (π.a ≫ R.toSource)) :=
  (holdsViaSome_iff_holdsViaEvery (P := @Smooth) (Or.inl rfl)
    R.isAlgebraicSpace R.toSource).mp
    (holdsViaSome_smooth_toSource R (schemeStack V).isGroupoid (repEtale_to_repSmooth b hb)) π

private theorem coarseNormal_chart {S : StackInGroupoids.{u}} (hS : IsDeligneMumford S)
    (hN : IsNormalDMStack S.toSchPseudofunctor) {V : Scheme.{u}}
    (p : StackInGroupoids.Hom (schemeStack V) S)
    (hp : IsRepresentableWith (HoldsViaSome @Etale) p) : IsNormalScheme V := by
  obtain ⟨U, a, ha, hs⟩ := hS.exists_etale_atlas
  have hU := hN U a ha hs
  have : IsNormal U := ⟨fun x => (isNormalScheme_iff_forall_stalk.mp hU x).1,
    fun x => (isNormalScheme_iff_forall_stalk.mp hU x).2⟩
  obtain ⟨R, π, hπ⟩ := ha.2.2 V p
  obtain ⟨R', π', hπ'⟩ := hs.2.2 V p
  let f := yoneda.preimage (π.a ≫ R.toBase)
  have : Etale f := hπ
  have : Surjective f := etalePresentation_surjective_of_spaceRep R R' π π' hπ'
  have := coarseNormal_smooth R π hp
  have := isNormal_of_smooth (yoneda.preimage (π.a ≫ R.toSource))
  have h := Stacks.AlgebraicGeometry.isNormal_of_flat_surjective f
  exact ⟨fun x => h.stalk_isDomain x, fun x => h.stalk_normal x⟩

private theorem coarseNormal_quotient {W : StackInGroupoids.{u}} {U V : Scheme.{u}}
    [IsAffine U] [IsLocallyNoetherian U] [IsAffine V] [IsLocallyNoetherian V] [IsNormalScheme V]
    (p : StackInGroupoids.Hom (schemeStack V) W)
    (hp : IsRepresentableWith (HoldsViaSome @Etale) p)
    (hs : IsRepresentableWith (HoldsViaSome @Surjective) p)
    (w : StackInGroupoids.Hom W (schemeStack U))
    (hw : ∀ (A : AlgSpace.{u}) (ψ : StackInGroupoids.Hom W (ofAlgSpace A)),
      ∃! d : AlgSpace.ofScheme.obj U ⟶ A, w.vcomp (ofPresheafHom d.hom) = ψ) :
    IsNormalScheme U := by
  obtain ⟨R, π, hπ⟩ := hp.2.2 V p
  let s : π.U ⟶ V := yoneda.preimage (π.a ≫ R.toSource)
  let t : π.U ⟶ V := yoneda.preimage (π.a ≫ R.toBase)
  have : Smooth s := coarseNormal_smooth R π hp
  have : Etale t := hπ
  let q : V ⟶ U := yoneda.preimage (homOfStrongTrans (p.vcomp w))
  have hq : yoneda.map q = homOfStrongTrans (p.vcomp w) := yoneda.map_preimage _
  have heq : s ≫ q = t ≫ q := by
    obtain ⟨m⟩ := spaceRep_etalePres_mod p p R π.a
    apply yoneda.map_injective
    rw [Functor.map_comp, Functor.map_comp, hq]
    ext ⟨T⟩ a
    let x : (schemeStack π.U).toSchPseudofunctor.obj ⟨op T⟩ := ⟨⟨a⟩⟩
    exact hom_eq (yoneda.obj U) ((w.app ⟨op T⟩).toFunctor.map
      ((m.app ⟨op T⟩).toNatTrans.app x))
  apply coarseNormal_affine q s t heq
  intro D f hf
  let A := AlgSpace.ofScheme.obj D
  let ψ : StackInGroupoids.Hom (schemeStack V) (ofAlgSpace A) := ofPresheafHom (yoneda.map f)
  have hinv : R.toSource ≫ yoneda.map f = R.toBase ≫ yoneda.map f := by
    apply etaleAtlas_hom_ext π.isEtaleAtlas A.property.isSheaf
    have h := congrArg yoneda.map hf
    rw [Functor.map_comp, Functor.map_comp, show yoneda.map s = _ from yoneda.map_preimage _,
      show yoneda.map t = _ from yoneda.map_preimage _, Category.assoc, Category.assoc] at h
    exact h
  have hover : (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p p).vcomp ψ =
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p p).vcomp ψ := by
    apply strongTrans_eq_of_pt
    intro T x
    have h := congrArg (fun k : R.space ⟶ yoneda.obj D => k.app (op T) (R.pointOf x)) hinv
    change (R.toSource.app (op T) (R.pointOf x)) ≫ f =
      (R.toBase.app (op T) (R.pointOf x)) ≫ f at h
    exact (congrArg (fun g : T ⟶ V => g ≫ f) (R.toSource_pointOf (d := op T) x)).symm.trans
      (h.trans (congrArg (fun g : T ⟶ V => g ≫ f) (R.toBase_pointOf (d := op T) x)))
  obtain ⟨k, hk, hk'⟩ := stackEtaleDescent_toAlgSpace p hp hs A ψ hover
  have hfac (d : AlgSpace.ofScheme.obj U ⟶ A) :
      q ≫ AlgSpace.ofScheme.preimage d = f ↔
        p.vcomp (w.vcomp (ofPresheafHom d.hom)) = ψ := by
    have hd : yoneda.map (AlgSpace.ofScheme.preimage d) = d.hom :=
      (AlgSpace.ofScheme_map_hom _).symm.trans
        (congrArg (fun l : AlgSpace.ofScheme.obj U ⟶ A => l.hom) (AlgSpace.ofScheme.map_preimage d))
    rw [← yoneda.map_injective.eq_iff, Functor.map_comp, hq, hd]
    constructor
    · intro h
      apply strongTrans_eq_of_pt
      intro T x
      obtain ⟨⟨a⟩⟩ := x
      exact congrArg (fun l : yoneda.obj V ⟶ yoneda.obj D => l.app (op T) a) h
    · intro h
      exact congrArg (fun l : StackInGroupoids.Hom (schemeStack V) (ofAlgSpace A) =>
        homOfStrongTrans l) h
  obtain ⟨d, hd, hd'⟩ := hw A k
  refine ⟨AlgSpace.ofScheme.preimage d, (hfac d).mpr (by rw [hd]; exact hk), ?_⟩
  intro g hg
  have he : AlgSpace.ofScheme.map g = d :=
    hd' _ (hk' _ ((hfac (AlgSpace.ofScheme.map g)).mp (by simpa using hg)))
  exact AlgSpace.ofScheme.map_injective (he.trans (AlgSpace.ofScheme.map_preimage d).symm)

private theorem coarseNormal_local {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B]
    [IsLocallyNoetherian B] {S W : StackOver B}
    (hS : IsDeligneMumford S.X) (hFT : dmFiniteTypeProperStacks.IsFiniteTypeStack S)
    (hN : IsNormalDMStack S.X.toSchPseudofunctor)
    (hW : IsAlgebraicStack W.X) (g : StackOver.Hom W S)
    (hg : IsRepresentableWith (HoldsViaSome @Etale) g.left)
    {V : Scheme.{u}} [IsAffine V] (v : StackInGroupoids.Hom (schemeStack V) W.X)
    (hv : IsRepresentableWith
      (fun F T q => ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ F) (p : Z ⟶ T),
        e.hom ≫ q = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p) v)
    {U : Scheme.{u}} [IsAffine U] [IsLocallyNoetherian U]
    (w : StackInGroupoids.Hom W.X (schemeStack U))
    (hw : ∀ (A : AlgSpace.{u}) (ψ : StackInGroupoids.Hom W.X (ofAlgSpace A)),
      ∃! d : AlgSpace.ofScheme.obj U ⟶ A, w.vcomp (ofPresheafHom d.hom) = ψ) :
    IsNormalScheme U := by
  -- Pull back the DM atlas to W, then take an étale presentation of that pullback.
  obtain ⟨T, a, ha, hs⟩ := hS.exists_etale_atlas
  obtain ⟨R, π, -⟩ := hg.2.2 T a
  let r := R.bicategoricalEquivalence.hom.vcomp
    (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g.left a)
  let b : StackInGroupoids.Hom (schemeStack π.U) W.X := (ofPresheafHom π.a).vcomp r
  obtain ⟨he, hu⟩ := etalePresentation_representable π
  have hb : IsRepresentableWith (HoldsViaSome @Etale) b :=
    compositionRepresentableEtale _ r he (R.firstProjection_isRepresentableWith W.X.isGroupoid ha)
  have hbs : IsRepresentableWith (HoldsViaSome @Surjective) b :=
    compositionRepresentableSurjective _ r he hu
      (R.firstProjection_isRepresentableWith W.X.isGroupoid hs)
  have hDM : IsDeligneMumford W.X := ⟨hW, π.U, b, hb, hbs⟩
  let L : SmoothAtlas W.X.toSchPseudofunctor := ⟨π.U, b, repEtale_to_repSmooth b hb, hbs⟩
  -- The finite flat cover is used only for quasi-compactness.
  have hcompact : CompactSpace (StackPoints W.X) := by
    have hc : Continuous (StackPoints.ofScheme v) :=
      continuous_def.mpr fun _ h => StackPoints.isOpen_iff_ofScheme.mp h V v
    apply Function.Surjective.compactSpace hc
    obtain ⟨P, Z, e, z, hz, -, -, -, hzsur⟩ := hv.2.2 π.U b
    let x : Z ⟶ V := yoneda.preimage (e.hom ≫ P.toSource)
    let y : Z ⟶ π.U := yoneda.preimage (e.hom ≫ P.toBase)
    have hy : y = z := yoneda.map_injective ((yoneda.map_preimage _).trans hz)
    obtain ⟨m⟩ := spaceRep_etalePres_mod v b P e.hom
    intro p
    obtain ⟨u, hu'⟩ := smoothAtlas_pointOfScheme_surjective W.X L p
    obtain ⟨k, hk⟩ := hzsur.surj u
    refine ⟨x k, ?_⟩
    calc
      StackPoints.ofScheme v (x k) = StackPoints.ofScheme b (y k) := by
        rw [← StackPoints.ofScheme_precomp, ← StackPoints.ofScheme_precomp b]
        exact StackPoints.ofScheme_eq_of_modification m k
      _ = p := by rw [hy, hk]; exact hu'
  have hWft : dmFiniteTypeProperStacks.IsFiniteTypeStack W := by
    apply ((finite_type_atlas_criterion W hW).2 inferInstance inferInstance).mpr
    refine ⟨(dmFiniteTypeProperStacks_isLocallyOfFiniteTypeStack_iff W).mpr ⟨hW, L, ?_⟩,
      hcompact⟩
    have hl := chart_locallyOfFiniteType S hFT π.U (b.vcomp g.left)
      (compositionRepresentableEtale b g.left hb hg)
    let x := (b.app ⟨op π.U⟩).toFunctor.obj
      (show ULift.{u + 1} (Discrete (π.U ⟶ π.U)) from ⟨⟨𝟙 π.U⟩⟩)
    have eq : S.str ((g.left.app ⟨op π.U⟩).toFunctor.obj x) = W.atlasStr L :=
      g.str_app π.U x
    exact eq ▸ (show LocallyOfFiniteType (S.str ((g.left.app ⟨op π.U⟩).toFunctor.obj x)) from hl)
  obtain ⟨A, p, hA, hl, hp, hps⟩ := exists_affine_etale_atlas W hDM hWft
  have := LocallyOfFiniteType.isLocallyNoetherian A.hom
  have : IsNormalScheme A.left := coarseNormal_chart hS hN (p.left.vcomp g.left)
    (compositionRepresentableEtale _ _ hp hg)
  exact coarseNormal_quotient p.left hp hps w hw

-- Compare two initial maps using uniqueness into discrete targets.
private theorem coarseNormal_iso {X : StackInGroupoids.{u}} {M N : AlgSpace.{u}}
    (p : StackInGroupoids.Hom X (ofAlgSpace M)) (q : StackInGroupoids.Hom X (ofAlgSpace N))
    (hp : ∀ (A : AlgSpace.{u}) (f : StackInGroupoids.Hom X (ofAlgSpace A)),
      ∃! d : M ⟶ A, Nonempty (Pseudofunctor.StrongTrans.Modification
        (p.vcomp (ofPresheafHom d.hom)) f))
    (hq : ∀ (A : AlgSpace.{u}) (f : StackInGroupoids.Hom X (ofAlgSpace A)),
      ∃! d : N ⟶ A, Nonempty (Pseudofunctor.StrongTrans.Modification
        (q.vcomp (ofPresheafHom d.hom)) f)) : Nonempty (M ≅ N) := by
  have init {Y : AlgSpace.{u}} (r : StackInGroupoids.Hom X (ofAlgSpace Y))
      (hr : ∀ (A : AlgSpace.{u}) (f : StackInGroupoids.Hom X (ofAlgSpace A)),
        ∃! d : Y ⟶ A, Nonempty (Pseudofunctor.StrongTrans.Modification
          (r.vcomp (ofPresheafHom d.hom)) f))
      (A : AlgSpace.{u}) (f : StackInGroupoids.Hom X (ofAlgSpace A)) :
      ∃! d : Y ⟶ A, r.vcomp (ofPresheafHom d.hom) = f := by
    obtain ⟨d, hd, hu⟩ := hr A f
    refine ⟨d, strongTrans_eq_of_modification_ofAlgSpace hd, fun l hl => hu l ?_⟩
    exact nonempty_modification_of_eq hl
  obtain ⟨a, ha, -⟩ := init p hp N q
  obtain ⟨b, hb, -⟩ := init q hq M p
  refine ⟨⟨a, b, ?_, ?_⟩⟩
  · apply (init p hp M p).unique
    · have h : p.vcomp (ofPresheafHom (a ≫ b).hom) =
          (p.vcomp (ofPresheafHom a.hom)).vcomp (ofPresheafHom b.hom) :=
        strongTrans_eq_of_pt fun _ _ => rfl
      exact h.trans ((congrArg (fun k : StackInGroupoids.Hom X (ofAlgSpace N) =>
        k.vcomp (ofPresheafHom b.hom)) ha).trans hb)
    · exact strongTrans_eq_of_pt fun _ _ => rfl
  · apply (init q hq N q).unique
    · have h : q.vcomp (ofPresheafHom (b ≫ a).hom) =
          (q.vcomp (ofPresheafHom b.hom)).vcomp (ofPresheafHom a.hom) :=
        strongTrans_eq_of_pt fun _ _ => rfl
      exact h.trans ((congrArg (fun k : StackInGroupoids.Hom X (ofAlgSpace M) =>
        k.vcomp (ofPresheafHom a.hom)) hb).trans ha)
    · exact strongTrans_eq_of_pt fun _ _ => rfl

-- Compare any test chart with a jointly surjective normal family on an isomorphic space.
private theorem coarseNormal_descent {M N : AlgSpace.{u}} (e : N ≅ M)
    {I : Type u} (U : I → Scheme.{u}) (f : ∀ i, AlgSpace.ofScheme.obj (U i) ⟶ N)
    (he : ∀ i, MorphismProperty.presheaf @Etale (f i).hom)
    (hcov : ∀ m : Points N.obj, ∃ i, m ∈ Set.range (Points.map (f i).hom))
    (hn : ∀ i, IsNormalScheme (U i)) : IsNormalDMStack (ofAlgSpace M).toSchPseudofunctor := by
  intro Z p hp _
  suffices h : IsNormal Z from ⟨fun z => h.stalk_isDomain z, fun z => h.stalk_normal z⟩
  apply isNormal_of_forall_exists_flat
  intro z
  let l : yoneda.obj Z ⟶ M.obj := homOfStrongTrans p
  let m := Points.map l (schemePoint Z z)
  let E : N.obj ≅ M.obj := AlgSpace.toPresheaf.mapIso e
  obtain ⟨i, y, hy⟩ := hcov (Points.map E.inv m)
  let a : yoneda.obj (U i) ⟶ M.obj := (f i).hom ≫ E.hom
  have : (MorphismProperty.presheaf @Etale.{u}).RespectsIso :=
    MorphismProperty.relative_respectsIso (F := yoneda) _
  have ha : MorphismProperty.presheaf @Etale a :=
    ((MorphismProperty.presheaf @Etale).cancel_right_of_respectsIso _ E.hom).mpr (he i)
  let t : StackInGroupoids.Hom (schemeStack (U i)) (ofAlgSpace M) := ofPresheafHom a
  have ht : IsRepresentableWith (HoldsViaSome @Etale) t :=
    isRepresentableEtale_of_presheaf (W := M) a ha
  obtain ⟨R, π, hπ⟩ := ht.2.2 Z p
  obtain ⟨k, hpb⟩ := SpaceRep.exists_isPullback (X := AlgSpace.ofScheme.obj (U i))
    (Y := M) (m := t) (t := p) R
  have heq : Points.map a y = m := by
    refine (pointsMap_comp (f i).hom E.hom y).trans ?_
    rw [hy, ← pointsMap_comp, E.inv_hom_id, pointsMap_id]
  have hat : homOfStrongTrans t = a := by ext; rfl
  have hpb' : IsPullback k R.toBase a l := by rw [← hat]; exact hpb
  obtain ⟨x, hx⟩ := points_lift_of_presheaf_isPullback hpb'.flip (schemePoint Z z) y heq.symm
  obtain ⟨r, hr⟩ := etale_atlas_points_surjective ⟨R.space, R.isAlgebraicSpace⟩ π.a π.isEtaleAtlas x
  let b : π.U ⟶ Z := yoneda.preimage (π.a ≫ R.toBase)
  have : Etale b := hπ
  have : IsNormalScheme (U i) := hn i
  have : IsNormal (U i) := ⟨fun _ => inferInstance, fun _ => inferInstance⟩
  have := coarseNormal_smooth R π hp
  refine ⟨π.U, b, inferInstance, isNormal_of_smooth (yoneda.preimage (π.a ≫ R.toSource)), r, ?_⟩
  apply schemePoint_injective Z
  rw [← schemePoint_map, show yoneda.map b = π.a ≫ R.toBase from yoneda.map_preimage _,
    pointsMap_comp]
  exact (congrArg (Points.map R.toBase) hr).trans hx

/-- The coarse space of a normal Deligne–Mumford stack is normal. On each affine
coarse chart, global functions form the equalizer of two flat maps from the ring
of a normal affine étale atlas. Step of
`generically_finite_image.coarse_moduli_pushforward_principal_divisor.coarse_divisor_formula.divisor_formula_of_comparison.coarse_correspondence.equiv`. -/
@[blueprint "generically_finite_image.coarse_moduli_pushforward_principal_divisor.coarse_divisor_formula.divisor_formula_of_comparison.coarse_correspondence.equiv.coarse_normal"]
theorem coarseDivisor_coarse_normal {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B]
    [IsLocallyNoetherian B] (S : StackOver B)
    (hS : IsDeligneMumford S.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack S ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack S)
    (hNorm : IsNormalDMStack S.X.toSchPseudofunctor)
    (M : Over (AlgSpace.ofScheme.obj B))
    (π : StackOver.Hom S (StackOver.ofAlgSpace M))
    (hM : IsDeligneMumford (StackOver.ofAlgSpace M).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M))
    (hCoarse : coarseModuliSpaceDMStack S hS.1 hS.2.1 hS.2.2 M.left π.left) :
    IsNormalDMStack (StackOver.ofAlgSpace M).X.toSchPseudofunctor := by
  classical
  obtain ⟨I, W, g, U, hft, V, v, hV, hv, hU, w, hW, he, hsep, hstab, hcov, hw⟩ :=
    etaleCoarsePresentation_cover S hS.1 hS.2.1 hS.2.2
      (finiteInertia_of_separated S hS.1 hS.2.1 hS.2.2)
  have hn (i : I) : IsNormalScheme (U i).left := by
    have := hft i
    have := LocallyOfFiniteType.isLocallyNoetherian (U i).hom
    have := hV i
    have := hU i
    exact coarseNormal_local hS.1 hS.2.2 hNorm (hW i) (g i) (he i) (v i) (hv i)
      (U := (U i).left) (w i).left (hw i)
  have hmap (i : I) : IsRepresentableWith
      (fun _ _ q => MorphismProperty.map
        (@IsFinite ⊓ @Flat ⊓ @LocallyOfFinitePresentation ⊓ @Surjective) yoneda q) (v i) := by
    refine ⟨(hv i).1, (hv i).2.1, fun T t => ?_⟩
    obtain ⟨R, Z, e, p, h, h₁, h₂, h₃, h₄⟩ := (hv i).2.2 T t
    exact ⟨R, Z, T, p, ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, ⟨Arrow.isoMk e (Iso.refl _) (by simp [h])⟩⟩
  have hpts (x : dmFiniteTypeProperStacks.points S.X) :
      ∃ i, x ∈ Set.range (stackPointsMap (g i).left) := by
    obtain ⟨i, y, rfl⟩ := hcov x
    refine ⟨i, y, ?_⟩
    induction y using Quot.ind with
    | _ a =>
      exact (stackPointsMap_mk (g i).left a.S a.isSpecOfField a.x).trans
        ((Classical.choose_spec (stackPoints_map_continuous (g i).left)).2 a).symm
  have hinit (i : I) (A : AlgSpace.{u}) (ψ : StackInGroupoids.Hom (W i).X (ofAlgSpace A)) :
      ∃! d : AlgSpace.ofScheme.obj (U i).left ⟶ A,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((w i).left.vcomp (ofPresheafHom d.hom)) ψ) := by
    obtain ⟨d, hd, hu⟩ := hw i A ψ
    refine ⟨d, ?_, fun l hl => hu l (strongTrans_eq_of_modification_ofAlgSpace hl)⟩
    exact nonempty_modification_of_eq hd
  obtain ⟨N, q, f, hq, hf, hc, -⟩ := glue_wellNighAffine_coarseSpaces S.X
    hS.1.isAlgebraicStack (fun i => (W i).X) hW V hV v hmap (fun i => (g i).left)
    he hsep hstab hpts (fun i => (U i).left) hU (fun i => (w i).left) hinit
  obtain ⟨e⟩ := coarseNormal_iso (N := M.left) q π.left hq hCoarse.1
  exact coarseNormal_descent e (fun i => (U i).left) f hf hc hn

end HodgeAtoms.Stack
