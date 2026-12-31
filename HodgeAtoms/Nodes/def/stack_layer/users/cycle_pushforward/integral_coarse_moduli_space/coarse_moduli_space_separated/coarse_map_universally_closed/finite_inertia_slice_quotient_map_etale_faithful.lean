module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_map_etale_faithful_atlas
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.groupoid.AffineSchemeGroupoid
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_every_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.space_rep_of_atlas.unique
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.local_smallness_homs_cover_injective
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic

/-!
# Faithfulness of the descended quotient morphism in all fibres
-/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Limits

namespace HodgeAtoms.Stack

universe u

/-- Global faithfulness of `f0`: in the setup of
`finite_inertia_slice_quotient_map_etale_faithful_atlas`, with `a0` also
representable by algebraic spaces flat and locally of finite presentation on
some etale presentation and surjective on some etale presentation, `f0` is
injective on morphisms in every fibre of `W0`. Every object lifts to the atlas
after pullback along a flat locally finitely presented surjective morphism of
schemes; faithfulness on atlas objects and separatedness of morphisms in the
stack `W0` conclude. -/
@[blueprint "finite_inertia_slice_quotient_map_etale_faithful"]
theorem finiteInertia_sliceQuotientMapEtaleFaithful (X : StackInGroupoids.{u})
    (U' P : Scheme.{u}) (GP : AffineSchemeGroupoid U' P)
    (W0 : StackInGroupoids.{u})
    (a0 : StackInGroupoids.Hom (schemeStack U') W0)
    (R0rep : SpaceRep a0 a0) (ε : yoneda.obj P ≅ R0rep.space)
    (hεs : ε.hom ≫ R0rep.toSource = yoneda.map GP.source)
    (hεt : ε.hom ≫ R0rep.toBase = yoneda.map GP.target)
    (ha0 : IsRepresentableWith
      (HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation)) a0)
    (ha0surj : IsRepresentableWith (HoldsViaSome @Surjective) a0)
    (a' : StackInGroupoids.Hom (schemeStack U') X)
    (R'rep : SpaceRep a' a') (R' : Scheme.{u}) (ε' : yoneda.obj R' ≅ R'rep.space)
    (s' t' : R' ⟶ U')
    (hε's : ε'.hom ≫ R'rep.toSource = yoneda.map s')
    (hε't : ε'.hom ≫ R'rep.toBase = yoneda.map t')
    (ι : P ⟶ R') (hι : IsOpenImmersion ι)
    (hGPs : ι ≫ s' = GP.source) (hGPt : ι ≫ t' = GP.target)
    (f0 : StackInGroupoids.Hom W0 X)
    (η : Pseudofunctor.StrongTrans.Modification (a0.vcomp f0) a')
    (hηiso : ∀ (T : Scheme.{u})
      (a : (schemeStack U').toSchPseudofunctor.obj (.mk (op T))),
      IsIso ((η.app (.mk (op T))).toNatTrans.app a))
    (hcompat : ∀ {T : Scheme.{u}} (g : T ⟶ P)
      (hsrc : (R0rep.objOf (ε.hom.app (op T) g)).fst =
        (R'rep.objOf (ε'.hom.app (op T) (g ≫ ι))).fst)
      (htgt : (R0rep.objOf (ε.hom.app (op T) g)).snd =
        (R'rep.objOf (ε'.hom.app (op T) (g ≫ ι))).snd),
      (f0.app ⟨op T⟩).toFunctor.map (R0rep.objOf (ε.hom.app (op T) g)).iso.hom ≫
          (η.app (.mk (op T))).toNatTrans.app (R0rep.objOf (ε.hom.app (op T) g)).snd =
        (η.app (.mk (op T))).toNatTrans.app (R0rep.objOf (ε.hom.app (op T) g)).fst ≫
          (eqToIso (congrArg (a'.app ⟨op T⟩).toFunctor.obj hsrc) ≪≫
            (R'rep.objOf (ε'.hom.app (op T) (g ≫ ι))).iso ≪≫
            (eqToIso (congrArg (a'.app ⟨op T⟩).toFunctor.obj htgt)).symm).hom) :
    ∀ {T : Scheme.{u}} (z z' : W0.toSchPseudofunctor.obj ⟨op T⟩),
      Function.Injective
        (fun α : z ⟶ z' => (f0.app ⟨op T⟩).toFunctor.map α) := by
  -- Local lift of an arbitrary object to the atlas along an fppf cover.
  have lift : ∀ {b : Scheme.{u}} (w : W0.toSchPseudofunctor.obj ⟨op b⟩),
      ∃ (V : Scheme.{u}) (q : V ⟶ b) (m : V ⟶ U'),
        Nonempty (((W0.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj w ≅
          (a0.app ⟨op V⟩).toFunctor.obj (⟨⟨m⟩⟩ :
            (schemeStack U').toSchPseudofunctor.obj (.mk (op V))))) ∧
        Flat q ∧ LocallyOfFinitePresentation q ∧ Surjective q := by
    intro b w
    obtain ⟨S, hSsurj⟩ := ha0surj.2.2 b (pointTrans W0.toSchPseudofunctor b w)
    obtain ⟨S', hS'⟩ := ha0.2.2 b (pointTrans W0.toSchPseudofunctor b w)
    obtain ⟨φ, hφ⟩ := spaceRep_space_iso S S'
    have hflatS : HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation) S.toBase := by
      obtain ⟨π', hπ'⟩ := hS'
      refine ⟨⟨π'.U, π'.a ≫ φ.inv, π'.isEtaleAtlas.comp_iso φ.symm⟩, ?_⟩
      have heq : (π'.a ≫ φ.inv) ≫ S.toBase = π'.a ≫ S'.toBase := by
        simp only [← hφ, Category.assoc, Iso.inv_hom_id_assoc, Category.id_comp]
      rw [heq]
      exact hπ'
    have hflatSome : HoldsViaSome @Flat S.toBase := by
      obtain ⟨π, hπ⟩ := hflatS
      exact ⟨π, hπ.1⟩
    have hlfpSome : HoldsViaSome @LocallyOfFinitePresentation S.toBase := by
      obtain ⟨π, hπ⟩ := hflatS
      exact ⟨π, hπ.2⟩
    have hflatEvery : HoldsViaEvery @Flat S.toBase :=
      (holdsViaSome_iff_holdsViaEvery (Or.inr (Or.inr (Or.inl rfl)))
        S.isAlgebraicSpace S.toBase).mp hflatSome
    have hlfpEvery : HoldsViaEvery @LocallyOfFinitePresentation S.toBase :=
      (holdsViaSome_iff_holdsViaEvery (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        S.isAlgebraicSpace S.toBase).mp hlfpSome
    have hsurjEvery : HoldsViaEvery @Surjective S.toBase :=
      (holdsViaSome_iff_holdsViaEvery (Or.inr (Or.inl rfl))
        S.isAlgebraicSpace S.toBase).mp hSsurj
    obtain ⟨V, aV, haV⟩ := S.isAlgebraicSpace.exists_etaleAtlas
    set πS : EtalePresentation S.space := ⟨V, aV, haV⟩ with hπS
    set q : V ⟶ b := yoneda.preimage (aV ≫ S.toBase) with hqdef
    have hqflat : Flat q :=
      (holdsViaEvery_iff_forall S.toBase).mp hflatEvery πS
    have hqlfp : LocallyOfFinitePresentation q :=
      (holdsViaEvery_iff_forall S.toBase).mp hlfpEvery πS
    have hqsurj : Surjective q :=
      (holdsViaEvery_iff_forall S.toBase).mp hsurjEvery πS
    set sV := aV.app (op V) (𝟙 V) with hsV
    set c := S.objOf sV with hc
    set m := Pseudofunctor.ofPresheaf.objEquiv (op V) c.fst with hm
    have hfst : c.fst = ⟨⟨m⟩⟩ := by
      apply (Pseudofunctor.ofPresheaf.objEquiv (op V)).injective
      rfl
    have hsndobj : Pseudofunctor.ofPresheaf.objEquiv (op V) c.snd = q := by
      have h1 : S.toBase.app (op V) sV = q := by
        rw [hqdef, hsV]
        have hpre : yoneda.preimage (aV ≫ S.toBase) =
            yonedaEquiv (aV ≫ S.toBase) := by
          rw [← yonedaEquiv_yoneda_map (yoneda.preimage (aV ≫ S.toBase)),
            Functor.map_preimage]
        rw [hpre, CategoryTheory.yonedaEquiv_apply]
        rfl
      have h2 : S.toBase.app (op V) sV =
          Pseudofunctor.ofPresheaf.objEquiv (op V) c.snd := rfl
      rw [h2] at h1
      exact h1
    have hsnd : c.snd = ⟨⟨q⟩⟩ := by
      apply (Pseudofunctor.ofPresheaf.objEquiv (op V)).injective
      rw [hsndobj]
      rfl
    refine ⟨V, q, m, ⟨?_⟩, hqflat, hqlfp, hqsurj⟩
    exact ((eqToIso (congrArg (a0.app ⟨op V⟩).toFunctor.obj hfst)).symm ≪≫
      c.iso ≪≫
      eqToIso (congrArg ((pointTrans W0.toSchPseudofunctor b w).app ⟨op V⟩).toFunctor.obj hsnd)).symm
  intro T z z' α₁ α₂ hα
  obtain ⟨V₁, q₁, m₁, ⟨e₁⟩, hf₁, hl₁, hs₁⟩ := lift z
  obtain ⟨V₂, q₂, m₂, ⟨e₂⟩, hf₂, hl₂, hs₂⟩ := lift z'
  -- Common cover: the fibre product of the two lifts.
  set V := pullback q₁ q₂ with hV
  set q : V ⟶ T := pullback.fst q₁ q₂ ≫ q₁ with hq
  have hq₂ : q = pullback.snd q₁ q₂ ≫ q₂ := pullback.condition
  haveI : Flat q₁ := hf₁
  haveI : Flat q₂ := hf₂
  haveI : LocallyOfFinitePresentation q₁ := hl₁
  haveI : LocallyOfFinitePresentation q₂ := hl₂
  haveI : Surjective q₁ := hs₁
  haveI : Surjective q₂ := hs₂
  have hflat : Flat q := inferInstance
  have hlfp : LocallyOfFinitePresentation q := inferInstance
  have hsurj : Surjective q := inferInstance
  have e₁V : (W0.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj z ≅
      (a0.app ⟨op V⟩).toFunctor.obj (⟨⟨pullback.fst q₁ q₂ ≫ m₁⟩⟩ :
        (schemeStack U').toSchPseudofunctor.obj (.mk (op V))) :=
    (Cat.Hom.toNatIso (W0.toSchPseudofunctor.mapComp q₁.op.toLoc
        (pullback.fst q₁ q₂).op.toLoc)).app z ≪≫
      (W0.toSchPseudofunctor.map (pullback.fst q₁ q₂).op.toLoc).toFunctor.mapIso e₁ ≪≫
      ((Cat.Hom.toNatIso (a0.naturality (pullback.fst q₁ q₂).op.toLoc)).app
        (⟨⟨m₁⟩⟩ : (schemeStack U').toSchPseudofunctor.obj (.mk (op V₁)))).symm ≪≫
      eqToIso (congrArg (a0.app ⟨op V⟩).toFunctor.obj (show
        ((schemeStack U').toSchPseudofunctor.map
          (pullback.fst q₁ q₂).op.toLoc).toFunctor.obj (⟨⟨m₁⟩⟩ :
            (schemeStack U').toSchPseudofunctor.obj (.mk (op V₁))) =
          ⟨⟨pullback.fst q₁ q₂ ≫ m₁⟩⟩ from rfl))
  have e₂V : (W0.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj z' ≅
      (a0.app ⟨op V⟩).toFunctor.obj (⟨⟨pullback.snd q₁ q₂ ≫ m₂⟩⟩ :
        (schemeStack U').toSchPseudofunctor.obj (.mk (op V))) := by
    rw [hq₂]
    exact (Cat.Hom.toNatIso (W0.toSchPseudofunctor.mapComp q₂.op.toLoc
        (pullback.snd q₁ q₂).op.toLoc)).app z' ≪≫
      (W0.toSchPseudofunctor.map (pullback.snd q₁ q₂).op.toLoc).toFunctor.mapIso e₂ ≪≫
      ((Cat.Hom.toNatIso (a0.naturality (pullback.snd q₁ q₂).op.toLoc)).app
        (⟨⟨m₂⟩⟩ : (schemeStack U').toSchPseudofunctor.obj (.mk (op V₂)))).symm ≪≫
      eqToIso (congrArg (a0.app ⟨op V⟩).toFunctor.obj (show
        ((schemeStack U').toSchPseudofunctor.map
          (pullback.snd q₁ q₂).op.toLoc).toFunctor.obj (⟨⟨m₂⟩⟩ :
            (schemeStack U').toSchPseudofunctor.obj (.mk (op V₂))) =
          ⟨⟨pullback.snd q₁ q₂ ≫ m₂⟩⟩ from rfl))
  -- Compatibility of `f0` with restriction along `q`.
  have key : ∀ θ : z ⟶ z',
      (f0.app ⟨op V⟩).toFunctor.map
          ((W0.toSchPseudofunctor.map q.op.toLoc).toFunctor.map θ) =
        ((Cat.Hom.toNatIso (f0.naturality q.op.toLoc)).app z).hom ≫
          (X.toSchPseudofunctor.map q.op.toLoc).toFunctor.map
            ((f0.app ⟨op T⟩).toFunctor.map θ) ≫
          ((Cat.Hom.toNatIso (f0.naturality q.op.toLoc)).app z').inv := by
    intro θ
    have h := ((Cat.Hom.toNatIso (f0.naturality q.op.toLoc)).hom).naturality θ
    refine (cancel_mono ((Cat.Hom.toNatIso (f0.naturality q.op.toLoc)).app z').hom).mp ?_
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact h
  have hβ : (f0.app ⟨op V⟩).toFunctor.map
        (e₁V.inv ≫ ((W0.toSchPseudofunctor.map q.op.toLoc).toFunctor.map α₁) ≫
          e₂V.hom) =
      (f0.app ⟨op V⟩).toFunctor.map
        (e₁V.inv ≫ ((W0.toSchPseudofunctor.map q.op.toLoc).toFunctor.map α₂) ≫
          e₂V.hom) := by
    simp only [Functor.map_comp, key, hα]
  have hβeq := finiteInertia_sliceQuotientMapEtaleFaithfulAtlas X U' P GP W0 a0
    R0rep ε hεs hεt a' R'rep R' ε' s' t' hε's hε't ι hι hGPs hGPt f0 η hηiso
    hcompat _ _ _ _ (Iso.refl _) (Iso.refl _) hβ
  have hlocal : ((W0.toSchPseudofunctor.map q.op.toLoc).toFunctor.map α₁) =
      ((W0.toSchPseudofunctor.map q.op.toLoc).toFunctor.map α₂) := by
    calc ((W0.toSchPseudofunctor.map q.op.toLoc).toFunctor.map α₁)
        = e₁V.hom ≫ (e₁V.inv ≫
            ((W0.toSchPseudofunctor.map q.op.toLoc).toFunctor.map α₁) ≫
            e₂V.hom) ≫ e₂V.inv := by simp [Category.assoc]
      _ = e₁V.hom ≫ (e₁V.inv ≫
            ((W0.toSchPseudofunctor.map q.op.toLoc).toFunctor.map α₂) ≫
            e₂V.hom) ≫ e₂V.inv := by rw [hβeq]
      _ = ((W0.toSchPseudofunctor.map q.op.toLoc).toFunctor.map α₂) := by
          simp [Category.assoc]
  haveI : Flat q := hflat
  haveI : LocallyOfFinitePresentation q := hlfp
  haveI : Surjective q := hsurj
  have hcover : Sieve.ofArrows (fun _ : Unit => V) (fun _ => q) ∈
      Scheme.fppfTopology T := by
    have hmem : Presieve.ofArrows (fun _ : Unit => V) (fun _ => q) ∈
        Scheme.fppfPrecoverage T := by
      rw [Scheme.fppfPrecoverage, Scheme.ofArrows_mem_precoverage_iff]
      refine ⟨fun x => ⟨⟨⟩, ?_⟩, fun _ => ⟨inferInstance, inferInstance⟩⟩
      obtain ⟨y, hy⟩ := AlgebraicGeometry.Surjective.surj (f := q) x
      exact ⟨y, hy⟩
    exact CategoryTheory.Precoverage.generate_mem_toGrothendieck hmem
  haveI := W0.isStack
  exact hom_ext_of_cover W0.toSchPseudofunctor Scheme.fppfTopology inferInstance
    (fun _ : Unit => V) (fun _ => q) hcover α₁ α₂ (fun _ => hlocal)

end HodgeAtoms.Stack
