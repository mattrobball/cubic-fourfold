module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.EquivalenceRelation
public import Mathlib.CategoryTheory.MorphismProperty.Representable
import Mathlib.CategoryTheory.Sites.RegularEpi
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.site_inclusion_fppf
import Mathlib.CategoryTheory.Sites.PreservesLimits
import StacksFrontier.AlgebraicGeometry.Spaces.QuotientSheafPresentationUnconditional
import StacksFrontier.AlgebraicGeometry.Spaces.SiteProperties
import StacksFrontier.AlgebraicGeometry.Spaces.Glueing.SchemeSizeBounds
import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.ContainingSet
import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.Sheafification
import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.StandardCoverings
import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.Continuous
import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.Precoverage
import StacksFrontier.SetTheory.Cardinal.StrongPrelimitCofinality

public section

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace HodgeAtoms.Stack.Stacks02WWBridge

universe u

private lemma bigFppfOver_terminal_toScheme_full (B : Stacks.AlgebraicGeometry.BigFppfSite.{u})
    (hZ : B.Contains (⊤_ Scheme.{u})) :
    (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hZ).Full where
  map_surjective f :=
    ⟨Over.homMk (B.inclusion.preimage f) (B.inclusion.map_injective (terminal.hom_ext _ _)),
      B.inclusion.map_preimage f⟩

private lemma bigFppfOver_terminal_toScheme_faithful (B : Stacks.AlgebraicGeometry.BigFppfSite.{u})
    (hZ : B.Contains (⊤_ Scheme.{u})) :
    (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hZ).Faithful where
  map_injective h := Over.OverMorphism.ext (B.inclusion.map_injective h)

/-- A monomorphism in `BigFppfOver B (⊤_ Scheme) hZ` is a monomorphism in `Scheme.{u}`. -/
private lemma mono_toScheme_of_mono (B : Stacks.AlgebraicGeometry.BigFppfSite.{u})
    (hZ : B.Contains (⊤_ Scheme.{u})) {X Y : Stacks.AlgebraicGeometry.BigFppfOver B (⊤_ Scheme.{u}) hZ}
    (f : X ⟶ Y) [Mono f] :
    Mono ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hZ).map f) := by
  let ι := Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hZ
  have : ι.Full := bigFppfOver_terminal_toScheme_full B hZ
  have : ι.Faithful := bigFppfOver_terminal_toScheme_faithful B hZ
  let P : Scheme.{u} := pullback (ι.map f) (ι.map f)
  have hP : B.Contains P :=
    Stacks.AlgebraicGeometry.Scheme.size_pullback_lt (ι.map f) (ι.map f) X.left.property X.left.property
  let P_B : Stacks.AlgebraicGeometry.BigFppfOver B (⊤_ Scheme.{u}) hZ :=
    Over.mk (B.inclusion.preimage (X := B.obj hP) (Y := B.obj hZ) (terminal.from P))
  let p₁ : P_B ⟶ X := ι.preimage (pullback.fst (ι.map f) (ι.map f))
  let p₂ : P_B ⟶ X := ι.preimage (pullback.snd (ι.map f) (ι.map f))
  have hp : p₁ = p₂ := by
    rw [← cancel_mono f]
    apply ι.map_injective
    simp only [Functor.map_comp, p₁, p₂, ι.map_preimage]
    exact pullback.condition
  have hfst_eq_snd : pullback.fst (ι.map f) (ι.map f) = pullback.snd (ι.map f) (ι.map f) := by
    have := congrArg (fun g => ι.map g) hp
    simpa [p₁, p₂] using this
  refine ⟨fun {W} g₁ g₂ hg => ?_⟩
  let hl := pullback.lift g₁ g₂ hg
  calc
    g₁ = hl ≫ pullback.fst (ι.map f) (ι.map f) := (pullback.lift_fst g₁ g₂ hg).symm
    _ = hl ≫ pullback.snd (ι.map f) (ι.map f) := by rw [hfst_eq_snd]
    _ = g₂ := pullback.lift_snd g₁ g₂ hg

/-- A larger `BigFppfSite` whose cutoff is at least `B.cutoff` and contains a small set `S₀`. -/
private lemma exists_bigFppfSite_ge_containing (B : Stacks.AlgebraicGeometry.BigFppfSite.{u})
    (S₀ : Set Scheme.{u}) [Small.{u} S₀] :
    ∃ B' : Stacks.AlgebraicGeometry.BigFppfSite.{u}, B.cutoff ≤ B'.cutoff ∧ ∀ X ∈ S₀, B'.Contains X := by
  let S₁ : Set Scheme.{u} := insert (Spec (CommRingCat.of (ULift.{u} ℤ))) S₀
  have : Small.{u} S₁ := inferInstance
  obtain ⟨κ₀, _, _, _, hS₁⟩ := Stacks.AlgebraicGeometry.exists_size_cutoff S₁
  obtain ⟨κ, hle, hsl, _, hcof⟩ :=
    Stacks.Cardinal.exists_isStrongPrelimit_gt_of_lt_cof (max B.cutoff κ₀) Cardinal.aleph0
  have hκ_gt_B : B.cutoff < κ := (le_max_left _ _).trans_lt hle
  have hκ_gt_κ₀ : κ₀ < κ := (le_max_right _ _).trans_lt hle
  have hS₀ : ∀ X ∈ S₀, (Stacks.AlgebraicGeometry.Scheme.size X) < κ := fun X hX =>
    (hS₁ X (Set.mem_insert_of_mem _ hX)).trans hκ_gt_κ₀
  refine ⟨Stacks.AlgebraicGeometry.BigFppfSite.ofCutoff κ (B.aleph0_lt_cutoff.trans hκ_gt_B) hsl hcof S₀ hS₀,
    hκ_gt_B.le, hS₀⟩

/-- Pointwise presheaf quotient `T ↦ U(T)/R(T)` for an equivalence relation on `Scheme.{u}`. -/
private noncomputable def schemeQuotientPresheaf {U R : Scheme.{u}} (s t : R ⟶ U) :
    Scheme.{u}ᵒᵖ ⥤ Type u where
  obj T := Quot (fun a b : T.unop ⟶ U => ∃ r : T.unop ⟶ R, r ≫ t = a ∧ r ≫ s = b)
  map f := TypeCat.ofHom (Quot.lift
    (fun a => Quot.mk _ (f.unop ≫ a))
    (fun a b ⟨r, hrt, hrs⟩ => Quot.sound ⟨f.unop ≫ r, by simp [hrt], by simp [hrs]⟩))
  map_id T := by
    ext x
    induction x using Quot.ind with
    | _ a => change Quot.mk _ (𝟙 _ ≫ a) = Quot.mk _ a; rw [Category.id_comp]
  map_comp f g := by
    ext x
    induction x using Quot.ind with
    | _ a => change Quot.mk _ ((g.unop ≫ f.unop) ≫ a) = Quot.mk _ (g.unop ≫ (f.unop ≫ a)); rw [Category.assoc]

private noncomputable def toSchemeQuotientPresheaf {U R : Scheme.{u}} (s t : R ⟶ U) :
    yoneda.obj U ⟶ schemeQuotientPresheaf s t where
  app _ := TypeCat.ofHom (Quot.mk _)
  naturality _ _ _ := by ext _; rfl

private lemma schemeQuotientPresheaf_isPullback {U R : Scheme.{u}} (s t : R ⟶ U)
    (heq : IsEquivalenceRelation t s) :
    IsPullback (yoneda.map t) (yoneda.map s)
      (toSchemeQuotientPresheaf s t) (toSchemeQuotientPresheaf s t) := by
  let e : EquivalenceRelation t s := Classical.choice heq.nonempty_equivalenceRelation
  have hcomm : yoneda.map t ≫ toSchemeQuotientPresheaf s t =
      yoneda.map s ≫ toSchemeQuotientPresheaf s t := by
    ext T r
    exact Quot.sound ⟨r, rfl, rfl⟩
  let c : PullbackCone (toSchemeQuotientPresheaf s t) (toSchemeQuotientPresheaf s t) :=
    PullbackCone.mk (yoneda.map t) (yoneda.map s) hcomm
  refine IsPullback.of_isLimit (c := c) (evaluationJointlyReflectsLimits c fun T => ?_)
  let ct : PullbackCone ((toSchemeQuotientPresheaf s t).app T)
      ((toSchemeQuotientPresheaf s t).app T) :=
    PullbackCone.mk ((yoneda.map t).app T) ((yoneda.map s).app T) (congr_app hcomm T)
  have hct : IsLimit ct := by
    apply (PullbackCone.isLimitEquivBijective ct).invFun
    constructor
    · intro a b hab
      exact e.right_cancellation a b
        (congrArg (fun x => x.val.1) hab) (congrArg (fun x => x.val.2) hab)
    · rintro ⟨⟨a, b⟩, hab⟩
      have hRelEq : _root_.Equivalence (fun x y : T.unop ⟶ U => ∃ r : T.unop ⟶ R, r ≫ t = x ∧ r ≫ s = y) :=
        { refl := fun x => ⟨x ≫ e.r, by simp [e.reflexivity₁], by simp [e.reflexivity₂]⟩
          symm := fun ⟨r, hrt, hrs⟩ =>
            ⟨r ≫ e.s, by simp [e.symmetry₁, hrs], by simp [e.symmetry₂, hrt]⟩
          trans := fun ⟨r₁, h1t, h1s⟩ ⟨r₂, h2t, h2s⟩ =>
            ⟨PullbackCone.IsLimit.lift e.isLimit r₁ r₂ (by rw [h1s, h2t]) ≫ e.t,
              by simp [Category.assoc, e.transitivity₁, h1t],
              by simp [Category.assoc, e.transitivity₂, h2s]⟩ }
      have hquot : Relation.EqvGen
          (fun x y : T.unop ⟶ U => ∃ r : T.unop ⟶ R, r ≫ t = x ∧ r ≫ s = y) a b :=
        Quot.eqvGen_exact hab
      have hrel : ∃ r : T.unop ⟶ R, r ≫ t = a ∧ r ≫ s = b := by
        clear hab
        induction hquot with
        | rel _ _ h => exact h
        | refl x => exact hRelEq.refl x
        | symm _ _ _ ih => exact hRelEq.symm ih
        | trans _ _ _ _ _ ih1 ih2 => exact hRelEq.trans ih1 ih2
      obtain ⟨r, hrt, hrs⟩ := hrel
      exact ⟨r, Subtype.ext (Prod.ext hrt hrs)⟩
  exact (IsLimit.equivOfNatIsoOfIso
    (cospanCompIso ((evaluation Scheme.{u}ᵒᵖ (Type u)).obj T)
      (toSchemeQuotientPresheaf s t) (toSchemeQuotientPresheaf s t))
    (((evaluation Scheme.{u}ᵒᵖ (Type u)).obj T).mapCone c) ct
    (PullbackCone.ext (Iso.refl _)
      (by change (yoneda.map t).app T = 𝟙 _ ≫ (yoneda.map t).app T; simp)
      (by change (yoneda.map s).app T = 𝟙 _ ≫ (yoneda.map s).app T; simp))).symm hct

/-- Helper: in a pullback square whose left vertical map is `diag F`, the right vertical map
`yoneda.map d` is a monomorphism, hence `d` is a monomorphism. -/
private lemma mono_of_isPullback_diag {C : Type*} [Category.{u} C]
    {F : Cᵒᵖ ⥤ Type u} {D T : C} {d : D ⟶ T} {a : yoneda.obj D ⟶ F} {g : yoneda.obj T ⟶ F ⨯ F}
    (hpb : IsPullback a (yoneda.map d) (diag F) g) : Mono d := by
  have : Mono (yoneda.map d) := ⟨fun {X} f₁ f₂ hf =>
    hpb.hom_ext
      (by
        rw [← cancel_mono (diag F), Category.assoc, Category.assoc, hpb.w,
          ← Category.assoc, hf, Category.assoc])
      hf⟩
  exact Functor.mono_of_mono_map yoneda inferInstance

/-- Pure-Mathlib statement of Stacks 02WW on all `Scheme.{u}`: every étale equivalence relation
`(s, t) : R ⇉ U` of schemes has an algebraic-space quotient `Q : Scheme.{u}ᵒᵖ ⥤ Type u` with
étale surjective atlas `q : yoneda.obj U ⟶ Q` and kernel pair `(t, s)`. -/
public theorem etaleEquivRel_quotientGeneral_mathlib {U R : Scheme.{u}} (s t : R ⟶ U)
    (hEq : IsEquivalenceRelation t s) (hEtS : Etale s) (hEtT : Etale t) :
    ∃ (Q : Scheme.{u}ᵒᵖ ⥤ Type u) (q : yoneda.obj U ⟶ Q),
      Presheaf.IsSheaf Scheme.fppfTopology.{u} Q ∧
      yoneda.relativelyRepresentable (diag Q) ∧
      MorphismProperty.presheaf @Etale.{u} q ∧
      MorphismProperty.presheaf @Surjective.{u} q ∧
      IsPullback (yoneda.map t) (yoneda.map s) q q := by
  classical
  let Z : Scheme.{u} := ⊤_ Scheme.{u}
  let H_all := (Functor.whiskeringRight Scheme.{u}ᵒᵖ (Type u) (Type (u + 1))).obj
    uliftFunctor.{u + 1, u}
  have : H_all.Full := inferInstance
  have : H_all.Faithful := inferInstance
  let Pbig : Scheme.{u}ᵒᵖ ⥤ Type (u + 1) := schemeQuotientPresheaf s t ⋙ uliftFunctor.{u + 1, u}
  let Fbig : Sheaf Scheme.fppfTopology.{u} (Type (u + 1)) :=
    (presheafToSheaf Scheme.fppfTopology.{u} (Type (u + 1))).obj Pbig
  let πpre : uliftYoneda.{u + 1}.obj U ⟶ Pbig :=
    Functor.whiskerRight (toSchemeQuotientPresheaf s t) uliftFunctor.{u + 1, u}
  let πbig_hom : uliftYoneda.{u + 1}.obj U ⟶ Fbig.obj :=
    πpre ≫ toSheafify Scheme.fppfTopology.{u} Pbig
  have hkp_big : IsPullback (uliftYoneda.{u + 1}.map t) (uliftYoneda.{u + 1}.map s)
      πbig_hom πbig_hom := by
    have hp := (schemeQuotientPresheaf_isPullback s t hEq).map H_all
    have hf := (hp.map (presheafToSheaf Scheme.fppfTopology.{u} (Type (u + 1)))).map
      (sheafToPresheaf Scheme.fppfTopology.{u} (Type (u + 1)))
    have hSheafU : Presheaf.IsSheaf Scheme.fppfTopology.{u} (uliftYoneda.{u + 1}.obj U) :=
      (Scheme.fppfTopology.{u}.uliftYoneda.{u + 1}.obj U).property
    have hSheafR : Presheaf.IsSheaf Scheme.fppfTopology.{u} (uliftYoneda.{u + 1}.obj R) :=
      (Scheme.fppfTopology.{u}.uliftYoneda.{u + 1}.obj R).property
    let iR := isoSheafify Scheme.fppfTopology.{u} hSheafR
    let iU := isoSheafify Scheme.fppfTopology.{u} hSheafU
    exact hf.of_iso' iR iU iU (Iso.refl _)
      (toSheafify_naturality Scheme.fppfTopology.{u} _).symm
      (toSheafify_naturality Scheme.fppfTopology.{u} _).symm
      (toSheafify_naturality Scheme.fppfTopology.{u} _).symm
      (toSheafify_naturality Scheme.fppfTopology.{u} _).symm
  have hπ_ls : Presheaf.IsLocallySurjective Scheme.fppfTopology.{u} πbig_hom := by
    have : Presheaf.IsLocallySurjective Scheme.fppfTopology.{u} πpre := by
      constructor
      intro T x
      obtain ⟨q⟩ := x
      induction q using Quot.ind with
      | _ a =>
        refine Scheme.fppfTopology.{u}.superset_covering ?_ (Scheme.fppfTopology.{u}.top_mem T)
        intro W g _
        exact ⟨ULift.up (g ≫ a), rfl⟩
    have : Presheaf.IsLocallySurjective Scheme.fppfTopology.{u}
        (toSheafify Scheme.fppfTopology.{u} Pbig) := inferInstance
    exact Presheaf.isLocallySurjective_comp Scheme.fppfTopology.{u} πpre
      (toSheafify Scheme.fppfTopology.{u} Pbig)
  -- Helper: given any `B` containing `Z, U, R`, compare `ι.op ⋙ Fbig.obj` with Stacks 02WW on `B`.
  have hSite : ∀ (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hZ : B.Contains Z) (hU : B.Contains U) (hR : B.Contains R),
      let ι := Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Z hZ
      let U_B : Stacks.AlgebraicGeometry.BigFppfOver B Z hZ :=
        Over.mk (B.inclusion.preimage (X := B.obj hU) (Y := B.obj hZ) (terminal.from U))
      let R_B : Stacks.AlgebraicGeometry.BigFppfOver B Z hZ :=
        Over.mk (B.inclusion.preimage (X := B.obj hR) (Y := B.obj hZ) (terminal.from R))
      let s_B : R_B ⟶ U_B :=
        Over.homMk (B.inclusion.preimage (X := B.obj hR) (Y := B.obj hU) s)
          (B.inclusion.map_injective (terminal.hom_ext _ _))
      let t_B : R_B ⟶ U_B :=
        Over.homMk (B.inclusion.preimage (X := B.obj hR) (Y := B.obj hU) t)
          (B.inclusion.map_injective (terminal.hom_ext _ _))
      ∃ (Q_B : (Stacks.AlgebraicGeometry.BigFppfOver B Z hZ)ᵒᵖ ⥤ Type u)
        (q_B : yoneda.obj U_B ⟶ Q_B)
        (e_B : ι.op ⋙ Fbig.obj ≅ Q_B ⋙ uliftFunctor.{u + 1, u}),
        Stacks.AlgebraicGeometry.IsAlgebraicSpace B Z hZ Q_B ∧
        (MorphismProperty.presheaf (MorphismProperty.inverseImage
          (@Etale.{u} : MorphismProperty Scheme.{u}) ι)) q_B ∧
        (MorphismProperty.presheaf (MorphismProperty.inverseImage
          (@Surjective.{u} : MorphismProperty Scheme.{u}) ι)) q_B ∧
        ∀ (X : Stacks.AlgebraicGeometry.BigFppfOver B Z hZ) (f : X ⟶ U_B),
          e_B.hom.app (op X) (πbig_hom.app (op (ι.obj X)) (ULift.up (ι.map f))) =
            ULift.up (q_B.app (op X) f) := by
    intro B hZ hU hR
    dsimp only
    let ι := Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Z hZ
    let J_B := Stacks.AlgebraicGeometry.BigFppfOver.topology B Z hZ
    have : ι.Full := bigFppfOver_terminal_toScheme_full B hZ
    have : ι.Faithful := bigFppfOver_terminal_toScheme_faithful B hZ
    have : ι.IsContinuous J_B Scheme.fppfTopology.{u} :=
      StacksBridge.bigFppfOver_toScheme_isContinuous_fppf B Z hZ
    have : ι.IsCocontinuous J_B Scheme.fppfTopology.{u} :=
      StacksBridge.bigFppfOver_toScheme_isCocontinuous_fppf B Z hZ
    have : HasSheafify J_B (Type (u + 1)) :=
      hasSheafifyEssentiallySmallSite.{_, _, _, _, u + 1} J_B _
    let U_B : Stacks.AlgebraicGeometry.BigFppfOver B Z hZ :=
      Over.mk (B.inclusion.preimage (X := B.obj hU) (Y := B.obj hZ) (terminal.from U))
    let R_B : Stacks.AlgebraicGeometry.BigFppfOver B Z hZ :=
      Over.mk (B.inclusion.preimage (X := B.obj hR) (Y := B.obj hZ) (terminal.from R))
    let s_B : R_B ⟶ U_B :=
      Over.homMk (B.inclusion.preimage (X := B.obj hR) (Y := B.obj hU) s)
        (B.inclusion.map_injective (terminal.hom_ext _ _))
    let t_B : R_B ⟶ U_B :=
      Over.homMk (B.inclusion.preimage (X := B.obj hR) (Y := B.obj hU) t)
        (B.inclusion.map_injective (terminal.hom_ext _ _))
    have hs_map : ι.map s_B = s := B.inclusion.map_preimage (X := B.obj hR) (Y := B.obj hU) s
    have ht_map : ι.map t_B = t := B.inclusion.map_preimage (X := B.obj hR) (Y := B.obj hU) t
    have hEtRel : Stacks.Groupoids.IsEtaleEquivalenceRelation
        (Stacks.AlgebraicGeometry.Space.relation B Z hZ s_B t_B) := by
      let j := Stacks.AlgebraicGeometry.Space.relation B Z hZ s_B t_B
      have hj_src : j.source = (Over.post B.inclusion).map s_B := prod.lift_snd _ _
      have hj_tgt : j.target = (Over.post B.inclusion).map t_B := prod.lift_fst _ _
      have hsrc : j.source.left = s := by
        rw [hj_src]; exact hs_map
      have htgt : j.target.left = t := by
        rw [hj_tgt]; exact ht_map
      have : Etale j.source.left := by rw [hsrc]; exact hEtS
      have : Etale j.target.left := by rw [htgt]; exact hEtT
      have : IsEquivalenceRelation j.target j.source := by
        let e0 : EquivalenceRelation t s := Classical.choice hEq.nonempty_equivalenceRelation
        have hOverEq : ∀ {A C : Over Z} (f g : A ⟶ C), f.left = g.left → f = g :=
          fun _ _ h => Over.OverMorphism.ext h
        let cOver : PullbackCone j.source j.target :=
          PullbackCone.mk
            (Over.homMk (U := Over.mk (terminal.from e0.c.pt))
              (V := (Over.post B.inclusion).obj R_B) e0.c.fst (terminal.hom_ext _ _))
            (Over.homMk (U := Over.mk (terminal.from e0.c.pt))
              (V := (Over.post B.inclusion).obj R_B) e0.c.snd (terminal.hom_ext _ _))
            (hOverEq _ _ (by
              show e0.c.fst ≫ j.source.left = e0.c.snd ≫ j.target.left
              rw [hsrc, htgt]
              exact e0.c.condition))
        have hcOver_lim : IsLimit cOver :=
          PullbackCone.IsLimit.mk cOver.condition
            (fun s' => Over.homMk
              (U := s'.pt) (V := Over.mk (terminal.from e0.c.pt))
              (PullbackCone.IsLimit.lift e0.isLimit s'.fst.left s'.snd.left
                (by
                  have h := congrArg CommaMorphism.left s'.condition
                  change s'.fst.left ≫ j.source.left = s'.snd.left ≫ j.target.left at h
                  rwa [hsrc, htgt] at h))
              (terminal.hom_ext _ _))
            (fun s' => hOverEq _ _ (PullbackCone.IsLimit.lift_fst e0.isLimit _ _ _))
            (fun s' => hOverEq _ _ (PullbackCone.IsLimit.lift_snd e0.isLimit _ _ _))
            (fun s' m hm1 hm2 => hOverEq _ _ (PullbackCone.IsLimit.hom_ext e0.isLimit
              ((congrArg CommaMorphism.left hm1).trans
                (PullbackCone.IsLimit.lift_fst e0.isLimit _ _ _).symm)
              ((congrArg CommaMorphism.left hm2).trans
                (PullbackCone.IsLimit.lift_snd e0.isLimit _ _ _).symm)))
        let e : EquivalenceRelation j.target j.source :=
          { r := Over.homMk (U := (Over.post B.inclusion).obj U_B)
              (V := (Over.post B.inclusion).obj R_B) e0.r (terminal.hom_ext _ _)
            reflexivity₁ := hOverEq _ _ (by
              show e0.r ≫ j.target.left = 𝟙 U
              rw [htgt]; exact e0.reflexivity₁)
            reflexivity₂ := hOverEq _ _ (by
              show e0.r ≫ j.source.left = 𝟙 U
              rw [hsrc]; exact e0.reflexivity₂)
            s := Over.homMk (U := (Over.post B.inclusion).obj R_B)
              (V := (Over.post B.inclusion).obj R_B) e0.s (terminal.hom_ext _ _)
            symmetry₁ := hOverEq _ _ (by
              show e0.s ≫ j.target.left = j.source.left
              rw [htgt, hsrc]; exact e0.symmetry₁)
            symmetry₂ := hOverEq _ _ (by
              show e0.s ≫ j.source.left = j.target.left
              rw [htgt, hsrc]; exact e0.symmetry₂)
            c := cOver
            isLimit := hcOver_lim
            t := Over.homMk (U := cOver.pt) (V := (Over.post B.inclusion).obj R_B)
              e0.t (terminal.hom_ext _ _)
            transitivity₁ := hOverEq _ _ (by
              show e0.t ≫ j.target.left = e0.c.fst ≫ j.target.left
              rw [htgt]; exact e0.transitivity₁)
            transitivity₂ := hOverEq _ _ (by
              show e0.t ≫ j.source.left = e0.c.snd ≫ j.source.left
              rw [hsrc]; exact e0.transitivity₂)
            right_cancellation := fun {T} a b ht_eq hs_eq =>
              hOverEq a b (e0.right_cancellation a.left b.left
                (by
                  have h := congrArg CommaMorphism.left ht_eq
                  change a.left ≫ j.target.left = b.left ≫ j.target.left at h
                  rwa [htgt] at h)
                (by
                  have h := congrArg CommaMorphism.left hs_eq
                  change a.left ≫ j.source.left = b.left ≫ j.source.left at h
                  rwa [hsrc] at h)) }
        exact ⟨⟨e⟩⟩
      exact {}
    let Q_B_sh := Stacks.Groupoids.quotientSheaf.{u} J_B (Over.post B.inclusion)
      (Stacks.AlgebraicGeometry.Space.relation B Z hZ s_B t_B)
    let Q_B := Q_B_sh.obj
    let q_B : yoneda.obj U_B ⟶ Q_B := Stacks.AlgebraicGeometry.Space.quotientMap B Z hZ s_B t_B
    have hAlg_B : Stacks.AlgebraicGeometry.IsAlgebraicSpace B Z hZ Q_B :=
      Stacks.AlgebraicGeometry.Space.isAlgebraicSpace_quotient_unconditional B Z hZ s_B t_B
    have hEt_B := Stacks.AlgebraicGeometry.Space.quotientMap_etale_unconditional B Z hZ s_B t_B
    have hSurj_B := Stacks.AlgebraicGeometry.Space.quotientMap_surjective_unconditional B Z hZ s_B t_B
    have hPb_B : IsPullback (yoneda.map t_B) (yoneda.map s_B) q_B q_B :=
      Stacks.AlgebraicGeometry.Space.quotientMap_isPullback B Z hZ s_B t_B
    let G₁ : Sheaf J_B (Type (u + 1)) :=
      ⟨ι.op ⋙ Fbig.obj,
        ι.op_comp_isSheaf_of_isSheaf J_B Scheme.fppfTopology.{u} Fbig.obj Fbig.property⟩
    let G₂ : Sheaf J_B (Type (u + 1)) :=
      ⟨Q_B ⋙ uliftFunctor.{u + 1, u},
        (isSheaf_iff_isSheaf_of_type J_B _).2
          ((Presieve.isSheaf_comp_uliftFunctor_iff _).2
            ((isSheaf_iff_isSheaf_of_type J_B _).1 Q_B_sh.property))⟩
    let hι : ι.FullyFaithful := Functor.FullyFaithful.ofFullyFaithful ι
    let mkYonIso (A : Stacks.AlgebraicGeometry.BigFppfOver B Z hZ) :
        uliftYoneda.{u + 1}.obj A ≅ ι.op ⋙ uliftYoneda.{u + 1}.obj (ι.obj A) :=
      NatIso.ofComponents
        (fun X => Equiv.toIso (Equiv.ulift.trans (hι.homEquiv.trans Equiv.ulift.symm)))
        (fun {X Y} g => by
          ext ⟨f⟩
          change ULift.up (ι.map (g.unop ≫ f)) = ULift.up (ι.map g.unop ≫ ι.map f)
          rw [Functor.map_comp])
    let eU := mkYonIso U_B
    let eR := mkYonIso R_B
    let p₁ : J_B.uliftYoneda.{u + 1}.obj U_B ⟶ G₁ :=
      ObjectProperty.homMk (eU.hom ≫ Functor.whiskerLeft ι.op πbig_hom)
    let p₂ : J_B.uliftYoneda.{u + 1}.obj U_B ⟶ G₂ :=
      ObjectProperty.homMk (Functor.whiskerRight q_B uliftFunctor.{u + 1, u})
    have hp₁_epi : Epi p₁ := by
      rw [← Sheaf.isLocallySurjective_iff_epi]
      change Presheaf.IsLocallySurjective J_B (eU.hom ≫ Functor.whiskerLeft ι.op πbig_hom)
      have := hπ_ls
      have : Presheaf.IsLocallySurjective J_B (Functor.whiskerLeft ι.op πbig_hom) := by
        constructor
        intro X y
        have hmem := hπ_ls.imageSieve_mem y
        have hlift := Functor.IsCocontinuous.cover_lift (G := ι) (J := J_B)
          (K := Scheme.fppfTopology.{u}) hmem
        refine J_B.superset_covering ?_ hlift
        intro W g hg
        exact hg
      exact Presheaf.isLocallySurjective_comp J_B eU.hom (Functor.whiskerLeft ι.op πbig_hom)
    have hp₂_epi : Epi p₂ := by
      rw [← Sheaf.isLocallySurjective_iff_epi]
      change Presheaf.IsLocallySurjective J_B (Functor.whiskerRight q_B uliftFunctor.{u + 1, u})
      constructor
      intro X y
      obtain ⟨y₀⟩ := y
      let gy : yoneda.obj X ⟶ Q_B := yonedaEquiv.symm y₀
      obtain ⟨P, p_snd, p_fst, hpbP⟩ := hEt_B.1 gy
      have hEt_p : Etale (ι.map p_snd) := hEt_B.2 gy p_fst p_snd hpbP
      have hSurj_p : Surjective (ι.map p_snd) := hSurj_B.2 gy p_fst p_snd hpbP
      have hCov : Sieve.generate (Presieve.singleton (ι.map p_snd)) ∈
          Scheme.fppfTopology.{u} (ι.obj X) :=
        Precoverage.generate_mem_toGrothendieck
          (Scheme.Hom.singleton_mem_fppfPrecoverage (ι.map p_snd))
      have hCovB : (Sieve.generate (Presieve.singleton (ι.map p_snd))).functorPullback ι ∈
          J_B X :=
        Functor.IsCocontinuous.cover_lift (G := ι) (J := J_B) (K := Scheme.fppfTopology.{u}) hCov
      refine J_B.superset_covering ?_ hCovB
      rintro W g ⟨_, l, _, ⟨⟩, hgl⟩
      let lB : W ⟶ P := hι.preimage l
      have hlB : lB ≫ p_snd = g := hι.map_injective (by simpa [lB] using hgl)
      refine ⟨ULift.up (yonedaEquiv (yoneda.map lB ≫ p_fst)), ?_⟩
      apply congrArg ULift.up
      have hw := congrArg (fun φ => (φ.app (op W)) (𝟙 W)) (congrArg (yoneda.map lB ≫ ·) hpbP.w)
      simp only [NatTrans.comp_app] at hw
      change q_B.app (op W) (yonedaEquiv (yoneda.map lB ≫ p_fst)) = Q_B.map g.op y₀
      rw [← hlB]
      simpa [gy, yonedaEquiv] using hw
    have hp₁_kp : IsKernelPair p₁ (J_B.uliftYoneda.{u + 1}.map t_B)
        (J_B.uliftYoneda.{u + 1}.map s_B) := by
      have hkp_w := hkp_big.map ((Functor.whiskeringLeft _ _ _).obj ι.op)
      have ht_comm : eR.hom ≫ Functor.whiskerLeft ι.op (uliftYoneda.{u + 1}.map t) =
          uliftYoneda.{u + 1}.map t_B ≫ eU.hom := by
        ext W ⟨f⟩
        change ULift.up (ι.map f ≫ t) = ULift.up (ι.map (f ≫ t_B))
        rw [Functor.map_comp, ht_map]
      have hs_comm : eR.hom ≫ Functor.whiskerLeft ι.op (uliftYoneda.{u + 1}.map s) =
          uliftYoneda.{u + 1}.map s_B ≫ eU.hom := by
        ext W ⟨f⟩
        change ULift.up (ι.map f ≫ s) = ULift.up (ι.map (f ≫ s_B))
        rw [Functor.map_comp, hs_map]
      have hkp_p₁_pre : IsPullback (uliftYoneda.{u + 1}.map t_B) (uliftYoneda.{u + 1}.map s_B)
          p₁.hom p₁.hom :=
        hkp_w.of_iso' eR eU eU (Iso.refl _)
          ht_comm hs_comm (Category.comp_id _).symm (Category.comp_id _).symm
      have hcomm : J_B.uliftYoneda.{u + 1}.map t_B ≫ p₁ = J_B.uliftYoneda.{u + 1}.map s_B ≫ p₁ := by
        ext1; exact hkp_p₁_pre.w
      exact hkp_p₁_pre.of_map (sheafToPresheaf J_B (Type (u + 1))) hcomm
    have hp₂_kp : IsKernelPair p₂ (J_B.uliftYoneda.{u + 1}.map t_B)
        (J_B.uliftYoneda.{u + 1}.map s_B) := by
      let H := (Functor.whiskeringRight (Stacks.AlgebraicGeometry.BigFppfOver B Z hZ)ᵒᵖ (Type u) (Type (u + 1))).obj
        uliftFunctor.{u + 1, u}
      have hkp_p₂_pre : IsPullback (uliftYoneda.{u + 1}.map t_B) (uliftYoneda.{u + 1}.map s_B)
          p₂.hom p₂.hom := hPb_B.map H
      have hcomm : J_B.uliftYoneda.{u + 1}.map t_B ≫ p₂ = J_B.uliftYoneda.{u + 1}.map s_B ≫ p₂ := by
        ext1; exact hkp_p₂_pre.w
      exact hkp_p₂_pre.of_map (sheafToPresheaf J_B (Type (u + 1))) hcomm
    have := IsRegularEpiCategory.regularEpiOfEpi p₁
    have := IsRegularEpiCategory.regularEpiOfEpi p₂
    let hc₁ : IsColimit (Cofork.ofπ p₁ hp₁_kp.w) :=
      isColimitCoforkOfEffectiveEpi p₁ _ hp₁_kp.isLimit
    let hc₂ : IsColimit (Cofork.ofπ p₂ hp₂_kp.w) :=
      isColimitCoforkOfEffectiveEpi p₂ _ hp₂_kp.isLimit
    let iso12 : G₁ ≅ G₂ := IsColimit.coconePointUniqueUpToIso hc₁ hc₂
    have hp₁_iso12 : p₁ ≫ iso12.hom = p₂ :=
      IsColimit.comp_coconePointUniqueUpToIso_hom hc₁ hc₂ WalkingParallelPair.one
    refine ⟨Q_B, q_B, (sheafToPresheaf J_B (Type (u + 1))).mapIso iso12, hAlg_B, hEt_B, hSurj_B, ?_⟩
    intro X f
    have h := congrArg (fun φ => φ.hom.app (op X) (ULift.up f)) hp₁_iso12
    exact h
  -- Step 1: Shrink `Fbig` to a `Type u`-valued fppf sheaf `Q`.
  have hSmall : ∀ T : Scheme.{u}ᵒᵖ, Small.{u} (Fbig.obj.obj T) := by
    intro T
    obtain ⟨B, hB⟩ := Stacks.AlgebraicGeometry.BigFppfSite.exists_containing ({Z, U, R, T.unop} : Set Scheme.{u})
    have hZ : B.Contains Z := hB Z (by simp)
    have hU : B.Contains U := hB U (by simp)
    have hR : B.Contains R := hB R (by simp)
    have hT : B.Contains T.unop := hB T.unop (by simp)
    obtain ⟨Q_B, _, e_B, -, -, -, -⟩ := hSite B hZ hU hR
    let T_B : Stacks.AlgebraicGeometry.BigFppfOver B Z hZ :=
      Over.mk (B.inclusion.preimage (X := B.obj hT) (Y := B.obj hZ) (terminal.from T.unop))
    have eT : Fbig.obj.obj T ≃ Q_B.obj (op T_B) :=
      ((e_B.app (op T_B)).toEquiv).trans Equiv.ulift
    exact small_of_injective eT.injective
  let _ := hSmall
  let Q : Scheme.{u}ᵒᵖ ⥤ Type u :=
    { obj := fun T => Shrink.{u} (Fbig.obj.obj T)
      map := fun f => TypeCat.ofHom (fun x => equivShrink _ (Fbig.obj.map f ((equivShrink _).symm x)))
      map_id := fun T => by ext x; simp
      map_comp := fun f g => by ext x; simp }
  let eQ : Q ⋙ uliftFunctor.{u + 1, u} ≅ Fbig.obj :=
    NatIso.ofComponents
      (fun T => Equiv.toIso (Equiv.ulift.trans (equivShrink (Fbig.obj.obj T)).symm))
      (fun {T₁ T₂} f => by ext ⟨x⟩; simp [Q])
  have hQ_sheaf : Presheaf.IsSheaf Scheme.fppfTopology.{u} Q := by
    rw [isSheaf_iff_isSheaf_of_type]
    exact (Presieve.isSheaf_comp_uliftFunctor_iff Scheme.fppfTopology.{u}).1
      (Presieve.isSheaf_iso Scheme.fppfTopology.{u} eQ.symm
        ((isSheaf_iff_isSheaf_of_type Scheme.fppfTopology.{u} _).1 Fbig.property))
  let q : yoneda.obj U ⟶ Q := H_all.preimage (πbig_hom ≫ eQ.inv)
  have hq_ulift : H_all.map q = πbig_hom ≫ eQ.inv := H_all.map_preimage _
  have hq_kp : IsPullback (yoneda.map t) (yoneda.map s) q q := by
    have hkp_H : IsPullback (H_all.map (yoneda.map t)) (H_all.map (yoneda.map s))
        (H_all.map q) (H_all.map q) := by
      rw [hq_ulift]
      exact hkp_big.of_iso' (Iso.refl _) (Iso.refl _) (Iso.refl _) eQ
        (by ext W ⟨f⟩; rfl) (by ext W ⟨f⟩; rfl) (by simp) (by simp)
    have hcomm : yoneda.map t ≫ q = yoneda.map s ≫ q :=
      H_all.map_injective (by simpa [Functor.map_comp] using hkp_H.w)
    exact hkp_H.of_map H_all hcomm
  -- Descend `e_B` to `Type u`: `eQ_B : ι.op ⋙ Q ≅ Q_B`.
  have hSiteQ : ∀ (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hZ : B.Contains Z) (hU : B.Contains U) (hR : B.Contains R),
      let ι := Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Z hZ
      let U_B : Stacks.AlgebraicGeometry.BigFppfOver B Z hZ :=
        Over.mk (B.inclusion.preimage (X := B.obj hU) (Y := B.obj hZ) (terminal.from U))
      ∃ (Q_B : (Stacks.AlgebraicGeometry.BigFppfOver B Z hZ)ᵒᵖ ⥤ Type u)
        (q_B : yoneda.obj U_B ⟶ Q_B)
        (eQ_B : ι.op ⋙ Q ≅ Q_B),
        Stacks.AlgebraicGeometry.IsAlgebraicSpace B Z hZ Q_B ∧
        (MorphismProperty.presheaf (MorphismProperty.inverseImage
          (@Etale.{u} : MorphismProperty Scheme.{u}) ι)) q_B ∧
        (MorphismProperty.presheaf (MorphismProperty.inverseImage
          (@Surjective.{u} : MorphismProperty Scheme.{u}) ι)) q_B ∧
        ∀ (X : Stacks.AlgebraicGeometry.BigFppfOver B Z hZ) (f : X ⟶ U_B),
          eQ_B.hom.app (op X) (q.app (op (ι.obj X)) (ι.map f)) = q_B.app (op X) f := by
    intro B hZ hU hR
    dsimp only
    let ι := Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Z hZ
    obtain ⟨Q_B, q_B, e_B, hAlg_B, hEt_B, hSurj_B, hcompat⟩ := hSite B hZ hU hR
    let H_B := (Functor.whiskeringRight (Stacks.AlgebraicGeometry.BigFppfOver B Z hZ)ᵒᵖ (Type u) (Type (u + 1))).obj
      uliftFunctor.{u + 1, u}
    have : H_B.Full := inferInstance
    have : H_B.Faithful := inferInstance
    let e_total : H_B.obj (ι.op ⋙ Q) ≅ H_B.obj Q_B :=
      Functor.isoWhiskerLeft ι.op eQ ≪≫ e_B
    let eQ_B : ι.op ⋙ Q ≅ Q_B :=
      (Functor.FullyFaithful.ofFullyFaithful H_B).preimageIso e_total
    refine ⟨Q_B, q_B, eQ_B, hAlg_B, hEt_B, hSurj_B, fun X f => ?_⟩
    apply ULift.up.inj
    have h1 : ULift.up (eQ_B.hom.app (op X) (q.app (op (ι.obj X)) (ι.map f))) =
        e_total.hom.app (op X) (ULift.up (q.app (op (ι.obj X)) (ι.map f))) := by
      have hm : H_B.map eQ_B.hom = e_total.hom :=
        (Functor.FullyFaithful.ofFullyFaithful H_B).map_preimage e_total.hom
      exact congrArg (fun φ => φ.app (op X) (ULift.up (q.app (op (ι.obj X)) (ι.map f)))) hm
    have h2 : (eQ.hom.app (op (ι.obj X))) (ULift.up (q.app (op (ι.obj X)) (ι.map f))) =
        πbig_hom.app (op (ι.obj X)) (ULift.up (ι.map f)) := by
      have hq' := congrArg (fun φ => φ.app (op (ι.obj X)) (ULift.up (ι.map f))) hq_ulift
      have hq'' := congrArg (eQ.hom.app (op (ι.obj X))) hq'
      have hc : (eQ.hom.app (op (ι.obj X))) ((eQ.inv.app (op (ι.obj X)))
          (πbig_hom.app (op (ι.obj X)) (ULift.up (ι.map f)))) =
          πbig_hom.app (op (ι.obj X)) (ULift.up (ι.map f)) :=
        congrArg (fun φ => φ (πbig_hom.app (op (ι.obj X)) (ULift.up (ι.map f))))
          (congr_app eQ.inv_hom_id (op (ι.obj X)))
      exact hq''.trans hc
    calc
      ULift.up (eQ_B.hom.app (op X) (q.app (op (ι.obj X)) (ι.map f)))
          = e_total.hom.app (op X) (ULift.up (q.app (op (ι.obj X)) (ι.map f))) := h1
      _ = e_B.hom.app (op X)
            (eQ.hom.app (op (ι.obj X)) (ULift.up (q.app (op (ι.obj X)) (ι.map f)))) := rfl
      _ = e_B.hom.app (op X) (πbig_hom.app (op (ι.obj X)) (ULift.up (ι.map f))) := by rw [h2]
      _ = ULift.up (q_B.app (op X) f) := hcompat X f
  have isPullback_of_bijective :
      ∀ {P₁ X₁ Y₁ Z₁ : Scheme.{u}ᵒᵖ ⥤ Type u}
        {fst : P₁ ⟶ X₁} {snd : P₁ ⟶ Y₁} {f : X₁ ⟶ Z₁} {g : Y₁ ⟶ Z₁}
        (w : fst ≫ f = snd ≫ g),
        (∀ W : Scheme.{u},
          Function.Bijective (fun (p : P₁.obj (op W)) =>
            (⟨(fst.app (op W) p, snd.app (op W) p),
              congrArg (fun φ => φ.app (op W) p) w⟩ :
              { xy : X₁.obj (op W) × Y₁.obj (op W) //
                f.app (op W) xy.1 = g.app (op W) xy.2 }))) →
        IsPullback fst snd f g := by
    intro P₁ X₁ Y₁ Z₁ fst snd f g w hbij
    let c : PullbackCone f g := PullbackCone.mk fst snd w
    refine IsPullback.of_isLimit (c := c) (evaluationJointlyReflectsLimits c fun W => ?_)
    let ct : PullbackCone (f.app W) (g.app W) :=
      PullbackCone.mk (fst.app W) (snd.app W) (congr_app w W)
    have hct : IsLimit ct := (PullbackCone.isLimitEquivBijective ct).invFun (hbij W.unop)
    exact (IsLimit.equivOfNatIsoOfIso
      (cospanCompIso ((evaluation Scheme.{u}ᵒᵖ (Type u)).obj W) f g)
      (((evaluation Scheme.{u}ᵒᵖ (Type u)).obj W).mapCone c) ct
      (PullbackCone.ext (Iso.refl _)
        (by change fst.app W = 𝟙 _ ≫ fst.app W; simp)
        (by change snd.app W = 𝟙 _ ≫ snd.app W; simp))).symm hct
  -- Step 2: `yoneda.relativelyRepresentable (diag Q)`.
  have hDiag : yoneda.relativelyRepresentable (diag Q) := by
    intro T g
    obtain ⟨B, hB⟩ := Stacks.AlgebraicGeometry.BigFppfSite.exists_containing ({Z, U, R, T} : Set Scheme.{u})
    have hZ : B.Contains Z := hB Z (by simp)
    have hU : B.Contains U := hB U (by simp)
    have hR : B.Contains R := hB R (by simp)
    have hT : B.Contains T := hB T (by simp)
    let ι := Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Z hZ
    have : ι.Full := bigFppfOver_terminal_toScheme_full B hZ
    have : ι.Faithful := bigFppfOver_terminal_toScheme_faithful B hZ
    let hι := Functor.FullyFaithful.ofFullyFaithful ι
    obtain ⟨Q_B, _, eQ_B, hAlg_B, -, -, -⟩ := hSiteQ B hZ hU hR
    let T_B : Stacks.AlgebraicGeometry.BigFppfOver B Z hZ :=
      Over.mk (B.inclusion.preimage (X := B.obj hT) (Y := B.obj hZ) (terminal.from T))
    let y₁ : Q.obj (op T) := (g ≫ Limits.prod.fst).app (op T) (𝟙 T)
    let y₂ : Q.obj (op T) := (g ≫ Limits.prod.snd).app (op T) (𝟙 T)
    let g_B : yoneda.obj T_B ⟶ Q_B ⨯ Q_B :=
      Limits.prod.lift
        (yonedaEquiv.symm (eQ_B.hom.app (op T_B) y₁))
        (yonedaEquiv.symm (eQ_B.hom.app (op T_B) y₂))
    obtain ⟨D_B, d_B, a_B, hpbD_B⟩ := hAlg_B.diagonal_representable g_B
    let D : Scheme.{u} := ι.obj D_B
    let d : D ⟶ T := ι.map d_B
    let a : yoneda.obj D ⟶ Q := yonedaEquiv.symm (eQ_B.inv.app (op D_B) (yonedaEquiv a_B))
    have hcomm_D : a ≫ diag Q = yoneda.map d ≫ g := by
      apply Limits.prod.hom_ext
      · apply yonedaEquiv.injective
        have hw1 := congrArg (fun φ => yonedaEquiv (φ ≫ Limits.prod.fst)) hpbD_B.w
        simp only [Category.assoc, diag, Limits.prod.lift_fst, Category.comp_id] at hw1 ⊢
        have h1 : yonedaEquiv a_B = Q_B.map d_B.op (eQ_B.hom.app (op T_B) y₁) := by
          simpa [yonedaEquiv, g_B] using hw1
        have h2 : eQ_B.inv.app (op D_B) (yonedaEquiv a_B) = Q.map d.op y₁ := by
          rw [h1]
          have hnat : eQ_B.inv.app (op D_B) (Q_B.map d_B.op (eQ_B.hom.app (op T_B) y₁)) =
              Q.map d.op (eQ_B.inv.app (op T_B) (eQ_B.hom.app (op T_B) y₁)) :=
            congrArg (fun φ => φ (eQ_B.hom.app (op T_B) y₁)) (eQ_B.inv.naturality d_B.op)
          have hcancel : eQ_B.inv.app (op T_B) (eQ_B.hom.app (op T_B) y₁) = y₁ :=
            congrArg (fun φ => φ y₁) (congr_app eQ_B.hom_inv_id (op T_B))
          exact hnat.trans (congrArg (Q.map d.op) hcancel)
        have h3 : yonedaEquiv (yoneda.map d ≫ g ≫ Limits.prod.fst) = Q.map d.op y₁ := by
          have hnat := congrArg (fun φ => φ (𝟙 T)) ((g ≫ Limits.prod.fst).naturality d.op)
          simpa [yonedaEquiv, y₁] using hnat
        simpa [a, yonedaEquiv] using h2.trans h3.symm
      · apply yonedaEquiv.injective
        have hw2 := congrArg (fun φ => yonedaEquiv (φ ≫ Limits.prod.snd)) hpbD_B.w
        simp only [Category.assoc, diag, Limits.prod.lift_snd, Category.comp_id] at hw2 ⊢
        have h1 : yonedaEquiv a_B = Q_B.map d_B.op (eQ_B.hom.app (op T_B) y₂) := by
          simpa [yonedaEquiv, g_B] using hw2
        have h2 : eQ_B.inv.app (op D_B) (yonedaEquiv a_B) = Q.map d.op y₂ := by
          rw [h1]
          have hnat : eQ_B.inv.app (op D_B) (Q_B.map d_B.op (eQ_B.hom.app (op T_B) y₂)) =
              Q.map d.op (eQ_B.inv.app (op T_B) (eQ_B.hom.app (op T_B) y₂)) :=
            congrArg (fun φ => φ (eQ_B.hom.app (op T_B) y₂)) (eQ_B.inv.naturality d_B.op)
          have hcancel : eQ_B.inv.app (op T_B) (eQ_B.hom.app (op T_B) y₂) = y₂ :=
            congrArg (fun φ => φ y₂) (congr_app eQ_B.hom_inv_id (op T_B))
          exact hnat.trans (congrArg (Q.map d.op) hcancel)
        have h3 : yonedaEquiv (yoneda.map d ≫ g ≫ Limits.prod.snd) = Q.map d.op y₂ := by
          have hnat := congrArg (fun φ => φ (𝟙 T)) ((g ≫ Limits.prod.snd).naturality d.op)
          simpa [yonedaEquiv, y₂] using hnat
        simpa [a, yonedaEquiv] using h2.trans h3.symm
    have hD_univ : ∀ (X : Stacks.AlgebraicGeometry.BigFppfOver B Z hZ) (k : ι.obj X ⟶ T),
        Q.map k.op y₁ = Q.map k.op y₂ →
        ∃! l : ι.obj X ⟶ D, l ≫ d = k ∧ a.app (op (ι.obj X)) l = Q.map k.op y₁ := by
      intro X k hk
      let k_B : X ⟶ T_B := hι.preimage (X := X) (Y := T_B) k
      have hk_map : ι.map k_B = k := hι.map_preimage (X := X) (Y := T_B) k
      have hk_B : Q_B.map k_B.op (eQ_B.hom.app (op T_B) y₁) =
          Q_B.map k_B.op (eQ_B.hom.app (op T_B) y₂) := by
        have hn1 : eQ_B.hom.app (op X) (Q.map k.op y₁) =
            Q_B.map k_B.op (eQ_B.hom.app (op T_B) y₁) := by
          rw [← hk_map]
          exact congrArg (fun φ => φ y₁) (eQ_B.hom.naturality k_B.op)
        have hn2 : eQ_B.hom.app (op X) (Q.map k.op y₂) =
            Q_B.map k_B.op (eQ_B.hom.app (op T_B) y₂) := by
          rw [← hk_map]
          exact congrArg (fun φ => φ y₂) (eQ_B.hom.naturality k_B.op)
        exact hn1.symm.trans ((congrArg (eQ_B.hom.app (op X)) hk).trans hn2)
      have hcomm_k : yonedaEquiv.symm (Q_B.map k_B.op (eQ_B.hom.app (op T_B) y₁)) ≫ diag Q_B =
          yoneda.map k_B ≫ g_B := by
        apply Limits.prod.hom_ext
        · apply yonedaEquiv.injective; simp [diag, g_B, yonedaEquiv]
        · apply yonedaEquiv.injective; simp [diag, g_B, yonedaEquiv, hk_B]
      let l_B : X ⟶ D_B :=
        yoneda.preimage (hpbD_B.lift
          (yonedaEquiv.symm (Q_B.map k_B.op (eQ_B.hom.app (op T_B) y₁)))
          (yoneda.map k_B) hcomm_k)
      have hl_snd : l_B ≫ d_B = k_B := yoneda.map_injective (by
        rw [Functor.map_comp, yoneda.map_preimage, hpbD_B.lift_snd])
      have hl_fst : yoneda.map l_B ≫ a_B =
          yonedaEquiv.symm (Q_B.map k_B.op (eQ_B.hom.app (op T_B) y₁)) := by
        rw [yoneda.map_preimage, hpbD_B.lift_fst]
      refine ⟨ι.map l_B, ⟨?_, ?_⟩, ?_⟩
      · rw [← Functor.map_comp, hl_snd]; exact hk_map
      · have h1 := congrArg (fun φ => eQ_B.inv.app (op X) (yonedaEquiv φ)) hl_fst
        have h2 : a.app (op (ι.obj X)) (ι.map l_B) =
            eQ_B.inv.app (op X) (yonedaEquiv (yoneda.map l_B ≫ a_B)) := by
          change Q.map (ι.map l_B).op (eQ_B.inv.app (op D_B) (yonedaEquiv a_B)) = _
          have hn : Q.map (ι.map l_B).op (eQ_B.inv.app (op D_B) (yonedaEquiv a_B)) =
              eQ_B.inv.app (op X) (Q_B.map l_B.op (yonedaEquiv a_B)) :=
            congrArg (fun φ => φ (yonedaEquiv a_B)) (eQ_B.inv.naturality l_B.op).symm
          have hy : yonedaEquiv (yoneda.map l_B ≫ a_B) = Q_B.map l_B.op (yonedaEquiv a_B) := by
            have := congrArg (fun φ => φ (𝟙 D_B)) (a_B.naturality l_B.op)
            simpa [yonedaEquiv] using this
          rw [hy]; exact hn
        rw [h2, h1, Equiv.apply_symm_apply]
        have hn : eQ_B.inv.app (op X) (Q_B.map k_B.op (eQ_B.hom.app (op T_B) y₁)) =
            Q.map k.op (eQ_B.inv.app (op T_B) (eQ_B.hom.app (op T_B) y₁)) := by
          rw [← hk_map]
          exact congrArg (fun φ => φ (eQ_B.hom.app (op T_B) y₁)) (eQ_B.inv.naturality k_B.op)
        have hcancel : eQ_B.inv.app (op T_B) (eQ_B.hom.app (op T_B) y₁) = y₁ :=
          congrArg (fun φ => φ y₁) (congr_app eQ_B.hom_inv_id (op T_B))
        exact hn.trans (congrArg (Q.map k.op) hcancel)
      · rintro l' ⟨hl'd, -⟩
        let l'_B : X ⟶ D_B := hι.preimage l'
        have hl'_eq : l'_B = l_B := by
          have : Mono d_B := mono_of_isPullback_diag hpbD_B
          rw [← cancel_mono d_B, hl_snd]
          exact hι.map_injective (by simpa [l'_B, k_B, d, hk_map] using hl'd)
        simpa [l'_B] using congrArg ι.map hl'_eq
    refine ⟨D, d, a, isPullback_of_bijective hcomm_D fun W => ?_⟩
    obtain ⟨B', _, hB'mem⟩ :=
      exists_bigFppfSite_ge_containing B ({Z, U, R, T, D, W} : Set Scheme.{u})
    have hZ' : B'.Contains Z := hB'mem Z (by simp)
    have hU' : B'.Contains U := hB'mem U (by simp)
    have hR' : B'.Contains R := hB'mem R (by simp)
    have hT' : B'.Contains T := hB'mem T (by simp)
    have hW' : B'.Contains W := hB'mem W (by simp)
    let ι' := Stacks.AlgebraicGeometry.BigFppfOver.toScheme B' Z hZ'
    have : ι'.Full := bigFppfOver_terminal_toScheme_full B' hZ'
    have : ι'.Faithful := bigFppfOver_terminal_toScheme_faithful B' hZ'
    let hι' := Functor.FullyFaithful.ofFullyFaithful ι'
    obtain ⟨Q_B', _, eQ_B', hAlg_B', -, -, -⟩ := hSiteQ B' hZ' hU' hR'
    let T_B' : Stacks.AlgebraicGeometry.BigFppfOver B' Z hZ' :=
      Over.mk (B'.inclusion.preimage (X := B'.obj hT') (Y := B'.obj hZ') (terminal.from T))
    let W_B' : Stacks.AlgebraicGeometry.BigFppfOver B' Z hZ' :=
      Over.mk (B'.inclusion.preimage (X := B'.obj hW') (Y := B'.obj hZ') (terminal.from W))
    let g_B' : yoneda.obj T_B' ⟶ Q_B' ⨯ Q_B' :=
      Limits.prod.lift
        (yonedaEquiv.symm (eQ_B'.hom.app (op T_B') y₁))
        (yonedaEquiv.symm (eQ_B'.hom.app (op T_B') y₂))
    obtain ⟨D'_B', d'_B', a'_B', hpbD'_B'⟩ := hAlg_B'.diagonal_representable g_B'
    have : Mono d'_B' := mono_of_isPullback_diag hpbD'_B'
    have hMono_d' : Mono (ι'.map d'_B') := mono_toScheme_of_mono B' hZ' d'_B'
    have hD'_in_B : B.Contains (ι'.obj D'_B') :=
      (Stacks.AlgebraicGeometry.size_le_of_mono_double_power (ι'.map d'_B')).trans_lt
        (B.cutoff_isStrongPrelimit (B.cutoff_isStrongPrelimit hT))
    let D'_in_B : Stacks.AlgebraicGeometry.BigFppfOver B Z hZ :=
      Over.mk (B.inclusion.preimage (X := B.obj hD'_in_B) (Y := B.obj hZ)
        (terminal.from (ι'.obj D'_B')))
    have hd'_eq : Q.map (ι'.map d'_B').op y₁ = Q.map (ι'.map d'_B').op y₂ := by
      have hw1 := congrArg (fun φ => yonedaEquiv (φ ≫ Limits.prod.fst)) hpbD'_B'.w
      have hw2 := congrArg (fun φ => yonedaEquiv (φ ≫ Limits.prod.snd)) hpbD'_B'.w
      simp only [Category.assoc, diag, Limits.prod.lift_fst, Limits.prod.lift_snd,
        Category.comp_id, g_B', yonedaEquiv] at hw1 hw2
      have h12 : Q_B'.map d'_B'.op (eQ_B'.hom.app (op T_B') y₁) =
          Q_B'.map d'_B'.op (eQ_B'.hom.app (op T_B') y₂) := hw1.symm.trans hw2
      have hn1 : eQ_B'.hom.app (op D'_B') (Q.map (ι'.map d'_B').op y₁) =
          Q_B'.map d'_B'.op (eQ_B'.hom.app (op T_B') y₁) :=
        congrArg (fun φ => φ y₁) (eQ_B'.hom.naturality d'_B'.op)
      have hn2 : eQ_B'.hom.app (op D'_B') (Q.map (ι'.map d'_B').op y₂) =
          Q_B'.map d'_B'.op (eQ_B'.hom.app (op T_B') y₂) :=
        congrArg (fun φ => φ y₂) (eQ_B'.hom.naturality d'_B'.op)
      exact (eQ_B'.app (op D'_B')).toEquiv.injective (hn1.trans (h12.trans hn2.symm))
    obtain ⟨β, ⟨hβd, hβa⟩, -⟩ := hD_univ D'_in_B (ι'.map d'_B') hd'_eq
    have : Mono d_B := mono_of_isPullback_diag hpbD_B
    have hMono_d : Mono d := mono_toScheme_of_mono B hZ d_B
    constructor
    · intro p₁ p₂ hp
      exact (cancel_mono d).mp (congrArg (fun x => x.val.2) hp)
    · rintro ⟨⟨x, k⟩, hxk⟩
      have hxk1 : x = Q.map k.op y₁ := by
        have h1 := congrArg (fun y => ((Limits.prod.fst : Q ⨯ Q ⟶ Q).app (op W)) y) hxk
        have hn := congrArg (fun φ => φ (𝟙 T)) ((g ≫ Limits.prod.fst).naturality k.op)
        have h1' : x = (g ≫ Limits.prod.fst).app (op W) k := by
          have hd1 : ((diag Q ≫ Limits.prod.fst).app (op W)) x = x := by
            simp [diag]
          exact hd1.symm.trans h1
        exact h1'.trans hn
      have hxk2 : x = Q.map k.op y₂ := by
        have h1 := congrArg (fun y => ((Limits.prod.snd : Q ⨯ Q ⟶ Q).app (op W)) y) hxk
        have hn := congrArg (fun φ => φ (𝟙 T)) ((g ≫ Limits.prod.snd).naturality k.op)
        have h1' : x = (g ≫ Limits.prod.snd).app (op W) k := by
          have hd2 : ((diag Q ≫ Limits.prod.snd).app (op W)) x = x := by
            simp [diag]
          exact hd2.symm.trans h1
        exact h1'.trans hn
      let k_B' : W_B' ⟶ T_B' := hι'.preimage (X := W_B') (Y := T_B') k
      have hk'_map : ι'.map k_B' = k := hι'.map_preimage (X := W_B') (Y := T_B') k
      have hk_comm' : yonedaEquiv.symm (eQ_B'.hom.app (op W_B') x) ≫ diag Q_B' =
          yoneda.map k_B' ≫ g_B' := by
        apply Limits.prod.hom_ext
        · apply yonedaEquiv.injective
          have hn : eQ_B'.hom.app (op W_B') (Q.map k.op y₁) =
              Q_B'.map k_B'.op (eQ_B'.hom.app (op T_B') y₁) := by
            rw [← hk'_map]
            exact congrArg (fun φ => φ y₁) (eQ_B'.hom.naturality k_B'.op)
          simpa [diag, g_B', yonedaEquiv, hxk1] using hn
        · apply yonedaEquiv.injective
          have hn : eQ_B'.hom.app (op W_B') (Q.map k.op y₂) =
              Q_B'.map k_B'.op (eQ_B'.hom.app (op T_B') y₂) := by
            rw [← hk'_map]
            exact congrArg (fun φ => φ y₂) (eQ_B'.hom.naturality k_B'.op)
          simpa [diag, g_B', yonedaEquiv, hxk2] using hn
      let l'_B' : W_B' ⟶ D'_B' :=
        yoneda.preimage (hpbD'_B'.lift
          (yonedaEquiv.symm (eQ_B'.hom.app (op W_B') x))
          (yoneda.map k_B') hk_comm')
      have hl'_d : ι'.map l'_B' ≫ ι'.map d'_B' = k := by
        have h1 : l'_B' ≫ d'_B' = k_B' := yoneda.map_injective (by
          rw [Functor.map_comp, yoneda.map_preimage, hpbD'_B'.lift_snd])
        simpa [hk'_map] using congrArg ι'.map h1
      refine ⟨ι'.map l'_B' ≫ β, Subtype.ext (Prod.ext ?_ ?_)⟩
      · dsimp only
        have h1 : a.app (op W) (ι'.map l'_B' ≫ β) =
            Q.map (ι'.map l'_B').op (a.app (op (ι'.obj D'_B')) β) :=
          congrArg (fun φ => φ β) (a.naturality (ι'.map l'_B').op)
        change a.app (op (ι'.obj D'_B')) β = Q.map (ι'.map d'_B').op y₁ at hβa
        rw [h1, hβa, ← Functor.map_comp_apply, ← op_comp, hl'_d, ← hxk1]
      · dsimp only
        simp [Category.assoc, hβd, hl'_d]
  -- Step 3: `MorphismProperty.presheaf @Etale q` and `MorphismProperty.presheaf @Surjective q`.
  have hRepAndProps : ∀ (T : Scheme.{u}) (g : yoneda.obj T ⟶ Q),
      ∃ (P : Scheme.{u}) (p₁ : P ⟶ U) (p₂ : P ⟶ T),
        IsPullback (yoneda.map p₁) (yoneda.map p₂) q g ∧ Etale p₂ ∧ Surjective p₂ := by
    intro T g
    obtain ⟨B, hB⟩ := Stacks.AlgebraicGeometry.BigFppfSite.exists_containing ({Z, U, R, T} : Set Scheme.{u})
    have hZ : B.Contains Z := hB Z (by simp)
    have hU : B.Contains U := hB U (by simp)
    have hR : B.Contains R := hB R (by simp)
    have hT : B.Contains T := hB T (by simp)
    let ι := Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Z hZ
    have : ι.Full := bigFppfOver_terminal_toScheme_full B hZ
    have : ι.Faithful := bigFppfOver_terminal_toScheme_faithful B hZ
    let hι := Functor.FullyFaithful.ofFullyFaithful ι
    obtain ⟨Q_B, q_B, eQ_B, -, hEt_B, hSurj_B, hcompat_B⟩ := hSiteQ B hZ hU hR
    let U_B : Stacks.AlgebraicGeometry.BigFppfOver B Z hZ :=
      Over.mk (B.inclusion.preimage (X := B.obj hU) (Y := B.obj hZ) (terminal.from U))
    let T_B : Stacks.AlgebraicGeometry.BigFppfOver B Z hZ :=
      Over.mk (B.inclusion.preimage (X := B.obj hT) (Y := B.obj hZ) (terminal.from T))
    let yT : Q.obj (op T) := yonedaEquiv g
    let g_B : yoneda.obj T_B ⟶ Q_B := yonedaEquiv.symm (eQ_B.hom.app (op T_B) yT)
    obtain ⟨P_B, p₂_B, p₁_yon, hpbP_B⟩ := hEt_B.1 g_B
    let p₁_B : P_B ⟶ U_B := yoneda.preimage p₁_yon
    have hpbP_B' : IsPullback (yoneda.map p₁_B) (yoneda.map p₂_B) q_B g_B := by
      rwa [yoneda.map_preimage]
    have hEt_p₂ : Etale (ι.map p₂_B) := hEt_B.2 g_B p₁_yon p₂_B hpbP_B
    have hSurj_p₂ : Surjective (ι.map p₂_B) := hSurj_B.2 g_B p₁_yon p₂_B hpbP_B
    let P : Scheme.{u} := ι.obj P_B
    let p₁ : P ⟶ U := ι.map p₁_B
    let p₂ : P ⟶ T := ι.map p₂_B
    have hcomm_P : yoneda.map p₁ ≫ q = yoneda.map p₂ ≫ g := by
      apply yonedaEquiv.injective
      have hw := congrArg yonedaEquiv hpbP_B'.w
      have h1 : q_B.app (op P_B) p₁_B = Q_B.map p₂_B.op (eQ_B.hom.app (op T_B) yT) := by
        simpa [yonedaEquiv, g_B] using hw
      have h2 : eQ_B.hom.app (op P_B) (q.app (op P) p₁) =
          eQ_B.hom.app (op P_B) (Q.map p₂.op yT) := by
        rw [hcompat_B P_B p₁_B, h1]
        exact (congrArg (fun φ => φ yT) (eQ_B.hom.naturality p₂_B.op)).symm
      have h3 : q.app (op P) p₁ = Q.map p₂.op yT :=
        (eQ_B.app (op P_B)).toEquiv.injective h2
      have h4 : yonedaEquiv (yoneda.map p₂ ≫ g) = Q.map p₂.op yT := by
        have hn := congrArg (fun φ => φ (𝟙 T)) (g.naturality p₂.op)
        simpa [yonedaEquiv, yT] using hn
      simpa [yonedaEquiv] using h3.trans h4.symm
    have hP_univ : ∀ (X : Stacks.AlgebraicGeometry.BigFppfOver B Z hZ) (u : ι.obj X ⟶ U) (k : ι.obj X ⟶ T),
        q.app (op (ι.obj X)) u = g.app (op (ι.obj X)) k →
        ∃! l : ι.obj X ⟶ P, l ≫ p₁ = u ∧ l ≫ p₂ = k := by
      intro X u k huk
      let u_B : X ⟶ U_B := hι.preimage (X := X) (Y := U_B) u
      let k_B : X ⟶ T_B := hι.preimage (X := X) (Y := T_B) k
      have hu_map : ι.map u_B = u := hι.map_preimage (X := X) (Y := U_B) u
      have hk_map : ι.map k_B = k := hι.map_preimage (X := X) (Y := T_B) k
      have hcomm_X : yoneda.map u_B ≫ q_B = yoneda.map k_B ≫ g_B := by
        apply yonedaEquiv.injective
        have h1 : q_B.app (op X) u_B = eQ_B.hom.app (op X) (q.app (op (ι.obj X)) u) := by
          rw [← hu_map]
          exact (hcompat_B X u_B).symm
        have h2 : Q_B.map k_B.op (eQ_B.hom.app (op T_B) yT) =
            eQ_B.hom.app (op X) (g.app (op (ι.obj X)) k) := by
          have hn1 : Q_B.map k_B.op (eQ_B.hom.app (op T_B) yT) =
              eQ_B.hom.app (op X) (Q.map k.op yT) := by
            rw [← hk_map]
            exact (congrArg (fun φ => φ yT) (eQ_B.hom.naturality k_B.op)).symm
          have hn2 : Q.map k.op yT = g.app (op (ι.obj X)) k := by
            have := congrArg (fun φ => φ (𝟙 T)) (g.naturality k.op)
            simpa [yT, yonedaEquiv] using this.symm
          exact hn1.trans (congrArg (eQ_B.hom.app (op X)) hn2)
        simpa [yonedaEquiv, g_B] using h1.trans ((congrArg (eQ_B.hom.app (op X)) huk).trans h2.symm)
      let l_B : X ⟶ P_B :=
        yoneda.preimage (hpbP_B'.lift (yoneda.map u_B) (yoneda.map k_B) hcomm_X)
      refine ⟨ι.map l_B, ⟨?_, ?_⟩, ?_⟩
      · have h1 : l_B ≫ p₁_B = u_B := yoneda.map_injective (by
          rw [Functor.map_comp, yoneda.map_preimage, hpbP_B'.lift_fst])
        simpa [p₁, hu_map] using congrArg ι.map h1
      · have h2 : l_B ≫ p₂_B = k_B := yoneda.map_injective (by
          rw [Functor.map_comp, yoneda.map_preimage, hpbP_B'.lift_snd])
        simpa [p₂, hk_map] using congrArg ι.map h2
      · rintro l' ⟨hl'1, hl'2⟩
        let l'_B : X ⟶ P_B := hι.preimage l'
        have hl'_eq : l'_B = l_B := yoneda.map_injective (hpbP_B'.hom_ext
          (by rw [← Functor.map_comp, yoneda.map_preimage, hpbP_B'.lift_fst]; congr 1
              exact hι.map_injective (by simpa [l'_B, p₁, hu_map] using hl'1))
          (by rw [← Functor.map_comp, yoneda.map_preimage, hpbP_B'.lift_snd]; congr 1
              exact hι.map_injective (by simpa [l'_B, p₂, hk_map] using hl'2)))
        simpa [l'_B] using congrArg ι.map hl'_eq
    refine ⟨P, p₁, p₂, isPullback_of_bijective hcomm_P fun W => ?_, hEt_p₂, hSurj_p₂⟩
    obtain ⟨B', _, hB'mem⟩ :=
      exists_bigFppfSite_ge_containing B ({Z, U, R, T, P, W} : Set Scheme.{u})
    have hZ' : B'.Contains Z := hB'mem Z (by simp)
    have hU' : B'.Contains U := hB'mem U (by simp)
    have hR' : B'.Contains R := hB'mem R (by simp)
    have hT' : B'.Contains T := hB'mem T (by simp)
    have hP' : B'.Contains P := hB'mem P (by simp)
    have hW' : B'.Contains W := hB'mem W (by simp)
    let ι' := Stacks.AlgebraicGeometry.BigFppfOver.toScheme B' Z hZ'
    have : ι'.Full := bigFppfOver_terminal_toScheme_full B' hZ'
    have : ι'.Faithful := bigFppfOver_terminal_toScheme_faithful B' hZ'
    let hι' := Functor.FullyFaithful.ofFullyFaithful ι'
    obtain ⟨Q_B', q_B', eQ_B', -, hEt_B', -, hcompat_B'⟩ := hSiteQ B' hZ' hU' hR'
    let U_B' : Stacks.AlgebraicGeometry.BigFppfOver B' Z hZ' :=
      Over.mk (B'.inclusion.preimage (X := B'.obj hU') (Y := B'.obj hZ') (terminal.from U))
    let T_B' : Stacks.AlgebraicGeometry.BigFppfOver B' Z hZ' :=
      Over.mk (B'.inclusion.preimage (X := B'.obj hT') (Y := B'.obj hZ') (terminal.from T))
    let P_in_B' : Stacks.AlgebraicGeometry.BigFppfOver B' Z hZ' :=
      Over.mk (B'.inclusion.preimage (X := B'.obj hP') (Y := B'.obj hZ') (terminal.from P))
    let W_B' : Stacks.AlgebraicGeometry.BigFppfOver B' Z hZ' :=
      Over.mk (B'.inclusion.preimage (X := B'.obj hW') (Y := B'.obj hZ') (terminal.from W))
    let g_B' : yoneda.obj T_B' ⟶ Q_B' := yonedaEquiv.symm (eQ_B'.hom.app (op T_B') yT)
    obtain ⟨P'_B', p₂'_B', p₁'_yon, hpbP'_B'⟩ := hEt_B'.1 g_B'
    let p₁'_B' : P'_B' ⟶ U_B' := yoneda.preimage p₁'_yon
    have hpbP'_B'' : IsPullback (yoneda.map p₁'_B') (yoneda.map p₂'_B') q_B' g_B' := by
      rwa [yoneda.map_preimage]
    have hEt_p₂' : Etale (ι'.map p₂'_B') := hEt_B'.2 g_B' p₁'_yon p₂'_B' hpbP'_B'
    let P' : Scheme.{u} := ι'.obj P'_B'
    let p₁' : P' ⟶ U := ι'.map p₁'_B'
    let p₂' : P' ⟶ T := ι'.map p₂'_B'
    have hP'_univ : ∀ (X : Stacks.AlgebraicGeometry.BigFppfOver B' Z hZ') (u : ι'.obj X ⟶ U) (k : ι'.obj X ⟶ T),
        q.app (op (ι'.obj X)) u = g.app (op (ι'.obj X)) k →
        ∃! l : ι'.obj X ⟶ P', l ≫ p₁' = u ∧ l ≫ p₂' = k := by
      intro X u k huk
      let u_B' : X ⟶ U_B' := hι'.preimage (X := X) (Y := U_B') u
      let k_B' : X ⟶ T_B' := hι'.preimage (X := X) (Y := T_B') k
      have hu'_map : ι'.map u_B' = u := hι'.map_preimage (X := X) (Y := U_B') u
      have hk'_map : ι'.map k_B' = k := hι'.map_preimage (X := X) (Y := T_B') k
      have hcomm_X : yoneda.map u_B' ≫ q_B' = yoneda.map k_B' ≫ g_B' := by
        apply yonedaEquiv.injective
        have h1 : q_B'.app (op X) u_B' = eQ_B'.hom.app (op X) (q.app (op (ι'.obj X)) u) := by
          rw [← hu'_map]
          exact (hcompat_B' X u_B').symm
        have h2 : Q_B'.map k_B'.op (eQ_B'.hom.app (op T_B') yT) =
            eQ_B'.hom.app (op X) (g.app (op (ι'.obj X)) k) := by
          have hn1 : Q_B'.map k_B'.op (eQ_B'.hom.app (op T_B') yT) =
              eQ_B'.hom.app (op X) (Q.map k.op yT) := by
            rw [← hk'_map]
            exact (congrArg (fun φ => φ yT) (eQ_B'.hom.naturality k_B'.op)).symm
          have hn2 : Q.map k.op yT = g.app (op (ι'.obj X)) k := by
            have := congrArg (fun φ => φ (𝟙 T)) (g.naturality k.op)
            simpa [yT, yonedaEquiv] using this.symm
          exact hn1.trans (congrArg (eQ_B'.hom.app (op X)) hn2)
        simpa [yonedaEquiv, g_B'] using h1.trans ((congrArg (eQ_B'.hom.app (op X)) huk).trans h2.symm)
      let l_B' : X ⟶ P'_B' :=
        yoneda.preimage (hpbP'_B''.lift (yoneda.map u_B') (yoneda.map k_B') hcomm_X)
      refine ⟨ι'.map l_B', ⟨?_, ?_⟩, ?_⟩
      · have h1 : l_B' ≫ p₁'_B' = u_B' := yoneda.map_injective (by
          rw [Functor.map_comp, yoneda.map_preimage, hpbP'_B''.lift_fst])
        simpa [p₁', hu'_map] using congrArg ι'.map h1
      · have h2 : l_B' ≫ p₂'_B' = k_B' := yoneda.map_injective (by
          rw [Functor.map_comp, yoneda.map_preimage, hpbP'_B''.lift_snd])
        simpa [p₂', hk'_map] using congrArg ι'.map h2
      · rintro l' ⟨hl'1, hl'2⟩
        let l'_B' : X ⟶ P'_B' := hι'.preimage l'
        have hl'_eq : l'_B' = l_B' := yoneda.map_injective (hpbP'_B''.hom_ext
          (by rw [← Functor.map_comp, yoneda.map_preimage, hpbP'_B''.lift_fst]; congr 1
              exact hι'.map_injective (by simpa [l'_B', p₁', hu'_map] using hl'1))
          (by rw [← Functor.map_comp, yoneda.map_preimage, hpbP'_B''.lift_snd]; congr 1
              exact hι'.map_injective (by simpa [l'_B', p₂', hk'_map] using hl'2)))
        simpa [l'_B'] using congrArg ι'.map hl'_eq
    have hcomm_P' : yoneda.map p₁' ≫ q = yoneda.map p₂' ≫ g := by
      apply yonedaEquiv.injective
      have hw := congrArg yonedaEquiv hpbP'_B''.w
      have h1 : q_B'.app (op P'_B') p₁'_B' = Q_B'.map p₂'_B'.op (eQ_B'.hom.app (op T_B') yT) := by
        simpa [yonedaEquiv, g_B'] using hw
      have h2 : eQ_B'.hom.app (op P'_B') (q.app (op P') p₁') =
          eQ_B'.hom.app (op P'_B') (Q.map p₂'.op yT) := by
        rw [hcompat_B' P'_B' p₁'_B', h1]
        exact (congrArg (fun φ => φ yT) (eQ_B'.hom.naturality p₂'_B'.op)).symm
      have h3 : q.app (op P') p₁' = Q.map p₂'.op yT :=
        (eQ_B'.app (op P'_B')).toEquiv.injective h2
      have h4 : yonedaEquiv (yoneda.map p₂' ≫ g) = Q.map p₂'.op yT := by
        have hn := congrArg (fun φ => φ (𝟙 T)) (g.naturality p₂'.op)
        simpa [yonedaEquiv, yT] using hn
      simpa [yonedaEquiv] using h3.trans h4.symm
    have hp_eq : q.app (op P) p₁ = g.app (op P) p₂ := by
      have := congrArg (fun φ => φ.app (op P) (𝟙 P)) hcomm_P
      simpa using this
    obtain ⟨α, ⟨hα1, hα2⟩, -⟩ := hP'_univ P_in_B' p₁ p₂ hp_eq
    have hex_aff : ∀ x : P', ∃ (V : P'.Opens) (_ : IsAffineOpen V) (WT : T.Opens)
        (_ : IsAffineOpen WT), x ∈ V ∧ V ≤ p₂' ⁻¹ᵁ WT := by
      intro x
      obtain ⟨WT, hWT, hxWT, -⟩ := exists_isAffineOpen_mem_and_subset (X := T)
        (x := p₂'.base x) (U := (⊤ : T.Opens)) trivial
      obtain ⟨V, hV, hxV, hVsub⟩ := exists_isAffineOpen_mem_and_subset (X := P')
        (x := x) (U := p₂' ⁻¹ᵁ WT) hxWT
      exact ⟨V, hV, WT, hWT, hxV, hVsub⟩
    choose V hV WT hWT hxV hVsub using hex_aff
    have hV_in_B : ∀ x : P', B.Contains (V x).toScheme := by
      intro x
      let qx : (V x).toScheme ⟶ (WT x).toScheme :=
        P'.homOfLE (hVsub x) ≫ p₂' ∣_ (WT x)
      have : IsAffine (V x).toScheme := hV x
      have : IsAffine (WT x).toScheme := hWT x
      have : IsAffineHom qx := inferInstance
      have : QuasiCompact qx := inferInstance
      have : LocallyOfFiniteType qx := inferInstance
      exact Stacks.AlgebraicGeometry.Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact qx
        (Stacks.AlgebraicGeometry.Scheme.size_lt_of_isOpenImmersion (WT x).ι hT)
    let cov : P'.OpenCover :=
      { I₀ := P'
        X := fun x => (V x).toScheme
        f := fun x => (V x).ι
        mem₀ := by
          rw [Scheme.presieve₀_mem_precoverage_iff]
          exact ⟨fun x => ⟨x, ⟨x, hxV x⟩, rfl⟩, fun _ => inferInstance⟩ }
    have hβ_chart : ∀ x : P',
        ∃! l : (V x).toScheme ⟶ P, l ≫ p₁ = (V x).ι ≫ p₁' ∧ l ≫ p₂ = (V x).ι ≫ p₂' := by
      intro x
      let Vx_B : Stacks.AlgebraicGeometry.BigFppfOver B Z hZ :=
        Over.mk (B.inclusion.preimage (X := B.obj (hV_in_B x)) (Y := B.obj hZ)
          (terminal.from (V x).toScheme))
      have hcomm_x : q.app (op (V x).toScheme) ((V x).ι ≫ p₁') =
          g.app (op (V x).toScheme) ((V x).ι ≫ p₂') := by
        have := congrArg (fun φ => φ.app (op (V x).toScheme) (V x).ι) hcomm_P'
        simpa using this
      exact hP_univ Vx_B ((V x).ι ≫ p₁') ((V x).ι ≫ p₂') hcomm_x
    let β_chart : ∀ x : P', cov.X x ⟶ P := fun x => (hβ_chart x).choose
    have hβ_chart_1 : ∀ x : P', β_chart x ≫ p₁ = cov.f x ≫ p₁' :=
      fun x => (hβ_chart x).choose_spec.1.1
    have hβ_chart_2 : ∀ x : P', β_chart x ≫ p₂ = cov.f x ≫ p₂' :=
      fun x => (hβ_chart x).choose_spec.1.2
    have hβ_glue : ∀ x y : P',
        pullback.fst (cov.f x) (cov.f y) ≫ β_chart x =
          pullback.snd (cov.f x) (cov.f y) ≫ β_chart y := by
      intro x y
      let O := pullback (cov.f x) (cov.f y)
      have hO_in_B : B.Contains O :=
        Stacks.AlgebraicGeometry.Scheme.size_lt_of_isOpenImmersion (pullback.fst (cov.f x) (cov.f y)) (hV_in_B x)
      let O_B : Stacks.AlgebraicGeometry.BigFppfOver B Z hZ :=
        Over.mk (B.inclusion.preimage (X := B.obj hO_in_B) (Y := B.obj hZ) (terminal.from O))
      have hcomm_O : q.app (op O) (pullback.fst (cov.f x) (cov.f y) ≫ cov.f x ≫ p₁') =
          g.app (op O) (pullback.fst (cov.f x) (cov.f y) ≫ cov.f x ≫ p₂') := by
        have := congrArg (fun φ => φ.app (op O) (pullback.fst (cov.f x) (cov.f y) ≫ cov.f x))
          hcomm_P'
        simpa [Category.assoc] using this
      obtain ⟨lO, -, huniq⟩ := hP_univ O_B
        (pullback.fst (cov.f x) (cov.f y) ≫ cov.f x ≫ p₁')
        (pullback.fst (cov.f x) (cov.f y) ≫ cov.f x ≫ p₂') hcomm_O
      have h1 : pullback.fst (cov.f x) (cov.f y) ≫ β_chart x = lO :=
        huniq _ ⟨by simp [Category.assoc, hβ_chart_1], by simp [Category.assoc, hβ_chart_2]⟩
      have h2 : pullback.snd (cov.f x) (cov.f y) ≫ β_chart y = lO :=
        huniq _ ⟨by simp [Category.assoc, hβ_chart_1, pullback.condition_assoc],
                 by simp [Category.assoc, hβ_chart_2, pullback.condition_assoc]⟩
      exact h1.trans h2.symm
    let β : P' ⟶ P := cov.glueMorphisms β_chart hβ_glue
    have hβ1 : β ≫ p₁ = p₁' := cov.hom_ext _ _ fun x => by simp [β, hβ_chart_1]
    have hβ2 : β ≫ p₂ = p₂' := cov.hom_ext _ _ fun x => by simp [β, hβ_chart_2]
    have hαβ : α ≫ β = 𝟙 P := by
      obtain ⟨l, -, huniq⟩ := hP_univ P_B p₁ p₂ hp_eq
      exact (huniq (α ≫ β) ⟨by simp [Category.assoc, hβ1, hα1],
        by simp [Category.assoc, hβ2, hα2]⟩).trans
        (huniq (𝟙 P) ⟨Category.id_comp _, Category.id_comp _⟩).symm
    constructor
    · intro l₁ l₂ hl
      have hl1 : l₁ ≫ p₁ = l₂ ≫ p₁ := congrArg (fun x => x.val.1) hl
      have hl2 : l₁ ≫ p₂ = l₂ ≫ p₂ := congrArg (fun x => x.val.2) hl
      have hcomm_l : q.app (op W) (l₁ ≫ p₁) = g.app (op W) (l₁ ≫ p₂) := by
        have := congrArg (fun φ => φ.app (op W) l₁) hcomm_P
        simpa using this
      obtain ⟨l', -, huniq⟩ := hP'_univ W_B' (l₁ ≫ p₁) (l₁ ≫ p₂) hcomm_l
      have h1 : l₁ ≫ α = l' := huniq _ ⟨by simp [Category.assoc, hα1], by simp [Category.assoc, hα2]⟩
      have h2 : l₂ ≫ α = l' :=
        huniq _ ⟨by simp [Category.assoc, hα1, hl1], by simp [Category.assoc, hα2, hl2]⟩
      calc
        l₁ = l₁ ≫ (α ≫ β) := by rw [hαβ, Category.comp_id]
        _ = (l₁ ≫ α) ≫ β := by rw [Category.assoc]
        _ = (l₂ ≫ α) ≫ β := by rw [h1, h2]
        _ = l₂ ≫ (α ≫ β) := by rw [Category.assoc]
        _ = l₂ := by rw [hαβ, Category.comp_id]
    · rintro ⟨⟨u, k⟩, huk⟩
      obtain ⟨l', ⟨hl'1, hl'2⟩, -⟩ := hP'_univ W_B' u k huk
      refine ⟨l' ≫ β, Subtype.ext (Prod.ext ?_ ?_)⟩
      · simp [Category.assoc, hβ1, hl'1]
      · simp [Category.assoc, hβ2, hl'2]
  have hEt_q : MorphismProperty.presheaf @Etale.{u} q := by
    refine ⟨fun T g => ?_, fun T P₀ g f₁ f₂ hpb => ?_⟩
    · obtain ⟨P, p₁, p₂, hpb, -, -⟩ := hRepAndProps T g
      exact ⟨P, p₂, yoneda.map p₁, hpb⟩
    · obtain ⟨P, p₁, p₂, hpb', hEt, -⟩ := hRepAndProps T g
      let e : P₀ ≅ P :=
        yoneda.preimageIso (IsPullback.isoPullback hpb ≪≫ (IsPullback.isoPullback hpb').symm)
      have he : e.hom ≫ p₂ = f₂ := yoneda.map_injective (by
        simp [e, Functor.map_comp, IsPullback.isoPullback_hom_snd])
      have : Etale p₂ := hEt
      rw [← he]; infer_instance
  have hSurj_q : MorphismProperty.presheaf @Surjective.{u} q := by
    refine ⟨fun T g => ?_, fun T P₀ g f₁ f₂ hpb => ?_⟩
    · obtain ⟨P, p₁, p₂, hpb, -, -⟩ := hRepAndProps T g
      exact ⟨P, p₂, yoneda.map p₁, hpb⟩
    · obtain ⟨P, p₁, p₂, hpb', -, hSurj⟩ := hRepAndProps T g
      let e : P₀ ≅ P :=
        yoneda.preimageIso (IsPullback.isoPullback hpb ≪≫ (IsPullback.isoPullback hpb').symm)
      have he : e.hom ≫ p₂ = f₂ := yoneda.map_injective (by
        simp [e, Functor.map_comp, IsPullback.isoPullback_hom_snd])
      have : Surjective p₂ := hSurj
      rw [← he]; infer_instance
  exact ⟨Q, q, hQ_sheaf, hDiag, hEt_q, hSurj_q, hq_kp⟩

end HodgeAtoms.Stack.Stacks02WWBridge
