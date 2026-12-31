module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
public import HodgeAtoms.Nodes.def.stack_layer.points.map

/-!
# Étale cancellation along a section

If `RU` and `RV` are étale over a scheme `T`, a map `ψ : RU ⟶ RV` over `T` and a section
`σ : T ⟶ RV` have a fibre product étale over `T`.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Let `RU`, `RV` be presheaves on schemes over a scheme `T`, each étale over `T` on some étale
presentation, with `RV` an algebraic space. For a map `ψ : RU ⟶ RV` over `T` and a section
`σ` of `RV ⟶ T`, any presheaf `P` isomorphic over `T` to the fibre product of `ψ` and `σ` is
étale over `T` on some étale presentation. -/
theorem holdsViaSome_etale_of_section_pullback {P RU RV : SchemePresheaf.{u}} {T : Scheme.{u}}
    (hRV : IsAlgebraicSpace RV) (bU : RU ⟶ yoneda.obj T) (bV : RV ⟶ yoneda.obj T)
    (ψ : RU ⟶ RV) (σ : yoneda.obj T ⟶ RV) (q : P ⟶ yoneda.obj T)
    (eP : P ≅ pullback ψ σ) (hψ : ψ ≫ bV = bU) (hσ : σ ≫ bV = 𝟙 (yoneda.obj T))
    (heP : eP.hom ≫ pullback.snd ψ σ = q)
    (hU : HoldsViaSome @Etale bU) (hV : HoldsViaSome @Etale bV) :
    HoldsViaSome @Etale q := by
  obtain ⟨πU, hπU⟩ := hU
  obtain ⟨πV, hπV⟩ := hV
  let eU : πU.U ⟶ T := yoneda.preimage (πU.a ≫ bU)
  let eV : πV.U ⟶ T := yoneda.preimage (πV.a ≫ bV)
  have : Etale eU := hπU
  have : Etale eV := hπV
  have heU : yoneda.map eU = πU.a ≫ bU := yoneda.map_preimage _
  have heV : yoneda.map eV = πV.a ≫ bV := yoneda.map_preimage _
  have hrV := πV.isEtaleAtlas.relativelyRepresentable
  let E : Scheme.{u} := hrV.pullback σ
  let pE_V : E ⟶ πV.U := hrV.fst' σ
  let pE_T : E ⟶ T := hrV.snd σ
  have : Etale pE_T := πV.isEtaleAtlas.etale_snd σ
  have hpE_comp : pE_V ≫ eV = pE_T := yoneda.map_injective (by
    rw [Functor.map_comp, heV, ← Category.assoc, (hrV.isPullback' σ).w, Category.assoc, hσ,
      Category.comp_id])
  have : Etale (pE_V ≫ eV) := hpE_comp.symm ▸ inferInstance
  have : Etale pE_V := Etale.of_comp (f := pE_V) eV
  let M : Scheme.{u} := hrV.pullback (πU.a ≫ ψ)
  let pM_V : M ⟶ πV.U := hrV.fst' (πU.a ≫ ψ)
  let pM_U : M ⟶ πU.U := hrV.snd (πU.a ≫ ψ)
  have : Etale pM_U := πV.isEtaleAtlas.etale_snd (πU.a ≫ ψ)
  have : Surjective pM_U := πV.isEtaleAtlas.surjective_snd (πU.a ≫ ψ)
  have hrU := hRV.representableDiagonal.relativelyRepresentable (πU.a ≫ ψ)
  let S_W : Scheme.{u} := hrU.pullback σ
  let pW_U : S_W ⟶ πU.U := hrU.fst' σ
  let pW_T : S_W ⟶ T := hrU.snd σ
  have hrU_w : yoneda.map pW_U ≫ πU.a ≫ ψ = yoneda.map pW_T ≫ σ := (hrU.isPullback' σ).w
  have hpW_comp : pW_U ≫ eU = pW_T := yoneda.map_injective (by
    rw [Functor.map_comp, heU, ← hψ, ← Category.assoc πU.a ψ bV,
      ← Category.assoc (yoneda.map pW_U), hrU_w, Category.assoc, hσ, Category.comp_id])
  let aW : yoneda.obj S_W ⟶ pullback ψ σ :=
    pullback.lift (yoneda.map pW_U ≫ πU.a) (yoneda.map pW_T)
      (by rw [Category.assoc, hrU_w])
  have hsqW : IsPullback (yoneda.map pW_U) aW πU.a (pullback.fst ψ σ) := by
    have hout : IsPullback (yoneda.map pW_U) (aW ≫ pullback.snd ψ σ) (πU.a ≫ ψ) σ := by
      rw [show aW ≫ pullback.snd ψ σ = yoneda.map pW_T from pullback.lift_snd _ _ _]
      exact hrU.isPullback' σ
    exact IsPullback.of_bot hout (pullback.lift_fst _ _ _).symm (IsPullback.of_hasPullback ψ σ)
  have haW : EtaleAtlas aW := by
    have : (MorphismProperty.presheaf @Etale.{u}).IsStableUnderBaseChange :=
      MorphismProperty.relative_isStableUnderBaseChange @Etale.{u}
    have : (MorphismProperty.presheaf @Surjective.{u}).IsStableUnderBaseChange :=
      MorphismProperty.relative_isStableUnderBaseChange @Surjective.{u}
    exact ⟨(MorphismProperty.presheaf @Etale.{u}).of_isPullback hsqW πU.isEtaleAtlas.etale,
      (MorphismProperty.presheaf @Surjective.{u}).of_isPullback hsqW πU.isEtaleAtlas.surjective⟩
  let N : Scheme.{u} := pullback pW_U pM_U
  have : Etale (pullback.fst pW_U pM_U) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback pW_U pM_U).flip inferInstance
  have : Surjective (pullback.fst pW_U pM_U) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback pW_U pM_U).flip inferInstance
  let aN : yoneda.obj N ⟶ P := yoneda.map (pullback.fst pW_U pM_U) ≫ aW ≫ eP.inv
  have haN : EtaleAtlas aN := by
    have := (haW.yoneda_map_comp (pullback.fst pW_U pM_U)).comp_iso eP.symm
    simpa [aN, Category.assoc] using this
  have hNE : ∃ l : N ⟶ E, IsPullback l (pullback.snd pW_U pM_U) pE_V pM_V := by
    let l : N ⟶ E := hrV.lift' (pullback.snd pW_U pM_U ≫ pM_V)
      (pullback.fst pW_U pM_U ≫ pW_T) (by
        rw [Functor.map_comp, Category.assoc, (hrV.isPullback' (πU.a ≫ ψ)).w,
          ← Category.assoc, ← Functor.map_comp, ← pullback.condition, Functor.map_comp,
          Category.assoc, hrU_w, ← Category.assoc, ← Functor.map_comp])
    refine ⟨l, ⟨⟨hrV.lift'_fst _ _ _⟩, ⟨PullbackCone.IsLimit.mk _ ?_ ?_ ?_ ?_⟩⟩⟩
    · intro c
      let cW : c.pt ⟶ S_W := hrU.lift' (c.snd ≫ pM_U) (c.fst ≫ pE_T) (by
        rw [Functor.map_comp, Category.assoc, ← (hrV.isPullback' (πU.a ≫ ψ)).w,
          ← Category.assoc, ← Functor.map_comp, ← c.condition, Functor.map_comp,
          Category.assoc, (hrV.isPullback' σ).w, ← Category.assoc, ← Functor.map_comp])
      exact pullback.lift cW c.snd (hrU.lift'_fst _ _ _)
    · intro c
      apply hrV.hom_ext'
      · rw [Category.assoc, hrV.lift'_fst, pullback.lift_snd_assoc, c.condition.symm]
      · rw [Category.assoc, hrV.lift'_snd, pullback.lift_fst_assoc, hrU.lift'_snd]
    · intro c
      exact pullback.lift_snd _ _ _
    · intro c k hk₁ hk₂
      apply pullback.hom_ext
      · apply hrU.hom_ext'
        · rw [pullback.lift_fst, hrU.lift'_fst, Category.assoc, pullback.condition,
            ← Category.assoc, hk₂]
        · rw [pullback.lift_fst, hrU.lift'_snd]
          have h1 := congrArg (· ≫ pE_T) hk₁
          have hlT : l ≫ pE_T = pullback.fst pW_U pM_U ≫ pW_T := hrV.lift'_snd _ _ _
          simpa only [Category.assoc, hlT] using h1
      · rw [pullback.lift_snd]
        exact hk₂
  obtain ⟨l, hl⟩ := hNE
  have : Etale (pullback.snd pW_U pM_U) :=
    MorphismProperty.of_isPullback hl inferInstance
  have hcomp_eq : yoneda.preimage (aN ≫ q) =
      pullback.snd pW_U pM_U ≫ pM_U ≫ eU := yoneda.map_injective (by
    rw [yoneda.map_preimage]
    calc aN ≫ q
        = yoneda.map (pullback.fst pW_U pM_U) ≫ aW ≫ (eP.inv ≫ q) := by
            simp [aN, Category.assoc]
      _ = yoneda.map (pullback.fst pW_U pM_U) ≫ aW ≫ pullback.snd ψ σ := by
            rw [← heP, Iso.inv_hom_id_assoc]
      _ = yoneda.map (pullback.fst pW_U pM_U) ≫ yoneda.map pW_T := by
            simp [aW]
      _ = yoneda.map (pullback.fst pW_U pM_U ≫ pW_U ≫ eU) := by
            rw [hpW_comp, Functor.map_comp]
      _ = yoneda.map (pullback.snd pW_U pM_U ≫ pM_U ≫ eU) := by
            rw [← Category.assoc, pullback.condition, Category.assoc])
  refine ⟨⟨N, aN, haN⟩, ?_⟩
  show Etale (yoneda.preimage (aN ≫ q))
  rw [hcomp_eq]
  infer_instance


/-- Every point of a presheaf with an étale atlas `a : h_S ⟶ F` lifts to a point of one of the
affine charts of `S`. -/
theorem exists_affineCover_point_lift {F : SchemePresheaf.{u}} {S : Scheme.{u}}
    {a : yoneda.obj S ⟶ F} (ha : EtaleAtlas a) (x : Points F) :
    ∃ (i : S.affineCover.I₀) (y : Points (yoneda.obj (S.affineCover.X i))),
      Points.map (yoneda.map (S.affineCover.f i) ≫ a) y = x := by
  induction x using Points.ind with
  | _ p =>
  obtain ⟨Sx, hSx, xv⟩ := p
  let g : yoneda.obj Sx ⟶ F := yonedaEquiv.symm xv
  have hr := ha.relativelyRepresentable
  have hs : Surjective (hr.snd g) := ha.surjective_snd g
  obtain ⟨K, hK, ⟨e⟩⟩ := id hSx
  let : Field K := hK.toField
  obtain ⟨s₀⟩ : Nonempty (Spec K) := inferInstanceAs (Nonempty (PrimeSpectrum K))
  obtain ⟨y₀, -⟩ := hs.surj (e.inv s₀)
  let ι := (hr.pullback g).fromSpecResidueField y₀
  obtain ⟨i, q, hq⟩ := S.affineCover.exists_eq (hr.fst' g y₀)
  have hrange : Set.range (ι ≫ hr.fst' g) ⊆ Set.range (S.affineCover.f i) := by
    rintro _ ⟨l, rfl⟩
    have hl : ι l = y₀ := by
      have : ι l ∈ Set.range ι := ⟨l, rfl⟩
      rwa [Scheme.range_fromSpecResidueField, Set.mem_singleton_iff] at this
    exact ⟨q, by simpa [hl] using hq⟩
  let ℓ := IsOpenImmersion.lift (S.affineCover.f i) (ι ≫ hr.fst' g) hrange
  have hℓ : ℓ ≫ S.affineCover.f i = ι ≫ hr.fst' g := IsOpenImmersion.lift_fac _ _ _
  have hL : IsSpecOfField (Spec ((hr.pullback g).residueField y₀)) :=
    ⟨_, Field.toIsField _, ⟨Iso.refl _⟩⟩
  refine ⟨i, Points.mk ⟨_, hL, ℓ⟩, ?_⟩
  rw [Points.map_mk]
  refine Points.sound ⟨_, hL, 𝟙 _, ι ≫ hr.snd g, ?_⟩
  have hw := congrArg (fun m => m.app (op (Spec ((hr.pullback g).residueField y₀))) ι)
    (hr.isPullback' g).w
  have h0 : ∀ z : F.obj (op (Spec ((hr.pullback g).residueField y₀))),
      F.map (𝟙 (Spec ((hr.pullback g).residueField y₀))).op z = z := fun z => by simp
  have h1 : (yoneda.map (S.affineCover.f i) ≫ a).app _ ℓ = a.app _ (ι ≫ hr.fst' g) := by
    exact congrArg (fun m => a.app (op (Spec ((hr.pullback g).residueField y₀))) m) hℓ
  have h3 : (yoneda.map (hr.snd g) ≫ g).app (op (Spec ((hr.pullback g).residueField y₀))) ι =
      F.map (ι ≫ hr.snd g).op xv := by
    exact yonedaEquiv_symm_app_apply xv (op (Spec ((hr.pullback g).residueField y₀)))
      (ι ≫ hr.snd g)
  exact (h0 _).trans (h1.trans (Eq.trans hw h3))

end HodgeAtoms.Stack
