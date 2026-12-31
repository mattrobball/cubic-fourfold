module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.proper_space_hom
public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import TauCeti.AlgebraicGeometry.Morphisms.Unramified.LocalStructure
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api

/-!
# Étale-local finite presentation of a proper unramified algebraic space

Over any scheme `E`, a proper unramified algebraic space `q : F ⟶ h_E` admits, over an affine
étale neighborhood of each point of `E`, an étale presentation whose composite to the base is
finite.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack.FiniteInertiaOfSeparated

universe u

/-- A proper algebraic space `q : F ⟶ h_E` over a scheme `E` that admits an étale presentation
whose composite to `E` is formally unramified and locally of finite type admits, over an affine
étale neighborhood `v : V ⟶ E` of every point `e : E`, an étale presentation whose composite to
`V` is finite. -/
@[blueprint "finite_inertia_of_separated.etale_local_finite_presentation"]
theorem etale_local_finite_presentation {E : Scheme.{u}} {F : SchemePresheaf.{u}}
    (hF : IsAlgebraicSpace F) (q : F ⟶ yoneda.obj E)
    (hProp : IsProperHom q)
    (hUnram : ∃ π : EtalePresentation F,
      FormallyUnramified (yoneda.preimage (π.a ≫ q)) ∧
        LocallyOfFiniteType (yoneda.preimage (π.a ≫ q))) :
    ∀ e : E, ∃ (V : Scheme.{u}) (v : V ⟶ E),
      IsAffine V ∧ Etale v ∧ e ∈ Set.range v ∧
        HoldsViaSome @IsFinite (pullback.snd q (yoneda.map v)) := by
  intro e
  have _ := hF
  rcases hProp with ⟨_hSep, ⟨hQC, _hLFT_prop⟩, hUC⟩
  rcases hUnram with ⟨π, hUnram_gU, hLFT_gU⟩
  set gU : π.U ⟶ E := yoneda.preimage (π.a ≫ q)
  have hgU_eq : yoneda.map gU = π.a ≫ q := yoneda.map_preimage (π.a ≫ q)
  -- Step 1: Choose an affine open neighborhood `E₀` of `e` in `E`.
  obtain ⟨_, ⟨E₀, hE₀, rfl⟩, heE₀, -⟩ :=
    E.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ e) isOpen_univ
  replace hE₀ : IsAffineOpen E₀ := hE₀
  let E₀S : Scheme.{u} := E₀
  let ιE₀ : E₀S ⟶ E := Scheme.Opens.ι E₀
  have : IsAffine E₀S := hE₀
  obtain ⟨e₀, he₀⟩ : e ∈ Set.range ιE₀ := by
    rw [Scheme.Opens.range_ι]
    exact heE₀
  -- Step 2: Algebraically closed field `Ω` over `κ(e₀)` and geometric fiber `F_Ω`.
  let Ω : Type u := AlgebraicClosure (E₀S.residueField e₀)
  let sΩ : Spec (.of Ω) ⟶ E₀S :=
    Spec.map (CommRingCat.ofHom (algebraMap (E₀S.residueField e₀) Ω)) ≫
      E₀S.fromSpecResidueField e₀
  let sE : Spec (.of Ω) ⟶ E := sΩ ≫ ιE₀
  let FΩ : SchemePresheaf.{u} := pullback q (yoneda.map sE)
  have hFΩ_compact : CompactSpace (Points FΩ) :=
    hQC (Spec (.of Ω)) inferInstance sE
  -- Step 3: Base change `U₀ = π.U ×_E E₀` and `U_Ω = U₀ ×_{E₀} Spec Ω`.
  let U₀ : Scheme.{u} := pullback gU ιE₀
  let g₀ : U₀ ⟶ E₀S := pullback.snd gU ιE₀
  have : FormallyUnramified gU := hUnram_gU
  have : LocallyOfFiniteType gU := hLFT_gU
  have : Unramified gU := ⟨⟩
  have hg₀_unram : Unramified g₀ := by dsimp [g₀]; infer_instance
  -- Helper: represented maps send scheme-points to scheme-points.
  have hSchemePoint_map : ∀ {X Y : Scheme.{u}} (f : X ⟶ Y) (z : X),
      Points.map (yoneda.map f) (schemePoint X z) = schemePoint Y (f z) := by
    intro X Y f z
    simp only [schemePoint_eq, Points.map_mk]
    refine Points.sound ⟨Spec (X.residueField z), ⟨X.residueField z, Field.toIsField _, ⟨Iso.refl _⟩⟩,
      𝟙 _, Spec.map (f.residueFieldMap z), ?_⟩
    simp only [yoneda_obj_map, yoneda_map_app, op_id, unop_id, Quiver.Hom.unop_op,
      Category.id_comp]
    exact (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField f z).symm
  -- Helper: any spectrum of a field is nonempty.
  have hSpecField_ne : ∀ {S : Scheme.{u}}, IsSpecOfField S → Nonempty S := by
    rintro S ⟨K, hK, ⟨eK⟩⟩
    let _ := hK.toField
    let eK' : S ≅ Spec (CommRingCat.of K) := eK
    exact ⟨eK'.inv default⟩
  -- Helper: along any chart `u`, preimage of `Set.range (Points.map f)` is `Set.range (hf.snd u)`.
  have hChartPreimage : ∀ {M : SchemePresheaf.{u}} {X U : Scheme.{u}}
      (f : yoneda.obj X ⟶ M) (hf : yoneda.relativelyRepresentable f) (u : yoneda.obj U ⟶ M),
      (fun y : U => Points.map u (schemePoint U y)) ⁻¹' Set.range (Points.map f) =
        Set.range (hf.snd u) := by
    intro M X U f hf u
    ext y
    constructor
    · intro hy
      obtain ⟨pt, hpt⟩ := hy
      revert hpt
      refine Points.ind ?_ pt
      intro a hpt
      let xy : Spec (U.residueField y) ⟶ U := U.fromSpecResidueField y
      obtain ⟨L, hL, i, k, he⟩ := (points_mk_eq_iff (X := M)
        (a := ⟨a.S, a.isSpecOfField, f.app _ a.x⟩)
        (b := ⟨Spec (U.residueField y), ⟨U.residueField y, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          u.app _ xy⟩)).1 (by simpa only [schemePoint_eq, Points.map_mk, xy] using hpt)
      have hEq : f.app (op L) (i ≫ a.x) = u.app (op L) (k ≫ xy) := by
        calc f.app (op L) (i ≫ a.x)
            = f.app (op L) ((yoneda.obj X).map i.op a.x) := by simp
          _ = M.map i.op (f.app (op a.S) a.x) := by
              simpa using (f.naturality_apply i.op a.x)
          _ = M.map k.op (u.app _ xy) := he
          _ = u.app (op L) ((yoneda.obj U).map k.op xy) := by
              simpa using (u.naturality_apply k.op xy).symm
          _ = u.app (op L) (k ≫ xy) := by simp
      have hnat : yoneda.map (i ≫ a.x) ≫ f = yoneda.map (k ≫ xy) ≫ u := by
        apply yonedaEquiv.injective
        rw [yonedaEquiv_comp, yonedaEquiv_comp, yonedaEquiv_yoneda_map, yonedaEquiv_yoneda_map]
        exact hEq
      let ℓ : L ⟶ hf.pullback u := hf.lift' (i ≫ a.x) (k ≫ xy) hnat
      let ptL : L := Classical.choice (hSpecField_ne hL)
      refine ⟨ℓ ptL, ?_⟩
      rw [← Scheme.Hom.comp_apply ℓ (hf.snd u), hf.lift'_snd (i ≫ a.x) (k ≫ xy) hnat,
        Scheme.Hom.comp_apply]
      exact Scheme.fromSpecResidueField_apply y (k ptL)
    · intro hy
      obtain ⟨z, rfl⟩ := hy
      refine ⟨Points.map (yoneda.map (hf.fst' u)) (schemePoint (hf.pullback u) z), ?_⟩
      have hw : yoneda.map (hf.fst' u) ≫ f = yoneda.map (hf.snd u) ≫ u := by
        simpa [hf.map_fst' u] using hf.w u
      rw [← pointsMap_comp, hw, pointsMap_comp, hSchemePoint_map]
  -- Helper: range of `Points.map f` is open for any representable étale `f : yoneda.obj X ⟶ M`.
  have hRange_open : ∀ {M : SchemePresheaf.{u}} {X : Scheme.{u}} (f : yoneda.obj X ⟶ M),
      MorphismProperty.presheaf @Etale f → IsOpen (Set.range (Points.map f)) := by
    intro M X f hf
    rw [isOpen_iSup_iff]
    intro U
    rw [isOpen_iSup_iff]
    intro u
    rw [isOpen_coinduced, hChartPreimage f hf.rep u]
    have het : Etale (hf.rep.snd u) := hf.property_snd u
    have huo : UniversallyOpen (hf.rep.snd u) := inferInstance
    exact (hf.rep.snd u).isOpenMap.isOpen_range
  -- Helper: `schemePoint X` is injective.
  have hSchemePoint_inj : ∀ {X : Scheme.{u}}, Function.Injective (schemePoint X) := by
    intro X x₁ x₂ h
    rw [schemePoint_eq, schemePoint_eq] at h
    obtain ⟨L, hL, i, j, hij⟩ := (points_mk_eq_iff (X := yoneda.obj X)).1 h
    let ptL : L := Classical.choice (hSpecField_ne hL)
    have heq : (i ≫ X.fromSpecResidueField x₁) ptL = (j ≫ X.fromSpecResidueField x₂) ptL :=
      congrArg (fun f : L ⟶ X => f ptL) (by simpa using hij)
    simpa [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply] using heq
  -- Helper: pullback of an étale atlas is an étale atlas.
  have hAtlas_of_isPullback : ∀ {M' M : SchemePresheaf.{u}} {U' U : Scheme.{u}}
      {k : U' ⟶ U} {a' : yoneda.obj U' ⟶ M'} {a : yoneda.obj U ⟶ M} {ψ : M' ⟶ M},
      IsPullback (yoneda.map k) a' a ψ → EtaleAtlas a → EtaleAtlas a' := by
    intro M' M U' U k a' a ψ hpb ha
    have hrep' : yoneda.relativelyRepresentable a' :=
      MorphismProperty.of_isPullback hpb ha.relativelyRepresentable
    have hiso : ∀ ⦃T : Scheme.{u}⦄ (t : yoneda.obj T ⟶ M'),
        ∃ (eT : hrep'.pullback t ≅ ha.relativelyRepresentable.pullback (t ≫ ψ)),
          eT.hom ≫ ha.relativelyRepresentable.snd (t ≫ ψ) = hrep'.snd t := by
      intro T t
      have hpb1 : IsPullback (yoneda.map (hrep'.fst' t)) (yoneda.map (hrep'.snd t)) a' t := by
        simpa [hrep'.map_fst' t] using hrep'.isPullback t
      have hpb_paste : IsPullback (yoneda.map (hrep'.fst' t ≫ k))
          (yoneda.map (hrep'.snd t)) a (t ≫ ψ) := by
        simpa [Functor.map_comp] using hpb1.paste_horiz hpb
      have hpb2 : IsPullback (yoneda.map (ha.relativelyRepresentable.fst' (t ≫ ψ)))
          (yoneda.map (ha.relativelyRepresentable.snd (t ≫ ψ))) a (t ≫ ψ) := by
        simpa [ha.relativelyRepresentable.map_fst' (t ≫ ψ)] using
          ha.relativelyRepresentable.isPullback (t ≫ ψ)
      refine ⟨yoneda.preimageIso (IsPullback.isoIsPullback _ _ hpb_paste hpb2), ?_⟩
      apply yoneda.map_injective
      rw [Functor.map_comp]
      have hmap : yoneda.map (yoneda.preimageIso (IsPullback.isoIsPullback _ _ hpb_paste hpb2)).hom =
          (IsPullback.isoIsPullback _ _ hpb_paste hpb2).hom := yoneda.map_preimage _
      rw [hmap]
      exact IsPullback.isoIsPullback_hom_snd _ _ hpb_paste hpb2
    refine EtaleAtlas.of_snd hrep' ?_ ?_
    · intro T t
      obtain ⟨eT, heT⟩ := hiso t
      have : Etale (ha.relativelyRepresentable.snd (t ≫ ψ)) := ha.etale_snd (t ≫ ψ)
      rw [← heT]
      infer_instance
    · intro T t
      obtain ⟨eT, heT⟩ := hiso t
      have : Surjective (ha.relativelyRepresentable.snd (t ≫ ψ)) := ha.surjective_snd (t ≫ ψ)
      rw [← heT]
      infer_instance
  -- Helper: precomposing an étale atlas with an étale scheme morphism is representably étale.
  have hEtalePresheaf_comp : ∀ {M : SchemePresheaf.{u}} {X U : Scheme.{u}}
      (f : X ⟶ U) [Etale f] {a : yoneda.obj U ⟶ M},
      EtaleAtlas a → MorphismProperty.presheaf @Etale (yoneda.map f ≫ a) := by
    intro M X U f hf a ha
    have : MorphismProperty.RespectsIso @Etale.{u} :=
      MorphismProperty.IsStableUnderBaseChange.respectsIso
    have hrep_comp : yoneda.relativelyRepresentable (yoneda.map f ≫ a) :=
      MorphismProperty.comp_mem _ (yoneda.map f) a
        (Functor.relativelyRepresentable.map yoneda f) ha.relativelyRepresentable
    refine MorphismProperty.relative_of_snd hrep_comp fun T t => ?_
    have hpb_a : IsPullback (yoneda.map (ha.relativelyRepresentable.fst' t))
        (yoneda.map (ha.relativelyRepresentable.snd t)) a t := by
      simpa [ha.relativelyRepresentable.map_fst' t] using ha.relativelyRepresentable.isPullback t
    let P := pullback f (ha.relativelyRepresentable.fst' t)
    have hpb_f : IsPullback (yoneda.map (pullback.fst f (ha.relativelyRepresentable.fst' t)))
        (yoneda.map (pullback.snd f (ha.relativelyRepresentable.fst' t)))
        (yoneda.map f) (yoneda.map (ha.relativelyRepresentable.fst' t)) :=
      (IsPullback.of_hasPullback f (ha.relativelyRepresentable.fst' t)).map yoneda
    have hpb_paste : IsPullback (yoneda.map (pullback.fst f (ha.relativelyRepresentable.fst' t)))
        (yoneda.map (pullback.snd f (ha.relativelyRepresentable.fst' t) ≫
          ha.relativelyRepresentable.snd t)) (yoneda.map f ≫ a) t := by
      simpa [Functor.map_comp] using hpb_f.paste_vert hpb_a
    have hpb_rep : IsPullback (yoneda.map (hrep_comp.fst' t)) (yoneda.map (hrep_comp.snd t))
        (yoneda.map f ≫ a) t := by
      simpa [hrep_comp.map_fst' t] using hrep_comp.isPullback t
    let eP : hrep_comp.pullback t ≅ P :=
      yoneda.preimageIso (IsPullback.isoIsPullback _ _ hpb_rep hpb_paste)
    have heP_snd : eP.hom ≫ pullback.snd f (ha.relativelyRepresentable.fst' t) ≫
        ha.relativelyRepresentable.snd t = hrep_comp.snd t := by
      apply yoneda.map_injective
      rw [Functor.map_comp]
      have hmap : yoneda.map eP.hom = (IsPullback.isoIsPullback _ _ hpb_rep hpb_paste).hom :=
        yoneda.map_preimage _
      rw [hmap]
      exact IsPullback.isoIsPullback_hom_snd _ _ hpb_rep hpb_paste
    have : Etale (ha.relativelyRepresentable.snd t) := ha.etale_snd t
    rw [← heP_snd]
    infer_instance
  -- Helper: base change of `π.a` along any `t : T ⟶ E₀S` gives an étale atlas of `F ×_{h_E} h_T`.
  have hBaseAtlas : ∀ {T : Scheme.{u}} (t : T ⟶ E₀S),
      let aT : yoneda.obj (pullback g₀ t) ⟶ pullback q (yoneda.map (t ≫ ιE₀)) :=
        pullback.lift (yoneda.map (pullback.fst g₀ t ≫ pullback.fst gU ιE₀) ≫ π.a)
          (yoneda.map (pullback.snd g₀ t)) (by
            rw [Category.assoc, ← hgU_eq, ← Functor.map_comp, Category.assoc,
              pullback.condition, ← Category.assoc, pullback.condition,
              Category.assoc, Functor.map_comp])
      EtaleAtlas aT := by
    intro T t aT
    have hpb_scheme : IsPullback (pullback.fst g₀ t ≫ pullback.fst gU ιE₀) (pullback.snd g₀ t)
        gU (t ≫ ιE₀) :=
      (IsPullback.of_hasPullback g₀ t).paste_horiz (IsPullback.of_hasPullback gU ιE₀)
    have hpb_y : IsPullback (yoneda.map (pullback.fst g₀ t ≫ pullback.fst gU ιE₀))
        (yoneda.map (pullback.snd g₀ t)) (π.a ≫ q) (yoneda.map (t ≫ ιE₀)) := by
      simpa [hgU_eq] using hpb_scheme.map yoneda
    have hpb_aT : IsPullback (yoneda.map (pullback.fst g₀ t ≫ pullback.fst gU ιE₀)) aT π.a
        (pullback.fst q (yoneda.map (t ≫ ιE₀))) := by
      have hcomm : aT ≫ pullback.fst q (yoneda.map (t ≫ ιE₀)) =
          yoneda.map (pullback.fst g₀ t ≫ pullback.fst gU ιE₀) ≫ π.a := by simp [aT]
      have hleft' : IsPullback (yoneda.map (pullback.fst g₀ t ≫ pullback.fst gU ιE₀))
          (aT ≫ pullback.snd q (yoneda.map (t ≫ ιE₀)))
          (π.a ≫ q) (yoneda.map (t ≫ ιE₀)) := by simpa [aT] using hpb_y
      exact (IsPullback.of_right hleft'.flip hcomm
        (IsPullback.of_hasPullback q (yoneda.map (t ≫ ιE₀))).flip).flip
    exact hAtlas_of_isPullback hpb_aT π.isEtaleAtlas
  -- Step 4: Pointwise étale neighborhood `(Vx, vx, sx)` and closed immersion `Wx ⟶ Vx`
  -- open in `U₀ ×_{E₀} Vx` covering each `x : Points FΩ`.
  have hPointwise : ∀ x : Points FΩ,
      ∃ (Vx : Scheme.{u}) (vx : Vx ⟶ E₀S) (sx : Spec (.of Ω) ⟶ Vx)
        (Wx : Scheme.{u}) (σx : Wx ⟶ pullback g₀ vx),
        IsAffine Vx ∧ Etale vx ∧ sx ≫ vx = sΩ ∧
        IsOpenImmersion σx ∧ IsClosedImmersion (σx ≫ pullback.snd g₀ vx) ∧
        ∃ (mx : yoneda.obj (pullback (σx ≫ pullback.snd g₀ vx) sx) ⟶ FΩ),
          mx ≫ pullback.fst q (yoneda.map sE) =
            yoneda.map (pullback.fst (σx ≫ pullback.snd g₀ vx) sx ≫ σx ≫
              pullback.fst g₀ vx ≫ pullback.fst gU ιE₀) ≫ π.a ∧
          mx ≫ pullback.snd q (yoneda.map sE) =
            yoneda.map (pullback.snd (σx ≫ pullback.snd g₀ vx) sx) ∧
          MorphismProperty.presheaf @Etale mx ∧ x ∈ Set.range (Points.map mx) := by
    let UΩ : Scheme.{u} := pullback g₀ sΩ
    let uΩ_to_U₀ : UΩ ⟶ U₀ := pullback.fst g₀ sΩ
    let gΩ : UΩ ⟶ Spec (.of Ω) := pullback.snd g₀ sΩ
    let aΩ : yoneda.obj UΩ ⟶ FΩ :=
      pullback.lift (yoneda.map (uΩ_to_U₀ ≫ pullback.fst gU ιE₀) ≫ π.a) (yoneda.map gΩ) (by
        rw [Category.assoc, ← hgU_eq, ← Functor.map_comp, Category.assoc,
          pullback.condition, ← Category.assoc, pullback.condition,
          Category.assoc, Functor.map_comp])
    have haΩ_atlas : EtaleAtlas aΩ := hBaseAtlas sΩ
    have : Unramified g₀ := hg₀_unram
    have hgΩ_unram : Unramified gΩ := by dsimp [gΩ]; infer_instance
    have : LocallyQuasiFinite gΩ := LocallyQuasiFinite.of_formallyUnramified gΩ
    intro x
    -- Lift `x : Points FΩ` to a point `u : UΩ` along the étale atlas `aΩ`.
    have hLift : ∃ u : UΩ, Points.map aΩ (schemePoint UΩ u) = x := by
      refine Points.ind ?_ x
      intro a
      let t : yoneda.obj a.S ⟶ FΩ := yonedaEquiv.symm a.x
      let pt : a.S := Classical.choice (hSpecField_ne a.isSpecOfField)
      have hta : Points.map t (schemePoint a.S pt) = Points.mk a := by
        simp only [schemePoint_eq, Points.map_mk]
        refine Points.sound ⟨Spec (a.S.residueField pt),
          ⟨a.S.residueField pt, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          𝟙 _, a.S.fromSpecResidueField pt, ?_⟩
        simp only [op_id, CategoryTheory.Functor.map_id, types_id_apply]
        have hnat := t.naturality_apply (a.S.fromSpecResidueField pt).op (𝟙 a.S)
        simp only [yoneda_obj_map, Quiver.Hom.unop_op] at hnat
        have ht1 : t.app (op a.S) (𝟙 a.S) = a.x := by simp [t]
        rw [ht1] at hnat
        exact hnat.symm
      obtain ⟨w, hw⟩ := (haΩ_atlas.surjective_snd t).surj pt
      refine ⟨haΩ_atlas.relativelyRepresentable.fst' t w, ?_⟩
      have hcomm : yoneda.map (haΩ_atlas.relativelyRepresentable.fst' t) ≫ aΩ =
          yoneda.map (haΩ_atlas.relativelyRepresentable.snd t) ≫ t := by
        simpa [haΩ_atlas.relativelyRepresentable.map_fst' t] using
          haΩ_atlas.relativelyRepresentable.w t
      let pw := schemePoint (haΩ_atlas.relativelyRepresentable.pullback t) w
      rw [← hta, ← hw]
      calc Points.map aΩ (schemePoint UΩ (haΩ_atlas.relativelyRepresentable.fst' t w))
          = Points.map aΩ (Points.map (yoneda.map (haΩ_atlas.relativelyRepresentable.fst' t)) pw) := by
              rw [hSchemePoint_map]
        _ = Points.map (yoneda.map (haΩ_atlas.relativelyRepresentable.fst' t) ≫ aΩ) pw :=
              (pointsMap_comp _ _ _).symm
        _ = Points.map (yoneda.map (haΩ_atlas.relativelyRepresentable.snd t) ≫ t) pw := by
              rw [hcomm]
        _ = Points.map t (schemePoint a.S (haΩ_atlas.relativelyRepresentable.snd t w)) := by
              rw [pointsMap_comp, hSchemePoint_map]
    obtain ⟨u, hu⟩ := hLift
    -- Since `gΩ : UΩ ⟶ Spec Ω` is unramified and `Ω` is algebraically closed, `κ(u) ≅ Ω`,
    -- giving a section `u_sec : Spec Ω ⟶ UΩ` hitting `u`.
    let eΩ : (Spec (.of Ω)).residueField (gΩ u) ≅ .of Ω :=
      Scheme.Spec.residueFieldIsoOfField (gΩ u)
    let φu : CommRingCat.of Ω ⟶ UΩ.residueField u := eΩ.inv ≫ gΩ.residueFieldMap u
    have hφu_iso : IsIso φu := by
      let _ : Algebra ((Spec (.of Ω)).residueField (gΩ u)) (UΩ.residueField u) :=
        (gΩ.residueFieldMap u).hom.toAlgebra
      have hfin1 : Module.Finite ((Spec (.of Ω)).residueField (gΩ u)) (UΩ.residueField u) :=
        gΩ.finite_residueField u
      let _ : Algebra Ω (UΩ.residueField u) := φu.hom.toAlgebra
      let _ : Algebra Ω ((Spec (.of Ω)).residueField (gΩ u)) := eΩ.inv.hom.toAlgebra
      have : IsScalarTower Ω ((Spec (.of Ω)).residueField (gΩ u)) (UΩ.residueField u) :=
        IsScalarTower.of_algebraMap_eq (fun _ => rfl)
      have hfin0 : Module.Finite Ω ((Spec (.of Ω)).residueField (gΩ u)) := by
        have hbij : Function.Bijective eΩ.inv.hom :=
          (ConcreteCategory.isIso_iff_bijective eΩ.inv).mp inferInstance
        exact Module.Finite.of_surjective (Algebra.linearMap Ω _) hbij.2
      have hfin2 : Module.Finite Ω (UΩ.residueField u) := Module.Finite.trans
        ((Spec (.of Ω)).residueField (gΩ u)) _
      have : Algebra.IsIntegral Ω (UΩ.residueField u) := Algebra.IsIntegral.of_finite Ω _
      have hbij : Function.Bijective φu.hom :=
        IsAlgClosed.algebraMap_bijective_of_isIntegral (k := Ω) (K := UΩ.residueField u)
      exact (ConcreteCategory.isIso_iff_bijective φu).mpr hbij
    have heΩ_spec : Spec.map eΩ.inv = (Spec (.of Ω)).fromSpecResidueField (gΩ u) := by
      rw [Scheme.fromSpecResidueField, Spec.fromSpecStalk_eq, ← Spec.map_comp,
        Scheme.Spec.residueFieldIsoOfField_inv, Scheme.Γevaluation, Category.assoc]
      rfl
    let u_sec : Spec (.of Ω) ⟶ UΩ := Spec.map (inv φu) ≫ UΩ.fromSpecResidueField u
    have hu_sec_gΩ : u_sec ≫ gΩ = 𝟙 (Spec (.of Ω)) := by
      calc u_sec ≫ gΩ
          = Spec.map (inv φu) ≫ UΩ.fromSpecResidueField u ≫ gΩ := Category.assoc _ _ _
        _ = Spec.map (inv φu) ≫ Spec.map (gΩ.residueFieldMap u) ≫
              (Spec (.of Ω)).fromSpecResidueField (gΩ u) := by
              rw [Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
        _ = Spec.map (inv φu) ≫ Spec.map (gΩ.residueFieldMap u) ≫ Spec.map eΩ.inv := by
              rw [← heΩ_spec]
        _ = Spec.map (eΩ.inv ≫ gΩ.residueFieldMap u ≫ inv φu) := by
              simp only [Spec.map_comp, Category.assoc]
        _ = Spec.map (φu ≫ inv φu) := by simp [φu, Category.assoc]
        _ = 𝟙 (Spec (.of Ω)) := by simp
    have hu_sec_apply : u_sec (default : Spec (.of Ω)) = u := by
      simp only [u_sec, Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
    -- Apply TauCeti's étale local structure of unramified morphisms to `g₀ ≫ hE₀.isoSpec.hom`
    -- at `z = uΩ_to_U₀ u`.
    have : Unramified (g₀ ≫ hE₀.isoSpec.hom) := by infer_instance
    obtain ⟨Ez, _, _, _, Wx, ιx, jx, wx, hιx, hjx, hcomm_x, hwx⟩ :=
      (g₀ ≫ hE₀.isoSpec.hom).exists_isClosedImmersion_etale_of_unramified (uΩ_to_U₀ u)
    let Vx : Scheme.{u} := Spec (.of Ez)
    let vx : Vx ⟶ E₀S := Spec.algebraMap Γ(E, E₀) Ez ≫ hE₀.isoSpec.inv
    have hvx_et : Etale vx := by
      have : Etale (Spec.algebraMap Γ(E, E₀) Ez) :=
        (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr inferInstance)
      dsimp [vx]
      infer_instance
    have hjx_comm : jx ≫ vx = ιx ≫ g₀ := by
      calc jx ≫ vx
          = (jx ≫ Spec.algebraMap Γ(E, E₀) Ez) ≫ hE₀.isoSpec.inv := by simp [vx, Category.assoc]
        _ = (ιx ≫ g₀ ≫ hE₀.isoSpec.hom) ≫ hE₀.isoSpec.inv := by rw [hcomm_x]
        _ = ιx ≫ g₀ := by simp [Category.assoc]
    -- Factor `u_sec ≫ uΩ_to_U₀` through the open immersion `ιx : Wx ⟶ U₀`.
    have hrange_sub : Set.range (u_sec ≫ uΩ_to_U₀) ⊆ Set.range ιx := by
      rintro _ ⟨y, rfl⟩
      rw [Subsingleton.elim y (default : Spec (.of Ω)), Scheme.Hom.comp_apply, hu_sec_apply]
      exact ⟨wx, hwx⟩
    let kx : Spec (.of Ω) ⟶ Wx := IsOpenImmersion.lift ιx (u_sec ≫ uΩ_to_U₀) hrange_sub
    have hkx_ι : kx ≫ ιx = u_sec ≫ uΩ_to_U₀ := IsOpenImmersion.lift_fac ιx _ hrange_sub
    let sx : Spec (.of Ω) ⟶ Vx := kx ≫ jx
    have hsx_comm : sx ≫ vx = sΩ := by
      calc sx ≫ vx = kx ≫ jx ≫ vx := Category.assoc _ _ _
        _ = kx ≫ ιx ≫ g₀ := by rw [hjx_comm]
        _ = (kx ≫ ιx) ≫ g₀ := (Category.assoc _ _ _).symm
        _ = (u_sec ≫ uΩ_to_U₀) ≫ g₀ := by rw [hkx_ι]
        _ = u_sec ≫ uΩ_to_U₀ ≫ g₀ := Category.assoc _ _ _
        _ = u_sec ≫ gΩ ≫ sΩ := by rw [pullback.condition]
        _ = (u_sec ≫ gΩ) ≫ sΩ := (Category.assoc _ _ _).symm
        _ = sΩ := by rw [hu_sec_gΩ, Category.id_comp]
    -- Lift `(ιx, jx)` to an open immersion `σx : Wx ⟶ pullback g₀ vx`.
    have : Etale vx := hvx_et
    let σx : Wx ⟶ pullback g₀ vx := (IsPullback.of_hasPullback g₀ vx).lift ιx jx hjx_comm.symm
    have hσx_fst : σx ≫ pullback.fst g₀ vx = ιx :=
      (IsPullback.of_hasPullback g₀ vx).lift_fst ιx jx hjx_comm.symm
    have hσx_snd : σx ≫ pullback.snd g₀ vx = jx :=
      (IsPullback.of_hasPullback g₀ vx).lift_snd ιx jx hjx_comm.symm
    have hσx_open : IsOpenImmersion σx :=
      isOpenImmersion_lift_of_isPullback (IsPullback.of_hasPullback g₀ vx) hjx_comm.symm
    have hσx_closed : IsClosedImmersion (σx ≫ pullback.snd g₀ vx) := by
      rwa [hσx_snd]
    -- Pull back `σx` along `sx` to get an open immersion `θ : WxΩ ⟶ UΩ`, and set `mx = h_θ ≫ aΩ`.
    let WxΩ : Scheme.{u} := pullback (σx ≫ pullback.snd g₀ vx) sx
    let θ : WxΩ ⟶ UΩ :=
      pullback.lift (pullback.fst (σx ≫ pullback.snd g₀ vx) sx ≫ σx ≫ pullback.fst g₀ vx)
        (pullback.snd (σx ≫ pullback.snd g₀ vx) sx) (by
          rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc σx,
            ← Category.assoc, pullback.condition, Category.assoc, hsx_comm])
    have hθ_open : IsOpenImmersion θ := by
      let ψ_pb : UΩ ⟶ pullback g₀ vx :=
        pullback.lift uΩ_to_U₀ (gΩ ≫ sx) (by rw [Category.assoc, hsx_comm, pullback.condition])
      have hpb_bot : IsPullback ψ_pb gΩ (pullback.snd g₀ vx) sx := by
        have hleft : IsPullback uΩ_to_U₀ gΩ g₀ (sx ≫ vx) := by
          simpa [hsx_comm] using IsPullback.of_hasPullback g₀ sΩ
        have hcomm : ψ_pb ≫ pullback.fst g₀ vx = uΩ_to_U₀ := by simp [ψ_pb]
        have hcomm2 : ψ_pb ≫ pullback.snd g₀ vx = gΩ ≫ sx := by simp [ψ_pb]
        exact IsPullback.of_right (by simpa [hcomm] using hleft) hcomm2
          (IsPullback.of_hasPullback g₀ vx)
      have hcomm_top : θ ≫ ψ_pb = pullback.fst (σx ≫ pullback.snd g₀ vx) sx ≫ σx := by
        apply pullback.hom_ext
        · simp [θ, ψ_pb, uΩ_to_U₀]
        · simp [θ, ψ_pb, gΩ, Category.assoc, ← pullback.condition]
      have hleft_top : IsPullback (pullback.fst (σx ≫ pullback.snd g₀ vx) sx)
          (θ ≫ gΩ) (σx ≫ pullback.snd g₀ vx) sx := by
        simpa [θ, gΩ] using IsPullback.of_hasPullback (σx ≫ pullback.snd g₀ vx) sx
      have hpb_top : IsPullback (pullback.fst (σx ≫ pullback.snd g₀ vx) sx) θ σx ψ_pb :=
        (IsPullback.of_right hleft_top.flip hcomm_top hpb_bot.flip).flip
      exact MorphismProperty.of_isPullback hpb_top hσx_open
    have : Etale θ := inferInstance
    let mx : yoneda.obj WxΩ ⟶ FΩ := yoneda.map θ ≫ aΩ
    have hmx_et : MorphismProperty.presheaf @Etale mx := hEtalePresheaf_comp θ haΩ_atlas
    have hx_mem : x ∈ Set.range (Points.map mx) := by
      let ℓ : Spec (.of Ω) ⟶ WxΩ :=
        pullback.lift kx (𝟙 (Spec (.of Ω))) (by simp [sx, hσx_snd])
      have hℓθ : ℓ ≫ θ = u_sec := by
        apply pullback.hom_ext
        · simp [ℓ, θ, hσx_fst, hkx_ι, uΩ_to_U₀]
        · simp [ℓ, θ, hu_sec_gΩ, gΩ]
      refine ⟨schemePoint WxΩ (ℓ (default : Spec (.of Ω))), ?_⟩
      calc Points.map mx (schemePoint WxΩ (ℓ (default : Spec (.of Ω))))
          = Points.map aΩ (Points.map (yoneda.map θ) (schemePoint WxΩ (ℓ default))) :=
              pointsMap_comp _ _ _
        _ = Points.map aΩ (schemePoint UΩ (θ (ℓ default))) := by rw [hSchemePoint_map]
        _ = Points.map aΩ (schemePoint UΩ ((ℓ ≫ θ) default)) := by rw [Scheme.Hom.comp_apply]
        _ = Points.map aΩ (schemePoint UΩ u) := by rw [hℓθ, hu_sec_apply]
        _ = x := hu
    refine ⟨Vx, vx, sx, Wx, σx, inferInstance, hvx_et, hsx_comm, hσx_open, hσx_closed,
      mx, ?_, ?_, hmx_et, hx_mem⟩
    · dsimp only [mx, aΩ]
      rw [Category.assoc, pullback.lift_fst, ← Category.assoc, ← Functor.map_comp]
      simp [θ, uΩ_to_U₀, Category.assoc]
    · simp [mx, aΩ, θ, gΩ, ← Functor.map_comp]
  -- Step 5: Compactness extracts finitely many pieces covering `Points FΩ`.
  choose Vx vx sx Wx σx hVx_aff hvx_et hsx_comm hσx_open hσx_closed mx hmx_fst hmx_snd hmx_et hx_mem
    using hPointwise
  obtain ⟨S, hS_cover⟩ := isCompact_univ.elim_finite_subcover
    (fun x : Points FΩ => Set.range (Points.map (mx x)))
    (fun x => hRange_open (mx x) (hmx_et x))
    (fun x _ => Set.mem_iUnion.2 ⟨x, hx_mem x⟩)
  -- Step 6: Finite fiber product `V` of `{Vx x | x ∈ S}` over `E₀` with lift `sV : Spec Ω ⟶ V`.
  have hProd : ∃ (V : Scheme.{u}) (v : V ⟶ E₀S) (sV : Spec (.of Ω) ⟶ V)
      (p : ∀ x ∈ S, V ⟶ Vx x),
      IsAffine V ∧ Etale v ∧ sV ≫ v = sΩ ∧
      (∀ x (hx : x ∈ S), p x hx ≫ vx x = v) ∧
      (∀ x (hx : x ∈ S), sV ≫ p x hx = sx x) := by
    classical
    refine Finset.induction_on S ?_ ?_
    · exact ⟨E₀S, 𝟙 E₀S, sΩ, fun _ h => absurd h (Finset.notMem_empty _),
        inferInstance, inferInstance, Category.comp_id _,
        fun _ h => absurd h (Finset.notMem_empty _),
        fun _ h => absurd h (Finset.notMem_empty _)⟩
    · intro a S' ha ⟨V', v', sV', p', hV'_aff, hv'_et, hsV'_comm, hp'_comm, hsV'_p'⟩
      have : IsAffine V' := hV'_aff
      have : IsAffine (Vx a) := hVx_aff a
      have : Etale v' := hv'_et
      have : Etale (vx a) := hvx_et a
      let V : Scheme.{u} := pullback v' (vx a)
      let v : V ⟶ E₀S := pullback.fst v' (vx a) ≫ v'
      let sV : Spec (.of Ω) ⟶ V := pullback.lift sV' (sx a) (by rw [hsV'_comm, hsx_comm a])
      have hv_et : Etale v := by dsimp [v]; infer_instance
      refine ⟨V, v, sV,
        fun x hx => if hxa : x = a then pullback.snd v' (vx a) ≫ eqToHom (by rw [hxa])
          else pullback.fst v' (vx a) ≫ p' x (Finset.mem_of_mem_insert_of_ne hx hxa),
        inferInstance, hv_et, ?_, ?_, ?_⟩
      · simp [v, sV, hsV'_comm]
      · intro x hx
        dsimp only
        split_ifs with hxa
        · subst hxa
          simpa [v] using (pullback.condition (f := v') (g := vx x)).symm
        · rw [Category.assoc, hp'_comm x (Finset.mem_of_mem_insert_of_ne hx hxa)]
      · intro x hx
        dsimp only
        split_ifs with hxa
        · subst hxa
          simp [sV]
        · simp [sV, hsV'_p' x (Finset.mem_of_mem_insert_of_ne hx hxa)]
  obtain ⟨V, v, sV, p, hV_aff, hv_et, hsV_comm, hp_comm, hsV_p⟩ := hProd
  -- Step 7: Pull back `Wx x` along `p x hx` and form finite coproduct `W ⟶ V`.
  let vE : V ⟶ E := v ≫ ιE₀
  let FV : SchemePresheaf.{u} := pullback q (yoneda.map vE)
  have hBuildW : ∃ (W : Scheme.{u}) (aW : yoneda.obj W ⟶ FV) (wV : W ⟶ V),
      IsFinite wV ∧ MorphismProperty.presheaf @Etale aW ∧
      aW ≫ pullback.snd q (yoneda.map vE) = yoneda.map wV ∧
      ∀ z : Points FV,
        Points.map (pullback.snd q (yoneda.map vE)) z =
          schemePoint V (sV (default : Spec (.of Ω))) →
        z ∈ Set.range (Points.map aW) := by
    let UV : Scheme.{u} := pullback g₀ v
    let aV : yoneda.obj UV ⟶ FV :=
      pullback.lift (yoneda.map (pullback.fst g₀ v ≫ pullback.fst gU ιE₀) ≫ π.a)
        (yoneda.map (pullback.snd g₀ v)) (by
          rw [Category.assoc, ← hgU_eq, ← Functor.map_comp, Category.assoc,
            pullback.condition, ← Category.assoc, pullback.condition,
            Category.assoc, Functor.map_comp])
    have haV_atlas : EtaleAtlas aV := hBaseAtlas v
    -- Index `S` by `ι := ULift.{u} (Fin S.toList.length)` (small in universe `u` and finite).
    let L : List (Points FΩ) := S.toList
    let ι := ULift.{u} (Fin L.length)
    let xi : ι → Points FΩ := fun i => L[i.down]
    have hxi_mem : ∀ i : ι, xi i ∈ S := fun i => Finset.mem_toList.1 (List.getElem_mem _)
    let Wi : ι → Scheme.{u} := fun i =>
      pullback (σx (xi i) ≫ pullback.snd g₀ (vx (xi i))) (p (xi i) (hxi_mem i))
    let wiV : ∀ i : ι, Wi i ⟶ V := fun i => pullback.snd _ _
    have hwiV_closed : ∀ i : ι, IsClosedImmersion (wiV i) := fun i => by
      have : IsClosedImmersion (σx (xi i) ≫ pullback.snd g₀ (vx (xi i))) := hσx_closed (xi i)
      dsimp [wiV]
      infer_instance
    have hwiV_fin : ∀ i : ι, IsFinite (wiV i) := fun i => by
      have : IsClosedImmersion (wiV i) := hwiV_closed i
      infer_instance
    have hWi_aff : ∀ i : ι, IsAffine (Wi i) := fun i => by
      have : IsAffine V := hV_aff
      have : IsClosedImmersion (wiV i) := hwiV_closed i
      exact isAffine_of_isAffineHom (wiV i)
    let wiUV : ∀ i : ι, Wi i ⟶ UV := fun i =>
      pullback.lift
        (pullback.fst (σx (xi i) ≫ pullback.snd g₀ (vx (xi i))) (p (xi i) (hxi_mem i)) ≫
          σx (xi i) ≫ pullback.fst g₀ (vx (xi i)))
        (wiV i) (by
          rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc (σx _),
            ← Category.assoc, pullback.condition, Category.assoc, hp_comm (xi i) (hxi_mem i)])
    have hwiUV_open : ∀ i : ι, IsOpenImmersion (wiUV i) := fun i => by
      let ψi : UV ⟶ pullback g₀ (vx (xi i)) :=
        pullback.lift (pullback.fst g₀ v) (pullback.snd g₀ v ≫ p (xi i) (hxi_mem i)) (by
          rw [Category.assoc, hp_comm (xi i) (hxi_mem i), pullback.condition])
      have hpb_bot : IsPullback ψi (pullback.snd g₀ v) (pullback.snd g₀ (vx (xi i)))
          (p (xi i) (hxi_mem i)) := by
        have hleft : IsPullback (pullback.fst g₀ v) (pullback.snd g₀ v) g₀
            (p (xi i) (hxi_mem i) ≫ vx (xi i)) := by
          simpa [hp_comm (xi i) (hxi_mem i)] using IsPullback.of_hasPullback g₀ v
        have hcomm1 : ψi ≫ pullback.fst g₀ (vx (xi i)) = pullback.fst g₀ v := by simp [ψi]
        have hcomm2 : ψi ≫ pullback.snd g₀ (vx (xi i)) =
            pullback.snd g₀ v ≫ p (xi i) (hxi_mem i) := by simp [ψi]
        exact IsPullback.of_right (by simpa [hcomm1] using hleft) hcomm2
          (IsPullback.of_hasPullback g₀ (vx (xi i)))
      have hcomm_top : wiUV i ≫ ψi =
          pullback.fst (σx (xi i) ≫ pullback.snd g₀ (vx (xi i))) (p (xi i) (hxi_mem i)) ≫
            σx (xi i) := by
        apply pullback.hom_ext
        · simp [wiUV, ψi]
        · simp [wiUV, ψi, Category.assoc, ← pullback.condition, wiV]
      have hleft_top : IsPullback
          (pullback.fst (σx (xi i) ≫ pullback.snd g₀ (vx (xi i))) (p (xi i) (hxi_mem i)))
          (wiUV i ≫ pullback.snd g₀ v) (σx (xi i) ≫ pullback.snd g₀ (vx (xi i)))
          (p (xi i) (hxi_mem i)) := by
        simpa [wiUV, wiV] using
          IsPullback.of_hasPullback (σx (xi i) ≫ pullback.snd g₀ (vx (xi i))) (p (xi i) (hxi_mem i))
      have hpb_top : IsPullback
          (pullback.fst (σx (xi i) ≫ pullback.snd g₀ (vx (xi i))) (p (xi i) (hxi_mem i)))
          (wiUV i) (σx (xi i)) ψi :=
        (IsPullback.of_right hleft_top.flip hcomm_top hpb_bot.flip).flip
      exact MorphismProperty.of_isPullback hpb_top (hσx_open (xi i))
    let W : Scheme.{u} := ∐ Wi
    let wUV : W ⟶ UV := Sigma.desc wiUV
    let wV : W ⟶ V := Sigma.desc wiV
    have hwUV_et : Etale wUV := by
      have : IsZariskiLocalAtSource @Etale.{u} :=
        HasRingHomProperty.instIsZariskiLocalAtSource (P := @Etale.{u})
      exact IsZariskiLocalAtSource.sigmaDesc (P := @Etale) fun i => by
        have := hwiUV_open i
        infer_instance
    have hwUV_snd : wUV ≫ pullback.snd g₀ v = wV := by
      apply Sigma.hom_ext
      intro i
      simp [wUV, wV, wiUV, wiV]
    have hwV_fin : IsFinite wV := by
      have : IsAffine V := hV_aff
      have : ∀ i : ι, IsAffine (Wi i) := hWi_aff
      let eW : W ≅ Spec (.of (∀ i : ι, Γ(Wi i, ⊤))) :=
        Limits.Sigma.mapIso (fun i => (Wi i).isoSpec) ≪≫
          asIso (sigmaSpec (fun i : ι => Γ(Wi i, ⊤)))
      let πRing : Γ(V, ⊤) ⟶ CommRingCat.of (∀ i : ι, Γ(Wi i, ⊤)) :=
        CommRingCat.ofHom (RingHom.pi fun i => (wiV i).appTop.hom)
      have hcomm_spec : eW.hom ≫ Spec.map πRing = wV ≫ V.isoSpec.hom := by
        apply Sigma.hom_ext
        intro i
        have hi : (Wi i).isoSpec.hom ≫ Spec.map (wiV i).appTop = wiV i ≫ V.isoSpec.hom := by
          simp [Scheme.isoSpec_hom_naturality]
        calc Sigma.ι Wi i ≫ eW.hom ≫ Spec.map πRing
            = (Wi i).isoSpec.hom ≫
                Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun j => Γ(Wi j, ⊤)) i)) ≫
                Spec.map πRing := by
                  simp [eW, Category.assoc]
          _ = (Wi i).isoSpec.hom ≫ Spec.map (wiV i).appTop := by
                rw [← Spec.map_comp]
                congr 1
          _ = wiV i ≫ V.isoSpec.hom := hi
          _ = Sigma.ι Wi i ≫ wV ≫ V.isoSpec.hom := by simp [wV]
      have hπ_fin : πRing.hom.Finite := by
        have hfin_i : ∀ i : ι, ((wiV i).appTop).hom.Finite := fun i =>
          (hwiV_fin i).finite_app ⊤ (isAffineOpen_top V)
        let _ : ∀ i : ι, Algebra Γ(V, ⊤) Γ(Wi i, ⊤) := fun i => (wiV i).appTop.hom.toAlgebra
        have : ∀ i : ι, Module.Finite Γ(V, ⊤) Γ(Wi i, ⊤) := fun i =>
          (RingHom.finite_algebraMap).mp (hfin_i i)
        have hfin_pi : Module.Finite Γ(V, ⊤) (∀ i : ι, Γ(Wi i, ⊤)) := Module.Finite.pi
        exact (RingHom.finite_algebraMap (A := Γ(V, ⊤))
          (B := (∀ i : ι, Γ(Wi i, ⊤)))).mpr hfin_pi
      have hSpec_fin : IsFinite (Spec.map πRing) := (IsFinite.SpecMap_iff πRing).mpr hπ_fin
      have hEq : wV = eW.hom ≫ Spec.map πRing ≫ V.isoSpec.inv := by
        rw [← Category.assoc, hcomm_spec, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rw [hEq]
      infer_instance
    let aW : yoneda.obj W ⟶ FV := yoneda.map wUV ≫ aV
    have haW_et : MorphismProperty.presheaf @Etale aW := hEtalePresheaf_comp wUV haV_atlas
    have haW_snd : aW ≫ pullback.snd q (yoneda.map vE) = yoneda.map wV := by
      simp [aW, aV, ← Functor.map_comp, hwUV_snd]
    -- Show every point `z : Points FV` over `sV default` lies in `Set.range (Points.map aW)`.
    have haW_fiber : ∀ z : Points FV,
        Points.map (pullback.snd q (yoneda.map vE)) z =
          schemePoint V (sV (default : Spec (.of Ω))) →
        z ∈ Set.range (Points.map aW) := by
      let ψΩV : FΩ ⟶ FV :=
        pullback.map q (yoneda.map sE) q (yoneda.map vE) (𝟙 F) (yoneda.map sV) (𝟙 _)
          (by simp) (by simp [sE, vE, ← Functor.map_comp, ← Category.assoc, hsV_comm])
      intro z hz
      revert hz
      refine Points.ind ?_ z
      intro a ha_eq
      let t : yoneda.obj a.S ⟶ FV := yonedaEquiv.symm a.x
      let fz : a.S ⟶ V := yoneda.preimage (t ≫ pullback.snd q (yoneda.map vE))
      let pt : a.S := Classical.choice (hSpecField_ne a.isSpecOfField)
      have hta : Points.map t (schemePoint a.S pt) = Points.mk a := by
        simp only [schemePoint_eq, Points.map_mk]
        refine Points.sound ⟨Spec (a.S.residueField pt),
          ⟨a.S.residueField pt, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          𝟙 _, a.S.fromSpecResidueField pt, ?_⟩
        simp only [op_id, CategoryTheory.Functor.map_id, types_id_apply]
        have hnat := t.naturality_apply (a.S.fromSpecResidueField pt).op (𝟙 a.S)
        simp only [yoneda_obj_map, Quiver.Hom.unop_op] at hnat
        have ht1 : t.app (op a.S) (𝟙 a.S) = a.x := by simp [t]
        rw [ht1] at hnat
        exact hnat.symm
      have hfz_pt : fz pt = sV (default : Spec (.of Ω)) := by
        apply hSchemePoint_inj
        calc schemePoint V (fz pt)
            = Points.map (yoneda.map fz) (schemePoint a.S pt) := (hSchemePoint_map fz pt).symm
          _ = Points.map (t ≫ pullback.snd q (yoneda.map vE)) (schemePoint a.S pt) := by
                rw [yoneda.map_preimage]
          _ = Points.map (pullback.snd q (yoneda.map vE)) (Points.map t (schemePoint a.S pt)) :=
                pointsMap_comp _ _ _
          _ = Points.map (pullback.snd q (yoneda.map vE)) (Points.mk a) := by rw [hta]
          _ = schemePoint V (sV (default : Spec (.of Ω))) := ha_eq
      obtain ⟨wP, -, -⟩ :=
        Scheme.Pullback.exists_preimage_pullback (f := fz) (g := sV) pt default hfz_pt
      let P : Scheme.{u} := pullback fz sV
      let Lf : Scheme.{u} := Spec (P.residueField wP)
      let k₁ : Lf ⟶ a.S := P.fromSpecResidueField wP ≫ pullback.fst fz sV
      let k₂ : Lf ⟶ Spec (.of Ω) := P.fromSpecResidueField wP ≫ pullback.snd fz sV
      have hk_comm : k₁ ≫ fz = k₂ ≫ sV := by
        simp [k₁, k₂, Category.assoc, pullback.condition]
      let yL : yoneda.obj Lf ⟶ FΩ :=
        pullback.lift (yoneda.map k₁ ≫ t ≫ pullback.fst q (yoneda.map vE)) (yoneda.map k₂) (by
          calc (yoneda.map k₁ ≫ t ≫ pullback.fst q (yoneda.map vE)) ≫ q
              = yoneda.map k₁ ≫ t ≫ pullback.fst q (yoneda.map vE) ≫ q := by
                  simp only [Category.assoc]
            _ = yoneda.map k₁ ≫ t ≫ pullback.snd q (yoneda.map vE) ≫ yoneda.map vE := by
                  rw [pullback.condition]
            _ = yoneda.map k₁ ≫ (t ≫ pullback.snd q (yoneda.map vE)) ≫ yoneda.map vE := by
                  simp only [Category.assoc]
            _ = yoneda.map k₁ ≫ yoneda.map fz ≫ yoneda.map vE := by
                  rw [yoneda.map_preimage]
            _ = yoneda.map ((k₁ ≫ fz) ≫ vE) := by
                  simp only [Functor.map_comp, Category.assoc]
            _ = yoneda.map ((k₂ ≫ sV) ≫ vE) := by rw [hk_comm]
            _ = yoneda.map k₂ ≫ yoneda.map sE := by
                  simp only [vE, sE, Functor.map_comp, Category.assoc, ← Category.assoc sV, hsV_comm])
      have hyL_ψ : yL ≫ ψΩV = yoneda.map k₁ ≫ t := by
        apply pullback.hom_ext
        · simp [yL, ψΩV]
        · calc (yL ≫ ψΩV) ≫ pullback.snd q (yoneda.map vE)
              = yoneda.map (k₂ ≫ sV) := by simp [yL, ψΩV, Functor.map_comp]
            _ = yoneda.map (k₁ ≫ fz) := by rw [hk_comm]
            _ = yoneda.map k₁ ≫ t ≫ pullback.snd q (yoneda.map vE) := by
                  rw [Functor.map_comp, yoneda.map_preimage]
            _ = (yoneda.map k₁ ≫ t) ≫ pullback.snd q (yoneda.map vE) := (Category.assoc _ _ _).symm
      let xL : Points FΩ := Points.map yL (schemePoint Lf default)
      have hxL_to_a : Points.map ψΩV xL = Points.mk a := by
        have h1 : Points.map ψΩV xL = Points.map (yoneda.map k₁ ≫ t) (schemePoint Lf default) := by
          dsimp [xL]
          rw [← pointsMap_comp, hyL_ψ]
        rw [h1, pointsMap_comp, hSchemePoint_map]
        have hk₁_pt : k₁ default = pt := by
          have : Subsingleton a.S := by
            obtain ⟨K, hK, ⟨eK⟩⟩ := a.isSpecOfField
            let _ := hK.toField
            let eK' : a.S ≅ Spec (CommRingCat.of K) := eK
            exact ⟨fun b₁ b₂ => by
              rw [← Scheme.hom_inv_apply eK' b₁, ← Scheme.hom_inv_apply eK' b₂,
                Subsingleton.elim (eK'.hom b₁) (eK'.hom b₂)]⟩
          exact Subsingleton.elim _ _
        rw [hk₁_pt, hta]
      have hxL_cov : xL ∈ ⋃ x ∈ S, Set.range (Points.map (mx x)) := hS_cover (Set.mem_univ xL)
      simp only [Set.mem_iUnion] at hxL_cov
      obtain ⟨x₀, hx₀S, q₀, hq₀⟩ := hxL_cov
      obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.1 (Finset.mem_toList.2 hx₀S)
      let i : ι := ⟨⟨idx, hidx_lt⟩⟩
      have hxi_eq : xi i = x₀ := hidx_eq
      subst hxi_eq
      let lift_i : pullback (σx (xi i) ≫ pullback.snd g₀ (vx (xi i))) (sx (xi i)) ⟶ Wi i :=
        pullback.lift
          (pullback.fst (σx (xi i) ≫ pullback.snd g₀ (vx (xi i))) (sx (xi i)))
          (pullback.snd (σx (xi i) ≫ pullback.snd g₀ (vx (xi i))) (sx (xi i)) ≫ sV)
          (by rw [Category.assoc, hsV_p (xi i) (hxi_mem i), pullback.condition])
      have hlift_comm : yoneda.map (lift_i ≫ Sigma.ι Wi i) ≫ aW = mx (xi i) ≫ ψΩV := by
        apply pullback.hom_ext
        · calc (yoneda.map (lift_i ≫ Sigma.ι Wi i) ≫ aW) ≫ pullback.fst q (yoneda.map vE)
              = yoneda.map (lift_i ≫ Sigma.ι Wi i ≫ wUV ≫ pullback.fst g₀ v ≫
                  pullback.fst gU ιE₀) ≫ π.a := by
                  simp [aW, aV, Functor.map_comp, Category.assoc]
            _ = yoneda.map (lift_i ≫ wiUV i ≫ pullback.fst g₀ v ≫ pullback.fst gU ιE₀) ≫ π.a := by
                  simp [wUV]
            _ = yoneda.map (pullback.fst (σx (xi i) ≫ pullback.snd g₀ (vx (xi i))) (sx (xi i)) ≫
                  σx (xi i) ≫ pullback.fst g₀ (vx (xi i)) ≫ pullback.fst gU ιE₀) ≫ π.a := by
                  simp [lift_i, wiUV, Category.assoc]
            _ = (mx (xi i) ≫ ψΩV) ≫ pullback.fst q (yoneda.map vE) := by
                  simp [ψΩV, hmx_fst]
        · calc (yoneda.map (lift_i ≫ Sigma.ι Wi i) ≫ aW) ≫ pullback.snd q (yoneda.map vE)
              = yoneda.map (lift_i ≫ Sigma.ι Wi i ≫ wV) := by
                  rw [Category.assoc, haW_snd, ← Functor.map_comp, Category.assoc]
            _ = yoneda.map (lift_i ≫ wiV i) := by simp [wV]
            _ = yoneda.map (pullback.snd (σx (xi i) ≫ pullback.snd g₀ (vx (xi i))) (sx (xi i)) ≫
                  sV) := by simp [lift_i, wiV]
            _ = (mx (xi i) ≫ ψΩV) ≫ pullback.snd q (yoneda.map vE) := by
                  have hψ : ψΩV ≫ pullback.snd q (yoneda.map vE) =
                      pullback.snd q (yoneda.map sE) ≫ yoneda.map sV := by simp [ψΩV]
                  rw [Category.assoc, hψ, ← Category.assoc, hmx_snd, ← Functor.map_comp]
      refine ⟨Points.map (yoneda.map (lift_i ≫ Sigma.ι Wi i)) q₀, ?_⟩
      rw [← pointsMap_comp, hlift_comm, pointsMap_comp, hq₀, hxL_to_a]
    exact ⟨W, aW, wV, hwV_fin, haW_et, haW_snd, haW_fiber⟩
  obtain ⟨W, aW, wV, hwV_fin, haW_et, haW_snd, haW_fiber⟩ := hBuildW
  -- Step 8: Use universal closedness of `q` to shrink `V` to an affine open `V'` around `v₀`.
  let v₀ : V := sV (default : Spec (.of Ω))
  have hI_open : IsOpen (Set.range (Points.map aW)) := hRange_open aW haW_et
  have hC_closed : IsClosed (Points.map (pullback.snd q (yoneda.map vE)) ''
      (Set.range (Points.map aW))ᶜ) :=
    hUC V vE _ hI_open.isClosed_compl
  have hv₀_notMem : schemePoint V v₀ ∉
      Points.map (pullback.snd q (yoneda.map vE)) '' (Set.range (Points.map aW))ᶜ := by
    rintro ⟨z, hz, hzeq⟩
    exact hz (haW_fiber z hzeq)
  have hsp_cont : Continuous (schemePoint V) := by
    have h1 : Continuous (fun y : V => Points.map (𝟙 (yoneda.obj V)) (schemePoint V y)) :=
      continuous_iSup_rng (i := V) (continuous_iSup_rng (i := 𝟙 _) continuous_coinduced_rng)
    simpa [pointsMap_id] using h1
  have hU_open : IsOpen (schemePoint V ⁻¹'
      (Points.map (pullback.snd q (yoneda.map vE)) '' (Set.range (Points.map aW))ᶜ))ᶜ :=
    (hC_closed.preimage hsp_cont).isOpen_compl
  obtain ⟨_, ⟨V', hV', rfl⟩, hv₀V', hV'_sub⟩ :=
    V.isBasis_affineOpens.exists_subset_of_mem_open hv₀_notMem hU_open
  replace hV' : IsAffineOpen V' := hV'
  let V'S : Scheme.{u} := V'
  let ιV' : V'S ⟶ V := Scheme.Opens.ι V'
  have : IsAffine V'S := hV'
  obtain ⟨v'₀, hv'₀⟩ : v₀ ∈ Set.range ιV' := by
    rw [Scheme.Opens.range_ι]
    exact hv₀V'
  let v' : V'S ⟶ E := ιV' ≫ vE
  have : Etale v := hv_et
  have : Etale ιV' := by dsimp [ιV']; infer_instance
  have : Etale ιE₀ := by dsimp [ιE₀]; infer_instance
  have : Etale vE := by dsimp [vE]; infer_instance
  have hv'_et : Etale v' := by dsimp [v']; infer_instance
  have he_range : e ∈ Set.range v' := by
    refine ⟨v'₀, ?_⟩
    calc v' v'₀ = ιE₀ (v (ιV' v'₀)) := by simp [v', vE]
      _ = ιE₀ (v (sV (default : Spec (.of Ω)))) := by rw [hv'₀]
      _ = ιE₀ ((sV ≫ v) (default : Spec (.of Ω))) := by rw [Scheme.Hom.comp_apply]
      _ = ιE₀ (sΩ (default : Spec (.of Ω))) := by rw [hsV_comm]
      _ = ιE₀ e₀ := by
            congr 1
            simp only [sΩ, Scheme.Hom.comp_apply]
            exact Scheme.fromSpecResidueField_apply e₀ _
      _ = e := he₀
  -- Build the finite étale presentation of `FV' = pullback q (yoneda.map v')`.
  let FV' : SchemePresheaf.{u} := pullback q (yoneda.map v')
  let φ : FV' ⟶ FV :=
    pullback.map q (yoneda.map v') q (yoneda.map vE) (𝟙 F) (yoneda.map ιV') (𝟙 _)
      (by simp) (by simp [v', vE])
  have hPB_FV : IsPullback φ (pullback.snd q (yoneda.map v'))
      (pullback.snd q (yoneda.map vE)) (yoneda.map ιV') := by
    have hleft : IsPullback (pullback.fst q (yoneda.map v')) (pullback.snd q (yoneda.map v'))
        q (yoneda.map ιV' ≫ yoneda.map vE) := by
      simpa [v', ← Functor.map_comp] using IsPullback.of_hasPullback q (yoneda.map v')
    have hright : IsPullback (pullback.fst q (yoneda.map vE)) (pullback.snd q (yoneda.map vE))
        q (yoneda.map vE) := IsPullback.of_hasPullback q (yoneda.map vE)
    have hcomm_fst : φ ≫ pullback.fst q (yoneda.map vE) = pullback.fst q (yoneda.map v') := by
      simp [φ]
    have hcomm_snd : φ ≫ pullback.snd q (yoneda.map vE) =
        pullback.snd q (yoneda.map v') ≫ yoneda.map ιV' := by
      simp [φ]
    exact IsPullback.of_right (by simpa [hcomm_fst] using hleft) hcomm_snd hright
  let W' : Scheme.{u} := pullback wV ιV'
  let w'V' : W' ⟶ V'S := pullback.snd wV ιV'
  have : IsFinite wV := hwV_fin
  have hw'V'_fin : IsFinite w'V' := by dsimp [w'V']; infer_instance
  let aW' : yoneda.obj W' ⟶ FV' :=
    pullback.lift
      (yoneda.map (pullback.fst wV ιV') ≫ aW ≫ pullback.fst q (yoneda.map vE))
      (yoneda.map w'V') (by
        calc (yoneda.map (pullback.fst wV ιV') ≫ aW ≫ pullback.fst q (yoneda.map vE)) ≫ q
            = yoneda.map (pullback.fst wV ιV') ≫ aW ≫ pullback.fst q (yoneda.map vE) ≫ q := by
                simp only [Category.assoc]
          _ = yoneda.map (pullback.fst wV ιV') ≫ aW ≫
                pullback.snd q (yoneda.map vE) ≫ yoneda.map vE := by
                rw [pullback.condition]
          _ = yoneda.map (pullback.fst wV ιV') ≫
                (aW ≫ pullback.snd q (yoneda.map vE)) ≫ yoneda.map vE := by
                simp only [Category.assoc]
          _ = yoneda.map (pullback.fst wV ιV') ≫ yoneda.map wV ≫ yoneda.map vE := by
                rw [haW_snd]
          _ = yoneda.map ((pullback.fst wV ιV' ≫ wV) ≫ vE) := by
                simp only [Functor.map_comp, Category.assoc]
          _ = yoneda.map ((w'V' ≫ ιV') ≫ vE) := by
                rw [pullback.condition]
          _ = yoneda.map w'V' ≫ yoneda.map v' := by
                simp only [v', Functor.map_comp, Category.assoc])
  have hPB_W : IsPullback (yoneda.map (pullback.fst wV ιV')) aW' aW φ := by
    have hcomm : aW' ≫ φ = yoneda.map (pullback.fst wV ιV') ≫ aW := by
      apply pullback.hom_ext
      · simp [aW', φ]
      · simp [aW', φ, haW_snd, ← Functor.map_comp, pullback.condition, w'V']
    have hleft : IsPullback (yoneda.map (pullback.fst wV ιV')) (yoneda.map w'V')
        (yoneda.map wV) (yoneda.map ιV') :=
      (IsPullback.of_hasPullback wV ιV').map yoneda
    have hleft' : IsPullback (yoneda.map (pullback.fst wV ιV'))
        (aW' ≫ pullback.snd q (yoneda.map v'))
        (aW ≫ pullback.snd q (yoneda.map vE)) (yoneda.map ιV') := by
      simpa [aW', haW_snd] using hleft
    exact (IsPullback.of_right hleft'.flip hcomm hPB_FV.flip).flip
  have haW'_atlas : EtaleAtlas aW' := by
    have hrep' : yoneda.relativelyRepresentable aW' :=
      MorphismProperty.of_isPullback hPB_W haW_et.rep
    have hiso_pb : ∀ ⦃T : Scheme.{u}⦄ (t : yoneda.obj T ⟶ FV'),
        ∃ (eT : hrep'.pullback t ≅ haW_et.rep.pullback (t ≫ φ)),
          eT.hom ≫ haW_et.rep.snd (t ≫ φ) = hrep'.snd t := by
      intro T t
      have hpb1 : IsPullback (yoneda.map (hrep'.fst' t)) (yoneda.map (hrep'.snd t)) aW' t := by
        simpa [hrep'.map_fst' t] using hrep'.isPullback t
      have hpb_paste : IsPullback (yoneda.map (hrep'.fst' t ≫ pullback.fst wV ιV'))
          (yoneda.map (hrep'.snd t)) aW (t ≫ φ) := by
        simpa [Functor.map_comp] using hpb1.paste_horiz hPB_W
      have hpb2 : IsPullback (yoneda.map (haW_et.rep.fst' (t ≫ φ)))
          (yoneda.map (haW_et.rep.snd (t ≫ φ))) aW (t ≫ φ) := by
        simpa [haW_et.rep.map_fst' (t ≫ φ)] using haW_et.rep.isPullback (t ≫ φ)
      refine ⟨yoneda.preimageIso (IsPullback.isoIsPullback _ _ hpb_paste hpb2), ?_⟩
      apply yoneda.map_injective
      rw [Functor.map_comp]
      have hmap : yoneda.map (yoneda.preimageIso (IsPullback.isoIsPullback _ _ hpb_paste hpb2)).hom =
          (IsPullback.isoIsPullback _ _ hpb_paste hpb2).hom := yoneda.map_preimage _
      rw [hmap]
      exact IsPullback.isoIsPullback_hom_snd _ _ hpb_paste hpb2
    refine EtaleAtlas.of_snd hrep' ?_ ?_
    · intro T t
      obtain ⟨eT, heT⟩ := hiso_pb t
      have : Etale (haW_et.rep.snd (t ≫ φ)) := haW_et.property_snd (t ≫ φ)
      rw [← heT]
      infer_instance
    · intro T t
      obtain ⟨eT, heT⟩ := hiso_pb t
      refine ⟨fun y => ?_⟩
      have hy_mem : y ∈ Set.range (haW_et.rep.snd (t ≫ φ)) := by
        rw [← hChartPreimage aW haW_et.rep (t ≫ φ)]
        by_contra hnot
        have hmemC : Points.map (pullback.snd q (yoneda.map vE))
            (Points.map (t ≫ φ) (schemePoint T y)) ∈
            Points.map (pullback.snd q (yoneda.map vE)) '' (Set.range (Points.map aW))ᶜ :=
          ⟨_, hnot, rfl⟩
        have hcomp : (t ≫ φ) ≫ pullback.snd q (yoneda.map vE) =
            yoneda.map (yoneda.preimage (t ≫ pullback.snd q (yoneda.map v')) ≫ ιV') := by
          calc (t ≫ φ) ≫ pullback.snd q (yoneda.map vE)
              = t ≫ (φ ≫ pullback.snd q (yoneda.map vE)) := Category.assoc _ _ _
            _ = t ≫ pullback.snd q (yoneda.map v') ≫ yoneda.map ιV' := by simp [φ]
            _ = (t ≫ pullback.snd q (yoneda.map v')) ≫ yoneda.map ιV' := (Category.assoc _ _ _).symm
            _ = yoneda.map (yoneda.preimage (t ≫ pullback.snd q (yoneda.map v'))) ≫
                  yoneda.map ιV' := by rw [yoneda.map_preimage]
            _ = yoneda.map (yoneda.preimage (t ≫ pullback.snd q (yoneda.map v')) ≫ ιV') :=
                  (Functor.map_comp _ _ _).symm
        rw [← pointsMap_comp, hcomp, hSchemePoint_map] at hmemC
        have hV'mem : (yoneda.preimage (t ≫ pullback.snd q (yoneda.map v')) ≫ ιV') y ∈
            (V' : Set V) := by
          rw [← Scheme.Opens.range_ι V', Scheme.Hom.comp_apply]
          exact Set.mem_range_self _
        exact hV'_sub hV'mem hmemC
      obtain ⟨z, hz⟩ := hy_mem
      refine ⟨eT.inv z, ?_⟩
      rw [← Scheme.Hom.comp_apply, ← heT, Iso.inv_hom_id_assoc, hz]
  refine ⟨V'S, v', inferInstance, hv'_et, he_range, ⟨W', aW', haW'_atlas⟩, ?_⟩
  have hpre : yoneda.preimage (aW' ≫ pullback.snd q (yoneda.map v')) = w'V' := by
    rw [pullback.lift_snd, yoneda.preimage_map]
  rwa [hpre]

end HodgeAtoms.Stack.FiniteInertiaOfSeparated
