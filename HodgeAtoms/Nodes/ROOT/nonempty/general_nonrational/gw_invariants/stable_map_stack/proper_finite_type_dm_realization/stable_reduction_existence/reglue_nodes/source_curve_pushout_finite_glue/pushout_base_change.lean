module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Flat

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.reglue_nodes.source_curve_pushout_finite_glue.ring_pullback_base_change
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.HenselianRings.EtaleLocalRingBaseChange
import StacksFrontier.AlgebraicGeometry.Pushout.ClosedImmersions
import StacksFrontier.AlgebraicGeometry.Pushout.GlueingClosedFibre
import StacksFrontier.AlgebraicGeometry.Pushout.SquareSections
import StacksFrontier.AlgebraicGeometry.Spaces.Pushouts.Schemes
import StacksFrontier.AlgebraicGeometry.Chow.TensorZeroScheme.AmbientChart

public section

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace HodgeAtoms.Stack

private lemma appLE_eq_of_comp_eq {A B B' C : Scheme.{u}} {f : A ⟶ B} {g : B ⟶ C}
    {f' : A ⟶ B'} {g' : B' ⟶ C} (h : f ≫ g = f' ≫ g') {U : C.Opens} {V : B.Opens}
    {V' : B'.Opens} {W : A.Opens} (e₁ : V ≤ g ⁻¹ᵁ U) (e₂ : W ≤ f ⁻¹ᵁ V)
    (e₃ : V' ≤ g' ⁻¹ᵁ U) (e₄ : W ≤ f' ⁻¹ᵁ V') :
    g.appLE U V e₁ ≫ f.appLE V W e₂ = g'.appLE U V' e₃ ≫ f'.appLE V' W e₄ := by
  rw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
  have key : ∀ (k k' : A ⟶ C) (_ : k = k') (e : W ≤ k ⁻¹ᵁ U) (e' : W ≤ k' ⁻¹ᵁ U),
      k.appLE U W e = k'.appLE U W e' := by
    rintro k k' rfl e e'
    rfl
  exact key _ _ h _ _

private lemma appLE_eq_of_eq_comp {A B C : Scheme.{u}} {f : A ⟶ B} {g : B ⟶ C}
    {k : A ⟶ C} (h : f ≫ g = k) {U : C.Opens} {V : B.Opens} {W : A.Opens}
    (e₁ : V ≤ g ⁻¹ᵁ U) (e₂ : W ≤ f ⁻¹ᵁ V) (e₃ : W ≤ k ⁻¹ᵁ U) :
    g.appLE U V e₁ ≫ f.appLE V W e₂ = k.appLE U W e₃ := by
  subst h
  rw [Scheme.Hom.appLE_comp_appLE]

/-- The sections of a pushout of two closed immersions over an open form a fibre product. -/
private lemma isPullback_appLE_of_isPushout {Z X Y P : Scheme.{u}} {i : Z ⟶ X} {j : Z ⟶ Y}
    {a : X ⟶ P} {b : Y ⟶ P} [IsClosedImmersion i] [IsClosedImmersion j] [IsClosedImmersion a]
    (h : IsPushout i j a b) (U : P.Opens) {V : X.Opens} {W : Y.Opens} {M : Z.Opens}
    (hV : a ⁻¹ᵁ U = V) (hW : b ⁻¹ᵁ U = W) (hM : j ⁻¹ᵁ W = M) (e₁ : V ≤ a ⁻¹ᵁ U)
    (e₂ : W ≤ b ⁻¹ᵁ U) (e₃ : M ≤ i ⁻¹ᵁ V) (e₄ : M ≤ j ⁻¹ᵁ W) :
    IsPullback (a.appLE U V e₁) (b.appLE U W e₂) (i.appLE V M e₃) (j.appLE W M e₄) := by
  have H := (Stacks.AlgebraicGeometry.structureSheaf_isPullback_of_isPushout_of_isAffineHom h U).flip
  subst hV hW hM
  have hi : i.appLE (a ⁻¹ᵁ U) (j ⁻¹ᵁ (b ⁻¹ᵁ U)) e₃ =
      i.app (a ⁻¹ᵁ U) ≫ eqToHom (congrArg (fun V => Γ(Z, V))
        (congrArg (fun f : Z ⟶ P => f ⁻¹ᵁ U) h.w)) := by
    have key : ∀ (M : Z.Opens) (hM : i ⁻¹ᵁ (a ⁻¹ᵁ U) = M) (e : M ≤ i ⁻¹ᵁ (a ⁻¹ᵁ U)),
        i.appLE (a ⁻¹ᵁ U) M e =
          i.app (a ⁻¹ᵁ U) ≫ eqToHom (congrArg (fun V => Γ(Z, V)) hM) := by
      rintro M rfl e
      rw [eqToHom_refl, Category.comp_id, Scheme.Hom.app_eq_appLE]
    exact key _ (congrArg (fun f : Z ⟶ P => f ⁻¹ᵁ U) h.w) _
  rw [hi, ← Scheme.Hom.app_eq_appLE, ← Scheme.Hom.app_eq_appLE, ← Scheme.Hom.app_eq_appLE]
  exact H

/-- An open of a pushout of closed immersions with affine preimages is affine. -/
private lemma isAffineOpen_pushout {Z X Y : Scheme.{u}} (i : Z ⟶ X) (j : Z ⟶ Y)
    [IsClosedImmersion i] [IsClosedImmersion j] (W : (pushout i j).Opens)
    (hX : IsAffineOpen (pushout.inl i j ⁻¹ᵁ W))
    (hY : IsAffineOpen (pushout.inr i j ⁻¹ᵁ W)) : IsAffineOpen W := by
  let s : Stacks.AlgebraicGeometry.PushoutAlongClosedImmersionAndIntegralSituation.{u} :=
    { S := ⊤_ Scheme.{u}
      X := X
      Y := Y
      Z := Z
      pX := terminal.from X
      pY := terminal.from Y
      pZ := terminal.from Z
      i := i
      j := j
      i_over := Subsingleton.elim _ _
      j_over := Subsingleton.elim _ _
      fiber_preimage_subset_affine := by
        intro y
        by_cases hy : ∃ z, j z = y
        · obtain ⟨z, rfl⟩ := hy
          obtain ⟨_, ⟨U, hU, rfl⟩, hzi, _⟩ :=
            X.isBasis_affineOpens.exists_subset_of_mem_open (a := i z) (by trivial) isOpen_univ
          refine ⟨U, hU, fun z' hz' => ?_⟩
          obtain rfl := j.isClosedEmbedding.injective hz'
          simpa using hzi
        · exact ⟨⊥, isAffineOpen_bot X, fun z hz => absurd ⟨z, hz⟩ hy⟩ }
  let h := Stacks.AlgebraicGeometry.pushoutAlongClosedImmersionAndIntegral s
  let e : Stacks.AlgebraicGeometry.pushoutScheme s ≅ pushout i j :=
    h.isPushout.isColimit.coconePointUniqueUpToIso (pushout.isColimit i j)
  have hinl : Stacks.AlgebraicGeometry.pushoutInl s ≫ e.hom = pushout.inl i j :=
    h.isPushout.isColimit.comp_coconePointUniqueUpToIso_hom (pushout.isColimit i j)
      WalkingSpan.left
  have hinr : Stacks.AlgebraicGeometry.pushoutInr s ≫ e.hom = pushout.inr i j :=
    h.isPushout.isColimit.comp_coconePointUniqueUpToIso_hom (pushout.isColimit i j)
      WalkingSpan.right
  have hW : IsAffineOpen (e.hom ⁻¹ᵁ W) := by
    refine Stacks.AlgebraicGeometry.isAffineOpen_of_isAffineOpen_preimages s _ ?_ ?_
    · rw [← Scheme.Hom.comp_preimage, hinl]
      exact hX
    · rw [← Scheme.Hom.comp_preimage, hinr]
      exact hY
  have h2 := hW.preimage e.inv
  rwa [← Scheme.Hom.comp_preimage, e.inv_hom_id, Scheme.Hom.id_preimage] at h2

/-- A pushout of closed immersions whose source is flat over `S` stays a pushout after any base
change `g : T ⟶ S`. -/
@[blueprint "glue_pushout_flat_base_change"]
theorem isPushout_baseChange_of_flat {S T Z X Y P ZT XT YT PT : Scheme.{u}}
    {i : Z ⟶ X} {j : Z ⟶ Y} {a : X ⟶ P} {b : Y ⟶ P}
    [IsClosedImmersion i] [IsClosedImmersion j] [IsClosedImmersion a] [IsClosedImmersion b]
    (h : IsPushout i j a b) (πP : P ⟶ S) (g : T ⟶ S) [Flat (i ≫ a ≫ πP)]
    {zf : ZT ⟶ Z} {zs : ZT ⟶ T} (hZ : IsPullback zf zs (i ≫ a ≫ πP) g)
    {xf : XT ⟶ X} {xs : XT ⟶ T} (hX : IsPullback xf xs (a ≫ πP) g)
    {yf : YT ⟶ Y} {ys : YT ⟶ T} (hY : IsPullback yf ys (b ≫ πP) g)
    {pf : PT ⟶ P} {ps : PT ⟶ T} (hP : IsPullback pf ps πP g)
    {iT : ZT ⟶ XT} {jT : ZT ⟶ YT} {aT : XT ⟶ PT} {bT : YT ⟶ PT}
    (hif : iT ≫ xf = zf ≫ i) (his : iT ≫ xs = zs)
    (hjf : jT ≫ yf = zf ≫ j) (hjs : jT ≫ ys = zs)
    (haf : aT ≫ pf = xf ≫ a) (has : aT ≫ ps = xs)
    (hbf : bT ≫ pf = yf ≫ b) (hbs : bT ≫ ps = ys) :
    IsPushout iT jT aT bT := by
  have hwT : iT ≫ aT = jT ≫ bT := by
    apply hP.hom_ext
    · rw [Category.assoc, haf, ← Category.assoc, hif, Category.assoc, h.w, Category.assoc,
        hbf, ← Category.assoc jT, hjf, Category.assoc]
    · rw [Category.assoc, has, his, Category.assoc, hbs, hjs]
  have hiT : IsClosedImmersion iT := by
    have s : IsPullback iT zf xf i :=
      IsPullback.of_right (h₁₂ := xs) (v₁₃ := g) (h₂₂ := a ≫ πP)
        (by rw [his]; exact hZ.flip) hif hX.flip
    exact MorphismProperty.of_isPullback (P := @IsClosedImmersion) s.flip inferInstance
  have hjT : IsClosedImmersion jT := by
    have s : IsPullback jT zf yf j :=
      IsPullback.of_right (h₁₂ := ys) (v₁₃ := g) (h₂₂ := b ≫ πP)
        (by
          rw [hjs, show j ≫ b ≫ πP = i ≫ a ≫ πP by
            rw [← Category.assoc, ← h.w, Category.assoc]]
          exact hZ.flip) hjf hY.flip
    exact MorphismProperty.of_isPullback (P := @IsClosedImmersion) s.flip inferInstance
  have haT : IsClosedImmersion aT := by
    have s : IsPullback aT xf pf a :=
      IsPullback.of_right (h₁₂ := ps) (v₁₃ := g) (h₂₂ := πP)
        (by rw [has]; exact hX.flip) haf hP.flip
    exact MorphismProperty.of_isPullback (P := @IsClosedImmersion) s.flip inferInstance
  have hbT : IsClosedImmersion bT := by
    have s : IsPullback bT yf pf b :=
      IsPullback.of_right (h₁₂ := ps) (v₁₃ := g) (h₂₂ := πP)
        (by rw [hbs]; exact hY.flip) hbf hP.flip
    exact MorphismProperty.of_isPullback (P := @IsClosedImmersion) s.flip inferInstance
  set c : pushout iT jT ⟶ PT := pushout.desc aT bT hwT with hcdef
  have hlc : pushout.inl iT jT ≫ c = aT := pushout.inl_desc _ _ _
  have hrc : pushout.inr iT jT ≫ c = bT := pushout.inr_desc _ _ _
  have hc : IsIso c := by
    apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict
      (P := MorphismProperty.isomorphisms Scheme)
    intro p'
    obtain ⟨VS, hVS, hsVS, -⟩ := exists_isAffineOpen_mem_and_subset
      (show πP (pf p') ∈ (⊤ : S.Opens) from trivial)
    obtain ⟨_, ⟨VP, hVP, rfl⟩, hpVP, hleP⟩ :=
      P.isBasis_affineOpens.exists_subset_of_mem_open (a := pf p') hsVS
        (VS.isOpen.preimage πP.continuous)
    obtain ⟨_, ⟨WT, hWT, rfl⟩, hpWT, hleT⟩ :=
      T.isBasis_affineOpens.exists_subset_of_mem_open (a := ps p')
        (show g (ps p') ∈ VS from by
          have e : πP (pf p') = g (ps p') := by
            rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hP.w]
          rwa [e] at hsVS) (VS.isOpen.preimage g.continuous)
    replace hleP : VP ≤ πP ⁻¹ᵁ VS := hleP
    replace hleT : WT ≤ g ⁻¹ᵁ VS := hleT
    set U₀ : PT.Opens := pf ⁻¹ᵁ VP ⊓ ps ⁻¹ᵁ WT with hU₀
    refine ⟨U₀, ⟨hpVP, hpWT⟩, ?_⟩
    have hU₀aff : IsAffineOpen U₀ := by
      let _ : IsAffine (Scheme.Opens.toScheme (X := P) VP) := hVP
      let _ : IsAffine (Scheme.Opens.toScheme (X := T) WT) := hWT
      let _ : IsAffine (Scheme.Opens.toScheme (X := S) VS) := hVS
      have hR := Scheme.Hom.isPullback_resLE hP hleT hleP hU₀
      exact IsAffine.of_isPullback hR
    set VX : X.Opens := a ⁻¹ᵁ VP with hVXdef
    set VY : Y.Opens := b ⁻¹ᵁ VP with hVYdef
    set VZ : Z.Opens := j ⁻¹ᵁ VY with hVZdef
    have hVZi : i ⁻¹ᵁ VX = VZ :=
      show i ⁻¹ᵁ (a ⁻¹ᵁ VP) = j ⁻¹ᵁ (b ⁻¹ᵁ VP) by
        rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, h.w]
    have hVX : IsAffineOpen VX := hVP.preimage a
    have hVY : IsAffineOpen VY := hVP.preimage b
    have hVZ : IsAffineOpen VZ := hVY.preimage j
    have hleX : VX ≤ (a ≫ πP) ⁻¹ᵁ VS := by
      rw [Scheme.Hom.comp_preimage]
      exact a.preimage_mono hleP
    have hleY : VY ≤ (b ≫ πP) ⁻¹ᵁ VS := by
      rw [Scheme.Hom.comp_preimage]
      exact b.preimage_mono hleP
    have hleZ : VZ ≤ (i ≫ a ≫ πP) ⁻¹ᵁ VS := by
      rw [← hVZi, Scheme.Hom.comp_preimage]
      exact i.preimage_mono hleX
    have hXU : aT ⁻¹ᵁ U₀ = xf ⁻¹ᵁ VX ⊓ xs ⁻¹ᵁ WT := by
      rw [hU₀, Scheme.Hom.preimage_inf,
        show aT ⁻¹ᵁ (pf ⁻¹ᵁ VP) = xf ⁻¹ᵁ VX by
          rw [← Scheme.Hom.comp_preimage, haf, Scheme.Hom.comp_preimage],
        show aT ⁻¹ᵁ (ps ⁻¹ᵁ WT) = xs ⁻¹ᵁ WT by
          rw [← Scheme.Hom.comp_preimage, has]]
    have hYU : bT ⁻¹ᵁ U₀ = yf ⁻¹ᵁ VY ⊓ ys ⁻¹ᵁ WT := by
      rw [hU₀, Scheme.Hom.preimage_inf,
        show bT ⁻¹ᵁ (pf ⁻¹ᵁ VP) = yf ⁻¹ᵁ VY by
          rw [← Scheme.Hom.comp_preimage, hbf, Scheme.Hom.comp_preimage],
        show bT ⁻¹ᵁ (ps ⁻¹ᵁ WT) = ys ⁻¹ᵁ WT by
          rw [← Scheme.Hom.comp_preimage, hbs]]
    have hZU : jT ⁻¹ᵁ (bT ⁻¹ᵁ U₀) = zf ⁻¹ᵁ VZ ⊓ zs ⁻¹ᵁ WT := by
      rw [hYU, Scheme.Hom.preimage_inf,
        show jT ⁻¹ᵁ (yf ⁻¹ᵁ VY) = zf ⁻¹ᵁ VZ by
          rw [← Scheme.Hom.comp_preimage, hjf, Scheme.Hom.comp_preimage],
        show jT ⁻¹ᵁ (ys ⁻¹ᵁ WT) = zs ⁻¹ᵁ WT by
          rw [← Scheme.Hom.comp_preimage, hjs]]
    set XU : XT.Opens := aT ⁻¹ᵁ U₀ with hXUdef
    set YU : YT.Opens := bT ⁻¹ᵁ U₀ with hYUdef
    set ZU : ZT.Opens := jT ⁻¹ᵁ YU with hZUdef
    have hZUi : ZU ≤ iT ⁻¹ᵁ XU := by
      rw [hZUdef, hYUdef, hXUdef, ← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, hwT]
    have hUf : U₀ ≤ pf ⁻¹ᵁ VP := inf_le_left
    have hUs : U₀ ≤ ps ⁻¹ᵁ WT := inf_le_right
    have hXf : XU ≤ xf ⁻¹ᵁ VX := hXU.le.trans inf_le_left
    have hXs : XU ≤ xs ⁻¹ᵁ WT := hXU.le.trans inf_le_right
    have hYf : YU ≤ yf ⁻¹ᵁ VY := hYU.le.trans inf_le_left
    have hYs : YU ≤ ys ⁻¹ᵁ WT := hYU.le.trans inf_le_right
    have hZf : ZU ≤ zf ⁻¹ᵁ VZ := hZU.le.trans inf_le_left
    have hZs : ZU ≤ zs ⁻¹ᵁ WT := hZU.le.trans inf_le_right
    have hDpo := Stacks.AlgebraicGeometry.isPushout_appLE_of_isPullback_inter hP hVS hVP hWT
      hleP hleT hU₀ hUf hUs
    have hXpo := Stacks.AlgebraicGeometry.isPushout_appLE_of_isPullback_inter hX hVS hVX hWT
      hleX hleT hXU hXf hXs
    have hYpo := Stacks.AlgebraicGeometry.isPushout_appLE_of_isPullback_inter hY hVS hVY hWT
      hleY hleT hYU hYf hYs
    have hZpo := Stacks.AlgebraicGeometry.isPushout_appLE_of_isPullback_inter hZ hVS hVZ hWT
      hleZ hleT hZU hZf hZs
    have eDX : πP.appLE VS VP hleP ≫ a.appLE VP VX le_rfl = (a ≫ πP).appLE VS VX hleX :=
      appLE_eq_of_eq_comp rfl _ _ _
    have eDY : πP.appLE VS VP hleP ≫ b.appLE VP VY le_rfl = (b ≫ πP).appLE VS VY hleY :=
      appLE_eq_of_eq_comp rfl _ _ _
    have eDZ : πP.appLE VS VP hleP ≫ a.appLE VP VX le_rfl ≫ i.appLE VX VZ hVZi.ge =
        (i ≫ a ≫ πP).appLE VS VZ hleZ := by
      rw [← Category.assoc, eDX]
      exact appLE_eq_of_eq_comp rfl _ _ _
    have hsurj : Function.Surjective (i.appLE VX VZ hVZi.ge).hom := by
      have key : ∀ (M : Z.Opens) (hM : i ⁻¹ᵁ VX = M),
          Function.Surjective (i.appLE VX M hM.ge).hom := by
        rintro M rfl
        rw [← Scheme.Hom.app_eq_appLE]
        exact i.app_surjective VX hVX
      exact key VZ hVZi
    have hflat : (πP.appLE VS VP hleP ≫ a.appLE VP VX le_rfl ≫
        i.appLE VX VZ hVZi.ge).hom.Flat := by
      rw [eDZ]
      exact Scheme.Hom.flat_appLE (i ≫ a ≫ πP) hVS hVZ hleZ
    have hsq := isPullback_appLE_of_isPushout h VP (V := VX) (W := VY) (M := VZ) rfl rfl rfl
      le_rfl le_rfl hVZi.ge le_rfl
    have hring := isPullback_of_isPushout_of_flat (r := πP.appLE VS VP hleP)
      (h := g.appLE VS WT hleT) hsq hsurj hflat hDpo (eDX ▸ hXpo) (eDY ▸ hYpo) (eDZ ▸ hZpo)
      (pT := aT.appLE U₀ XU le_rfl) (qT := bT.appLE U₀ YU le_rfl)
      (fT := iT.appLE XU ZU hZUi) (gT := jT.appLE YU ZU le_rfl)
      (appLE_eq_of_comp_eq haf _ _ _ _) (appLE_eq_of_eq_comp has _ _ _)
      (appLE_eq_of_comp_eq hbf _ _ _ _) (appLE_eq_of_eq_comp hbs _ _ _)
      (appLE_eq_of_comp_eq hif _ _ _ _) (appLE_eq_of_eq_comp his _ _ _)
      (appLE_eq_of_comp_eq hjf _ _ _ _) (appLE_eq_of_eq_comp hjs _ _ _)
    have hQX : pushout.inl iT jT ⁻¹ᵁ (c ⁻¹ᵁ U₀) = XU := by
      rw [← Scheme.Hom.comp_preimage, hlc]
    have hQY : pushout.inr iT jT ⁻¹ᵁ (c ⁻¹ᵁ U₀) = YU := by
      rw [← Scheme.Hom.comp_preimage, hrc]
    have hQ := isPullback_appLE_of_isPushout (IsPushout.of_hasPushout iT jT) (c ⁻¹ᵁ U₀)
      (V := XU) (W := YU) (M := ZU) hQX hQY rfl hQX.ge hQY.ge hZUi le_rfl
    have happ : IsIso (c.app U₀) := by
      have e : c.app U₀ = (hring.isoIsPullback _ _ hQ).hom := by
        apply hQ.hom_ext
        · rw [hring.isoIsPullback_hom_fst _ _ hQ, Scheme.Hom.app_eq_appLE]
          exact appLE_eq_of_eq_comp hlc _ _ _
        · rw [hring.isoIsPullback_hom_snd _ _ hQ, Scheme.Hom.app_eq_appLE]
          exact appLE_eq_of_eq_comp hrc _ _ _
      rw [e]
      infer_instance
    have haff : IsAffineOpen (c ⁻¹ᵁ U₀) := by
      refine isAffineOpen_pushout iT jT _ ?_ ?_
      · rw [hQX]
        exact hU₀aff.preimage aT
      · rw [hQY]
        exact hU₀aff.preimage bT
    let _ : IsAffine U₀.toScheme := hU₀aff
    let _ : IsAffine (c ⁻¹ᵁ U₀).toScheme := haff
    have htop : IsIso (c ∣_ U₀).appTop := by
      rw [Stacks.Chow.morphismRestrict_appTop' c U₀]
      infer_instance
    have e : c ∣_ U₀ = (c ⁻¹ᵁ U₀).toScheme.isoSpec.hom ≫ Spec.map (c ∣_ U₀).appTop ≫
        U₀.toScheme.isoSpec.inv := by
      rw [← Category.assoc, Scheme.isoSpec_hom_naturality, Category.assoc, Iso.hom_inv_id,
        Category.comp_id]
    change IsIso (c ∣_ U₀)
    rw [e]
    infer_instance
  exact IsPushout.of_iso (IsPushout.of_hasPushout iT jT) (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (asIso c) (by simp) (by simp) (by simpa using hlc) (by simpa using hrc)

end HodgeAtoms.Stack
