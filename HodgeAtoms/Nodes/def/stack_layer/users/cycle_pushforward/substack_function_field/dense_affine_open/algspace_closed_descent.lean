module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.points_topology
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import TauCeti.AlgebraicGeometry.Descent.Representable
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.atlas_common_refinement.etale_atlas_base_change

public section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- A closed subscheme of a smooth atlas stable under the atlas relation descends.
A presheaf map factors through the descended subspace if it does so on atlas tests. -/
@[blueprint "algspace_closed_descent"]
theorem algSpace_closedDescent {M : AlgSpace.{u}} {U U_Z : Scheme.{u}}
    (a : yoneda.obj U ⟶ M.obj) (ha : MorphismProperty.presheaf @Smooth a)
    (hs : MorphismProperty.presheaf @Surjective a)
    (i : U_Z ⟶ U) [IsClosedImmersion i]
    (hsat : ∃ t : ha.rep.pullback (yoneda.map i ≫ a) ⟶ U_Z,
      t ≫ i = ha.rep.fst' (yoneda.map i ≫ a)) :
    ∃ (Z : AlgSpace.{u}) (ι : Z.obj ⟶ M.obj) (a_Z : yoneda.obj U_Z ⟶ Z.obj),
      MorphismProperty.presheaf @IsClosedImmersion ι ∧
      IsPullback a_Z (yoneda.map i) ι a ∧
      ∀ {G : SchemePresheaf.{u}} (f : G ⟶ M.obj),
        (∀ {S : Scheme.{u}} (x : yoneda.obj S ⟶ G) (g : S ⟶ U),
          yoneda.map g ≫ a = x ≫ f → ∃ t : S ⟶ U_Z, t ≫ i = g) →
        ∃ l : G ⟶ Z.obj, l ≫ ι = f := by
  classical
  let hr : yoneda.relativelyRepresentable a := ha.rep
  -- Step 2: Define the subpresheaf `F` of `M.obj` of morphisms whose pullback to `U` factors
  -- through `i : U_Z ⟶ U`.
  let P : ∀ (S : Scheme.{u}), M.obj.obj (op S) → Prop := fun S x =>
    ∃ g' : hr.pullback (yonedaEquiv.symm x) ⟶ U_Z,
      g' ≫ i = hr.fst' (yonedaEquiv.symm x)
  have hP_map : ∀ {S₁ S₂ : Scheme.{u}} (h : S₁ ⟶ S₂) (x : M.obj.obj (op S₂)),
      P S₂ x → P S₁ (M.obj.map h.op x) := by
    intro S₁ S₂ h x ⟨g₂, hg₂⟩
    let fx₂ : yoneda.obj S₂ ⟶ M.obj := yonedaEquiv.symm x
    let fx₁ : yoneda.obj S₁ ⟶ M.obj := yonedaEquiv.symm (M.obj.map h.op x)
    have hfx : fx₁ = yoneda.map h ≫ fx₂ := by
      apply yonedaEquiv.injective
      dsimp only [fx₁, fx₂]
      rw [Equiv.apply_symm_apply]
      change M.obj.map h.op x = (yonedaEquiv.symm x).app (op S₁) (𝟙 S₁ ≫ h)
      simp [yonedaEquiv]
    let φ : hr.pullback fx₁ ⟶ hr.pullback fx₂ :=
      hr.lift' (hr.fst' fx₁) (hr.snd fx₁ ≫ h) (by
        rw [hr.map_fst', hr.w, hfx, yoneda.map_comp, Category.assoc])
    exact ⟨φ ≫ g₂, by rw [Category.assoc, hg₂, hr.lift'_fst]⟩
  let F : SchemePresheaf.{u} :=
    { obj := fun S => { x : M.obj.obj S // P S.unop x }
      map := fun {S₂ S₁} h => TypeCat.ofHom (fun x => ⟨M.obj.map h x.1, hP_map h.unop x.1 x.2⟩)
      map_id := fun S => by
        ext x
        change (M.obj.map (𝟙 S)) x.1 = x.1
        simp
      map_comp := fun f g => by
        ext x
        change (M.obj.map (f ≫ g)) x.1 = (M.obj.map g) ((M.obj.map f) x.1)
        simp }
  let ι_hom : F ⟶ M.obj :=
    { app := fun _ => TypeCat.ofHom Subtype.val
      naturality := fun _ _ _ => rfl }
  have hι_mono : Mono ι_hom := by
    have : ∀ S, Mono (ι_hom.app S) := fun S =>
      (CategoryTheory.mono_iff_injective (ι_hom.app S)).2 Subtype.val_injective
    exact NatTrans.mono_of_mono_app ι_hom
  have hLift : ∀ {S : Scheme.{u}} (f : yoneda.obj S ⟶ M.obj), P S (yonedaEquiv f) →
      ∃ f' : yoneda.obj S ⟶ F, f' ≫ ι_hom = f := by
    intro S f hf
    refine ⟨yonedaEquiv.symm ⟨yonedaEquiv f, hf⟩, ?_⟩
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  have hP_of_hom : ∀ {S : Scheme.{u}} (f : yoneda.obj S ⟶ F), P S (yonedaEquiv (f ≫ ι_hom)) := by
    intro S f
    have hval : yonedaEquiv (f ≫ ι_hom) = (yonedaEquiv f).1 := by
      rw [yonedaEquiv_comp]
      rfl
    rw [hval]
    exact (yonedaEquiv f).2
  -- Descent for sections and representability of the diagonal.
  have hF_sheaf : Presheaf.IsSheaf Scheme.fppfTopology F := by
    rw [isSheaf_iff_isSheaf_of_type]
    intro S R hR fam hfam
    let famM : Presieve.FamilyOfElements M.obj R.arrows := fun W k hk => (fam k hk).1
    have hfamM : famM.Compatible := by
      intro W₁ W₂ Q g₁ g₂ f₁ f₂ hf₁ hf₂ hcomm
      exact congrArg Subtype.val (hfam g₁ g₂ hf₁ hf₂ hcomm)
    have hM_sheaf := (isSheaf_iff_isSheaf_of_type Scheme.fppfTopology M.obj).1
      M.property.isSheaf R hR
    obtain ⟨x, hx_amalg, hx_uniq⟩ := hM_sheaf famM hfamM
    have hxP : P S x := by
      let fx : yoneda.obj S ⟶ M.obj := yonedaEquiv.symm x
      let S' : Scheme.{u} := hr.pullback fx
      let p : S' ⟶ S := hr.snd fx
      let g : S' ⟶ U := hr.fst' fx
      let R' : Sieve S' := R.pullback p
      have hR' : R' ∈ Scheme.fppfTopology S' := Scheme.fppfTopology.pullback_stable p hR
      have hlocal : ∀ ⦃W : Scheme.{u}⦄ (k : W ⟶ S') (hk : R'.arrows k),
          ∃ u : W ⟶ U_Z, u ≫ i = k ≫ g := by
        intro W k hk
        have hkp : R.arrows (k ≫ p) := hk
        have hval : M.obj.map (k ≫ p).op x = (fam (k ≫ p) hkp).1 := hx_amalg (k ≫ p) hkp
        obtain ⟨gW, hgW⟩ : P W (M.obj.map (k ≫ p).op x) := hval ▸ (fam (k ≫ p) hkp).2
        let fW : yoneda.obj W ⟶ M.obj := yonedaEquiv.symm (M.obj.map (k ≫ p).op x)
        have hfW : fW = yoneda.map (k ≫ p) ≫ fx := by
          apply yonedaEquiv.injective
          dsimp only [fW, fx]
          rw [Equiv.apply_symm_apply]
          change M.obj.map (k ≫ p).op x = (yonedaEquiv.symm x).app (op W) (𝟙 W ≫ (k ≫ p))
          simp [yonedaEquiv]
        let ψ : W ⟶ hr.pullback fW :=
          hr.lift' (k ≫ g) (𝟙 W) (by
            rw [yoneda.map_comp, Category.assoc, hr.map_fst', hr.w, hfW,
              yoneda.map_comp, Category.assoc, yoneda.map_id, Category.id_comp])
        exact ⟨ψ ≫ gW, by rw [Category.assoc, hgW, hr.lift'_fst]⟩
      let famU : Presieve.FamilyOfElements (yoneda.obj U_Z) R'.arrows :=
        fun W k hk => (hlocal k hk).choose
      have hfamU : famU.Compatible := by
        intro W₁ W₂ Q q₁ q₂ k₁ k₂ hk₁ hk₂ hcomm
        change q₁ ≫ (hlocal k₁ hk₁).choose = q₂ ≫ (hlocal k₂ hk₂).choose
        apply (cancel_mono i).1
        rw [Category.assoc, (hlocal k₁ hk₁).choose_spec, Category.assoc,
          (hlocal k₂ hk₂).choose_spec, ← Category.assoc, ← Category.assoc, hcomm]
      have hUZ_sheaf := (isSheaf_iff_isSheaf_of_type Scheme.fppfTopology
        (yoneda.obj U_Z)).1 (Scheme.fppfTopology.yoneda.obj U_Z).property R' hR'
      obtain ⟨g', hg'_amalg, _⟩ := hUZ_sheaf famU hfamU
      refine ⟨g', ?_⟩
      have hU_sheaf := (isSheaf_iff_isSheaf_of_type Scheme.fppfTopology
        (yoneda.obj U)).1 (Scheme.fppfTopology.yoneda.obj U).property R' hR'
      apply hU_sheaf.isSeparatedFor (fun W k hk => k ≫ g) (g' ≫ i) g
      · intro W k hk
        change k ≫ (g' ≫ i) = k ≫ g
        rw [← Category.assoc]
        have h1 : k ≫ g' = (hlocal k hk).choose := hg'_amalg k hk
        rw [h1, (hlocal k hk).choose_spec]
      · intro W k hk
        rfl
    refine ⟨⟨x, hxP⟩, ?_, ?_⟩
    · intro W k hk
      apply Subtype.ext
      exact hx_amalg k hk
    · intro y hy
      apply Subtype.ext
      exact hx_uniq y.1 fun W k hk => congrArg Subtype.val (hy k hk)
  have hF_diag : RepresentableDiagonal F := by
    rw [representableDiagonal_iff]
    intro S g
    have hgM : yoneda.relativelyRepresentable (g ≫ ι_hom) :=
      M.property.representableDiagonal.relativelyRepresentable (g ≫ ι_hom)
    intro W f
    refine ⟨hgM.pullback (f ≫ ι_hom), hgM.snd (f ≫ ι_hom), hgM.fst (f ≫ ι_hom), ?_⟩
    have hpb := hgM.isPullback (f ≫ ι_hom)
    have hw : hgM.fst (f ≫ ι_hom) ≫ g = yoneda.map (hgM.snd (f ≫ ι_hom)) ≫ f := by
      apply (cancel_mono ι_hom).1
      simpa only [Category.assoc] using hpb.w
    refine ⟨⟨hw⟩, ⟨PullbackCone.IsLimit.mk hw
      (fun s => hpb.lift s.fst s.snd (by rw [← Category.assoc, s.condition, Category.assoc]))
      (fun s => hpb.lift_fst _ _ _)
      (fun s => hpb.lift_snd _ _ _)
      (fun s m hm1 hm2 => hpb.hom_ext
        (by simpa using hm1)
        (by simpa using hm2))⟩⟩
  have ha₀_P : P U_Z (yonedaEquiv (yoneda.map i ≫ a)) := by
    dsimp only [P]
    rw [Equiv.symm_apply_apply]
    exact hsat
  obtain ⟨a_Z, ha_Z_eq⟩ := hLift (yoneda.map i ≫ a) ha₀_P
  -- Key fact: for any `S ⟶ U`, `yoneda.map h ≫ a` factors through `ι_hom` iff `h` factors
  -- through `i : U_Z ⟶ U`.
  have hP_iff_lift : ∀ {S : Scheme.{u}} (h : S ⟶ U),
      P S (yonedaEquiv (yoneda.map h ≫ a)) ↔ ∃ h' : S ⟶ U_Z, h' ≫ i = h := by
    intro S h
    constructor
    · intro hP
      let f : yoneda.obj S ⟶ M.obj := yoneda.map h ≫ a
      have hf_eq : yonedaEquiv.symm (yonedaEquiv f) = f := Equiv.symm_apply_apply _ _
      obtain ⟨g', hg'⟩ : ∃ g' : hr.pullback f ⟶ U_Z, g' ≫ i = hr.fst' f := by
        dsimp only [P] at hP
        rw [hf_eq] at hP
        exact hP
      let δ : S ⟶ hr.pullback f := hr.lift' h (𝟙 S) (by simp [f])
      exact ⟨δ ≫ g', by rw [Category.assoc, hg', hr.lift'_fst]⟩
    · rintro ⟨h', rfl⟩
      have hcomp : yoneda.map (h' ≫ i) ≫ a = (yoneda.map h' ≫ a_Z) ≫ ι_hom := by
        rw [yoneda.map_comp, Category.assoc, ← ha_Z_eq, Category.assoc]
      rw [hcomp]
      exact hP_of_hom (yoneda.map h' ≫ a_Z)
  have hclosed : MorphismProperty.presheaf @IsClosedImmersion ι_hom := by
    refine MorphismProperty.relative.of_exists fun W w => ?_
    -- Pullback presheaf `G_W` on `Over W` of `F ⟶ M.obj` along `w : h_W ⟶ M.obj`.
    let w_sec : M.obj.obj (op W) := yonedaEquiv w
    have hw_app : ∀ {S : Scheme.{u}} (b : S ⟶ W),
        w.app (op S) b = M.obj.map b.op w_sec := by
      intro S b
      have hnat := w.naturality_apply b.op (𝟙 W)
      simpa [w_sec, yonedaEquiv] using hnat
    let G_W : (Over W)ᵒᵖ ⥤ Type u :=
      { obj := fun S => { x : F.obj (op S.unop.left) // x.1 = M.obj.map S.unop.hom.op w_sec }
        map := fun {S₂ S₁} φ => TypeCat.ofHom (fun x =>
          ⟨F.map φ.unop.left.op x.1, by
            change M.obj.map φ.unop.left.op x.1.1 = _
            rw [x.2, ← M.obj.map_comp_apply, ← op_comp, Over.w φ.unop]⟩)
        map_id := fun S => by
          ext x
          change (M.obj.map (𝟙 (op S.unop.left))) x.1.1 = x.1.1
          simp
        map_comp := fun f g => by
          ext x
          change (M.obj.map (f.unop.left.op ≫ g.unop.left.op)) x.1.1 =
            (M.obj.map g.unop.left.op) ((M.obj.map f.unop.left.op) x.1.1)
          simp }
    -- `G_W` is an fppf sheaf on `Over W`.
    have hGW_sheaf_type : Presieve.IsSheaf (Scheme.fppfTopology.over W) G_W := by
      rw [Over.isSheaf_over_iff_isSheaf_sigmaPresheaf Scheme.fppfTopology
        ((isSheaf_iff_isSheaf_of_type _ _).1 (Scheme.fppfTopology.yoneda.obj W).property)]
      intro S R hR fam hfam
      let famW : Presieve.FamilyOfElements (yoneda.obj W) R.arrows := fun V k hk => (fam k hk).1
      have hfamW : famW.Compatible := by
        intro V₁ V₂ Q g₁ g₂ k₁ k₂ hk₁ hk₂ hcomm
        have h := congrArg Sigma.fst (hfam g₁ g₂ hk₁ hk₂ hcomm)
        exact h
      obtain ⟨h, hh_amalg, hh_uniq⟩ :=
        ((isSheaf_iff_isSheaf_of_type _ _).1 (Scheme.fppfTopology.yoneda.obj W).property R hR)
          famW hfamW
      let famF : Presieve.FamilyOfElements F R.arrows := fun V k hk => (fam k hk).2.1
      have hfamF : famF.Compatible := by
        intro V₁ V₂ Q g₁ g₂ k₁ k₂ hk₁ hk₂ hcomm
        have h := hfam g₁ g₂ hk₁ hk₂ hcomm
        -- Comparing the `F`-components via `Subtype.val` (since `ι_hom` is mono).
        apply Subtype.ext
        have h1 : (fam k₁ hk₁).2.1.1 = M.obj.map (fam k₁ hk₁).1.op w_sec := (fam k₁ hk₁).2.2
        have h2 : (fam k₂ hk₂).2.1.1 = M.obj.map (fam k₂ hk₂).1.op w_sec := (fam k₂ hk₂).2.2
        change M.obj.map g₁.op (fam k₁ hk₁).2.1.1 = M.obj.map g₂.op (fam k₂ hk₂).2.1.1
        rw [h1, h2, ← M.obj.map_comp_apply, ← M.obj.map_comp_apply, ← op_comp, ← op_comp]
        exact congrArg (fun m => M.obj.map m.op w_sec) (congrArg Sigma.fst h)
      obtain ⟨x, hx_amalg, hx_uniq⟩ :=
        ((isSheaf_iff_isSheaf_of_type _ _).1 hF_sheaf R hR) famF hfamF
      have hx_eq : x.1 = M.obj.map h.op w_sec := by
        have hM_sheaf := (isSheaf_iff_isSheaf_of_type _ _).1 M.property.isSheaf R hR
        apply hM_sheaf.isSeparatedFor (fun V k hk => (fam k hk).2.1.1) x.1 (M.obj.map h.op w_sec)
        · intro V k hk
          exact congrArg Subtype.val (hx_amalg k hk)
        · intro V k hk
          dsimp only
          rw [← M.obj.map_comp_apply, ← op_comp]
          have hkW : k ≫ h = (fam k hk).1 := hh_amalg k hk
          rw [hkW]
          exact (fam k hk).2.2.symm
      refine ⟨⟨h, ⟨x, hx_eq⟩⟩, ?_, ?_⟩
      · intro V k hk
        change (⟨k ≫ h, ⟨F.map k.op x, _⟩⟩ : (Over.sigmaPresheaf G_W).obj (op V)) = fam k hk
        have hkW : k ≫ h = (fam k hk).1 := hh_amalg k hk
        have hkx : F.map k.op x = (fam k hk).2.1 := hx_amalg k hk
        rcases hfamk : fam k hk with ⟨h', ⟨x', hx'⟩⟩
        rw [hfamk] at hkW hkx
        dsimp only at hkW hkx
        subst hkW
        subst hkx
        rfl
      · intro y hy
        have hy1 : y.1 = h := hh_uniq y.1 fun V k hk => congrArg Sigma.fst (hy k hk)
        have hy2 : y.2.1 = x := hx_uniq y.2.1 fun V k hk => by
          have hky := hy k hk
          apply Subtype.ext
          change M.obj.map k.op y.2.1.1 = (fam k hk).2.1.1
          rw [y.2.2, ← M.obj.map_comp_apply, ← op_comp, (fam k hk).2.2]
          exact congrArg (fun m => M.obj.map m.op w_sec) (congrArg Sigma.fst hky)
        refine Sigma.ext hy1 ?_
        cases hy1
        apply heq_of_eq
        exact Subtype.ext hy2
    let G_W_sheaf : Sheaf (Scheme.fppfTopology.over W) (Type u) :=
      ⟨G_W, (isSheaf_iff_isSheaf_of_type _ _).2 hGW_sheaf_type⟩
    -- Around every point `s : W`, find an open neighbourhood `W_s` and a surjective, flat,
    -- quasi-compact, lfp morphism `p_s : V_s ⟶ W_s` over which `G_W` is represented by a closed
    -- subscheme of `V_s`.
    let P_W : Scheme.{u} := hr.pullback w
    let q : P_W ⟶ W := hr.snd w
    let r : P_W ⟶ U := hr.fst' w
    have : Smooth q := ha.property_snd w
    have : Surjective q := hs.property_snd w
    have hlocal_rep : ∀ s : W,
        ∃ (Ws : W.Opens) (Xs : Over (Ws : Scheme.{u})),
          s ∈ Ws ∧ IsClosedImmersion Xs.hom ∧
          Nonempty (((Over.map Ws.ι).op ⋙ G_W).RepresentableBy Xs) := by
      intro s
      obtain ⟨y, hy⟩ := q.surjective s
      obtain ⟨Us, hUs, hyUs, -⟩ :=
        TopologicalSpace.Opens.isBasis_iff_nbhd.mp W.isBasis_affineOpens
          (TopologicalSpace.Opens.mem_top s)
      obtain ⟨Vs, hVs, hyVs, hVU⟩ :=
        TopologicalSpace.Opens.isBasis_iff_nbhd.mp P_W.isBasis_affineOpens
          (q.mem_preimage.2 (hy ▸ hyUs))
      let Ws : W.Opens := ⟨q '' Vs, q.isOpenMap _ Vs.isOpen⟩
      have hVW : Vs ≤ q ⁻¹ᵁ Ws := fun v hv => ⟨v, hv, rfl⟩
      have hWU : Ws ≤ Us := by
        rintro _ ⟨v, hv, rfl⟩
        exact hVU hv
      let p : (Vs : Scheme.{u}) ⟶ (Ws : Scheme.{u}) := q.resLE Ws Vs hVW
      have : IsAffine (Vs : Scheme.{u}) := hVs
      have : IsAffine (Us : Scheme.{u}) := hUs
      have : QuasiCompact (p ≫ W.homOfLE hWU) := by
        rw [Scheme.Hom.resLE_map]
        infer_instance
      have hp_qc : QuasiCompact p := QuasiCompact.of_comp p (W.homOfLE hWU)
      have hp_surj : Surjective p := ⟨fun z => by
        obtain ⟨v, hv, hvz⟩ := z.property
        obtain ⟨v, rfl⟩ : v ∈ Set.range (Scheme.Opens.ι Vs) := by rwa [Scheme.Opens.range_ι]
        refine ⟨v, Ws.ι.isOpenEmbedding.injective ?_⟩
        rw [← Scheme.Hom.comp_apply p Ws.ι, Scheme.Hom.resLE_comp_ι, Scheme.Hom.comp_apply]
        exact hvz⟩
      have hp_sm : Smooth p := inferInstance
      let r_s : (Vs : Scheme.{u}) ⟶ U := Scheme.Opens.ι Vs ≫ r
      have hrs_comm : yoneda.map r_s ≫ a = yoneda.map (p ≫ Ws.ι) ≫ w := by
        dsimp only [r_s, p, r, q]
        rw [Scheme.Hom.resLE_comp_ι, yoneda.map_comp, yoneda.map_comp, Category.assoc,
          Category.assoc, hr.map_fst', hr.w]
      let Zs : Over (Vs : Scheme.{u}) := Over.mk (pullback.fst r_s i)
      have : IsClosedImmersion Zs.hom := inferInstanceAs (IsClosedImmersion (pullback.fst r_s i))
      -- `((Over.map p).op ⋙ ((Over.map Ws.ι).op ⋙ G_W))` is represented by `Zs`.
      let GW_Ws : Sheaf (Scheme.fppfTopology.over (Ws : Scheme.{u})) (Type u) :=
        (Scheme.fppfTopology.overMapPullback (Type u) Ws.ι).obj G_W_sheaf
      have hsec_eq : ∀ (T : Over (Vs : Scheme.{u})),
          M.obj.map ((T.hom ≫ p) ≫ Ws.ι).op w_sec = yonedaEquiv (yoneda.map (T.hom ≫ r_s) ≫ a) := by
        intro T
        have h1 : yoneda.map ((T.hom ≫ p) ≫ Ws.ι) ≫ w = yoneda.map (T.hom ≫ r_s) ≫ a := by
          rw [Category.assoc, yoneda.map_comp, Category.assoc, ← hrs_comm, ← Category.assoc,
            ← yoneda.map_comp]
        rw [← h1, ← hw_app ((T.hom ≫ p) ≫ Ws.ι)]
        simp [yonedaEquiv]
      let e_s : ((Over.map p).op ⋙ GW_Ws.obj).RepresentableBy Zs :=
        { homEquiv := fun {T} =>
            { toFun := fun φ =>
                let h' : T.left ⟶ U_Z := φ.left ≫ pullback.snd r_s i
                have hh' : h' ≫ i = T.hom ≫ r_s := by
                  rw [Category.assoc, ← pullback.condition, ← Category.assoc]
                  exact congrArg (· ≫ r_s) (Over.w φ)
                have hP : P T.left (M.obj.map ((T.hom ≫ p) ≫ Ws.ι).op w_sec) := by
                  rw [hsec_eq T]
                  exact (hP_iff_lift (T.hom ≫ r_s)).2 ⟨h', hh'⟩
                ⟨⟨M.obj.map ((T.hom ≫ p) ≫ Ws.ι).op w_sec, hP⟩, rfl⟩
              invFun := fun x =>
                have hx2 : x.1.1 = M.obj.map ((T.hom ≫ p) ≫ Ws.ι).op w_sec := x.2
                have hP : P T.left (yonedaEquiv (yoneda.map (T.hom ≫ r_s) ≫ a)) := by
                  rw [← hsec_eq T, ← hx2]
                  exact x.1.2
                let h' : T.left ⟶ U_Z := ((hP_iff_lift (T.hom ≫ r_s)).1 hP).choose
                have hh' : h' ≫ i = T.hom ≫ r_s := ((hP_iff_lift (T.hom ≫ r_s)).1 hP).choose_spec
                Over.homMk (pullback.lift T.hom h' hh'.symm) (pullback.lift_fst _ _ _)
              left_inv := fun φ => by
                ext
                apply pullback.hom_ext
                · simpa [Zs] using (Over.w φ).symm
                · apply (cancel_mono i).1
                  simp only [Category.assoc, ← pullback.condition]
                  rw [← Category.assoc, ← Category.assoc]
                  simpa [Zs] using congrArg (· ≫ r_s) (Over.w φ).symm
              right_inv := fun x => by
                apply Subtype.ext
                apply Subtype.ext
                exact x.2.symm }
          homEquiv_comp := fun {T₁ T₂} f φ => by
            apply Subtype.ext
            apply Subtype.ext
            change M.obj.map ((T₁.hom ≫ p) ≫ Ws.ι).op w_sec =
              M.obj.map f.left.op (M.obj.map ((T₂.hom ≫ p) ≫ Ws.ι).op w_sec)
            rw [← Over.w f, Category.assoc, Category.assoc, op_comp, M.obj.map_comp_apply,
              Category.assoc] }
      obtain ⟨Xs, hXs, f_desc, hf_desc⟩ :=
        e_s.descentDatum.exists_isClosedImmersion_baseChange_hom_isIso_of_quasiCompact
      have : IsIso f_desc.hom := hf_desc
      exact ⟨Ws, Xs, ⟨y, hyVs, hy⟩, hXs, ⟨e_s.descend (p.isSheafFor_singleton_counit GW_Ws) f_desc⟩⟩
    choose Ws Xs hWs hXs eXs using hlocal_rep
    have hGW_zar : Presieve.IsSheaf (Scheme.zariskiTopology.over W) G_W :=
      Presieve.isSheaf_of_le _ (GrothendieckTopology.over_mono
        (Precoverage.toGrothendieck_mono Scheme.zariskiPrecoverage_le_fppfPrecoverage) W)
        hGW_sheaf_type
    obtain ⟨X, hX_closed, ⟨eX⟩⟩ := Scheme.OpenCover.exists_hom_mem_nonempty_representableBy
      (W.openCoverOfIsOpenCover Ws
        (top_le_iff.1 fun s _ => TopologicalSpace.Opens.mem_iSup.2 ⟨s, hWs s⟩))
      hGW_zar (fun s => (eXs s).some) @IsClosedImmersion hXs
    -- Convert `eX : G_W.RepresentableBy X` into a pullback square in `SchemePresheaf`.
    let u : G_W.obj (op X) := eX.homEquiv (𝟙 X)
    let fst : yoneda.obj X.left ⟶ F := yonedaEquiv.symm u.1
    have hw_sq : fst ≫ ι_hom = yoneda.map X.hom ≫ w := by
      apply yonedaEquiv.injective
      rw [yonedaEquiv_comp, yonedaEquiv_comp]
      have hR : w.app (op X.left) (yonedaEquiv (yoneda.map X.hom)) =
          M.obj.map X.hom.op w_sec := by
        simpa [yonedaEquiv] using hw_app X.hom
      rw [hR]
      change (yonedaEquiv fst).1 = M.obj.map X.hom.op w_sec
      dsimp only [fst]
      rw [Equiv.apply_symm_apply]
      exact u.2
    have hpb_X : IsPullback fst (yoneda.map X.hom) ι_hom w := by
      refine ⟨⟨hw_sq⟩, ⟨PullbackCone.IsLimit.mk hw_sq ?_ ?_ ?_ ?_⟩⟩
      · intro s
        have hs_cond : ∀ (T : Scheme.{u}) (z : s.pt.obj (op T)),
            (s.fst.app (op T) z).1 = M.obj.map (s.snd.app (op T) z).op w_sec := by
          intro T z
          have hcond := congrArg (fun ν : s.pt ⟶ M.obj => ν.app (op T) z) s.condition
          have h1 : (s.fst.app (op T) z).1 = w.app (op T) (s.snd.app (op T) z) := by
            simpa [ι_hom] using hcond
          rw [h1, hw_app]
        refine
          { app := fun T => TypeCat.ofHom fun z =>
              (eX.homEquiv.symm (⟨s.fst.app (op T.unop) z, hs_cond T.unop z⟩ :
                G_W.obj (op (Over.mk (s.snd.app (op T.unop) z))))).left
            naturality := fun {T₂ T₁} k => by
              ext z
              let b₂ : T₂.unop ⟶ W := s.snd.app (op T₂.unop) z
              let b₁ : T₁.unop ⟶ W := s.snd.app (op T₁.unop) (s.pt.map k z)
              have hb : k.unop ≫ b₂ = b₁ := by
                simp [b₁, b₂]
              let kOver : Over.mk b₁ ⟶ Over.mk b₂ := Over.homMk k.unop hb
              have hmap : G_W.map kOver.op ⟨s.fst.app (op T₂.unop) z, hs_cond T₂.unop z⟩ =
                  ⟨s.fst.app (op T₁.unop) (s.pt.map k z), hs_cond T₁.unop (s.pt.map k z)⟩ := by
                apply Subtype.ext
                exact (s.fst.naturality_apply k z).symm
              have hcomp_eq : kOver ≫ eX.homEquiv.symm ⟨s.fst.app (op T₂.unop) z, hs_cond T₂.unop z⟩ =
                  eX.homEquiv.symm ⟨s.fst.app (op T₁.unop) (s.pt.map k z), hs_cond T₁.unop (s.pt.map k z)⟩ := by
                apply eX.homEquiv.injective
                rw [eX.homEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
                exact hmap
              exact congrArg CommaMorphism.left hcomp_eq.symm }
      · intro s
        ext T z
        have hs_cond : (s.fst.app (op T.unop) z).1 = M.obj.map (s.snd.app (op T.unop) z).op w_sec := by
          have hcond := congrArg (fun ν : s.pt ⟶ M.obj => ν.app (op T.unop) z) s.condition
          have h1 : (s.fst.app (op T.unop) z).1 = w.app (op T.unop) (s.snd.app (op T.unop) z) := by
            simpa [ι_hom] using hcond
          rw [h1, hw_app]
        let g : Over.mk (s.snd.app (op T.unop) z) ⟶ X :=
          eX.homEquiv.symm ⟨s.fst.app (op T.unop) z, hs_cond⟩
        have h1 : (G_W.map g.op u).1 = (eX.homEquiv g).1 :=
          congrArg Subtype.val (eX.homEquiv_eq g).symm
        have h2 : F.map g.left.op u.1 = s.fst.app (op T.unop) z := by
          simpa [g, G_W, Equiv.apply_symm_apply] using h1
        simpa [fst, g, yonedaEquiv] using congrArg Subtype.val h2
      · intro s
        ext T z
        exact Over.w (eX.homEquiv.symm _)
      · intro s m hm1 hm2
        ext T z
        have hs_cond : (s.fst.app (op T.unop) z).1 = M.obj.map (s.snd.app (op T.unop) z).op w_sec := by
          have hcond := congrArg (fun ν : s.pt ⟶ M.obj => ν.app (op T.unop) z) s.condition
          have h1 : (s.fst.app (op T.unop) z).1 = w.app (op T.unop) (s.snd.app (op T.unop) z) := by
            simpa [ι_hom] using hcond
          rw [h1, hw_app]
        let b : T.unop ⟶ W := s.snd.app (op T.unop) z
        have hmb : m.app (op T.unop) z ≫ X.hom = b := by
          have h := congrArg (fun ν : s.pt ⟶ yoneda.obj W => ν.app (op T.unop) z) hm2
          simpa [b] using h
        let mOver : Over.mk b ⟶ X := Over.homMk (m.app (op T.unop) z) hmb
        have heq : mOver = eX.homEquiv.symm ⟨s.fst.app (op T.unop) z, hs_cond⟩ := by
          apply eX.homEquiv.injective
          rw [Equiv.apply_symm_apply]
          apply Subtype.ext
          rw [eX.homEquiv_eq]
          change F.map (m.app (op T.unop) z).op u.1 = s.fst.app (op T.unop) z
          have h := congrArg (fun ν : s.pt ⟶ F => ν.app (op T.unop) z) hm1
          simpa [fst, u, yonedaEquiv] using h
        exact congrArg CommaMorphism.left heq
    exact ⟨X.left, fst, X.hom, hpb_X, hX_closed⟩
  -- Representability now permits pulling back any étale atlas of M.
  obtain ⟨V, v, hv⟩ := M.property.exists_etaleAtlas
  have hv' := etaleAtlas_baseChange (hclosed.rep.isPullback v).flip hv
  let Z : AlgSpace.{u} := ⟨F, hF_sheaf, hF_diag, ⟨_, _, hv'⟩⟩
  refine ⟨Z, ι_hom, a_Z, hclosed, ?_, ?_⟩
  · let r := hclosed.rep
    have hP := hP_of_hom (r.fst a)
    rw [r.w] at hP
    obtain ⟨t, ht⟩ := (hP_iff_lift (r.snd a)).mp hP
    have ht' : yoneda.map t ≫ yoneda.map i = yoneda.map (r.snd a) := by
      rw [← yoneda.map_comp, ht]
    have hpb := r.isPullback a
    refine ⟨⟨ha_Z_eq⟩, ⟨PullbackCone.IsLimit.mk ha_Z_eq
      (fun c => hpb.lift c.fst c.snd c.condition ≫ yoneda.map t) ?_ ?_ ?_⟩⟩
    · intro c
      apply (cancel_mono ι_hom).mp
      rw [Category.assoc, Category.assoc, ha_Z_eq, ← Category.assoc (yoneda.map t),
        ht', ← Category.assoc, hpb.lift_snd, c.condition]
    · intro c
      rw [Category.assoc, ht', hpb.lift_snd]
    · intro c m _ hm
      apply (cancel_mono (yoneda.map i)).mp
      rw [hm, Category.assoc, ht', hpb.lift_snd]
  · intro G f hf
    have hx : ∀ {S : Scheme.{u}} (x : G.obj (op S)), P S (f.app (op S) x) := by
      intro S x
      let b : yoneda.obj S ⟶ M.obj := yonedaEquiv.symm (f.app (op S) x)
      have hb : b = yonedaEquiv.symm x ≫ f := by
        apply yonedaEquiv.injective
        simp only [b, yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact hf (yoneda.map (hr.snd b) ≫ yonedaEquiv.symm x) (hr.fst' b)
        (by rw [hr.map_fst', hr.w, Category.assoc, ← hb])
    let l : G ⟶ F :=
      { app := fun S => TypeCat.ofHom fun x => ⟨f.app S x, hx x⟩
        naturality := fun S T k => by
          ext x
          exact f.naturality_apply k x }
    exact ⟨l, by ext S x; rfl⟩

end HodgeAtoms.Stack
