module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral.isReduced_of_smooth

/-!
# Reduced induced closed subspace of an algebraic space

Every algebraic space `M` admits a reduced algebraic space `M_red` with a monomorphism
`ι : M_red ⟶ M` through which every morphism from a reduced scheme factors.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- Every algebraic space `M` admits an algebraic space `M_red` and a morphism `ι : M_red ⟶ M`
whose underlying morphism of presheaves is a monomorphism, every étale presentation of `M_red` has
reduced source, and every morphism `h_U ⟶ M` from a reduced scheme `U` factors through `ι`. -/
@[blueprint "alg_space_reduction_exists"]
theorem algSpace_reduction_exists (M : AlgSpace.{u}) :
    ∃ (M_red : AlgSpace.{u}) (ι : M_red ⟶ M),
      Mono ι.hom ∧
      (∀ π : EtalePresentation M_red.obj, IsReduced π.U) ∧
      (∀ (U : Scheme.{u}) [IsReduced U] (u : yoneda.obj U ⟶ M.obj),
        ∃ u' : yoneda.obj U ⟶ M_red.obj, u' ≫ ι.hom = u) := by
  classical
  -- Step 1: Pick an étale atlas `a : h_U ⟶ M` and take the reduction `i : U_red ⟶ U`.
  obtain ⟨U, a, ha⟩ := M.property.exists_etaleAtlas
  let hr : yoneda.relativelyRepresentable a := ha.relativelyRepresentable
  let Ured : Scheme.{u} := U.nilradical.subscheme
  let i : Ured ⟶ U := U.nilradical.subschemeι
  have hi_closed : IsClosedImmersion i := inferInstance
  have hi_mono : Mono i := inferInstance
  have hUred_red : IsReduced Ured := U.isReduced_subscheme_nilradical
  -- Step 2: Helper facts on reducedness along étale morphisms.
  have hRed_etale_src : ∀ {X Y : Scheme.{u}} (f : X ⟶ Y) [Etale f], IsReduced Y → IsReduced X :=
    fun f _ _ => isReduced_of_smooth f
  have hRed_etale_surj_tgt : ∀ {X Y : Scheme.{u}} (f : X ⟶ Y) [Etale f] [Surjective f],
      IsReduced X → IsReduced Y := by
    intro X Y f _ _ _
    have hstalk : ∀ y : Y, _root_.IsReduced (Y.presheaf.stalk y) := by
      intro y
      obtain ⟨x, rfl⟩ := f.surjective y
      have hflat : (f.stalkMap x).hom.Flat := Flat.stalkMap f x
      let _ : Algebra (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) := (f.stalkMap x).hom.toAlgebra
      have _ : Module.Flat (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) := hflat
      have _ : IsLocalHom (algebraMap (Y.presheaf.stalk (f x)) (X.presheaf.stalk x)) :=
        inferInstanceAs (IsLocalHom (f.stalkMap x).hom)
      have hff : (f.stalkMap x).hom.FaithfullyFlat := by
        rw [RingHom.FaithfullyFlat]
        exact Module.FaithfullyFlat.of_flat_of_isLocalHom
      exact isReduced_of_injective (f.stalkMap x).hom hff.injective
    exact isReduced_of_isReduced_stalk Y
  -- Step 3: Define the reduction subpresheaf `F : SchemePresheaf.{u}` of `M.obj`.
  let P : ∀ (T : Scheme.{u}), M.obj.obj (op T) → Prop := fun T x =>
    ∃ g' : hr.pullback (yonedaEquiv.symm x) ⟶ Ured,
      g' ≫ i = hr.fst' (yonedaEquiv.symm x)
  have hP_map : ∀ {T₁ T₂ : Scheme.{u}} (h : T₁ ⟶ T₂) (x : M.obj.obj (op T₂)),
      P T₂ x → P T₁ (M.obj.map h.op x) := by
    intro T₁ T₂ h x ⟨g₂, hg₂⟩
    let fx₂ : yoneda.obj T₂ ⟶ M.obj := yonedaEquiv.symm x
    let fx₁ : yoneda.obj T₁ ⟶ M.obj := yonedaEquiv.symm (M.obj.map h.op x)
    have hfx : fx₁ = yoneda.map h ≫ fx₂ := by
      apply yonedaEquiv.injective
      dsimp only [fx₁, fx₂]
      rw [Equiv.apply_symm_apply]
      change M.obj.map h.op x = (yonedaEquiv.symm x).app (op T₁) (𝟙 T₁ ≫ h)
      simp [yonedaEquiv]
    let φ : hr.pullback fx₁ ⟶ hr.pullback fx₂ :=
      hr.lift' (hr.fst' fx₁) (hr.snd fx₁ ≫ h) (by
        rw [hr.map_fst', hr.w, hfx, yoneda.map_comp, Category.assoc])
    exact ⟨φ ≫ g₂, by rw [Category.assoc, hg₂, hr.lift'_fst]⟩
  let F : SchemePresheaf.{u} :=
    { obj := fun T => { x : M.obj.obj T // P T.unop x }
      map := fun {T₂ T₁} h => TypeCat.ofHom (fun x => ⟨M.obj.map h x.1, hP_map h.unop x.1 x.2⟩)
      map_id := fun T => by
        ext x
        change (M.obj.map (𝟙 T)) x.1 = x.1
        simp
      map_comp := fun f g => by
        ext x
        change (M.obj.map (f ≫ g)) x.1 = (M.obj.map g) ((M.obj.map f) x.1)
        simp }
  let ι_hom : F ⟶ M.obj :=
    { app := fun _ => TypeCat.ofHom Subtype.val
      naturality := fun _ _ _ => rfl }
  have hι_mono : Mono ι_hom := by
    have : ∀ T, Mono (ι_hom.app T) := fun T =>
      (CategoryTheory.mono_iff_injective (ι_hom.app T)).2 Subtype.val_injective
    exact NatTrans.mono_of_mono_app ι_hom
  have hLift : ∀ {T : Scheme.{u}} (f : yoneda.obj T ⟶ M.obj), P T (yonedaEquiv f) →
      ∃ f' : yoneda.obj T ⟶ F, f' ≫ ι_hom = f := by
    intro T f hf
    refine ⟨yonedaEquiv.symm ⟨yonedaEquiv f, hf⟩, ?_⟩
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  have hP_of_hom : ∀ {T : Scheme.{u}} (f : yoneda.obj T ⟶ F), P T (yonedaEquiv (f ≫ ι_hom)) := by
    intro T f
    have hval : yonedaEquiv (f ≫ ι_hom) = (yonedaEquiv f).1 := by
      rw [yonedaEquiv_comp]
      rfl
    rw [hval]
    exact (yonedaEquiv f).2
  -- Step 4: Show `F` is an algebraic space.
  have hF_sheaf : Presheaf.IsSheaf Scheme.fppfTopology F := by
    rw [isSheaf_iff_isSheaf_of_type]
    intro T S hS fam hfam
    let famM : Presieve.FamilyOfElements M.obj S.arrows := fun W k hk => (fam k hk).1
    have hfamM : famM.Compatible := by
      intro W₁ W₂ Z g₁ g₂ f₁ f₂ hf₁ hf₂ hcomm
      exact congrArg Subtype.val (hfam g₁ g₂ hf₁ hf₂ hcomm)
    have hM_sheaf := (isSheaf_iff_isSheaf_of_type Scheme.fppfTopology M.obj).1
      M.property.isSheaf S hS
    obtain ⟨x, hx_amalg, hx_uniq⟩ := hM_sheaf famM hfamM
    have hxP : P T x := by
      let fx : yoneda.obj T ⟶ M.obj := yonedaEquiv.symm x
      let T' : Scheme.{u} := hr.pullback fx
      let p : T' ⟶ T := hr.snd fx
      let g : T' ⟶ U := hr.fst' fx
      let S' : Sieve T' := S.pullback p
      have hS' : S' ∈ Scheme.fppfTopology T' := Scheme.fppfTopology.pullback_stable p hS
      have hlocal : ∀ ⦃W : Scheme.{u}⦄ (k : W ⟶ T') (hk : S'.arrows k),
          ∃ u : W ⟶ Ured, u ≫ i = k ≫ g := by
        intro W k hk
        have hkp : S.arrows (k ≫ p) := hk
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
      let famU : Presieve.FamilyOfElements (yoneda.obj Ured) S'.arrows :=
        fun W k hk => (hlocal k hk).choose
      have hfamU : famU.Compatible := by
        intro W₁ W₂ Z q₁ q₂ k₁ k₂ hk₁ hk₂ hcomm
        change q₁ ≫ (hlocal k₁ hk₁).choose = q₂ ≫ (hlocal k₂ hk₂).choose
        apply (cancel_mono i).1
        rw [Category.assoc, (hlocal k₁ hk₁).choose_spec, Category.assoc,
          (hlocal k₂ hk₂).choose_spec, ← Category.assoc, ← Category.assoc, hcomm]
      have hUred_sheaf := (isSheaf_iff_isSheaf_of_type Scheme.fppfTopology
        (yoneda.obj Ured)).1 (Scheme.fppfTopology.yoneda.obj Ured).property S' hS'
      obtain ⟨g', hg'_amalg, _⟩ := hUred_sheaf famU hfamU
      refine ⟨g', ?_⟩
      have hU_sheaf := (isSheaf_iff_isSheaf_of_type Scheme.fppfTopology
        (yoneda.obj U)).1 (Scheme.fppfTopology.yoneda.obj U).property S' hS'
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
    intro T g
    have hgM : yoneda.relativelyRepresentable (g ≫ ι_hom) :=
      M.property.representableDiagonal.relativelyRepresentable (g ≫ ι_hom)
    intro S f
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
  have hF_atlas : ∃ (a_red : yoneda.obj Ured ⟶ F),
      a_red ≫ ι_hom = yoneda.map i ≫ a ∧ EtaleAtlas a_red := by
    let a₀ : yoneda.obj Ured ⟶ M.obj := yoneda.map i ≫ a
    have ha₀_P : P Ured (yonedaEquiv a₀) := by
      have het : Etale (hr.snd (yonedaEquiv.symm (yonedaEquiv a₀))) := ha.etale_snd _
      have hred : IsReduced (hr.pullback (yonedaEquiv.symm (yonedaEquiv a₀))) :=
        hRed_etale_src (hr.snd (yonedaEquiv.symm (yonedaEquiv a₀))) hUred_red
      refine ⟨IsClosedImmersion.lift i (hr.fst' (yonedaEquiv.symm (yonedaEquiv a₀))) ?_,
        IsClosedImmersion.lift_fac _ _ _⟩
      rw [Scheme.IdealSheafData.ker_subschemeι]
      exact (hr.fst' (yonedaEquiv.symm (yonedaEquiv a₀))).nilradical_le_ker
    obtain ⟨a_red, ha_red_eq⟩ := hLift a₀ ha₀_P
    have ha_red_eq' : a_red ≫ ι_hom = yoneda.map i ≫ a := ha_red_eq
    have hpb_red : ∀ {T : Scheme.{u}} (f : yoneda.obj T ⟶ F),
        ∃ g' : hr.pullback (f ≫ ι_hom) ⟶ Ured,
          IsPullback (yoneda.map g') (yoneda.map (hr.snd (f ≫ ι_hom))) a_red f := by
      intro T f
      let fM : yoneda.obj T ⟶ M.obj := f ≫ ι_hom
      have hfP : P T (yonedaEquiv fM) := hP_of_hom f
      have hfM_eq : yonedaEquiv.symm (yonedaEquiv fM) = fM := Equiv.symm_apply_apply _ _
      obtain ⟨g', hg'⟩ : ∃ g' : hr.pullback fM ⟶ Ured, g' ≫ i = hr.fst' fM := by
        dsimp only [P] at hfP
        rw [hfM_eq] at hfP
        exact hfP
      refine ⟨g', ?_⟩
      have hpb := hr.isPullback fM
      have hw : yoneda.map g' ≫ a_red = yoneda.map (hr.snd fM) ≫ f := by
        apply (cancel_mono ι_hom).1
        rw [Category.assoc, ha_red_eq', ← Category.assoc, ← yoneda.map_comp, hg',
          hr.map_fst', hpb.w, Category.assoc]
      refine ⟨⟨hw⟩, ⟨PullbackCone.IsLimit.mk hw
        (fun s => hpb.lift (s.fst ≫ yoneda.map i) s.snd (by
          rw [Category.assoc, ← ha_red_eq', ← Category.assoc, s.condition, Category.assoc]))
        (fun s => by
          have : Mono (yoneda.map i) := inferInstance
          apply (cancel_mono (yoneda.map i)).1
          rw [Category.assoc, ← yoneda.map_comp, hg', hr.map_fst']
          exact hpb.lift_fst _ _ _)
        (fun s => hpb.lift_snd _ _ _)
        (fun s m hm1 hm2 => hpb.hom_ext
          (by
            rw [hpb.lift_fst]
            calc m ≫ hr.fst fM
                = m ≫ yoneda.map (g' ≫ i) := by rw [hg', hr.map_fst']
              _ = (m ≫ yoneda.map g') ≫ yoneda.map i := by rw [yoneda.map_comp, Category.assoc]
              _ = s.fst ≫ yoneda.map i := by rw [hm1])
          (by simpa using hm2))⟩⟩
    have hrep_red : yoneda.relativelyRepresentable a_red := by
      intro T f
      obtain ⟨g', hpb'⟩ := hpb_red f
      exact ⟨hr.pullback (f ≫ ι_hom), hr.snd (f ≫ ι_hom), yoneda.map g', hpb'⟩
    have hIso_red : ∀ {T : Scheme.{u}} (f : yoneda.obj T ⟶ F),
        ∃ e : hrep_red.pullback f ≅ hr.pullback (f ≫ ι_hom),
          e.hom ≫ hr.snd (f ≫ ι_hom) = hrep_red.snd f := by
      intro T f
      obtain ⟨g', hpb'⟩ := hpb_red f
      let e : hrep_red.pullback f ≅ hr.pullback (f ≫ ι_hom) :=
        yoneda.preimageIso ((hrep_red.isPullback f).isoPullback.trans hpb'.isoPullback.symm)
      refine ⟨e, ?_⟩
      apply yoneda.map_injective
      simp [e]
    have hatlas_red : EtaleAtlas a_red := by
      refine EtaleAtlas.of_snd hrep_red ?_ ?_
      · intro T f
        obtain ⟨e, he⟩ := hIso_red f
        rw [← he]
        have : Etale (hr.snd (f ≫ ι_hom)) := ha.etale_snd (f ≫ ι_hom)
        exact inferInstance
      · intro T f
        obtain ⟨e, he⟩ := hIso_red f
        rw [← he]
        have : Surjective (hr.snd (f ≫ ι_hom)) := ha.surjective_snd (f ≫ ι_hom)
        exact inferInstance
    exact ⟨a_red, ha_red_eq', hatlas_red⟩
  obtain ⟨a_red, ha_red_eq, ha_red⟩ := hF_atlas
  let hF_space : IsAlgebraicSpace F := ⟨hF_sheaf, hF_diag, ⟨Ured, a_red, ha_red⟩⟩
  let M_red : AlgSpace.{u} := ⟨F, hF_space⟩
  let ι : M_red ⟶ M := ObjectProperty.homMk ι_hom
  refine ⟨M_red, ι, hι_mono, ?_, ?_⟩
  · -- Step 5: Every étale presentation of `M_red` has reduced source.
    intro π
    let hr' := ha_red.relativelyRepresentable
    let hπ := π.isEtaleAtlas.relativelyRepresentable
    let q₁ : hr'.pullback π.a ⟶ π.U := hr'.snd π.a
    let q₂ : hr'.pullback π.a ⟶ Ured := hr'.fst' π.a
    have hq₁_et : Etale q₁ := ha_red.etale_snd π.a
    have hq₁_surj : Surjective q₁ := ha_red.surjective_snd π.a
    let sym : hr'.pullback π.a ≅ hπ.pullback a_red :=
      ⟨hr'.symmetry hπ, hπ.symmetry hr', hr'.symmetry_symmetry hπ, hπ.symmetry_symmetry hr'⟩
    have hq₂_eq : sym.hom ≫ hπ.snd a_red = q₂ := hr'.symmetry_snd hπ
    have hq₂_et : Etale q₂ := by
      rw [← hq₂_eq]
      have : Etale (hπ.snd a_red) := π.isEtaleAtlas.etale_snd a_red
      exact inferInstance
    have hW_red : IsReduced (hr'.pullback π.a) := hRed_etale_src q₂ hUred_red
    exact hRed_etale_surj_tgt q₁ hW_red
  · -- Step 6: Every morphism from a reduced scheme to `M` factors through `ι`.
    intro V hV u
    have hu_P : P V (yonedaEquiv u) := by
      have het : Etale (hr.snd (yonedaEquiv.symm (yonedaEquiv u))) := ha.etale_snd _
      have hred : IsReduced (hr.pullback (yonedaEquiv.symm (yonedaEquiv u))) :=
        hRed_etale_src (hr.snd (yonedaEquiv.symm (yonedaEquiv u))) hV
      refine ⟨IsClosedImmersion.lift i (hr.fst' (yonedaEquiv.symm (yonedaEquiv u))) ?_,
        IsClosedImmersion.lift_fac _ _ _⟩
      rw [Scheme.IdealSheafData.ker_subschemeι]
      exact (hr.fst' (yonedaEquiv.symm (yonedaEquiv u))).nilradical_le_ker
    exact hLift u hu_P

end HodgeAtoms.Stack
