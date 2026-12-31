module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic
import TauCeti.AlgebraicGeometry.Descent.QuasiFinite
import TauCeti.AlgebraicGeometry.Descent.Gluing
import TauCeti.AlgebraicGeometry.Descent.Representable
import TauCeti.AlgebraicGeometry.Sites.Big.Representability
import TauCeti.AlgebraicGeometry.Sites.Zariski.Coproduct
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.AlgebraicGeometry.Morphisms.Immersion

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

/-- An fppf sheaf on schemes admitting a jointly surjective family of morphisms from schemes
representable by étale morphisms has representable diagonal (Stacks, Tag 02WQ / 0417).
This is the argument of the private lemma of the same name in
`space_rep_alg_space_descends_etale_local.lean`, which is not exported from that file. -/
@[blueprint "representable_diagonal_of_etale_family"]
theorem representableDiagonal_of_etale_family
    {P : SchemePresheaf.{u}}
    (hP : Presieve.IsSheaf Scheme.fppfTopology P)
    {I : Type u} {V : I → Scheme.{u}}
    (a : ∀ i, yoneda.obj (V i) ⟶ P)
    (ha : ∀ i, MorphismProperty.presheaf @Etale (a i))
    (hs : ∀ ⦃T' : Scheme.{u}⦄ (g : yoneda.obj T' ⟶ P) (x : T'),
      ∃ i, x ∈ Set.range ((ha i).rep.snd g)) :
    RepresentableDiagonal P := by
  classical
  rw [representableDiagonal_iff_diag]
  intro S φ
  let α : yoneda.obj S ⟶ P := φ ≫ prod.fst
  let β : yoneda.obj S ⟶ P := φ ≫ prod.snd
  -- Define the equalizer subfunctor `mkE u` over any scheme `B` with map `u : B ⟶ S`.
  let mkE {B : Scheme.{u}} (u : B ⟶ S) : (Over B)ᵒᵖ ⥤ Type u :=
    { obj := fun X => ULift.{u} (PLift ((yoneda.map (X.unop.hom ≫ u) ≫ α) =
        (yoneda.map (X.unop.hom ≫ u) ≫ β)))
      map := fun {X Y} m => TypeCat.ofHom fun h => ⟨⟨by
        have hm : Y.unop.hom ≫ u = m.unop.left ≫ X.unop.hom ≫ u := by
          rw [← Category.assoc, Over.w m.unop]
        rw [hm, Functor.map_comp, Category.assoc, Category.assoc, h.down.down]⟩⟩
      map_id := fun _ => by ext ⟨⟨_⟩⟩; rfl
      map_comp := fun _ _ => by ext ⟨⟨_⟩⟩; rfl }
  -- Helper: `mkE u` is an fppf sheaf on `Over B`.
  have hmkE_fppf : ∀ {B : Scheme.{u}} (u : B ⟶ S),
      Presieve.IsSheaf (Scheme.fppfTopology.over B) (mkE u) := by
    intro B u X R hR x hx
    have hR' : Sieve.overEquiv X R ∈ Scheme.fppfTopology X.left :=
      (Scheme.fppfTopology.mem_over_iff R).1 hR
    have heq : yoneda.map (X.hom ≫ u) ≫ α = yoneda.map (X.hom ≫ u) ≫ β := by
      refine yonedaEquiv.injective ?_
      have hsep := (hP (Sieve.overEquiv X R) hR').isSeparatedFor
      apply hsep.ext
      intro Y g hg
      have hgR : R.arrows (Over.homMk g rfl : Over.mk (g ≫ X.hom) ⟶ X) :=
        (Sieve.overEquiv_iff R g).1 hg
      have hxy := (x (Over.homMk g rfl : Over.mk (g ≫ X.hom) ⟶ X) hgR).down.down
      rw [yonedaEquiv_naturality, yonedaEquiv_naturality]
      refine congrArg yonedaEquiv ?_
      rw [← Category.assoc, ← Functor.map_comp, ← Category.assoc]
      exact hxy
    refine ⟨⟨⟨heq⟩⟩, fun Y m hm => ?_, fun s _ => by cases s; rfl⟩
    cases x m hm; rfl
  have hmkE_zar : ∀ {B : Scheme.{u}} (u : B ⟶ S),
      Presieve.IsSheaf (Scheme.zariskiTopology.over B) (mkE u) := fun u =>
    Presieve.isSheaf_of_le (mkE u)
      (fun X R hR =>
        (Scheme.fppfTopology.mem_over_iff R).2
          (Precoverage.toGrothendieck_mono Scheme.zariskiPrecoverage_le_fppfPrecoverage
            _ ((Scheme.zariskiTopology.mem_over_iff R).1 hR)))
      (hmkE_fppf u)
  -- Local representability: whenever `u : B ⟶ S` lifts along some `a i`, `mkE u` is represented
  -- by a scheme `Z` locally of finite type over `B`.
  have hRep_of_lift : ∀ {B : Scheme.{u}} (u : B ⟶ S) (i : I) (v : B ⟶ V i),
      yoneda.map v ≫ a i = yoneda.map u ≫ α →
      ∃ Z : Over B, LocallyOfFiniteType Z.hom ∧ Nonempty ((mkE u).RepresentableBy Z) := by
    intro B u i v hv
    let Q : Scheme.{u} := (ha i).rep.pullback (yoneda.map u ≫ β)
    let wQ : Q ⟶ V i := (ha i).rep.fst' (yoneda.map u ≫ β)
    let qQ : Q ⟶ B := (ha i).rep.snd (yoneda.map u ≫ β)
    have hqQ_et : Etale qQ := (ha i).property_snd (yoneda.map u ≫ β)
    have hpbQ : IsPullback (yoneda.map wQ) (yoneda.map qQ) (a i) (yoneda.map u ≫ β) :=
      (ha i).rep.isPullback' (yoneda.map u ≫ β)
    let diagV := pullback.diagonal (terminal.from (V i))
    let pairQ : Q ⟶ pullback (terminal.from (V i)) (terminal.from (V i)) :=
      pullback.lift wQ (qQ ≫ v) (terminal.hom_ext _ _)
    let Z : Scheme.{u} := pullback pairQ diagV
    let eZ : Z ⟶ Q := pullback.fst pairQ diagV
    have heZ_eq : eZ ≫ wQ = eZ ≫ qQ ≫ v := by
      have h1 := congrArg (· ≫ pullback.fst (terminal.from (V i)) (terminal.from (V i)))
        (pullback.condition (f := pairQ) (g := diagV))
      have h2 := congrArg (· ≫ pullback.snd (terminal.from (V i)) (terminal.from (V i)))
        (pullback.condition (f := pairQ) (g := diagV))
      simp only [Category.assoc, pairQ, diagV, pullback.lift_fst, pullback.lift_snd,
        pullback.diagonal_fst, pullback.diagonal_snd, Category.comp_id] at h1 h2
      exact h1.trans h2.symm
    have : LocallyOfFiniteType diagV := inferInstance
    have : LocallyOfFiniteType eZ := inferInstance
    have : LocallyOfFiniteType qQ := inferInstance
    let jZ : Z ⟶ B := eZ ≫ qQ
    have hjZ_lft : LocallyOfFiniteType jZ := inferInstance
    have hjZ_eq : yoneda.map (jZ ≫ u) ≫ α = yoneda.map (jZ ≫ u) ≫ β := by
      calc yoneda.map (jZ ≫ u) ≫ α
          = yoneda.map (eZ ≫ qQ) ≫ yoneda.map u ≫ α := by
            rw [Functor.map_comp, Category.assoc]
        _ = yoneda.map (eZ ≫ qQ ≫ v) ≫ a i := by
            rw [← hv, ← Functor.map_comp_assoc, Category.assoc]
        _ = yoneda.map (eZ ≫ wQ) ≫ a i := by rw [heZ_eq]
        _ = yoneda.map eZ ≫ yoneda.map qQ ≫ yoneda.map u ≫ β := by
            rw [Functor.map_comp, Category.assoc, hpbQ.w]
        _ = yoneda.map (jZ ≫ u) ≫ β := by
            rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
    refine ⟨Over.mk jZ, hjZ_lft, ⟨{
      homEquiv := fun {X} => {
        toFun := fun m => ⟨⟨by
          have hm : m.left ≫ jZ = X.hom := Over.w m
          rw [← hm, Category.assoc, Functor.map_comp, Category.assoc, Category.assoc]
          exact congrArg (yoneda.map m.left ≫ ·) hjZ_eq⟩⟩
        invFun := fun h => by
          have hcond : yoneda.map (X.hom ≫ v) ≫ a i = yoneda.map X.hom ≫ (yoneda.map u ≫ β) := by
            rw [Functor.map_comp, Category.assoc, hv, ← Category.assoc, ← Functor.map_comp,
              h.down.down, Functor.map_comp, Category.assoc]
          let mQ : X.left ⟶ Q := yoneda.preimage (hpbQ.lift (yoneda.map (X.hom ≫ v)) (yoneda.map X.hom) hcond)
          have hmQ : yoneda.map mQ = hpbQ.lift (yoneda.map (X.hom ≫ v)) (yoneda.map X.hom) hcond :=
            yoneda.map_preimage _
          have hmQ_w : mQ ≫ wQ = X.hom ≫ v := yoneda.map_injective (by
            rw [Functor.map_comp, hmQ, hpbQ.lift_fst])
          have hmQ_q : mQ ≫ qQ = X.hom := yoneda.map_injective (by
            rw [Functor.map_comp, hmQ, hpbQ.lift_snd])
          have hmZ_cond : mQ ≫ pairQ = (X.hom ≫ v) ≫ diagV := by
            apply pullback.hom_ext
            · simp [pairQ, diagV, hmQ_w]
            · simp [pairQ, diagV]
              rw [← Category.assoc, hmQ_q]
          exact Over.homMk (pullback.lift mQ (X.hom ≫ v) hmZ_cond) (by
            change pullback.lift mQ (X.hom ≫ v) hmZ_cond ≫ (eZ ≫ qQ) = X.hom
            rw [← Category.assoc, pullback.lift_fst, hmQ_q])
        left_inv := fun m => by
          apply Over.OverMorphism.ext
          apply pullback.hom_ext
          · change (pullback.lift _ _ _ ≫ pullback.fst pairQ diagV) = m.left ≫ eZ
            rw [pullback.lift_fst]
            apply yoneda.map_injective
            apply hpbQ.hom_ext
            · rw [yoneda.map_preimage, hpbQ.lift_fst]
              rw [← Functor.map_comp (f := m.left ≫ eZ) (g := wQ)]
              congr 1
              calc X.hom ≫ v = (m.left ≫ jZ) ≫ v := by rw [← Over.w m]; rfl
                _ = m.left ≫ eZ ≫ qQ ≫ v := by simp [jZ, Category.assoc]
                _ = (m.left ≫ eZ) ≫ wQ := by rw [← heZ_eq, Category.assoc]
            · rw [yoneda.map_preimage, hpbQ.lift_snd]
              rw [← Functor.map_comp (f := m.left ≫ eZ) (g := qQ)]
              congr 1
              simpa [jZ, Category.assoc] using (Over.w m).symm
          · change (pullback.lift _ _ _ ≫ pullback.snd pairQ diagV) = m.left ≫ pullback.snd pairQ diagV
            rw [pullback.lift_snd]
            have h1 := congrArg (· ≫ pullback.snd (terminal.from (V i)) (terminal.from (V i)))
              (pullback.condition (f := pairQ) (g := diagV))
            simp only [Category.assoc, pairQ, diagV, pullback.lift_snd,
              pullback.diagonal_snd, Category.comp_id] at h1
            calc X.hom ≫ v = (m.left ≫ jZ) ≫ v := by rw [← Over.w m]; rfl
              _ = m.left ≫ (eZ ≫ qQ ≫ v) := by simp [jZ, Category.assoc]
              _ = m.left ≫ pullback.snd pairQ diagV := by rw [h1]
        right_inv := fun ⟨⟨_⟩⟩ => rfl }
      homEquiv_comp := fun _ _ => rfl }⟩⟩
  -- Now prove representability of `mkE (𝒰.f k)` over each affine open `A := 𝒰.X k` of `S`.
  let 𝒰 := S.affineCover
  have hRep_aff : ∀ k : 𝒰.I₀, ∃ Y : Over (𝒰.X k), Nonempty ((mkE (𝒰.f k)).RepresentableBy Y) := by
    intro k
    let A : Scheme.{u} := 𝒰.X k
    let ιA : A ⟶ S := 𝒰.f k
    have : IsAffine A := inferInstance
    -- Cover `A` by affine étale charts `B_{i, l} ⟶ A` lifting `ιA` through `a i`.
    let S_i (i : I) : Scheme.{u} := (ha i).rep.pullback (yoneda.map ιA ≫ α)
    let p_i (i : I) : S_i i ⟶ A := (ha i).rep.snd (yoneda.map ιA ≫ α)
    let v_i (i : I) : S_i i ⟶ V i := (ha i).rep.fst' (yoneda.map ιA ≫ α)
    have hp_i_et : ∀ i, Etale (p_i i) := fun i => (ha i).property_snd (yoneda.map ιA ≫ α)
    have hv_i_eq : ∀ i, yoneda.map (v_i i) ≫ a i = yoneda.map (p_i i ≫ ιA) ≫ α := fun i => by
      have hw := (ha i).rep.w (yoneda.map ιA ≫ α)
      rw [← Functor.relativelyRepresentable.map_fst'] at hw
      simpa [v_i, p_i, Functor.map_comp, Category.assoc] using hw
    let Idx := Σ i : I, (S_i i).affineCover.I₀
    let B_idx (x : Idx) : Scheme.{u} := (S_i x.1).affineCover.X x.2
    let p_idx (x : Idx) : B_idx x ⟶ A := (S_i x.1).affineCover.f x.2 ≫ p_i x.1
    have hB_aff : ∀ x : Idx, IsAffine (B_idx x) := fun x => inferInstance
    have hp_idx_et : ∀ x : Idx, Etale (p_idx x) := fun x => by
      have : Etale (p_i x.1) := hp_i_et x.1
      have : IsOpenImmersion ((S_i x.1).affineCover.f x.2) := inferInstance
      infer_instance
    have hcov_A : (Set.univ : Set A) ⊆ ⋃ x : Idx, Set.range (p_idx x) := by
      intro y _
      obtain ⟨i, w, hw⟩ := hs (yoneda.map ιA ≫ α) y
      obtain ⟨l, z, hz⟩ := ((S_i i).affineCover.exists_eq w)
      exact Set.mem_iUnion.2 ⟨⟨i, l⟩, z, by
        change p_i i ((S_i i).affineCover.f l z) = y
        rw [hz, hw]⟩
    have hopen : ∀ x : Idx, IsOpen (Set.range (p_idx x)) := fun x => by
      have : Etale (p_idx x) := hp_idx_et x
      simpa only [Set.image_univ] using (p_idx x).isOpenMap _ isOpen_univ
    obtain ⟨F_fin, hF_cov⟩ := isCompact_univ.elim_finite_subcover
      (fun x : Idx => Set.range (p_idx x)) hopen hcov_A
    -- Form the finite disjoint union `A' := ∐ (x : F_fin), B_idx x.1` over `A`.
    let A' : Scheme.{u} := ∐ fun x : F_fin => B_idx x.1
    let p : A' ⟶ A := Sigma.desc fun x : F_fin => p_idx x.1
    have hA'_aff : IsAffine A' := by
      let R_fam : F_fin → CommRingCat.{u} := fun x => Γ(B_idx x.1, ⊤)
      let e1 : A' ≅ ∐ fun x : F_fin => Spec (R_fam x) :=
        Sigma.mapIso fun x => (B_idx x.1).isoSpec
      exact IsAffine.of_isIso (e1.hom ≫ sigmaSpec R_fam)
    have hp_et : Etale p := by
      have : IsZariskiLocalAtSource @Etale.{u} := HasRingHomProperty.instIsZariskiLocalAtSource
      refine IsZariskiLocalAtSource.of_openCover (sigmaOpenCover fun x : F_fin => B_idx x.1)
        fun x => ?_
      let x' : F_fin := x
      change Etale (Sigma.ι (fun x : F_fin => B_idx x.1) x' ≫ Sigma.desc fun x : F_fin => p_idx x.1)
      rw [Sigma.ι_comp_desc]
      exact hp_idx_et x'.1
    have hp_surj : Surjective p := by
      refine ⟨fun y => ?_⟩
      obtain ⟨x, hxF, z, hz⟩ := Set.mem_iUnion₂.1 (hF_cov (Set.mem_univ y))
      refine ⟨Sigma.ι (fun x : F_fin => B_idx x.1) ⟨x, hxF⟩ z, ?_⟩
      rw [← Scheme.Hom.comp_apply, Sigma.ι_comp_desc]
      exact hz
    -- Glue local representations on `sigmaOpenCover` of `A'` to represent `mkE (p ≫ ιA)`.
    have hRep_x : ∀ x : F_fin,
        ∃ Z : Over (B_idx x.1), LocallyOfFiniteType Z.hom ∧
          Nonempty (((Over.map (Sigma.ι (fun x : F_fin => B_idx x.1) x)).op ⋙
            mkE (p ≫ ιA)).RepresentableBy Z) := fun x => by
      have hfac : Sigma.ι (fun x : F_fin => B_idx x.1) x ≫ p ≫ ιA = p_idx x.1 ≫ ιA := by
        rw [← Category.assoc, Sigma.ι_comp_desc]
      have hlift : yoneda.map ((S_i x.1.1).affineCover.f x.1.2 ≫ v_i x.1.1) ≫ a x.1.1 =
          yoneda.map (p_idx x.1 ≫ ιA) ≫ α := by
        rw [Functor.map_comp, Category.assoc, hv_i_eq x.1.1, ← Functor.map_comp_assoc]
        rfl
      obtain ⟨Z, hZ_lft, ⟨eZ⟩⟩ := hRep_of_lift (p_idx x.1 ≫ ιA) x.1.1 _ hlift
      refine ⟨Z, hZ_lft, ⟨eZ.ofIso (NatIso.ofComponents (fun X => {
        hom := TypeCat.ofHom fun h => ⟨⟨by
          have heq : (X.unop.hom ≫ Sigma.ι (fun x : F_fin => B_idx x.1) x) ≫ p ≫ ιA =
              X.unop.hom ≫ p_idx x.1 ≫ ιA := by
            rw [Category.assoc, hfac]
          exact heq.symm ▸ h.down.down⟩⟩
        inv := TypeCat.ofHom fun h => ⟨⟨by
          have heq : (X.unop.hom ≫ Sigma.ι (fun x : F_fin => B_idx x.1) x) ≫ p ≫ ιA =
              X.unop.hom ≫ p_idx x.1 ≫ ιA := by
            rw [Category.assoc, hfac]
          exact heq ▸ h.down.down⟩⟩
        hom_inv_id := by ext ⟨⟨_⟩⟩; rfl
        inv_hom_id := by ext ⟨⟨_⟩⟩; rfl }) (fun _ => by ext ⟨⟨_⟩⟩; rfl))⟩⟩
    choose Zx hZx_lft eZx using hRep_x
    have : IsZariskiLocalAtTarget @LocallyOfFiniteType.{u} :=
      HasRingHomProperty.instIsZariskiLocalAtTarget _
    obtain ⟨X', hX'_lft, ⟨eA'⟩⟩ :=
      (sigmaOpenCover fun x : F_fin => B_idx x.1).exists_hom_mem_nonempty_representableBy
        (hmkE_zar (p ≫ ιA)) (fun x => Classical.choice (eZx x))
        @LocallyOfFiniteType.{u} hZx_lft
    -- `X'.hom : X'.left ⟶ A'` is a monomorphism locally of finite type, hence separated and lqf.
    have hX'_mono : Mono X'.hom := by
      refine ⟨fun {W} g₁ g₂ hg => ?_⟩
      let m₁ : Over.mk (g₁ ≫ X'.hom) ⟶ X' := Over.homMk g₁ rfl
      let m₂ : Over.mk (g₁ ≫ X'.hom) ⟶ X' := Over.homMk g₂ hg.symm
      have heq : m₁ = m₂ := eA'.homEquiv.injective (by
        rcases eA'.homEquiv m₁ with ⟨⟨_⟩⟩; rcases eA'.homEquiv m₂ with ⟨⟨_⟩⟩; rfl)
      exact congrArg CommaMorphism.left heq
    have : LocallyOfFiniteType X'.hom := hX'_lft
    have : Mono X'.hom := hX'_mono
    have : IsSeparated X'.hom := inferInstance
    have : LocallyQuasiFinite X'.hom := inferInstance
    have : Flat p := inferInstance
    have : QuasiCompact p := inferInstance
    have : LocallyOfFinitePresentation p := inferInstance
    have : UniversallyOpen p := inferInstance
    -- Bridge `eA'` to `((Over.map p).op ⋙ mkE ιA).RepresentableBy X'`.
    let eA'_comp : ((Over.map p).op ⋙ mkE ιA).RepresentableBy X' :=
      eA'.ofIso (NatIso.ofComponents (fun X => {
        hom := TypeCat.ofHom fun h => ⟨⟨by
          simpa only [Functor.op_obj, unop_op, Over.map_obj_hom, Category.assoc] using h.down.down⟩⟩
        inv := TypeCat.ofHom fun h => ⟨⟨by
          simpa only [Functor.op_obj, unop_op, Over.map_obj_hom, Category.assoc] using h.down.down⟩⟩
        hom_inv_id := by ext ⟨⟨_⟩⟩; rfl
        inv_hom_id := by ext ⟨⟨_⟩⟩; rfl }) (fun _ => by ext ⟨⟨_⟩⟩; rfl))
    -- Descend `eA'_comp.descentDatum` using TauCeti's quasi-finite saturation + gluing!
    let D := eA'_comp.descentDatum
    obtain ⟨X₀, fD, hfD⟩ :=
      D.exists_baseChange_hom_isIso_of_iSup_eq_top
        (fun U : X'.left.affineOpens => D.saturation D.isOpenMap_act U.val)
        (D.iSup_saturation_affineOpens_eq_top D.isOpenMap_act)
        (fun U => D.isStable_saturation D.isOpenMap_act U.val)
        (fun U => by
          obtain ⟨Y₀, _, gD, hgD⟩ := D.exists_isQuasiAffine_baseChange_hom_isIso_saturation U
          exact ⟨Y₀, gD, hgD⟩)
    let F_sh : Sheaf (Scheme.fppfTopology.over A) (Type u) :=
      ⟨mkE ιA, (CategoryTheory.isSheaf_iff_isSheaf_of_type _ _).2 (hmkE_fppf ιA)⟩
    exact ⟨X₀, ⟨eA'_comp.descend (p.isSheafFor_singleton_counit F_sh) fD⟩⟩
  choose Y_aff eY_aff using hRep_aff
  -- Glue over `𝒰 = S.affineCover` to represent `mkE (𝟙 S)` over `S`.
  have : IsZariskiLocalAtTarget (⊤ : MorphismProperty Scheme.{u}) :=
    ⟨fun _ _ _ => trivial, fun _ _ => trivial⟩
  obtain ⟨Z_S, _, ⟨eS⟩⟩ :=
    𝒰.exists_hom_mem_nonempty_representableBy (hmkE_zar (𝟙 S))
      (fun k => (Classical.choice (eY_aff k)).ofIso (NatIso.ofComponents (fun X => {
        hom := TypeCat.ofHom fun h => ⟨⟨by
          simpa only [Functor.op_obj, unop_op, Over.map_obj_hom, Category.comp_id] using h.down.down⟩⟩
        inv := TypeCat.ofHom fun h => ⟨⟨by
          simpa only [Functor.op_obj, unop_op, Over.map_obj_hom, Category.comp_id] using h.down.down⟩⟩
        hom_inv_id := by ext ⟨⟨_⟩⟩; rfl
        inv_hom_id := by ext ⟨⟨_⟩⟩; rfl }) (fun _ => by ext ⟨⟨_⟩⟩; rfl)))
      (⊤ : MorphismProperty Scheme.{u}) (fun _ => trivial)
  -- Convert `eS : (mkE (𝟙 S)).RepresentableBy Z_S` into `IsPullback` of `diag P` along `φ`.
  have hZ_eq : yoneda.map Z_S.hom ≫ α = yoneda.map Z_S.hom ≫ β := by
    have h := (eS.homEquiv (𝟙 Z_S)).down.down
    simpa only [Category.comp_id] using h
  refine ⟨Z_S.left, Z_S.hom, yoneda.map Z_S.hom ≫ α, ?_⟩
  have hw : (yoneda.map Z_S.hom ≫ α) ≫ diag P = yoneda.map Z_S.hom ≫ φ := by
    apply prod.hom_ext
    · simp [diag, α, Category.assoc]
    · simp [diag, β, Category.assoc, hZ_eq]
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk hw ?_ ?_ ?_ ?_)
  · intro c
    have hc1 := congrArg (· ≫ prod.fst) c.condition
    have hc2 := congrArg (· ≫ prod.snd) c.condition
    simp only [Category.assoc, diag, prod.lift_fst, prod.lift_snd, Category.comp_id] at hc1 hc2
    have hlift_b : ∀ (b : Scheme.{u}ᵒᵖ) (s : c.pt.obj b),
        yoneda.map ((c.snd.app b s : b.unop ⟶ S) ≫ 𝟙 S) ≫ α =
          yoneda.map ((c.snd.app b s : b.unop ⟶ S) ≫ 𝟙 S) ≫ β := fun b s => by
      rw [Category.comp_id]
      have h1 := congrArg (fun k : c.pt ⟶ P => k.app b s) (hc1.symm.trans hc2)
      apply yonedaEquiv.injective
      simpa [yonedaEquiv, α, β] using h1
    refine
      { app := fun b => TypeCat.ofHom fun s =>
          ((eS.homEquiv (X := Over.mk (c.snd.app b s))).symm ⟨⟨hlift_b b s⟩⟩).left
        naturality := fun {b b'} v => by
          ext s
          let u : b.unop ⟶ S := c.snd.app b s
          let u' : b'.unop ⟶ S := c.snd.app b' (c.pt.map v s)
          have hu' : u' = v.unop ≫ u :=
            ConcreteCategory.congr_hom (c.snd.naturality v) s
          let m1 : Over.mk u' ⟶ Z_S := (eS.homEquiv (X := Over.mk u')).symm ⟨⟨hlift_b b' (c.pt.map v s)⟩⟩
          let m0 : Over.mk u ⟶ Z_S := (eS.homEquiv (X := Over.mk u)).symm ⟨⟨hlift_b b s⟩⟩
          have hm2 : (v.unop ≫ m0.left) ≫ Z_S.hom = u' := by
            rw [Category.assoc, Over.w m0, hu']; rfl
          have heq : m1 = Over.homMk (v.unop ≫ m0.left) hm2 :=
            eS.homEquiv.injective (by
              rcases eS.homEquiv m1 with ⟨⟨_⟩⟩; rcases eS.homEquiv _ with ⟨⟨_⟩⟩; rfl)
          exact congrArg CommaMorphism.left heq }
  · intro c
    ext b s
    let u : b.unop ⟶ S := c.snd.app b s
    have hc1 := congrArg (· ≫ prod.fst) c.condition
    simp only [Category.assoc, diag, prod.lift_fst, Category.comp_id] at hc1
    have h1 := congrArg (fun k : c.pt ⟶ P => k.app b s) hc1
    change α.app b (((eS.homEquiv (X := Over.mk u)).symm _).left ≫ Z_S.hom) = c.fst.app b s
    rw [Over.w ((eS.homEquiv (X := Over.mk u)).symm _)]
    exact h1.symm
  · intro c
    ext b s
    let u : b.unop ⟶ S := c.snd.app b s
    change ((eS.homEquiv (X := Over.mk u)).symm _).left ≫ Z_S.hom = u
    exact Over.w ((eS.homEquiv (X := Over.mk u)).symm _)
  · intro c m hm₁ hm₂
    ext b s
    let u : b.unop ⟶ S := c.snd.app b s
    have hms : (m.app b s : b.unop ⟶ Z_S.left) ≫ Z_S.hom = u := by
      simpa using congrArg (fun k : c.pt ⟶ yoneda.obj S => k.app b s) hm₂
    let m1 : Over.mk u ⟶ Z_S := Over.homMk (m.app b s) hms
    refine congrArg CommaMorphism.left (eS.homEquiv.injective (a₁ := m1) ?_)
    rcases eS.homEquiv m1 with ⟨⟨_⟩⟩
    rcases eS.homEquiv _ with ⟨⟨_⟩⟩
    rfl

end HodgeAtoms.Stack
