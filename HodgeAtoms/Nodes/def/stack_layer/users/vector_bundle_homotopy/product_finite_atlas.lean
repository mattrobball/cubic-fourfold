module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_over
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_inertia_of_separated.etale_local_finite_presentation
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_inertia_of_separated.finite_scheme_of_separated_finite_presentation
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_inertia_of_separated.finite_scheme_of_etale_local_finite_scheme
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.two_fibre_product_atlas_comparison_smooth_surj
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks

/-!
# A finite atlas for a 2-fibre product of finite-type stacks
-/

@[expose] public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Over any scheme `B`, the 2-fibre product of two stacks of finite type over `B`
over a Deligne–Mumford stack separated over `B` admits a smooth atlas whose structure
map to `B` is quasi-compact and locally of finite type. -/
@[blueprint "def.stack_layer.users.vector_bundle_homotopy.product_finite_atlas"]
theorem twoFibreProduct_existsFiniteAtlas {B : Scheme.{u}} {X Y Y' : StackOver B}
    (f : StackOver.Hom X Y) (g : StackOver.Hom Y' Y)
    (hYdm : dmFiniteTypeProperStacks.IsDeligneMumfordStack Y.X)
    (hYsep : dmFiniteTypeProperStacks.IsSeparatedStack Y)
    (hXft : dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY'ft : dmFiniteTypeProperStacks.IsFiniteTypeStack Y') :
    ∃ A : SmoothAtlas (StackOver.twoFibreProduct f g).X.toSchPseudofunctor,
      QuasiCompact ((StackOver.twoFibreProduct f g).str
        ((A.map.app (.mk (op A.U))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩))) ∧
      LocallyOfFiniteType ((StackOver.twoFibreProduct f g).str
        ((A.map.app (.mk (op A.U))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩))) := by
  classical
  obtain ⟨_, A, hUqc, hUlft⟩ := hXft
  obtain ⟨_, A', hVqc, hVlft⟩ := hY'ft
  let mk : ∀ {F : SchemePresheaf.{u}} {d : Scheme.{u}ᵒᵖ}, F.obj d →
      (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F).obj ⟨d⟩ := fun x => (⟨⟨x⟩⟩ : ULift.{u + 1} (Discrete _))
  -- Helper: structure map of `c(w)` equals `w ≫ structure map of c(id_U)`.
  have h_str_map : ∀ {𝒳 : StackOver B} {U : Scheme.{u}}
      (c : StackInGroupoids.Hom (schemeStack U) 𝒳.X) {W : Scheme.{u}} (w : W ⟶ U),
      𝒳.str ((c.app (.mk (op W))).toFunctor.obj (mk (F := yoneda.obj U) w)) =
        w ≫ 𝒳.str ((c.app (.mk (op U))).toFunctor.obj (mk (F := yoneda.obj U) (𝟙 U))) := by
    intro 𝒳 U c W w
    have hpt : pt (yoneda.obj U) (T := W) (mk (F := yoneda.obj U) w) =
        pt (yoneda.obj U) (T := W)
          (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).map w.op.toLoc).toFunctor.obj
            (mk (F := yoneda.obj U) (𝟙 U))) :=
      (Category.comp_id w).symm.trans (pt_map (yoneda.obj U) w (mk (F := yoneda.obj U) (𝟙 U))).symm
    let h1 : mk (F := yoneda.obj U) w ⟶
        ((schemeStack U).toSchPseudofunctor.map w.op.toLoc).toFunctor.obj
          (mk (F := yoneda.obj U) (𝟙 U)) :=
      homOfEq (yoneda.obj U) (T := W) hpt
    let h2 : (c.app (.mk (op W))).toFunctor.obj (mk (F := yoneda.obj U) w) ⟶
        (𝒳.X.toSchPseudofunctor.map w.op.toLoc).toFunctor.obj
          ((c.app (.mk (op U))).toFunctor.obj (mk (F := yoneda.obj U) (𝟙 U))) :=
      (c.app (.mk (op W))).toFunctor.map h1 ≫
        (c.naturality w.op.toLoc).hom.toNatTrans.app (mk (F := yoneda.obj U) (𝟙 U))
    let h3 : (𝒳.toBase.app (.mk (op W))).toFunctor.obj
          ((c.app (.mk (op W))).toFunctor.obj (mk (F := yoneda.obj U) w)) ⟶
        ((schemeStack B).toSchPseudofunctor.map w.op.toLoc).toFunctor.obj
          ((𝒳.toBase.app (.mk (op U))).toFunctor.obj
            ((c.app (.mk (op U))).toFunctor.obj (mk (F := yoneda.obj U) (𝟙 U)))) :=
      (𝒳.toBase.app (.mk (op W))).toFunctor.map h2 ≫
        (𝒳.toBase.naturality w.op.toLoc).hom.toNatTrans.app
          ((c.app (.mk (op U))).toFunctor.obj (mk (F := yoneda.obj U) (𝟙 U)))
    exact (hom_eq (yoneda.obj B) h3).trans (pt_map (yoneda.obj B) w _)
  -- Step 1: Form P = A.U ×_B A'.U; its map to B is quasi-compact and locally of finite type.
  let uB : A.U ⟶ B := X.atlasStr A
  let vB : A'.U ⟶ B := Y'.atlasStr A'
  have : QuasiCompact uB := hUqc
  have : LocallyOfFiniteType uB := hUlft
  have : QuasiCompact vB := hVqc
  have : LocallyOfFiniteType vB := hVlft
  let P : Scheme.{u} := pullback uB vB
  let p₁ : P ⟶ A.U := pullback.fst uB vB
  let p₂ : P ⟶ A'.U := pullback.snd uB vB
  have hPqc : QuasiCompact (p₁ ≫ uB) := inferInstance
  have hPlft : LocallyOfFiniteType (p₁ ≫ uB) := inferInstance
  -- Pull back the atlas compositions to P.
  let af : StackInGroupoids.Hom (schemeStack A.U) Y.X :=
    Pseudofunctor.StrongTrans.vcomp A.map f.left
  let bg : StackInGroupoids.Hom (schemeStack A'.U) Y.X :=
    Pseudofunctor.StrongTrans.vcomp A'.map g.left
  let aP : StackInGroupoids.Hom (schemeStack P) Y.X :=
    Pseudofunctor.StrongTrans.vcomp
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map p₁)) af
  let bP : StackInGroupoids.Hom (schemeStack P) Y.X :=
    Pseudofunctor.StrongTrans.vcomp
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map p₂)) bg
  have hStrEq :
      Y.str ((aP.app (.mk (op P))).toFunctor.obj (mk (F := yoneda.obj P) (𝟙 P))) =
      Y.str ((bP.app (.mk (op P))).toFunctor.obj (mk (F := yoneda.obj P) (𝟙 P))) := by
    have ha : Y.str ((aP.app (.mk (op P))).toFunctor.obj (mk (F := yoneda.obj P) (𝟙 P))) =
        p₁ ≫ uB := by
      change Y.str ((f.left.app (.mk (op P))).toFunctor.obj
        ((A.map.app (.mk (op P))).toFunctor.obj (mk (F := yoneda.obj A.U) (𝟙 P ≫ p₁)))) = p₁ ≫ uB
      rw [Category.id_comp, f.str_app]
      exact h_str_map A.map p₁
    have hb : Y.str ((bP.app (.mk (op P))).toFunctor.obj (mk (F := yoneda.obj P) (𝟙 P))) =
        p₂ ≫ vB := by
      change Y.str ((g.left.app (.mk (op P))).toFunctor.obj
        ((A'.map.app (.mk (op P))).toFunctor.obj (mk (F := yoneda.obj A'.U) (𝟙 P ≫ p₂)))) = p₂ ≫ vB
      rw [Category.id_comp, g.str_app]
      exact h_str_map A'.map p₂
    rw [ha, hb]
    exact pullback.condition
  -- Step 2: Represent R_Y.isomSpace by a scheme Z finite over P.
  obtain ⟨R_Y, -⟩ := (hYdm.isAlgebraicStack.diagonal P aP).2.2 P bP
  have hFinScheme : ∃ (Z : Scheme.{u}) (q : Z ⟶ P) (iso : yoneda.obj Z ≅ R_Y.isomSpace),
      IsFinite q ∧ iso.hom ≫ R_Y.isomToBase = yoneda.map q := by
    have hProp : IsProperHom R_Y.isomToBase := hYsep.2 P aP bP hStrEq R_Y
    have hUnram : ∃ π : EtalePresentation R_Y.isomSpace,
        FormallyUnramified (yoneda.preimage (π.a ≫ R_Y.isomToBase)) ∧
          LocallyOfFiniteType (yoneda.preimage (π.a ≫ R_Y.isomToBase)) :=
      (dm_etale_atlas_criterion Y.X hYdm.isAlgebraicStack).mpr hYdm P aP bP R_Y
    have hAlgSpace : IsAlgebraicSpace R_Y.isomSpace := by
      refine ⟨?_, ?_, ?_⟩
      · let F_sh : Sheaf Scheme.fppfTopology (Type u) := ⟨R_Y.space, R_Y.isAlgebraicSpace.isSheaf⟩
        let P_sh : Sheaf Scheme.fppfTopology (Type u) :=
          ⟨yoneda.obj P, (IsAlgebraicSpace.yoneda_obj P).isSheaf⟩
        let D : WalkingParallelPair ⥤ Sheaf Scheme.fppfTopology (Type u) :=
          parallelPair (⟨R_Y.toSource⟩ : F_sh ⟶ P_sh) (⟨R_Y.toBase⟩ : F_sh ⟶ P_sh)
        let eD : parallelPair R_Y.toSource R_Y.toBase ≅
            D ⋙ sheafToPresheaf Scheme.fppfTopology (Type u) :=
          parallelPairIsoMk (Iso.refl _) (Iso.refl _) (by simp [D]) (by simp [D])
        exact Sheaf.isSheaf_of_isLimit D
          ((Cone.postcompose eD.hom).obj (limit.cone (parallelPair R_Y.toSource R_Y.toBase)))
          ((IsLimit.postcomposeHomEquiv eD _).symm (limit.isLimit _))
      · rw [representableDiagonal_iff]
        intro U g
        let m : R_Y.isomSpace ⟶ R_Y.space := equalizer.ι R_Y.toSource R_Y.toBase
        have hm_mono : Mono m := inferInstanceAs (Mono (equalizer.ι R_Y.toSource R_Y.toBase))
        have hm_rep : yoneda.relativelyRepresentable (g ≫ m) :=
          R_Y.isAlgebraicSpace.representableDiagonal.relativelyRepresentable (g ≫ m)
        intro W h
        obtain ⟨Q, snd, fst, hpb⟩ := hm_rep (h ≫ m)
        have hfac : fst ≫ g = yoneda.map snd ≫ h :=
          (cancel_mono m).1 (by rw [Category.assoc, Category.assoc]; exact hpb.w)
        refine ⟨Q, snd, fst, IsPullback.of_isLimit
          (PullbackCone.isLimitAux' (PullbackCone.mk fst (yoneda.map snd) hfac) fun s => ?_)⟩
        have hms : s.fst ≫ g ≫ m = s.snd ≫ h ≫ m := by
          rw [← Category.assoc, s.condition, Category.assoc]
        refine ⟨hpb.lift s.fst s.snd hms, hpb.lift_fst _ _ _, hpb.lift_snd _ _ _, fun hl₁ hl₂ => ?_⟩
        exact hpb.hom_ext (hl₁.trans (hpb.lift_fst _ _ _).symm) (hl₂.trans (hpb.lift_snd _ _ _).symm)
      · obtain ⟨π, _, _⟩ := hUnram
        exact ⟨π.U, π.a, π.isEtaleAtlas⟩
    have hLocFinPres := FiniteInertiaOfSeparated.etale_local_finite_presentation
      hAlgSpace R_Y.isomToBase hProp hUnram
    have hLocFinScheme : ∀ x : P, ∃ (V : Scheme.{u}) (v : V ⟶ P),
        IsAffine V ∧ Etale v ∧ x ∈ Set.range v ∧
          ∃ (Z : Scheme.{u}) (q : Z ⟶ V)
            (iso : yoneda.obj Z ≅ pullback R_Y.isomToBase (yoneda.map v)),
            IsFinite q ∧ iso.hom ≫ pullback.snd R_Y.isomToBase (yoneda.map v) = yoneda.map q := by
      intro x
      obtain ⟨V, v, hV, hv, hx, hFinV⟩ := hLocFinPres x
      have hAlgV : IsAlgebraicSpace (pullback R_Y.isomToBase (yoneda.map v)) :=
        isAlgebraicSpace_pullback R_Y.isomToBase (yoneda.map v) hAlgSpace
          (IsAlgebraicSpace.yoneda_obj V) (IsAlgebraicSpace.yoneda_obj P)
      have hSepV : IsSeparatedHom (pullback.snd R_Y.isomToBase (yoneda.map v)) := by
        let q := R_Y.isomToBase
        let s := yoneda.map v
        let p := pullback.snd q s
        let mapPP : pullback p p ⟶ pullback q q :=
          pullback.lift (pullback.fst p p ≫ pullback.fst q s)
            (pullback.snd p p ≫ pullback.fst q s) (by
              rw [Category.assoc, pullback.condition, Category.assoc, pullback.condition,
                ← Category.assoc, pullback.condition, Category.assoc])
        have hcomm_pb : pullback.fst q s ≫ pullback.diagonal q = pullback.diagonal p ≫ mapPP := by
          apply pullback.hom_ext <;> simp [mapPP, Category.assoc]
        have hpb : IsPullback (pullback.fst q s) (pullback.diagonal p) (pullback.diagonal q) mapPP := by
          refine IsPullback.of_isLimit
            (PullbackCone.isLimitAux' (PullbackCone.mk (pullback.fst q s) (pullback.diagonal p) hcomm_pb)
              fun c => ?_)
          have hc₁ : c.snd ≫ pullback.fst p p ≫ pullback.fst q s = c.fst := by
            have := congrArg (· ≫ pullback.fst q q) c.condition.symm
            simpa [mapPP, Category.assoc] using this
          have hc₂ : c.snd ≫ pullback.snd p p ≫ pullback.fst q s = c.fst := by
            have := congrArg (· ≫ pullback.snd q q) c.condition.symm
            simpa [mapPP, Category.assoc] using this
          refine ⟨c.snd ≫ pullback.fst p p, hc₁, ?_, ?_⟩
          · dsimp only [PullbackCone.mk_snd]
            apply pullback.hom_ext
            · simp [Category.assoc]
            · simp only [Category.assoc, pullback.diagonal_snd, Category.comp_id]
              apply pullback.hom_ext
              · simpa only [Category.assoc] using hc₁.trans hc₂.symm
              · simpa only [Category.assoc] using
                  congrArg (c.snd ≫ ·) (pullback.condition (f := p) (g := p))
          · intro l _ hl₂
            dsimp only [PullbackCone.mk_snd] at hl₂
            have := congrArg (· ≫ pullback.fst p p) hl₂
            simpa [Category.assoc] using this
        have hq_sep : MorphismProperty.presheaf @IsClosedImmersion.{u} (pullback.diagonal q) := hProp.1
        refine ⟨MorphismProperty.IsStableUnderBaseChange.of_isPullback hpb hq_sep.rep, ?_⟩
        intro W P' g fst' snd' hpb'
        exact hq_sep.property (g ≫ mapPP) (fst' ≫ pullback.fst q s) snd' (hpb'.paste_horiz hpb)
      obtain ⟨Z, q, iso, hq, hcomm⟩ :=
        FiniteInertiaOfSeparated.finite_scheme_of_separated_finite_presentation
          hAlgV (pullback.snd R_Y.isomToBase (yoneda.map v)) hSepV hFinV
      exact ⟨V, v, hV, hv, hx, Z, q, iso, hq, hcomm⟩
    exact FiniteInertiaOfSeparated.finite_scheme_of_etale_local_finite_scheme
      hAlgSpace R_Y.isomToBase hLocFinScheme
  obtain ⟨Z, q, iso, hqFin, hqComm⟩ := hFinScheme
  -- Step 3: Build a SpaceRep for `af` and `bg` with representing space `yoneda.obj Z`.
  let eqι : R_Y.isomSpace ⟶ R_Y.space := equalizer.ι R_Y.toSource R_Y.toBase
  let mZ : yoneda.obj Z ⟶ R_Y.space := iso.hom ≫ eqι
  have hmZ_mono : Mono mZ := by
    have : Mono eqι := inferInstanceAs (Mono (equalizer.ι R_Y.toSource R_Y.toBase))
    exact mono_comp iso.hom eqι
  have hmZ_base : mZ ≫ R_Y.toBase = yoneda.map q := by
    change (iso.hom ≫ eqι) ≫ R_Y.toBase = yoneda.map q
    rw [Category.assoc]
    exact hqComm
  have hmZ_src : mZ ≫ R_Y.toSource = yoneda.map q := by
    change (iso.hom ≫ eqι) ≫ R_Y.toSource = yoneda.map q
    rw [Category.assoc]
    have hcond : eqι ≫ R_Y.toSource = eqι ≫ R_Y.toBase :=
      equalizer.condition R_Y.toSource R_Y.toBase
    rw [hcond]
    exact hqComm
  let mp₁Trans : (schemeStack P).toSchPseudofunctor ⟶ (schemeStack A.U).toSchPseudofunctor :=
    HodgeAtoms.Stack.ofPresheafHom (yoneda.map p₁)
  let mp₂Trans : (schemeStack P).toSchPseudofunctor ⟶ (schemeStack A'.U).toSchPseudofunctor :=
    HodgeAtoms.Stack.ofPresheafHom (yoneda.map p₂)
  let mZTrans : (schemeStack Z).toSchPseudofunctor ⟶ CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R_Y.space :=
    HodgeAtoms.Stack.ofPresheafHom mZ
  have hThinDisc : ∀ {F : SchemePresheaf.{u}} (b : Scheme.{u}ᵒᵖ)
      (x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F).obj ⟨b⟩) (k l : x ⟶ y), k = l := by
    intro F b x y k l
    let x' : ULift.{u + 1} (Discrete (F.obj b)) := x
    let y' : ULift.{u + 1} (Discrete (F.obj b)) := y
    exact Subsingleton.elim (α := x'.down ⟶ y'.down) k l
  have hThinCP : ∀ (b : Scheme.{u}ᵒᵖ)
      (x y : CategoricalPullback (af.app ⟨b⟩).toFunctor (bg.app ⟨b⟩).toFunctor)
      (k l : x ⟶ y), k = l := by
    intro b x y k l
    ext
    · exact hThinDisc b _ _ _ _
    · exact hThinDisc b _ _ _ _
  let F_proj (b : Scheme.{u}ᵒᵖ) :
      CategoricalPullback (aP.app ⟨b⟩).toFunctor (bP.app ⟨b⟩).toFunctor ⥤
        CategoricalPullback (af.app ⟨b⟩).toFunctor (bg.app ⟨b⟩).toFunctor :=
    { obj := fun c =>
        { fst := (mp₁Trans.app ⟨b⟩).toFunctor.obj c.fst
          snd := (mp₂Trans.app ⟨b⟩).toFunctor.obj c.snd
          iso := c.iso }
      map := fun k =>
        { fst := (mp₁Trans.app ⟨b⟩).toFunctor.map k.fst
          snd := (mp₂Trans.app ⟨b⟩).toFunctor.map k.snd
          w := k.w }
      map_id := fun _ => hThinCP b _ _ _ _
      map_comp := fun _ _ => hThinCP b _ _ _ _ }
  let equivZ (b : Scheme.{u}ᵒᵖ) :
      (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj Z)).obj ⟨b⟩ ⥤
        CategoricalPullback (af.app ⟨b⟩).toFunctor (bg.app ⟨b⟩).toFunctor :=
    (mZTrans.app ⟨b⟩).toFunctor ⋙ R_Y.equiv b ⋙ F_proj b
  have hEquivZ : ∀ b : Scheme.{u}ᵒᵖ, (equivZ b).IsEquivalence := by
    intro b
    have : (equivZ b).Faithful :=
      ⟨fun {_ _ _ _} _ => hThinDisc b _ _ _ _⟩
    have : (equivZ b).Full := by
      refine ⟨fun {x y} k => ?_⟩
      let z₁ : b.unop ⟶ Z := pt (yoneda.obj Z) x
      let z₂ : b.unop ⟶ Z := pt (yoneda.obj Z) y
      let r₁ : R_Y.space.obj b := mZ.app b z₁
      let r₂ : R_Y.space.obj b := mZ.app b z₂
      have hx_eq : (mZTrans.app ⟨b⟩).toFunctor.obj x = mk (F := R_Y.space) r₁ := rfl
      have hy_eq : (mZTrans.app ⟨b⟩).toFunctor.obj y = mk (F := R_Y.space) r₂ := rfl
      let c₁ := (R_Y.equiv b).obj ((mZTrans.app ⟨b⟩).toFunctor.obj x)
      let c₂ := (R_Y.equiv b).obj ((mZTrans.app ⟨b⟩).toFunctor.obj y)
      have hc₁_fst : pt (yoneda.obj P) c₁.fst = z₁ ≫ q := by
        change R_Y.toSource.app b (mZ.app b z₁) = z₁ ≫ q
        have h := congrArg (fun η : yoneda.obj Z ⟶ yoneda.obj P => η.app b z₁) hmZ_src
        exact h
      have hc₁_snd : pt (yoneda.obj P) c₁.snd = z₁ ≫ q := by
        change R_Y.toBase.app b (mZ.app b z₁) = z₁ ≫ q
        have h := congrArg (fun η : yoneda.obj Z ⟶ yoneda.obj P => η.app b z₁) hmZ_base
        exact h
      have hc₂_fst : pt (yoneda.obj P) c₂.fst = z₂ ≫ q := by
        change R_Y.toSource.app b (mZ.app b z₂) = z₂ ≫ q
        have h := congrArg (fun η : yoneda.obj Z ⟶ yoneda.obj P => η.app b z₂) hmZ_src
        exact h
      have hc₂_snd : pt (yoneda.obj P) c₂.snd = z₂ ≫ q := by
        change R_Y.toBase.app b (mZ.app b z₂) = z₂ ≫ q
        have h := congrArg (fun η : yoneda.obj Z ⟶ yoneda.obj P => η.app b z₂) hmZ_base
        exact h
      have hp1_eq : (z₁ ≫ q) ≫ p₁ = (z₂ ≫ q) ≫ p₁ := by
        have hk := hom_eq (yoneda.obj A.U) k.fst
        change pt (yoneda.obj P) c₁.fst ≫ p₁ = pt (yoneda.obj P) c₂.fst ≫ p₁ at hk
        rwa [hc₁_fst, hc₂_fst] at hk
      have hp2_eq : (z₁ ≫ q) ≫ p₂ = (z₂ ≫ q) ≫ p₂ := by
        have hk := hom_eq (yoneda.obj A'.U) k.snd
        change pt (yoneda.obj P) c₁.snd ≫ p₂ = pt (yoneda.obj P) c₂.snd ≫ p₂ at hk
        rwa [hc₁_snd, hc₂_snd] at hk
      have hzq : z₁ ≫ q = z₂ ≫ q := pullback.hom_ext hp1_eq hp2_eq
      let k₁ : c₁.fst ⟶ c₂.fst := homOfEq (yoneda.obj P) (by rw [hc₁_fst, hc₂_fst, hzq])
      let k₂ : c₁.snd ⟶ c₂.snd := homOfEq (yoneda.obj P) (by rw [hc₁_snd, hc₂_snd, hzq])
      have hk₁ : (mp₁Trans.app ⟨b⟩).toFunctor.map k₁ = k.fst := hThinDisc b _ _ _ _
      have hk₂ : (mp₂Trans.app ⟨b⟩).toFunctor.map k₂ = k.snd := hThinDisc b _ _ _ _
      let k_Y : c₁ ⟶ c₂ :=
        { fst := k₁
          snd := k₂
          w := by
            change (af.app ⟨b⟩).toFunctor.map ((mp₁Trans.app ⟨b⟩).toFunctor.map k₁) ≫ c₂.iso.hom =
              c₁.iso.hom ≫ (bg.app ⟨b⟩).toFunctor.map ((mp₂Trans.app ⟨b⟩).toFunctor.map k₂)
            rw [hk₁, hk₂]
            exact k.w }
      have : (R_Y.equiv b).IsEquivalence := R_Y.isEquivalence b
      let hr : (mZTrans.app ⟨b⟩).toFunctor.obj x ⟶ (mZTrans.app ⟨b⟩).toFunctor.obj y :=
        (R_Y.equiv b).preimage k_Y
      have hr_eq : r₁ = r₂ := hom_eq R_Y.space hr
      have hz_eq : z₁ = z₂ := by
        apply Functor.map_injective yoneda
        apply (cancel_mono mZ).1
        apply yonedaEquiv.injective
        simpa [yonedaEquiv_comp, yonedaEquiv, r₁, r₂] using hr_eq
      exact ⟨homOfEq (yoneda.obj Z) hz_eq, hThinCP b _ _ _ _⟩
    have : (equivZ b).EssSurj := by
      refine ⟨fun c => ?_⟩
      let w₁ : b.unop ⟶ A.U := pt (yoneda.obj A.U) c.fst
      let w₂ : b.unop ⟶ A'.U := pt (yoneda.obj A'.U) c.snd
      have hwb : w₁ ≫ uB = w₂ ≫ vB := by
        have hYeq : Y.str ((af.app ⟨b⟩).toFunctor.obj c.fst) =
            Y.str ((bg.app ⟨b⟩).toFunctor.obj c.snd) :=
          hom_eq (yoneda.obj B) ((Y.toBase.app ⟨b⟩).toFunctor.map c.iso.hom)
        have h1 : Y.str ((af.app ⟨b⟩).toFunctor.obj c.fst) = w₁ ≫ uB := by
          change Y.str ((f.left.app ⟨b⟩).toFunctor.obj
            ((A.map.app ⟨b⟩).toFunctor.obj (mk (F := yoneda.obj A.U) w₁))) = w₁ ≫ uB
          rw [f.str_app]
          exact h_str_map A.map w₁
        have h2 : Y.str ((bg.app ⟨b⟩).toFunctor.obj c.snd) = w₂ ≫ vB := by
          change Y.str ((g.left.app ⟨b⟩).toFunctor.obj
            ((A'.map.app ⟨b⟩).toFunctor.obj (mk (F := yoneda.obj A'.U) w₂))) = w₂ ≫ vB
          rw [g.str_app]
          exact h_str_map A'.map w₂
        rw [← h1, ← h2]
        exact hYeq
      let w : b.unop ⟶ P := pullback.lift w₁ w₂ hwb
      have hw₁ : w ≫ p₁ = w₁ := pullback.lift_fst _ _ _
      have hw₂ : w ≫ p₂ = w₂ := pullback.lift_snd _ _ _
      let e₁_disc : (mp₁Trans.app ⟨b⟩).toFunctor.obj (mk (F := yoneda.obj P) w) ≅ c.fst :=
        { hom := homOfEq (yoneda.obj A.U) hw₁
          inv := homOfEq (yoneda.obj A.U) hw₁.symm
          hom_inv_id := hThinDisc b _ _ _ _
          inv_hom_id := hThinDisc b _ _ _ _ }
      let e₂_disc : (mp₂Trans.app ⟨b⟩).toFunctor.obj (mk (F := yoneda.obj P) w) ≅ c.snd :=
        { hom := homOfEq (yoneda.obj A'.U) hw₂
          inv := homOfEq (yoneda.obj A'.U) hw₂.symm
          hom_inv_id := hThinDisc b _ _ _ _
          inv_hom_id := hThinDisc b _ _ _ _ }
      let c_Y : CategoricalPullback (aP.app ⟨b⟩).toFunctor (bP.app ⟨b⟩).toFunctor :=
        { fst := mk (F := yoneda.obj P) w
          snd := mk (F := yoneda.obj P) w
          iso := (af.app ⟨b⟩).toFunctor.mapIso e₁_disc ≪≫ c.iso ≪≫
            ((bg.app ⟨b⟩).toFunctor.mapIso e₂_disc).symm }
      have : (R_Y.equiv b).IsEquivalence := R_Y.isEquivalence b
      let x_Y := (R_Y.equiv b).objPreimage c_Y
      let e_Y : (R_Y.equiv b).obj x_Y ≅ c_Y := (R_Y.equiv b).objObjPreimageIso c_Y
      let r : R_Y.space.obj b := pt R_Y.space x_Y
      have hr_src : R_Y.toSource.app b r = w := by
        exact hom_eq (yoneda.obj P) e_Y.hom.fst
      have hr_base : R_Y.toBase.app b r = w := by
        exact hom_eq (yoneda.obj P) e_Y.hom.snd
      let r_hom : yoneda.obj b.unop ⟶ R_Y.space := yonedaEquiv.symm r
      have hr_eq : r_hom ≫ R_Y.toSource = r_hom ≫ R_Y.toBase := by
        ext c' h'
        change R_Y.toSource.app c' (R_Y.space.map h'.op r) =
          R_Y.toBase.app c' (R_Y.space.map h'.op r)
        have h1 : R_Y.toSource.app c' (R_Y.space.map h'.op r) =
            (yoneda.obj P).map h'.op (R_Y.toSource.app b r) :=
          NatTrans.naturality_apply R_Y.toSource h'.op r
        have h2 : R_Y.toBase.app c' (R_Y.space.map h'.op r) =
            (yoneda.obj P).map h'.op (R_Y.toBase.app b r) :=
          NatTrans.naturality_apply R_Y.toBase h'.op r
        rw [h1, h2, hr_src, hr_base]
      let eqLift : yoneda.obj b.unop ⟶ R_Y.isomSpace := equalizer.lift r_hom hr_eq
      let z_hom : yoneda.obj b.unop ⟶ yoneda.obj Z := eqLift ≫ iso.inv
      let z : b.unop ⟶ Z := yoneda.preimage z_hom
      have hmz : mZ.app b z = r := by
        have hcomp : yoneda.map z ≫ mZ = r_hom := by
          change yoneda.map (yoneda.preimage z_hom) ≫ iso.hom ≫ eqι = r_hom
          rw [yoneda.map_preimage]
          change (eqLift ≫ iso.inv) ≫ iso.hom ≫ eqι = r_hom
          rw [Category.assoc, Iso.inv_hom_id_assoc]
          exact equalizer.lift_ι r_hom hr_eq
        have h := congrArg yonedaEquiv hcomp
        simpa [r_hom, yonedaEquiv_comp, yonedaEquiv] using h
      let e_x : (mZTrans.app ⟨b⟩).toFunctor.obj (mk (F := yoneda.obj Z) z) ≅ x_Y :=
        { hom := homOfEq R_Y.space hmz
          inv := homOfEq R_Y.space hmz.symm
          hom_inv_id := hThinDisc b _ _ _ _
          inv_hom_id := hThinDisc b _ _ _ _ }
      let e_proj : (F_proj b).obj c_Y ≅ c :=
        CategoricalPullback.mkIso e₁_disc e₂_disc (by
          change (af.app ⟨b⟩).toFunctor.map e₁_disc.hom ≫ c.iso.hom =
            ((af.app ⟨b⟩).toFunctor.map e₁_disc.hom ≫ c.iso.hom ≫
              (bg.app ⟨b⟩).toFunctor.map e₂_disc.inv) ≫ (bg.app ⟨b⟩).toFunctor.map e₂_disc.hom
          rw [Category.assoc, Category.assoc, ← CategoryTheory.Functor.map_comp, e₂_disc.inv_hom_id,
            CategoryTheory.Functor.map_id, Category.comp_id])
      exact ⟨mk (F := yoneda.obj Z) z, ⟨(F_proj b).mapIso ((R_Y.equiv b).mapIso e_x ≪≫ e_Y) ≪≫ e_proj⟩⟩
    exact { }
  let R_Z : SpaceRep af bg :=
    { space := yoneda.obj Z
      isAlgebraicSpace := IsAlgebraicSpace.yoneda_obj Z
      equiv := equivZ
      isEquivalence := hEquivZ
      naturality := fun {b b'} u => by
        -- Combine naturality of `mZTrans`, `R_Y.naturality u`, and `F_proj` compatibility.
        have hProjNat : TauCeti.Stack.twoFiberProduct.map.{u + 1, u} aP bP u ⋙ F_proj b' ≅
            F_proj b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} af bg u := by
          refine NatIso.ofComponents (fun c => ?_) (fun _ => hThinCP b' _ _ _ _)
          let eqFst : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} aP bP u ⋙ F_proj b').obj c).fst ≅
              ((F_proj b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} af bg u).obj c).fst :=
            { hom := homOfEq (yoneda.obj A.U) (by
                change (u.unop ≫ pt (yoneda.obj P) c.fst) ≫ p₁ =
                  u.unop ≫ (pt (yoneda.obj P) c.fst ≫ p₁)
                exact Category.assoc _ _ _)
              inv := homOfEq (yoneda.obj A.U) (by
                change u.unop ≫ (pt (yoneda.obj P) c.fst ≫ p₁) =
                  (u.unop ≫ pt (yoneda.obj P) c.fst) ≫ p₁
                exact (Category.assoc _ _ _).symm)
              hom_inv_id := hThinDisc b' _ _ _ _
              inv_hom_id := hThinDisc b' _ _ _ _ }
          let eqSnd : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} aP bP u ⋙ F_proj b').obj c).snd ≅
              ((F_proj b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} af bg u).obj c).snd :=
            { hom := homOfEq (yoneda.obj A'.U) (by
                change (u.unop ≫ pt (yoneda.obj P) c.snd) ≫ p₂ =
                  u.unop ≫ (pt (yoneda.obj P) c.snd ≫ p₂)
                exact Category.assoc _ _ _)
              inv := homOfEq (yoneda.obj A'.U) (by
                change u.unop ≫ (pt (yoneda.obj P) c.snd ≫ p₂) =
                  (u.unop ≫ pt (yoneda.obj P) c.snd) ≫ p₂
                exact (Category.assoc _ _ _).symm)
              hom_inv_id := hThinDisc b' _ _ _ _
              inv_hom_id := hThinDisc b' _ _ _ _ }
          refine CategoricalPullback.mkIso eqFst eqSnd ?_
          have hL : ((F_proj b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} af bg u).obj c).iso.hom =
              (af.naturality u.toLoc).hom.toNatTrans.app ((mp₁Trans.app ⟨b⟩).toFunctor.obj c.fst) ≫
                (Y.X.toSchPseudofunctor.map u.toLoc).toFunctor.map c.iso.hom ≫
                  (bg.naturality u.toLoc).inv.toNatTrans.app ((mp₂Trans.app ⟨b⟩).toFunctor.obj c.snd) :=
            twoFibreProduct_map_obj_iso_hom.{u, u + 1} af bg u ((F_proj b).obj c)
          have hR : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} aP bP u ⋙ F_proj b').obj c).iso.hom =
              (aP.naturality u.toLoc).hom.toNatTrans.app c.fst ≫
                (Y.X.toSchPseudofunctor.map u.toLoc).toFunctor.map c.iso.hom ≫
                  (bP.naturality u.toLoc).inv.toNatTrans.app c.snd :=
            twoFibreProduct_map_obj_iso_hom.{u, u + 1} aP bP u c
          have haP_nat : (aP.naturality u.toLoc).hom.toNatTrans.app c.fst =
              (af.app ⟨b'⟩).toFunctor.map eqFst.hom ≫
                (af.naturality u.toLoc).hom.toNatTrans.app ((mp₁Trans.app ⟨b⟩).toFunctor.obj c.fst) := by
            have hcp := Pseudofunctor.StrongTrans.comp_naturality_hom_app mp₁Trans af u.toLoc c.fst
            have hthin : (mp₁Trans.naturality u.toLoc).hom.toNatTrans.app c.fst = eqFst.hom :=
              hThinDisc b' _ _ _ _
            rw [← hthin]
            exact hcp
          have hbP_nat : (bP.naturality u.toLoc).inv.toNatTrans.app c.snd ≫
              (bg.app ⟨b'⟩).toFunctor.map eqSnd.hom =
                (bg.naturality u.toLoc).inv.toNatTrans.app ((mp₂Trans.app ⟨b⟩).toFunctor.obj c.snd) := by
            have hcp := Pseudofunctor.StrongTrans.comp_naturality_hom_app mp₂Trans bg u.toLoc c.snd
            have hthin : (mp₂Trans.naturality u.toLoc).hom.toNatTrans.app c.snd = eqSnd.hom :=
              hThinDisc b' _ _ _ _
            have hb_hom : (bP.naturality u.toLoc).hom.toNatTrans.app c.snd =
                (bg.app ⟨b'⟩).toFunctor.map eqSnd.hom ≫
                  (bg.naturality u.toLoc).hom.toNatTrans.app ((mp₂Trans.app ⟨b⟩).toFunctor.obj c.snd) := by
              rw [← hthin]
              exact hcp
            let g1 := (bP.naturality u.toLoc).inv.toNatTrans.app c.snd
            let g2 := (bg.app ⟨b'⟩).toFunctor.map eqSnd.hom
            let g3 := (bg.naturality u.toLoc).hom.toNatTrans.app
              ((mp₂Trans.app ⟨b⟩).toFunctor.obj c.snd)
            have h_inv_hom : g1 ≫ (bP.naturality u.toLoc).hom.toNatTrans.app c.snd = 𝟙 _ :=
              (Cat.Hom.toNatIso (bP.naturality u.toLoc)).inv_hom_id_app c.snd
            have h_g_inv_hom :
                (bg.naturality u.toLoc).inv.toNatTrans.app
                  ((mp₂Trans.app ⟨b⟩).toFunctor.obj c.snd) ≫ g3 = 𝟙 _ :=
              (Cat.Hom.toNatIso (bg.naturality u.toLoc)).inv_hom_id_app _
            have : Mono g3 :=
              inferInstanceAs (Mono ((Cat.Hom.toNatIso (bg.naturality u.toLoc)).hom.app _))
            apply (cancel_mono g3).1
            exact (Category.assoc g1 g2 g3).trans
              ((congrArg (g1 ≫ ·) hb_hom.symm).trans (h_inv_hom.trans h_g_inv_hom.symm))
          let f0 := (af.app ⟨b'⟩).toFunctor.map eqFst.hom
          let f1 := (af.naturality u.toLoc).hom.toNatTrans.app
            ((mp₁Trans.app ⟨b⟩).toFunctor.obj c.fst)
          let fM : (Y.X.toSchPseudofunctor.map u.toLoc).toFunctor.obj
              ((af.app ⟨b⟩).toFunctor.obj ((mp₁Trans.app ⟨b⟩).toFunctor.obj c.fst)) ⟶
            (Y.X.toSchPseudofunctor.map u.toLoc).toFunctor.obj
              ((bg.app ⟨b⟩).toFunctor.obj ((mp₂Trans.app ⟨b⟩).toFunctor.obj c.snd)) :=
            (Y.X.toSchPseudofunctor.map u.toLoc).toFunctor.map c.iso.hom
          let f2 := (bg.naturality u.toLoc).inv.toNatTrans.app
            ((mp₂Trans.app ⟨b⟩).toFunctor.obj c.snd)
          let f2' := (bP.naturality u.toLoc).inv.toNatTrans.app c.snd
          let f3 := (bg.app ⟨b'⟩).toFunctor.map eqSnd.hom
          have hStep1 : f0 ≫ ((F_proj b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} af bg u).obj c).iso.hom =
              (aP.naturality u.toLoc).hom.toNatTrans.app c.fst ≫ (fM ≫ f2) :=
            (congrArg (f0 ≫ ·) hL).trans
              ((Category.assoc f0 f1 (fM ≫ f2)).symm.trans
                (congrArg (· ≫ (fM ≫ f2)) haP_nat.symm))
          have hStep2 : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} aP bP u ⋙ F_proj b').obj c).iso.hom ≫ f3 =
              (aP.naturality u.toLoc).hom.toNatTrans.app c.fst ≫ (fM ≫ f2) :=
            (congrArg (· ≫ f3) hR).trans
              ((Category.assoc ((aP.naturality u.toLoc).hom.toNatTrans.app c.fst)
                  (fM ≫ f2') f3).trans
                ((congrArg (((aP.naturality u.toLoc).hom.toNatTrans.app c.fst) ≫ ·)
                    (Category.assoc fM f2' f3)).trans
                  (congrArg (fun t => (aP.naturality u.toLoc).hom.toNatTrans.app c.fst ≫ (fM ≫ t))
                    hbP_nat)))
          exact hStep1.trans hStep2.symm
        have hMZNat : ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj Z)).map u.toLoc).toFunctor ⋙
              (mZTrans.app ⟨b'⟩).toFunctor ≅
            (mZTrans.app ⟨b⟩).toFunctor ⋙ ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R_Y.space).map u.toLoc).toFunctor :=
          Cat.Hom.toNatIso (mZTrans.naturality u.toLoc)
        exact (Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight hMZNat _ ≪≫
          Functor.associator _ _ _ ≪≫
          Functor.isoWhiskerLeft _ ((Functor.associator _ _ _).symm ≪≫
            Functor.isoWhiskerRight (R_Y.naturality u) _ ≪≫
            Functor.associator _ _ _ ≪≫
            Functor.isoWhiskerLeft _ hProjNat ≪≫
            (Functor.associator _ _ _).symm) ≪≫
          (Functor.associator _ _ _).symm }
  -- Step 4: Obtain the smooth surjective atlas from Z to X ×_Y Y' and check its map to B.
  obtain ⟨c, e₁, -, -, hcSm, hcSurj⟩ :=
    twoFibreProduct_atlasComparison_smoothSurj f.left g.left A.map A'.map
      A.isSmooth A.isSurjective A'.isSmooth A'.isSurjective R_Z
  let A_Z : SmoothAtlas (StackOver.twoFibreProduct f g).X.toSchPseudofunctor :=
    { U := Z
      map := c
      isSmooth := hcSm
      isSurjective := hcSurj }
  have hStrZ : (StackOver.twoFibreProduct f g).str
      ((A_Z.map.app (.mk (op A_Z.U))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (A_Z.U ⟶ A_Z.U)) from ⟨⟨𝟙 A_Z.U⟩⟩)) =
      q ≫ p₁ ≫ uB := by
    let x₀ : (schemeStack Z).toSchPseudofunctor.obj (.mk (op Z)) :=
      mk (F := yoneda.obj Z) (𝟙 Z)
    have h1 : (StackOver.twoFibreProduct f g).str ((c.app (.mk (op Z))).toFunctor.obj x₀) =
        X.str (((c ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left g.left).app (.mk (op Z))).toFunctor.obj x₀) :=
      rfl
    have h2 : X.str (((c ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left g.left).app (.mk (op Z))).toFunctor.obj x₀) =
        X.str (((R_Z.bicategoricalEquivalence.hom ≫
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} af bg ≫ A.map)).app (.mk (op Z))).toFunctor.obj x₀) :=
      hom_eq (yoneda.obj B) ((X.toBase.app (.mk (op Z))).toFunctor.map
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e₁ (.mk (op Z)))).hom.app x₀))
    have h3 : X.str (((R_Z.bicategoricalEquivalence.hom ≫
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} af bg ≫ A.map)).app (.mk (op Z))).toFunctor.obj x₀) =
        pt (yoneda.obj A.U) ((R_Z.equiv (op Z)).obj x₀).fst ≫ uB := by
      exact h_str_map A.map (pt (yoneda.obj A.U) ((R_Z.equiv (op Z)).obj x₀).fst)
    have h4 : pt (yoneda.obj A.U) ((R_Z.equiv (op Z)).obj x₀).fst = q ≫ p₁ := by
      change R_Y.toSource.app (op Z) (mZ.app (op Z) (𝟙 Z)) ≫ p₁ = q ≫ p₁
      have h := congrArg (fun η : yoneda.obj Z ⟶ yoneda.obj P => η.app (op Z) (𝟙 Z)) hmZ_src
      change R_Y.toSource.app (op Z) (mZ.app (op Z) (𝟙 Z)) = 𝟙 Z ≫ q at h
      rw [h, Category.id_comp]
    rw [h1, h2, h3, h4, Category.assoc]
  have : IsFinite q := hqFin
  refine ⟨A_Z, ?_, ?_⟩
  · rw [hStrZ]
    infer_instance
  · rw [hStrZ]
    infer_instance

end HodgeAtoms.Stack
