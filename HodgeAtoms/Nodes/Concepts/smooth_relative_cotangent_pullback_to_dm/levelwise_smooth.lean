module

public import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_on_cech
public import HodgeAtoms.Nodes.Concepts.smooth_atlas_lift_public.IsSmoothAtlasLift
public import HodgeAtoms.Nodes.Concepts.simplicial_lisse_module_extension
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.relative_cotangent_base_change
import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_on_cech_public.smoothAtlasSplitPair.api
import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.atlas_str
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_restrict
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_over_c_independence
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.space_representation_iso_over_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.smooth_cover_lfp
import StacksFrontier.AlgebraicGeometry.Descent.SmoothDescent
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import TauCeti.CategoryTheory.Sites.Descent.Discrete

public noncomputable section

open CategoryTheory Bicategory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace IsAlgebraicSpace EtaleAtlas)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

local notation "SchemeMap" k:arg =>
  HodgeAtoms.Stack.ofPresheafHom (yoneda.map k)

attribute [local instance] CategoryTheory.uliftCategory

set_option backward.isDefEq.respectTransparency false in
/-- A morphism of algebraic spaces pulled back along a test from a scheme is represented by
the presheaf pullback with its second projection, transporting `HoldsViaSome @Smooth`. -/
private theorem spaceRep_of_presheafPullback {U V : AlgSpace.{u}} (f : U.obj ⟶ V.obj)
    (T : Scheme.{u})
    (v : (schemeStack T).toSchPseudofunctor ⟶ (ofAlgSpace V).toSchPseudofunctor)
    (h : HoldsViaSome @Smooth (pullback.snd f (homOfStrongTrans v : yoneda.obj T ⟶ V.obj))) :
    ∃ R : SpaceRep (show (ofAlgSpace U).toSchPseudofunctor ⟶ (ofAlgSpace V).toSchPseudofunctor
      from HodgeAtoms.Stack.ofPresheafHom f) v, HoldsViaSome @Smooth R.toBase := by
  let fm : (ofAlgSpace U).toSchPseudofunctor ⟶ (ofAlgSpace V).toSchPseudofunctor :=
    HodgeAtoms.Stack.ofPresheafHom f
  let v₀ : yoneda.obj T ⟶ V.obj := homOfStrongTrans v
  let X : SchemePresheaf.{u} := pullback f v₀
  have hX : IsAlgebraicSpace X :=
    isAlgebraicSpace_pullback f v₀ U.property (.yoneda_obj T) V.property
  let P := Pseudofunctor.ofPresheaf.{u + 1} X
  have thin : ∀ {b : Scheme.{u}ᵒᵖ}
      (c d : CategoricalPullback (fm.app ⟨b⟩).toFunctor (v.app ⟨b⟩).toFunctor),
      Subsingleton (c ⟶ d) :=
    fun _ _ => ⟨fun _ _ => CategoricalPullback.hom_ext Discrete.hom_eq Discrete.hom_eq⟩
  have hv₀ : ∀ (b : Scheme.{u}ᵒᵖ) (t : (yoneda.obj T).obj b),
      v₀.app b t = pt V.obj ((v.app ⟨b⟩).toFunctor.obj ⟨⟨t⟩⟩) := fun _ _ => rfl
  let E_obj (b : Scheme.{u}ᵒᵖ) (z : X.obj b) :
      CategoricalPullback (fm.app ⟨b⟩).toFunctor (v.app ⟨b⟩).toFunctor :=
    let u := (pullback.fst f v₀).app b z
    let t := (pullback.snd f v₀).app b z
    have heq : f.app b u = pt V.obj ((v.app ⟨b⟩).toFunctor.obj ⟨⟨t⟩⟩) := by
      rw [← hv₀ b t]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition (f := f) (g := v₀)) b) z
    { fst := ULift.up (Discrete.mk u)
      snd := ULift.up (Discrete.mk t)
      iso :=
        { hom := homOfEq V.obj (T := b.unop) (M := ⟨⟨f.app b u⟩⟩)
            (N := (v.app ⟨b⟩).toFunctor.obj ⟨⟨t⟩⟩) heq
          inv := homOfEq V.obj (T := b.unop) (M := (v.app ⟨b⟩).toFunctor.obj ⟨⟨t⟩⟩)
            (N := ⟨⟨f.app b u⟩⟩) heq.symm
          hom_inv_id := Discrete.hom_eq
          inv_hom_id := Discrete.hom_eq } }
  let E (b : Scheme.{u}ᵒᵖ) :
      P.obj ⟨b⟩ ⥤ CategoricalPullback (fm.app ⟨b⟩).toFunctor (v.app ⟨b⟩).toFunctor :=
    { obj := fun x => E_obj b (pt X (T := b.unop) x)
      map := fun g => eqToHom (congrArg (E_obj b) (hom_eq X (T := b.unop) g))
      map_id := fun _ => (thin _ _).elim _ _
      map_comp := fun _ _ => (thin _ _).elim _ _ }
  have equiv : ∀ (b : Scheme.{u}ᵒᵖ), (E b).IsEquivalence := fun b => by
    have : (E b).Faithful := ⟨fun {_ _} {_ _} _ => Discrete.hom_eq⟩
    have : (E b).Full := by
      refine ⟨fun {x y} m => ?_⟩
      refine ⟨homOfEq X (T := b.unop) ?_, (thin _ _).elim _ _⟩
      let zx := pt X (T := b.unop) x
      let zy := pt X (T := b.unop) y
      change zx = zy
      apply (yonedaEquiv (X := b.unop) (F := X)).symm.injective
      apply pullback.hom_ext
      · change yonedaEquiv.symm zx ≫ pullback.fst f v₀ = yonedaEquiv.symm zy ≫ pullback.fst f v₀
        rw [yonedaEquiv_symm_naturality_right, yonedaEquiv_symm_naturality_right]
        exact congrArg yonedaEquiv.symm (hom_eq U.obj (T := b.unop) m.fst)
      · change yonedaEquiv.symm zx ≫ pullback.snd f v₀ = yonedaEquiv.symm zy ≫ pullback.snd f v₀
        rw [yonedaEquiv_symm_naturality_right, yonedaEquiv_symm_naturality_right]
        exact congrArg yonedaEquiv.symm (hom_eq (yoneda.obj T) (T := b.unop) m.snd)
    have : (E b).EssSurj := by
      refine ⟨fun c => ?_⟩
      let u : U.obj.obj b := pt U.obj (T := b.unop) c.fst
      let t : (yoneda.obj T).obj b := pt (yoneda.obj T) (T := b.unop) c.snd
      have hw : yonedaEquiv.symm u ≫ f = yonedaEquiv.symm t ≫ v₀ := by
        rw [yonedaEquiv_symm_naturality_right, yonedaEquiv_symm_naturality_right]
        apply congrArg yonedaEquiv.symm
        exact (hom_eq V.obj (T := b.unop) c.iso.hom).trans (hv₀ b t).symm
      let l : yoneda.obj b.unop ⟶ X := pullback.lift (yonedaEquiv.symm u) (yonedaEquiv.symm t) hw
      let z : X.obj b := yonedaEquiv l
      refine ⟨(show ULift.{u + 1} (Discrete (X.obj b)) from ⟨⟨z⟩⟩), ⟨CategoricalPullback.mkIso
        { hom := homOfEq U.obj (T := b.unop) (by
            change (pullback.fst f v₀).app (op b.unop) (yonedaEquiv l) = u
            rw [← yonedaEquiv_comp, pullback.lift_fst]
            exact Equiv.apply_symm_apply _ _)
          inv := homOfEq U.obj (T := b.unop) (by
            change u = (pullback.fst f v₀).app (op b.unop) (yonedaEquiv l)
            rw [← yonedaEquiv_comp, pullback.lift_fst]
            exact (Equiv.apply_symm_apply _ _).symm)
          hom_inv_id := Discrete.hom_eq
          inv_hom_id := Discrete.hom_eq }
        { hom := homOfEq (yoneda.obj T) (T := b.unop) (by
            change (pullback.snd f v₀).app (op b.unop) (yonedaEquiv l) = t
            rw [← yonedaEquiv_comp, pullback.lift_snd]
            exact Equiv.apply_symm_apply _ _)
          inv := homOfEq (yoneda.obj T) (T := b.unop) (by
            change t = (pullback.snd f v₀).app (op b.unop) (yonedaEquiv l)
            rw [← yonedaEquiv_comp, pullback.lift_snd]
            exact (Equiv.apply_symm_apply _ _).symm)
          hom_inv_id := Discrete.hom_eq
          inv_hom_id := Discrete.hom_eq }
        Discrete.hom_eq⟩⟩
    exact { }
  have nat : ∀ {b b' : Scheme.{u}ᵒᵖ} (w : b ⟶ b'),
      (P.map w.toLoc).toFunctor ⋙ E b' ≅
        E b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} fm v w := fun {b b'} w => by
    refine NatIso.ofComponents (fun x => ?_) (fun {_ _} _ => (thin _ _).elim _ _)
    let z := pt X (T := b.unop) x
    have h1 : (pullback.fst f v₀).app b' (X.map w z) =
        U.obj.map w ((pullback.fst f v₀).app b z) :=
      ConcreteCategory.congr_hom ((pullback.fst f v₀).naturality w) z
    have h2 : (pullback.snd f v₀).app b' (X.map w z) =
        (yoneda.obj T).map w ((pullback.snd f v₀).app b z) :=
      ConcreteCategory.congr_hom ((pullback.snd f v₀).naturality w) z
    exact CategoricalPullback.mkIso
      { hom := homOfEq U.obj (T := b'.unop) h1
        inv := homOfEq U.obj (T := b'.unop) h1.symm
        hom_inv_id := Discrete.hom_eq
        inv_hom_id := Discrete.hom_eq }
      { hom := homOfEq (yoneda.obj T) (T := b'.unop) h2
        inv := homOfEq (yoneda.obj T) (T := b'.unop) h2.symm
        hom_inv_id := Discrete.hom_eq
        inv_hom_id := Discrete.hom_eq }
      Discrete.hom_eq
  let R : SpaceRep fm v := ⟨X, hX, E, equiv, nat⟩
  have hbase : R.toBase = pullback.snd f v₀ := by
    ext b x
    exact R.toBase_app b x
  exact ⟨R, hbase.symm ▸ h⟩

/-- Smooth descent along an algebraic-space cover: if `P ⟶ X` over a scheme `T` has
`HoldsViaSome @Smooth (P ⟶ T)` and its pullback along an étale presentation `W₁ ⟶ X`
has smooth and surjective projection to `W₁`, then `X ⟶ T` satisfies `HoldsViaSome @Smooth`. -/
private theorem holdsViaSome_smooth_of_pullback_atlas_cover
    {X P : SchemePresheaf.{u}} (hX : IsAlgebraicSpace X) (hP : IsAlgebraicSpace P)
    {T : Scheme.{u}} (qX : X ⟶ yoneda.obj T) (pX : P ⟶ X) (pT_P : P ⟶ yoneda.obj T)
    (hpcomm : pX ≫ qX = pT_P) (hPSm : HoldsViaSome @Smooth pT_P)
    (π₁ : EtalePresentation X)
    (hPullSm : HoldsViaSome @Smooth (pullback.snd pX π₁.a))
    (hPullSurj : HoldsViaSome @Surjective (pullback.snd pX π₁.a)) :
    HoldsViaSome @Smooth qX := by
  obtain ⟨πP, hπP⟩ := (holdsViaSome_iff_exists pT_P).mp hPSm
  let Q := pullback pX π₁.a
  have hQ : IsAlgebraicSpace Q := isAlgebraicSpace_pullback pX π₁.a hP (.yoneda_obj π₁.U) hX
  let hr := π₁.isEtaleAtlas.relativelyRepresentable
  let g : yoneda.obj πP.U ⟶ X := πP.a ≫ pX
  let W₂ : Scheme.{u} := hr.pullback g
  let f₂ : W₂ ⟶ πP.U := hr.snd g
  let f₁ : W₂ ⟶ π₁.U := hr.fst' g
  have sq : IsPullback (yoneda.map f₁) (yoneda.map f₂) π₁.a g := by
    simpa only [f₁, Functor.relativelyRepresentable.fst', Functor.map_preimage] using hr.isPullback g
  have hf₂_et : Etale f₂ := π₁.isEtaleAtlas.etale.2 g (yoneda.map f₁) f₂ sq
  have hf₂_sm : Smooth f₂ := inferInstance
  let cQ : yoneda.obj W₂ ⟶ Q :=
    pullback.lift (yoneda.map f₂ ≫ πP.a) (yoneda.map f₁)
      (by rw [Category.assoc, ← sq.w])
  have hcQ_atlas : EtaleAtlas cQ := by
    let m : pullback (πP.a ≫ pX) (𝟙 (yoneda.obj π₁.U) ≫ π₁.a) ⟶ pullback pX π₁.a :=
      pullback.map (πP.a ≫ pX) (𝟙 (yoneda.obj π₁.U) ≫ π₁.a) pX π₁.a πP.a (𝟙 _) (𝟙 _)
        (by simp) (by simp)
    have hsq' : IsPullback (yoneda.map f₂) (yoneda.map f₁) (πP.a ≫ pX)
        (𝟙 (yoneda.obj π₁.U) ≫ π₁.a) := by
      simpa only [Category.id_comp] using sq.flip
    have hcm : cQ = hsq'.isoPullback.hom ≫ m := by
      apply pullback.hom_ext <;> simp [cQ, m]
    have hidAtlas : EtaleAtlas (𝟙 (yoneda.obj π₁.U)) := EtaleAtlas.of_isIso (𝟙 (yoneda.obj π₁.U))
    have key : ∀ (R : MorphismProperty Scheme.{u}) [R.IsStableUnderComposition]
        [R.IsStableUnderBaseChange],
        MorphismProperty.presheaf R πP.a → MorphismProperty.presheaf R (𝟙 (yoneda.obj π₁.U)) →
        MorphismProperty.presheaf R cQ := by
      intro R _ _ hRa hid
      have : (MorphismProperty.presheaf R).IsStableUnderBaseChange :=
        MorphismProperty.relative_isStableUnderBaseChange R
      rw [hcm, (MorphismProperty.presheaf R).cancel_left_of_respectsIso]
      exact (MorphismProperty.presheaf R).pullbackMap hRa hid rfl rfl
    have : MorphismProperty.IsStableUnderComposition @Etale.{u} :=
      MorphismProperty.IsMultiplicative.toIsStableUnderComposition
    have : MorphismProperty.IsStableUnderComposition @Surjective.{u} :=
      MorphismProperty.IsMultiplicative.toIsStableUnderComposition
    exact ⟨key @Etale πP.isEtaleAtlas.etale hidAtlas.etale,
      key @Surjective πP.isEtaleAtlas.surjective hidAtlas.surjective⟩
  let π₂ : EtalePresentation Q := ⟨W₂, cQ, hcQ_atlas⟩
  have hf₁_eq : yoneda.preimage (π₂.a ≫ pullback.snd pX π₁.a) = f₁ := by
    apply yoneda.map_injective
    simp [π₂, cQ]
  have hf₁_sm : Smooth f₁ := by
    rw [← hf₁_eq]
    exact (holdsViaSome_iff_holdsViaEvery (Or.inl rfl) hQ _).mp hPullSm π₂
  have hf₁_surj : Surjective f₁ := by
    rw [← hf₁_eq]
    exact (holdsViaSome_iff_holdsViaEvery (Or.inr (Or.inl rfl)) hQ _).mp hPullSurj π₂
  let pT : π₁.U ⟶ T := yoneda.preimage (π₁.a ≫ qX)
  let uP : πP.U ⟶ T := yoneda.preimage (πP.a ≫ pT_P)
  have hcomp_eq : f₁ ≫ pT = f₂ ≫ uP := by
    apply yoneda.map_injective
    simp only [Functor.map_comp, pT, uP, Functor.map_preimage]
    rw [← Category.assoc, sq.w, Category.assoc, Category.assoc, hpcomm]
  have hcomp_sm : Smooth (f₁ ≫ pT) := by
    rw [hcomp_eq]
    exact MorphismProperty.comp_mem @Smooth _ _ hf₂_sm hπP
  have hpT_sm : Smooth pT :=
    @Stacks.Smooth.smooth_of_comp_surjective_smooth _ _ _ f₁ pT hf₁_surj hf₁_sm hcomp_sm
  exact (holdsViaSome_iff_exists qX).mpr ⟨π₁, hpT_sm⟩

set_option backward.isDefEq.respectTransparency false in
/-- When `h : B ⟶ schemeStack S₀` makes `B` smooth over the scheme `S₀` and `comm` admits a
smooth atlas lift, every degree `n` of `smoothAtlasCechMap` is a smooth morphism of algebraic
spaces (`smoothSpaceHom`). -/
theorem smoothAtlasCechMap_smooth {B : StackInGroupoids.{u}} {S₀ : Scheme.{u}}
    (h : StackInGroupoids.Hom B (schemeStack S₀))
    (hB : IsAlgebraicStack B) (hSm : IsSmoothOver ⟨B, h⟩)
    (aS : SmoothAtlas (schemeStack S₀).toSchPseudofunctor)
    (aB : SmoothAtlas B.toSchPseudofunctor)
    (k : aB.U ⟶ aS.U) (comm : SchemeMap k ≫ aS.map ≅ aB.map ≫ h)
    (hlift : IsSmoothAtlasLift h aS aB k comm)
    (n : SemiSimplexCategoryᵒᵖ) :
    smoothSpaceHom ((smoothAtlasCechMap h hB (schemeStack_isAlgebraicStack S₀) aS aB k comm).app n) := by
  classical
  let S : StackInGroupoids.{u} := schemeStack S₀
  let hS : IsAlgebraicStack S := schemeStack_isAlgebraicStack S₀
  let 𝒳 : StackOver S₀ := ⟨B, h⟩
  let I := Fin (n.unop.len + 1)
  let Uₙ : AlgSpace.{u} := (representedSmoothCech B hB aB).obj n
  let Vₙ : AlgSpace.{u} := (representedSmoothCech S hS aS).obj n
  let f : Uₙ.obj ⟶ Vₙ.obj := ((smoothAtlasCechMap h hB hS aS aB k comm).app n).hom
  let repS := (relativeCechAlgebraicSpaceModels hS (𝟙 S.toSchPseudofunctor)
    (stackIdentity_isRepresentable S) aS n).1.2
  obtain ⟨q, hqSm, ⟨α⟩⟩ :=
    smoothAtlasCechMap_exists_smooth_factor h hB hS aS aB k comm hlift n
  have haBSm : Smooth (𝒳.atlasStr aB) := (isSmoothOver_iff_forall_atlas 𝒳 hB).mp hSm aB
  have str_eq_of_hom : ∀ {D : Scheme.{u}}
      {x x' : B.toSchPseudofunctor.obj ⟨op D⟩} (_ : x ⟶ x'),
      𝒳.str x = 𝒳.str x' := fun {D x x'} φ =>
    hom_eq (yoneda.obj S₀) ((h.app ⟨op D⟩).toFunctor.map φ)
  have str_pullback : ∀ {D₁ D₂ : Scheme.{u}} (m : D₁ ⟶ D₂)
      (x : B.toSchPseudofunctor.obj ⟨op D₂⟩),
      𝒳.str ((B.toSchPseudofunctor.map m.op.toLoc).toFunctor.obj x) = m ≫ 𝒳.str x := fun m x =>
    hom_eq (yoneda.obj S₀) ((Cat.Hom.toNatIso (h.naturality m.op.toLoc)).hom.app x)
  have str_atlasMap : ∀ {D : Scheme.{u}} (m : D ⟶ aB.U),
      𝒳.str ((aB.map.app ⟨op D⟩).toFunctor.obj ⟨⟨m⟩⟩) = m ≫ 𝒳.atlasStr aB := by
    intro D m
    let x : (schemeStack aB.U).toSchPseudofunctor.obj ⟨op D⟩ := ⟨⟨m⟩⟩
    let x₀ : (schemeStack aB.U).toSchPseudofunctor.obj ⟨op aB.U⟩ := ⟨⟨𝟙 aB.U⟩⟩
    have e : x ⟶ ((schemeStack aB.U).toSchPseudofunctor.map m.op.toLoc).toFunctor.obj x₀ :=
      homOfEq (yoneda.obj aB.U) (Category.comp_id m).symm
    exact (str_eq_of_hom ((aB.map.app ⟨op D⟩).toFunctor.map e)).trans
      ((str_eq_of_hom ((Cat.Hom.toNatIso (aB.map.naturality m.op.toLoc)).hom.app x₀)).trans
        (str_pullback m _))
  refine (isRepresentableWith_iff _).mpr ⟨(ofAlgSpace Uₙ).isGroupoid, (ofAlgSpace Vₙ).isGroupoid,
    fun T v => ?_⟩
  apply spaceRep_of_presheafPullback f T v
  let v₀ : yoneda.obj T ⟶ Vₙ.obj := homOfStrongTrans v
  let X : SchemePresheaf.{u} := pullback f v₀
  have hX : IsAlgebraicSpace X :=
    isAlgebraicSpace_pullback f v₀ Uₙ.property (.yoneda_obj T) Vₙ.property
  obtain ⟨W₁, a₁, ha₁⟩ := hX.exists_etaleAtlas
  let π₁ : EtalePresentation X := ⟨W₁, a₁, ha₁⟩
  let fstS : relativeCechLevel.{u + 1, u, u, u + 1} I (𝟙 S.toSchPseudofunctor) aS.map ⟶
      S.toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
      ((𝟙 S.toSchPseudofunctor) ≫ relativeCechPowerDiagonal I S.toSchPseudofunctor)
      (relativeCechPowerHom I aS.map)
  let sndS : relativeCechLevel.{u + 1, u, u, u + 1} I (𝟙 S.toSchPseudofunctor) aS.map ⟶
      (schemeStack aS.U).toSchPseudofunctor.comp (catPower I) :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
      ((𝟙 S.toSchPseudofunctor) ≫ relativeCechPowerDiagonal I S.toSchPseudofunctor)
      (relativeCechPowerHom I aS.map)
  let fstZ : relativeCechLevel.{u + 1, u, u, u + 1} I h aS.map ⟶ B.toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
      (h ≫ relativeCechPowerDiagonal I S.toSchPseudofunctor)
      (relativeCechPowerHom I aS.map)
  let vS : (schemeStack T).toSchPseudofunctor ⟶ S.toSchPseudofunctor := v ≫ repS.inv ≫ fstS
  let g₀ : T ⟶ S₀ := yoneda.preimage (homOfStrongTrans vS)
  have hg₀_app : ∀ {D : Scheme.{u}} (d : D ⟶ T),
      pt (yoneda.obj S₀) (((repS.inv.app ⟨op D⟩).toFunctor.obj
        ((v.app ⟨op D⟩).toFunctor.obj ⟨⟨d⟩⟩)).fst) = d ≫ g₀ := by
    intro D d
    have h1 : homOfStrongTrans vS = yoneda.map g₀ := (Functor.map_preimage yoneda _).symm
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h1 (op D)) d
  let A : Scheme.{u} := pullback (𝒳.atlasStr aB) g₀
  let πA : A ⟶ aB.U := pullback.fst (𝒳.atlasStr aB) g₀
  let πT : A ⟶ T := pullback.snd (𝒳.atlasStr aB) g₀
  have hπTSm : Smooth πT := MorphismProperty.pullback_snd _ _ haBSm
  let zA_fst : (schemeStack A).toSchPseudofunctor ⟶ B.toSchPseudofunctor :=
    SchemeMap πA ≫ aB.map
  let zA_snd : (schemeStack A).toSchPseudofunctor ⟶
      (schemeStack aS.U).toSchPseudofunctor.comp (catPower I) :=
    SchemeMap πT ≫ v ≫ repS.inv ≫ sndS
  have hzA_pt : ∀ (W : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (w : (schemeStack A).toSchPseudofunctor.obj W) (i : I),
      pt (yoneda.obj S₀) (T := W.as.unop)
        (((zA_fst ≫ h ≫ relativeCechPowerDiagonal I S.toSchPseudofunctor).app W).toFunctor.obj w i) =
      pt (yoneda.obj S₀) (T := W.as.unop)
        (((zA_snd ≫ relativeCechPowerHom I aS.map).app W).toFunctor.obj w i) := by
    intro W w i
    rcases W with ⟨⟨D⟩⟩
    let d : D ⟶ A := w.down.as
    have hL : pt (yoneda.obj S₀) (T := D)
        (((zA_fst ≫ h ≫ relativeCechPowerDiagonal I S.toSchPseudofunctor).app ⟨op D⟩).toFunctor.obj w i) =
        (d ≫ πA) ≫ 𝒳.atlasStr aB := str_atlasMap (d ≫ πA)
    let rv := (repS.inv.app ⟨op D⟩).toFunctor.obj ((v.app ⟨op D⟩).toFunctor.obj ⟨⟨d ≫ πT⟩⟩)
    have hR : pt (yoneda.obj S₀) (T := D)
        (((zA_snd ≫ relativeCechPowerHom I aS.map).app ⟨op D⟩).toFunctor.obj w i) =
        (d ≫ πT) ≫ g₀ :=
      (hom_eq (yoneda.obj S₀) (T := D) (rv.iso.inv i)).trans (hg₀_app (d ≫ πT))
    have hmid : (d ≫ πA) ≫ 𝒳.atlasStr aB = (d ≫ πT) ≫ g₀ := by
      rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact hL.trans (hmid.trans hR.symm)
  let zA_cell : zA_fst ≫ (h ≫ relativeCechPowerDiagonal I S.toSchPseudofunctor) ≅
      zA_snd ≫ relativeCechPowerHom I aS.map :=
    Pseudofunctor.StrongTrans.isoMk
      (fun W => Cat.Hom.isoMk (NatIso.ofComponents (fun w =>
        { hom := fun i => homOfEq (yoneda.obj S₀) (T := W.as.unop) (hzA_pt W w i)
          inv := fun i => homOfEq (yoneda.obj S₀) (T := W.as.unop) (hzA_pt W w i).symm
          hom_inv_id := funext fun _ => Discrete.hom_eq
          inv_hom_id := funext fun _ => Discrete.hom_eq })
        (fun _ => funext fun _ => Discrete.hom_eq)))
      (fun {_ _} _ => by ext _; funext _; exact Discrete.hom_eq)
  let zA : (schemeStack A).toSchPseudofunctor ⟶
      relativeCechLevel.{u + 1, u, u, u + 1} I h aS.map :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u}
      (h ≫ relativeCechPowerDiagonal I S.toSchPseudofunctor)
      (relativeCechPowerHom I aS.map) zA_fst zA_snd zA_cell
  obtain ⟨RP, hRPSm⟩ := ((isRepresentableWith_iff _).mp hqSm).2.2 A zA
  have hP_toT_sm : HoldsViaSome @Smooth (RP.toBase ≫ yoneda.map πT) := by
    obtain ⟨πP, hπP⟩ := (holdsViaSome_iff_exists RP.toBase).mp hRPSm
    refine (holdsViaSome_iff_exists _).mpr ⟨πP, ?_⟩
    have heq : yoneda.preimage (πP.a ≫ RP.toBase ≫ yoneda.map πT) =
        yoneda.preimage (πP.a ≫ RP.toBase) ≫ πT := by
      apply yoneda.map_injective
      simp [Category.assoc]
    rw [heq]
    exact MorphismProperty.comp_mem @Smooth _ _ hπP hπTSm
  have hRP_compat : ∀ (b : Scheme.{u}ᵒᵖ) (y : RP.space.obj b),
      f.app b (pt Uₙ.obj (T := b.unop) (RP.objOf y).fst) =
        v₀.app b (RP.toBase.app b y ≫ πT) := by
    intro b y
    let obj := RP.objOf y
    let a_y : b.unop ⟶ A := pt (yoneda.obj A) (T := b.unop) obj.snd
    have ha_y : a_y = RP.toBase.app b y := (RP.toBase_app b y).symm
    let toS := relativeCechLevelMap.{u + 1, u, u, u + 1} I h aS.map
    let rv := (repS.inv.app ⟨b⟩).toFunctor.obj ((v.app ⟨b⟩).toFunctor.obj ⟨⟨a_y ≫ πT⟩⟩)
    let iso1 : ((toS.app ⟨b⟩).toFunctor.obj ((q.app ⟨b⟩).toFunctor.obj obj.fst)) ≅
        ((toS.app ⟨b⟩).toFunctor.obj ((zA.app ⟨b⟩).toFunctor.obj obj.snd)) :=
      (toS.app ⟨b⟩).toFunctor.mapIso obj.iso
    let iso2 : ((toS.app ⟨b⟩).toFunctor.obj ((zA.app ⟨b⟩).toFunctor.obj obj.snd)) ≅ rv :=
      have hmid : (a_y ≫ πA) ≫ 𝒳.atlasStr aB = (a_y ≫ πT) ≫ g₀ := by
        rw [Category.assoc, pullback.condition, ← Category.assoc]
      have hfstEq : pt (yoneda.obj S₀) (T := b.unop)
          (((toS.app ⟨b⟩).toFunctor.obj ((zA.app ⟨b⟩).toFunctor.obj obj.snd)).fst) =
          pt (yoneda.obj S₀) (T := b.unop) rv.fst :=
        (str_atlasMap (a_y ≫ πA)).trans (hmid.trans (hg₀_app (a_y ≫ πT)).symm)
      CategoricalPullback.mkIso
        { hom := homOfEq (yoneda.obj S₀) (T := b.unop) hfstEq
          inv := homOfEq (yoneda.obj S₀) (T := b.unop) hfstEq.symm
          hom_inv_id := Discrete.hom_eq
          inv_hom_id := Discrete.hom_eq }
        (Iso.refl _)
        (funext fun _ => Discrete.hom_eq)
    let iso3 : ((q ≫ toS ≫ repS.hom).app ⟨b⟩).toFunctor.obj obj.fst ≅
        (v.app ⟨b⟩).toFunctor.obj ⟨⟨a_y ≫ πT⟩⟩ :=
      (repS.hom.app ⟨b⟩).toFunctor.mapIso (iso1 ≪≫ iso2) ≪≫
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp repS.counit ⟨b⟩)).app
          ((v.app ⟨b⟩).toFunctor.obj ⟨⟨a_y ≫ πT⟩⟩)
    let iso4 : ((HodgeAtoms.Stack.ofPresheafHom f).app ⟨b⟩).toFunctor.obj obj.fst ≅
        (v.app ⟨b⟩).toFunctor.obj ⟨⟨a_y ≫ πT⟩⟩ :=
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp α ⟨b⟩)).app obj.fst).symm ≪≫ iso3
    rw [← ha_y]
    exact hom_eq Vₙ.obj (T := b.unop) iso4.hom
  let pU : RP.space ⟶ Uₙ.obj :=
    { app := fun b => TypeCat.ofHom fun y => pt Uₙ.obj (T := b.unop) (RP.objOf y).fst
      naturality := fun {b b'} w => by
        ext y
        let θ := (RP.naturality w).app (ULift.up (Discrete.mk y))
        exact hom_eq Uₙ.obj (T := b'.unop) θ.hom.fst }
  have hpU_comm : pU ≫ f = (RP.toBase ≫ yoneda.map πT) ≫ v₀ := by
    ext b y
    exact hRP_compat b y
  let pX : RP.space ⟶ X := pullback.lift pU (RP.toBase ≫ yoneda.map πT) hpU_comm
  have hpX_comm : pX ≫ pullback.snd f v₀ = RP.toBase ≫ yoneda.map πT :=
    pullback.lift_snd _ _ _
  -- Build a `SpaceRep` identifying `Q = pullback pX a₁` with `aB.U ×_B W₁`.
  let Q : SchemePresheaf.{u} := pullback pX a₁
  have hQ : IsAlgebraicSpace Q :=
    isAlgebraicSpace_pullback pX a₁ RP.isAlgebraicSpace (.yoneda_obj W₁) hX
  let uMap : yoneda.obj W₁ ⟶ Uₙ.obj := a₁ ≫ pullback.fst f v₀
  let β : (schemeStack W₁).toSchPseudofunctor ⟶ B.toSchPseudofunctor :=
    HodgeAtoms.Stack.ofPresheafHom uMap ≫ q ≫ fstZ
  obtain ⟨R₁, hR₁Sm⟩ := ((isRepresentableWith_iff _).mp aB.isSmooth).2.2 W₁ β
  obtain ⟨R₂, hR₂Surj⟩ := ((isRepresentableWith_iff _).mp aB.isSurjective).2.2 W₁ β
  let pW₁ : W₁ ⟶ T := yoneda.preimage (a₁ ≫ pullback.snd f v₀)
  have hpW₁_eq : yoneda.map pW₁ = a₁ ≫ pullback.snd f v₀ := Functor.map_preimage yoneda _
  have hQ_u_eq : ∀ (b : Scheme.{u}ᵒᵖ) (x : Q.obj b),
      pt Uₙ.obj (T := b.unop) (RP.objOf ((pullback.fst pX a₁).app b x)).fst =
        uMap.app b ((pullback.snd pX a₁).app b x) := by
    intro b x
    have hcond := ConcreteCategory.congr_hom
      (NatTrans.congr_app (pullback.condition (f := pX) (g := a₁)) b) x
    have hfst := congrArg (fun z => (pullback.fst f v₀).app b z) hcond
    have hlift : (pX ≫ pullback.fst f v₀).app b ((pullback.fst pX a₁).app b x) =
        pU.app b ((pullback.fst pX a₁).app b x) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst _ _ _) b) _
    exact hlift.symm.trans hfst
  have hQ_t_eq : ∀ (b : Scheme.{u}ᵒᵖ) (x : Q.obj b),
      RP.toBase.app b ((pullback.fst pX a₁).app b x) ≫ πT =
        (pullback.snd pX a₁).app b x ≫ pW₁ := by
    intro b x
    have hcond := ConcreteCategory.congr_hom
      (NatTrans.congr_app (pullback.condition (f := pX) (g := a₁)) b) x
    have hsnd := congrArg (fun z => (pullback.snd f v₀).app b z) hcond
    have hlift : (pX ≫ pullback.snd f v₀).app b ((pullback.fst pX a₁).app b x) =
        (RP.toBase ≫ yoneda.map πT).app b ((pullback.fst pX a₁).app b x) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hpX_comm b) _
    have hright : (a₁ ≫ pullback.snd f v₀).app b ((pullback.snd pX a₁).app b x) =
        (yoneda.map pW₁).app b ((pullback.snd pX a₁).app b x) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hpW₁_eq.symm b) _
    exact hlift.symm.trans (hsnd.trans hright)
  let PQ := Pseudofunctor.ofPresheaf.{u + 1} Q
  let CB (b : Scheme.{u}ᵒᵖ) :=
    CategoricalPullback (aB.map.app ⟨b⟩).toFunctor (β.app ⟨b⟩).toFunctor
  have hCB_thin (b : Scheme.{u}ᵒᵖ) (c d : CB b) : Subsingleton (c ⟶ d) :=
    R₁.subsingleton_hom b c d
  let EQ_obj (b : Scheme.{u}ᵒᵖ) (x : Q.obj b) : CB b :=
    let y := (pullback.fst pX a₁).app b x
    let w₁ := (pullback.snd pX a₁).app b x
    let a_y : b.unop ⟶ A := pt (yoneda.obj A) (T := b.unop) (RP.objOf y).snd
    let uIso : (RP.objOf y).fst ≅ ULift.up (Discrete.mk (uMap.app b w₁)) :=
      { hom := homOfEq Uₙ.obj (T := b.unop) (hQ_u_eq b x)
        inv := homOfEq Uₙ.obj (T := b.unop) (hQ_u_eq b x).symm
        hom_inv_id := Discrete.hom_eq
        inv_hom_id := Discrete.hom_eq }
    let iso1 : (aB.map.app ⟨b⟩).toFunctor.obj ⟨⟨a_y ≫ πA⟩⟩ ≅
        ((q.app ⟨b⟩).toFunctor.obj (RP.objOf y).fst).fst :=
      { hom := (RP.objOf y).iso.inv.fst
        inv := (RP.objOf y).iso.hom.fst
        hom_inv_id := congrArg (·.fst) (RP.objOf y).iso.inv_hom_id
        inv_hom_id := congrArg (·.fst) (RP.objOf y).iso.hom_inv_id }
    let iso2 : ((q.app ⟨b⟩).toFunctor.obj (RP.objOf y).fst).fst ≅
        (β.app ⟨b⟩).toFunctor.obj ⟨⟨w₁⟩⟩ :=
      { hom := ((q.app ⟨b⟩).toFunctor.map uIso.hom).fst
        inv := ((q.app ⟨b⟩).toFunctor.map uIso.inv).fst
        hom_inv_id := by
          change ((q.app ⟨b⟩).toFunctor.map uIso.hom ≫ (q.app ⟨b⟩).toFunctor.map uIso.inv).fst = 𝟙 _
          rw [← CategoryTheory.Functor.map_comp, uIso.hom_inv_id, CategoryTheory.Functor.map_id]
          rfl
        inv_hom_id := by
          change ((q.app ⟨b⟩).toFunctor.map uIso.inv ≫ (q.app ⟨b⟩).toFunctor.map uIso.hom).fst = 𝟙 _
          rw [← CategoryTheory.Functor.map_comp, uIso.inv_hom_id, CategoryTheory.Functor.map_id]
          rfl }
    { fst := ULift.up (Discrete.mk (a_y ≫ πA))
      snd := ULift.up (Discrete.mk w₁)
      iso := iso1 ≪≫ iso2 }
  let EQ (b : Scheme.{u}ᵒᵖ) : PQ.obj ⟨b⟩ ⥤ CB b :=
    { obj := fun x => EQ_obj b (pt Q (T := b.unop) x)
      map := fun g => eqToHom (congrArg (EQ_obj b) (hom_eq Q (T := b.unop) g))
      map_id := fun _ => (hCB_thin b _ _).elim _ _
      map_comp := fun _ _ => (hCB_thin b _ _).elim _ _ }
  have hEQ_equiv (b : Scheme.{u}ᵒᵖ) : (EQ b).IsEquivalence := by
    have : (EQ b).Faithful := ⟨fun {_ _} {_ _} _ => Discrete.hom_eq⟩
    have : (EQ b).Full := by
      refine ⟨fun {x₁ x₂} m => ?_⟩
      refine ⟨homOfEq Q (T := b.unop) ?_, (hCB_thin b _ _).elim _ _⟩
      let zx₁ := pt Q (T := b.unop) x₁
      let zx₂ := pt Q (T := b.unop) x₂
      let y₁ := (pullback.fst pX a₁).app b zx₁
      let y₂ := (pullback.fst pX a₁).app b zx₂
      let w₁ := (pullback.snd pX a₁).app b zx₁
      let w₂ := (pullback.snd pX a₁).app b zx₂
      have hw : w₁ = w₂ := hom_eq (yoneda.obj W₁) (T := b.unop) m.snd
      have haU : pt (yoneda.obj A) (T := b.unop) (RP.objOf y₁).snd ≫ πA =
          pt (yoneda.obj A) (T := b.unop) (RP.objOf y₂).snd ≫ πA :=
        hom_eq (yoneda.obj aB.U) (T := b.unop) m.fst
      have haT : pt (yoneda.obj A) (T := b.unop) (RP.objOf y₁).snd ≫ πT =
          pt (yoneda.obj A) (T := b.unop) (RP.objOf y₂).snd ≫ πT := by
        have ht1 : pt (yoneda.obj A) (T := b.unop) (RP.objOf y₁).snd = RP.toBase.app b y₁ :=
          (RP.toBase_app b y₁).symm
        have ht2 : pt (yoneda.obj A) (T := b.unop) (RP.objOf y₂).snd = RP.toBase.app b y₂ :=
          (RP.toBase_app b y₂).symm
        rw [ht1, ht2, hQ_t_eq b zx₁, hQ_t_eq b zx₂]
        exact congrArg (· ≫ pW₁) hw
      have ha : pt (yoneda.obj A) (T := b.unop) (RP.objOf y₁).snd =
          pt (yoneda.obj A) (T := b.unop) (RP.objOf y₂).snd :=
        pullback.hom_ext haU haT
      have hu : pt Uₙ.obj (T := b.unop) (RP.objOf y₁).fst =
          pt Uₙ.obj (T := b.unop) (RP.objOf y₂).fst := by
        rw [hQ_u_eq b zx₁, hQ_u_eq b zx₂]
        exact congrArg (uMap.app b) hw
      have hRP_iso : RP.objOf y₁ ≅ RP.objOf y₂ := by
        let fstIso : (RP.objOf y₁).fst ≅ (RP.objOf y₂).fst :=
          { hom := homOfEq Uₙ.obj (T := b.unop) hu
            inv := homOfEq Uₙ.obj (T := b.unop) hu.symm
            hom_inv_id := Discrete.hom_eq
            inv_hom_id := Discrete.hom_eq }
        let sndIso : (RP.objOf y₁).snd ≅ (RP.objOf y₂).snd :=
          { hom := homOfEq (yoneda.obj A) (T := b.unop) ha
            inv := homOfEq (yoneda.obj A) (T := b.unop) ha.symm
            hom_inv_id := Discrete.hom_eq
            inv_hom_id := Discrete.hom_eq }
        refine CategoricalPullback.mkIso fstIso sndIso ?_
        apply CategoricalPullback.hom_ext
        · let u1Hom : (RP.objOf y₁).fst ⟶ ULift.up (Discrete.mk (uMap.app b w₁)) :=
            homOfEq Uₙ.obj (T := b.unop) (M := (RP.objOf y₁).fst)
              (N := ⟨⟨uMap.app b w₁⟩⟩) (hQ_u_eq b zx₁)
          let u2Iso : (RP.objOf y₂).fst ≅ ULift.up (Discrete.mk (uMap.app b w₂)) :=
            { hom := homOfEq Uₙ.obj (T := b.unop) (M := (RP.objOf y₂).fst)
                (N := ⟨⟨uMap.app b w₂⟩⟩) (hQ_u_eq b zx₂)
              inv := homOfEq Uₙ.obj (T := b.unop) (M := ⟨⟨uMap.app b w₂⟩⟩)
                (N := (RP.objOf y₂).fst) (hQ_u_eq b zx₂).symm
              hom_inv_id := Discrete.hom_eq
              inv_hom_id := Discrete.hom_eq }
          have hmw := m.w
          change (aB.map.app ⟨b⟩).toFunctor.map m.fst ≫
              ((RP.objOf y₂).iso.inv.fst ≫ ((q.app ⟨b⟩).toFunctor.map u2Iso.hom).fst) =
            ((RP.objOf y₁).iso.inv.fst ≫ ((q.app ⟨b⟩).toFunctor.map u1Hom).fst) ≫
              (β.app ⟨b⟩).toFunctor.map m.snd at hmw
          have hmfst : m.fst = ((SchemeMap πA).app ⟨b⟩).toFunctor.map sndIso.hom := Discrete.hom_eq
          have hqcomp : ((q.app ⟨b⟩).toFunctor.map fstIso.hom).fst ≫
              ((q.app ⟨b⟩).toFunctor.map u2Iso.hom).fst =
            ((q.app ⟨b⟩).toFunctor.map u1Hom).fst ≫
              (β.app ⟨b⟩).toFunctor.map m.snd := by
            have h1 : fstIso.hom ≫ u2Iso.hom =
                u1Hom ≫ ((HodgeAtoms.Stack.ofPresheafHom uMap).app ⟨b⟩).toFunctor.map m.snd :=
              Discrete.hom_eq
            have hL : ((q.app ⟨b⟩).toFunctor.map fstIso.hom).fst ≫
                ((q.app ⟨b⟩).toFunctor.map u2Iso.hom).fst =
                ((q.app ⟨b⟩).toFunctor.map (fstIso.hom ≫ u2Iso.hom)).fst := by
              rw [CategoryTheory.Functor.map_comp]; rfl
            have hR : ((q.app ⟨b⟩).toFunctor.map u1Hom).fst ≫ (β.app ⟨b⟩).toFunctor.map m.snd =
                ((q.app ⟨b⟩).toFunctor.map
                  (u1Hom ≫ ((HodgeAtoms.Stack.ofPresheafHom uMap).app ⟨b⟩).toFunctor.map m.snd)).fst := by
              rw [CategoryTheory.Functor.map_comp]; rfl
            exact hL.trans ((congrArg (fun k => ((q.app ⟨b⟩).toFunctor.map k).fst) h1).trans hR.symm)
          have h1hi : (RP.objOf y₁).iso.hom.fst ≫ (RP.objOf y₁).iso.inv.fst = 𝟙 _ :=
            congrArg (·.fst) (RP.objOf y₁).iso.hom_inv_id
          have h2ih : (RP.objOf y₂).iso.inv.fst ≫ (RP.objOf y₂).iso.hom.fst = 𝟙 _ :=
            congrArg (·.fst) (RP.objOf y₂).iso.inv_hom_id
          have hu2hi : ((q.app ⟨b⟩).toFunctor.map u2Iso.hom).fst ≫
              ((q.app ⟨b⟩).toFunctor.map u2Iso.inv).fst = 𝟙 _ := by
            change ((q.app ⟨b⟩).toFunctor.map u2Iso.hom ≫ (q.app ⟨b⟩).toFunctor.map u2Iso.inv).fst = 𝟙 _
            rw [← CategoryTheory.Functor.map_comp, u2Iso.hom_inv_id, CategoryTheory.Functor.map_id]
            rfl
          rw [hmfst] at hmw
          change ((q.app ⟨b⟩).toFunctor.map fstIso.hom).fst ≫ (RP.objOf y₂).iso.hom.fst =
            (RP.objOf y₁).iso.hom.fst ≫ (aB.map.app ⟨b⟩).toFunctor.map
              (((SchemeMap πA).app ⟨b⟩).toFunctor.map sndIso.hom)
          calc
            ((q.app ⟨b⟩).toFunctor.map fstIso.hom).fst ≫ (RP.objOf y₂).iso.hom.fst
                = ((q.app ⟨b⟩).toFunctor.map fstIso.hom).fst ≫
                    (((q.app ⟨b⟩).toFunctor.map u2Iso.hom).fst ≫
                      ((q.app ⟨b⟩).toFunctor.map u2Iso.inv).fst) ≫ (RP.objOf y₂).iso.hom.fst := by
              rw [hu2hi, Category.id_comp]
            _ = (((q.app ⟨b⟩).toFunctor.map fstIso.hom).fst ≫
                    ((q.app ⟨b⟩).toFunctor.map u2Iso.hom).fst) ≫
                    ((q.app ⟨b⟩).toFunctor.map u2Iso.inv).fst ≫ (RP.objOf y₂).iso.hom.fst := by
              simp only [Category.assoc]
            _ = (((q.app ⟨b⟩).toFunctor.map u1Hom).fst ≫ (β.app ⟨b⟩).toFunctor.map m.snd) ≫
                    ((q.app ⟨b⟩).toFunctor.map u2Iso.inv).fst ≫ (RP.objOf y₂).iso.hom.fst := by
              rw [hqcomp]
            _ = (RP.objOf y₁).iso.hom.fst ≫
                    (((RP.objOf y₁).iso.inv.fst ≫ ((q.app ⟨b⟩).toFunctor.map u1Hom).fst) ≫
                      (β.app ⟨b⟩).toFunctor.map m.snd) ≫
                    ((q.app ⟨b⟩).toFunctor.map u2Iso.inv).fst ≫ (RP.objOf y₂).iso.hom.fst := by
              simp only [← Category.assoc]
              rw [h1hi, Category.id_comp]
            _ = (RP.objOf y₁).iso.hom.fst ≫
                    ((aB.map.app ⟨b⟩).toFunctor.map (((SchemeMap πA).app ⟨b⟩).toFunctor.map sndIso.hom) ≫
                      ((RP.objOf y₂).iso.inv.fst ≫ ((q.app ⟨b⟩).toFunctor.map u2Iso.hom).fst)) ≫
                    ((q.app ⟨b⟩).toFunctor.map u2Iso.inv).fst ≫ (RP.objOf y₂).iso.hom.fst := by
              rw [← hmw]
            _ = (RP.objOf y₁).iso.hom.fst ≫
                    (aB.map.app ⟨b⟩).toFunctor.map (((SchemeMap πA).app ⟨b⟩).toFunctor.map sndIso.hom) := by
              simp only [Category.assoc]
              rw [← Category.assoc ((q.app ⟨b⟩).toFunctor.map u2Iso.hom).fst, hu2hi,
                Category.id_comp, h2ih]
              erw [Category.comp_id]
        · funext i
          exact Discrete.hom_eq
      have hy : y₁ = y₂ := by
        rw [← RP.pointOf_objOf y₁, ← RP.pointOf_objOf y₂]
        exact RP.pointOf_eq_iff.mpr ⟨hRP_iso⟩
      change zx₁ = zx₂
      apply (yonedaEquiv (X := b.unop) (F := Q)).symm.injective
      apply pullback.hom_ext
      · change yonedaEquiv.symm zx₁ ≫ pullback.fst pX a₁ = yonedaEquiv.symm zx₂ ≫ pullback.fst pX a₁
        rw [yonedaEquiv_symm_naturality_right, yonedaEquiv_symm_naturality_right]
        exact congrArg yonedaEquiv.symm hy
      · change yonedaEquiv.symm zx₁ ≫ pullback.snd pX a₁ = yonedaEquiv.symm zx₂ ≫ pullback.snd pX a₁
        rw [yonedaEquiv_symm_naturality_right, yonedaEquiv_symm_naturality_right]
        exact congrArg yonedaEquiv.symm hw
    have : (EQ b).EssSurj := by
      refine ⟨fun c => ?_⟩
      let aU : b.unop ⟶ aB.U := pt (yoneda.obj aB.U) (T := b.unop) c.fst
      let w₁ : b.unop ⟶ W₁ := pt (yoneda.obj W₁) (T := b.unop) c.snd
      let u := uMap.app b w₁
      let toS := relativeCechLevelMap.{u + 1, u, u, u + 1} I h aS.map
      have hfu : f.app b u = v₀.app b (w₁ ≫ pW₁) := by
        have h1 : (a₁ ≫ pullback.fst f v₀ ≫ f).app b w₁ = (a₁ ≫ pullback.snd f v₀ ≫ v₀).app b w₁ :=
          ConcreteCategory.congr_hom
            (NatTrans.congr_app (congrArg (a₁ ≫ ·) (pullback.condition (f := f) (g := v₀))) b) w₁
        have heq2 : a₁ ≫ pullback.snd f v₀ ≫ v₀ = yoneda.map pW₁ ≫ v₀ := by
          rw [← Category.assoc, hpW₁_eq]
        have h2 : (a₁ ≫ pullback.snd f v₀ ≫ v₀).app b w₁ = (yoneda.map pW₁ ≫ v₀).app b w₁ :=
          ConcreteCategory.congr_hom (NatTrans.congr_app heq2 b) w₁
        exact h1.trans h2
      -- Build `iso_toS : toS(q(u)) ≅ repS.inv(v(w₁ ≫ pW₁))` via `α` and `repS.unit`.
      let iso_V : ((q ≫ toS ≫ repS.hom).app ⟨b⟩).toFunctor.obj ⟨⟨u⟩⟩ ≅
          (v.app ⟨b⟩).toFunctor.obj ⟨⟨w₁ ≫ pW₁⟩⟩ :=
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp α ⟨b⟩)).app ⟨⟨u⟩⟩) ≪≫
          { hom := homOfEq Vₙ.obj (T := b.unop) hfu
            inv := homOfEq Vₙ.obj (T := b.unop) hfu.symm
            hom_inv_id := Discrete.hom_eq
            inv_hom_id := Discrete.hom_eq }
      let iso_toS : ((toS.app ⟨b⟩).toFunctor.obj ((q.app ⟨b⟩).toFunctor.obj ⟨⟨u⟩⟩)) ≅
          (repS.inv.app ⟨b⟩).toFunctor.obj ((v.app ⟨b⟩).toFunctor.obj ⟨⟨w₁ ≫ pW₁⟩⟩) :=
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp repS.unit ⟨b⟩)).app _) ≪≫
          (repS.inv.app ⟨b⟩).toFunctor.mapIso iso_V
      have ha_cond : aU ≫ 𝒳.atlasStr aB = (w₁ ≫ pW₁) ≫ g₀ := by
        have h1 : aU ≫ 𝒳.atlasStr aB = 𝒳.str ((aB.map.app ⟨b⟩).toFunctor.obj ⟨⟨aU⟩⟩) :=
          (str_atlasMap aU).symm
        have h2 : 𝒳.str ((aB.map.app ⟨b⟩).toFunctor.obj ⟨⟨aU⟩⟩) =
            𝒳.str (((q.app ⟨b⟩).toFunctor.obj ⟨⟨u⟩⟩).fst) := str_eq_of_hom c.iso.hom
        have h3 : 𝒳.str (((q.app ⟨b⟩).toFunctor.obj ⟨⟨u⟩⟩).fst) =
            pt (yoneda.obj S₀) (T := b.unop)
              (((repS.inv.app ⟨b⟩).toFunctor.obj ((v.app ⟨b⟩).toFunctor.obj ⟨⟨w₁ ≫ pW₁⟩⟩)).fst) :=
          hom_eq (yoneda.obj S₀) (T := b.unop) iso_toS.hom.fst
        exact h1.trans (h2.trans (h3.trans (hg₀_app (w₁ ≫ pW₁))))
      let a : b.unop ⟶ A := pullback.lift aU (w₁ ≫ pW₁) ha_cond
      have haA : a ≫ πA = aU := pullback.lift_fst _ _ _
      have haT : a ≫ πT = w₁ ≫ pW₁ := pullback.lift_snd _ _ _
      let m_haA : (ULift.up (Discrete.mk aU) : (schemeStack aB.U).toSchPseudofunctor.obj ⟨b⟩) ⟶
          ⟨⟨a ≫ πA⟩⟩ :=
        homOfEq (yoneda.obj aB.U) (T := b.unop) (M := ⟨⟨aU⟩⟩) (N := ⟨⟨a ≫ πA⟩⟩) haA.symm
      let m_haA_inv : (ULift.up (Discrete.mk (a ≫ πA)) : (schemeStack aB.U).toSchPseudofunctor.obj ⟨b⟩) ⟶
          ⟨⟨aU⟩⟩ :=
        homOfEq (yoneda.obj aB.U) (T := b.unop) (M := ⟨⟨a ≫ πA⟩⟩) (N := ⟨⟨aU⟩⟩) haA
      let m_haT : (ULift.up (Discrete.mk (w₁ ≫ pW₁)) : (schemeStack T).toSchPseudofunctor.obj ⟨b⟩) ⟶
          ⟨⟨a ≫ πT⟩⟩ :=
        homOfEq (yoneda.obj T) (T := b.unop) (M := ⟨⟨w₁ ≫ pW₁⟩⟩) (N := ⟨⟨a ≫ πT⟩⟩) haT.symm
      let m_haT_inv : (ULift.up (Discrete.mk (a ≫ πT)) : (schemeStack T).toSchPseudofunctor.obj ⟨b⟩) ⟶
          ⟨⟨w₁ ≫ pW₁⟩⟩ :=
        homOfEq (yoneda.obj T) (T := b.unop) (M := ⟨⟨a ≫ πT⟩⟩) (N := ⟨⟨w₁ ≫ pW₁⟩⟩) haT
      let iso_q : ((q.app ⟨b⟩).toFunctor.obj ⟨⟨u⟩⟩) ≅ ((zA.app ⟨b⟩).toFunctor.obj ⟨⟨a⟩⟩) := by
        let fstI : ((q.app ⟨b⟩).toFunctor.obj ⟨⟨u⟩⟩).fst ≅
            ((zA.app ⟨b⟩).toFunctor.obj ⟨⟨a⟩⟩).fst :=
          c.iso.symm ≪≫ (aB.map.app ⟨b⟩).toFunctor.mapIso
            { hom := m_haA
              inv := m_haA_inv
              hom_inv_id := Discrete.hom_eq
              inv_hom_id := Discrete.hom_eq }
        let sndI : ((q.app ⟨b⟩).toFunctor.obj ⟨⟨u⟩⟩).snd ≅
            ((zA.app ⟨b⟩).toFunctor.obj ⟨⟨a⟩⟩).snd :=
          { hom := fun i => iso_toS.hom.snd i ≫
              (((repS.inv.app ⟨b⟩).toFunctor.map ((v.app ⟨b⟩).toFunctor.map m_haT)).snd i)
            inv := fun i =>
              (((repS.inv.app ⟨b⟩).toFunctor.map ((v.app ⟨b⟩).toFunctor.map m_haT_inv)).snd i) ≫
                iso_toS.inv.snd i
            hom_inv_id := funext fun _ => Discrete.hom_eq
            inv_hom_id := funext fun _ => Discrete.hom_eq }
        exact CategoricalPullback.mkIso fstI sndI (funext fun _ => Discrete.hom_eq)
      let cRP : CategoricalPullback (q.app ⟨b⟩).toFunctor (zA.app ⟨b⟩).toFunctor :=
        ⟨⟨⟨u⟩⟩, ⟨⟨a⟩⟩, iso_q⟩
      let y : RP.space.obj b := RP.pointOf cRP
      obtain ⟨eRP⟩ := RP.pointOf_eq_iff.mp (RP.pointOf_objOf y)
      have hpX_eq : yonedaEquiv.symm y ≫ pX = yonedaEquiv.symm w₁ ≫ a₁ := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, Category.assoc,
            yonedaEquiv_symm_naturality_right, yonedaEquiv_symm_naturality_right]
          apply congrArg yonedaEquiv.symm
          exact hom_eq Uₙ.obj (T := b.unop) eRP.hom.fst
        · rw [Category.assoc, hpX_comm, yonedaEquiv_symm_naturality_right, Category.assoc,
            ← hpW₁_eq, yonedaEquiv_symm_naturality_right]
          apply congrArg yonedaEquiv.symm
          have h1 : RP.toBase.app b y = a :=
            (RP.toBase_app b y).trans (hom_eq (yoneda.obj A) (T := b.unop) eRP.hom.snd)
          change RP.toBase.app b y ≫ πT = w₁ ≫ pW₁
          rw [h1, haT]
      let l : yoneda.obj b.unop ⟶ Q := pullback.lift (yonedaEquiv.symm y) (yonedaEquiv.symm w₁) hpX_eq
      let zx : Q.obj b := yonedaEquiv l
      have hzx_fst : (pullback.fst pX a₁).app b zx = y := by
        change (pullback.fst pX a₁).app (op b.unop) (yonedaEquiv l) = y
        rw [← yonedaEquiv_comp, pullback.lift_fst]
        exact Equiv.apply_symm_apply _ _
      have hzx_snd : (pullback.snd pX a₁).app b zx = w₁ := by
        change (pullback.snd pX a₁).app (op b.unop) (yonedaEquiv l) = w₁
        rw [← yonedaEquiv_comp, pullback.lift_snd]
        exact Equiv.apply_symm_apply _ _
      refine ⟨(show ULift.{u + 1} (Discrete (Q.obj b)) from ⟨⟨zx⟩⟩), ?_⟩
      -- Transport along `hzx_fst` and `hzx_snd` to compare `EQ_obj b zx` with `c`.
      have heq_aU : pt (yoneda.obj A) (T := b.unop) (RP.objOf ((pullback.fst pX a₁).app b zx)).snd ≫ πA = aU := by
        rw [hzx_fst]
        have h1 : pt (yoneda.obj A) (T := b.unop) (RP.objOf y).snd = a :=
          hom_eq (yoneda.obj A) (T := b.unop) eRP.hom.snd
        rw [h1, haA]
      let m_aU : (ULift.up (Discrete.mk (pt (yoneda.obj A) (T := b.unop)
            (RP.objOf ((pullback.fst pX a₁).app b zx)).snd ≫ πA)) :
            (schemeStack aB.U).toSchPseudofunctor.obj ⟨b⟩) ⟶ c.fst :=
        homOfEq (yoneda.obj aB.U) (T := b.unop)
          (M := ⟨⟨pt (yoneda.obj A) (T := b.unop) (RP.objOf ((pullback.fst pX a₁).app b zx)).snd ≫ πA⟩⟩)
          (N := c.fst) heq_aU
      let m_w₁ : (ULift.up (Discrete.mk ((pullback.snd pX a₁).app b zx)) :
            (schemeStack W₁).toSchPseudofunctor.obj ⟨b⟩) ⟶ c.snd :=
        homOfEq (yoneda.obj W₁) (T := b.unop)
          (M := ⟨⟨(pullback.snd pX a₁).app b zx⟩⟩) (N := c.snd) hzx_snd
      let m_u : (RP.objOf ((pullback.fst pX a₁).app b zx)).fst ⟶
            ⟨⟨uMap.app b ((pullback.snd pX a₁).app b zx)⟩⟩ :=
        homOfEq Uₙ.obj (T := b.unop) (M := (RP.objOf ((pullback.fst pX a₁).app b zx)).fst)
          (N := ⟨⟨uMap.app b ((pullback.snd pX a₁).app b zx)⟩⟩) (hQ_u_eq b zx)
      refine ⟨CategoricalPullback.mkIso
        { hom := m_aU
          inv := homOfEq (yoneda.obj aB.U) (T := b.unop) (M := c.fst)
            (N := ⟨⟨pt (yoneda.obj A) (T := b.unop) (RP.objOf ((pullback.fst pX a₁).app b zx)).snd ≫ πA⟩⟩)
            heq_aU.symm
          hom_inv_id := Discrete.hom_eq
          inv_hom_id := Discrete.hom_eq }
        { hom := m_w₁
          inv := homOfEq (yoneda.obj W₁) (T := b.unop) (M := c.snd)
            (N := ⟨⟨(pullback.snd pX a₁).app b zx⟩⟩) hzx_snd.symm
          hom_inv_id := Discrete.hom_eq
          inv_hom_id := Discrete.hom_eq }
        ?_⟩
      -- Deduce the `w` coherence from `eRP.hom.w` on the first factor.
      have heRPw := congrArg (·.fst) eRP.hom.w
      change ((q.app ⟨b⟩).toFunctor.map eRP.hom.fst).fst ≫
          (c.iso.inv ≫ (aB.map.app ⟨b⟩).toFunctor.map m_haA) =
        (RP.objOf y).iso.hom.fst ≫
          (aB.map.app ⟨b⟩).toFunctor.map (((SchemeMap πA).app ⟨b⟩).toFunctor.map eRP.hom.snd) at heRPw
      have hy_obj : RP.objOf ((pullback.fst pX a₁).app b zx) = RP.objOf y :=
        congrArg RP.objOf hzx_fst
      let eY : RP.objOf ((pullback.fst pX a₁).app b zx) ≅ RP.objOf y := eqToIso hy_obj
      have hzx_w1 : (aB.map.app ⟨b⟩).toFunctor.map m_aU ≫ c.iso.hom =
          (RP.objOf ((pullback.fst pX a₁).app b zx)).iso.inv.fst ≫
            ((q.app ⟨b⟩).toFunctor.map m_u).fst ≫ (β.app ⟨b⟩).toFunctor.map m_w₁ := by
        have hcomp_u : ((q.app ⟨b⟩).toFunctor.map eY.hom.fst).fst ≫
            ((q.app ⟨b⟩).toFunctor.map eRP.hom.fst).fst =
          ((q.app ⟨b⟩).toFunctor.map m_u).fst ≫ (β.app ⟨b⟩).toFunctor.map m_w₁ := by
          have h1 : eY.hom.fst ≫ eRP.hom.fst =
              m_u ≫ ((HodgeAtoms.Stack.ofPresheafHom uMap).app ⟨b⟩).toFunctor.map m_w₁ :=
            Discrete.hom_eq
          have hL : ((q.app ⟨b⟩).toFunctor.map eY.hom.fst).fst ≫
              ((q.app ⟨b⟩).toFunctor.map eRP.hom.fst).fst =
              ((q.app ⟨b⟩).toFunctor.map (eY.hom.fst ≫ eRP.hom.fst)).fst := by
            rw [CategoryTheory.Functor.map_comp]; rfl
          have hR : ((q.app ⟨b⟩).toFunctor.map m_u).fst ≫ (β.app ⟨b⟩).toFunctor.map m_w₁ =
              ((q.app ⟨b⟩).toFunctor.map
                (m_u ≫ ((HodgeAtoms.Stack.ofPresheafHom uMap).app ⟨b⟩).toFunctor.map m_w₁)).fst := by
            rw [CategoryTheory.Functor.map_comp]; rfl
          exact hL.trans ((congrArg (fun k => ((q.app ⟨b⟩).toFunctor.map k).fst) h1).trans hR.symm)
        have hcomp_a : ((SchemeMap πA).app ⟨b⟩).toFunctor.map eY.hom.snd ≫
            ((SchemeMap πA).app ⟨b⟩).toFunctor.map eRP.hom.snd ≫ m_haA_inv = m_aU := Discrete.hom_eq
        have heYw : ((q.app ⟨b⟩).toFunctor.map eY.hom.fst).fst ≫ (RP.objOf y).iso.hom.fst =
            (RP.objOf ((pullback.fst pX a₁).app b zx)).iso.hom.fst ≫
              (aB.map.app ⟨b⟩).toFunctor.map (((SchemeMap πA).app ⟨b⟩).toFunctor.map eY.hom.snd) :=
          congrArg (·.fst) eY.hom.w
        have hih_zx : (RP.objOf ((pullback.fst pX a₁).app b zx)).iso.inv.fst ≫
            (RP.objOf ((pullback.fst pX a₁).app b zx)).iso.hom.fst = 𝟙 _ :=
          congrArg (·.fst) (RP.objOf ((pullback.fst pX a₁).app b zx)).iso.inv_hom_id
        have hhaA : (aB.map.app ⟨b⟩).toFunctor.map m_haA ≫
            (aB.map.app ⟨b⟩).toFunctor.map m_haA_inv = 𝟙 _ := by
          rw [← CategoryTheory.Functor.map_comp]
          have : m_haA ≫ m_haA_inv = 𝟙 _ := Discrete.hom_eq
          rw [this, CategoryTheory.Functor.map_id]
        have hstep : ((q.app ⟨b⟩).toFunctor.map eY.hom.fst).fst ≫
            ((q.app ⟨b⟩).toFunctor.map eRP.hom.fst).fst ≫ c.iso.inv =
            (RP.objOf ((pullback.fst pX a₁).app b zx)).iso.hom.fst ≫
              (aB.map.app ⟨b⟩).toFunctor.map m_aU := by
          calc
            ((q.app ⟨b⟩).toFunctor.map eY.hom.fst).fst ≫
                ((q.app ⟨b⟩).toFunctor.map eRP.hom.fst).fst ≫ c.iso.inv
                = ((q.app ⟨b⟩).toFunctor.map eY.hom.fst).fst ≫
                    (((q.app ⟨b⟩).toFunctor.map eRP.hom.fst).fst ≫ c.iso.inv ≫
                      (aB.map.app ⟨b⟩).toFunctor.map m_haA) ≫
                    (aB.map.app ⟨b⟩).toFunctor.map m_haA_inv := by
              simp only [Category.assoc]
              rw [hhaA]
              erw [Category.comp_id]
            _ = (((q.app ⟨b⟩).toFunctor.map eY.hom.fst).fst ≫ (RP.objOf y).iso.hom.fst) ≫
                    (aB.map.app ⟨b⟩).toFunctor.map (((SchemeMap πA).app ⟨b⟩).toFunctor.map eRP.hom.snd) ≫
                    (aB.map.app ⟨b⟩).toFunctor.map m_haA_inv := by
              rw [heRPw]; simp only [Category.assoc]
            _ = (RP.objOf ((pullback.fst pX a₁).app b zx)).iso.hom.fst ≫
                    (aB.map.app ⟨b⟩).toFunctor.map (((SchemeMap πA).app ⟨b⟩).toFunctor.map eY.hom.snd) ≫
                    (aB.map.app ⟨b⟩).toFunctor.map (((SchemeMap πA).app ⟨b⟩).toFunctor.map eRP.hom.snd) ≫
                    (aB.map.app ⟨b⟩).toFunctor.map m_haA_inv := by
              rw [heYw]; simp only [Category.assoc]
            _ = (RP.objOf ((pullback.fst pX a₁).app b zx)).iso.hom.fst ≫
                    (aB.map.app ⟨b⟩).toFunctor.map m_aU := by
              rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, hcomp_a]
        calc
          (aB.map.app ⟨b⟩).toFunctor.map m_aU ≫ c.iso.hom
              = (RP.objOf ((pullback.fst pX a₁).app b zx)).iso.inv.fst ≫
                  ((RP.objOf ((pullback.fst pX a₁).app b zx)).iso.hom.fst ≫
                    (aB.map.app ⟨b⟩).toFunctor.map m_aU) ≫ c.iso.hom := by
            rw [← Category.assoc, ← Category.assoc, hih_zx, Category.id_comp]
          _ = (RP.objOf ((pullback.fst pX a₁).app b zx)).iso.inv.fst ≫
                  (((q.app ⟨b⟩).toFunctor.map eY.hom.fst).fst ≫
                    ((q.app ⟨b⟩).toFunctor.map eRP.hom.fst).fst ≫ c.iso.inv) ≫ c.iso.hom := by
            rw [← hstep]
          _ = (RP.objOf ((pullback.fst pX a₁).app b zx)).iso.inv.fst ≫
                  (((q.app ⟨b⟩).toFunctor.map eY.hom.fst).fst ≫
                    ((q.app ⟨b⟩).toFunctor.map eRP.hom.fst).fst) := by
            simp only [Category.assoc]
            rw [c.iso.inv_hom_id]
            erw [Category.comp_id]
          _ = _ := by
            rw [hcomp_u]
      change (aB.map.app ⟨b⟩).toFunctor.map m_aU ≫ c.iso.hom =
          ((RP.objOf ((pullback.fst pX a₁).app b zx)).iso.inv.fst ≫
            ((q.app ⟨b⟩).toFunctor.map m_u).fst) ≫ (β.app ⟨b⟩).toFunctor.map m_w₁
      rw [Category.assoc]
      exact hzx_w1
    exact { }
  have hEQ_nat {b b' : Scheme.{u}ᵒᵖ} (w : b ⟶ b') :
      (PQ.map w.toLoc).toFunctor ⋙ EQ b' ≅
        EQ b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} aB.map β w := by
    refine NatIso.ofComponents (fun x => ?_) (fun {_ _} _ => (hCB_thin b' _ _).elim _ _)
    let zx := pt Q (T := b.unop) x
    let y := (pullback.fst pX a₁).app b zx
    let w₁ := (pullback.snd pX a₁).app b zx
    let zx' := Q.map w zx
    let y' := (pullback.fst pX a₁).app b' zx'
    let w₁' := (pullback.snd pX a₁).app b' zx'
    have hy' : y' = RP.space.map w y :=
      ConcreteCategory.congr_hom ((pullback.fst pX a₁).naturality w) zx
    have hw₁' : w₁' = (yoneda.obj W₁).map w w₁ :=
      ConcreteCategory.congr_hom ((pullback.snd pX a₁).naturality w) zx
    let θ : RP.objOf y' ≅ (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} q zA w).obj (RP.objOf y) :=
      eqToIso (congrArg RP.objOf hy') ≪≫ (RP.naturality w).app ⟨⟨y⟩⟩
    have haU' : pt (yoneda.obj A) (T := b'.unop) (RP.objOf y').snd ≫ πA =
        w.unop ≫ pt (yoneda.obj A) (T := b.unop) (RP.objOf y).snd ≫ πA := by
      have hs := hom_eq (yoneda.obj A) (T := b'.unop) θ.hom.snd
      change pt (yoneda.obj A) (T := b'.unop) (RP.objOf y').snd =
        w.unop ≫ pt (yoneda.obj A) (T := b.unop) (RP.objOf y).snd at hs
      rw [hs, Category.assoc]
    let m_aU' : (ULift.up (Discrete.mk (pt (yoneda.obj A) (T := b'.unop) (RP.objOf y').snd ≫ πA)) :
          (schemeStack aB.U).toSchPseudofunctor.obj ⟨b'⟩) ⟶
          ⟨⟨w.unop ≫ pt (yoneda.obj A) (T := b.unop) (RP.objOf y).snd ≫ πA⟩⟩ :=
      homOfEq (yoneda.obj aB.U) (T := b'.unop)
        (M := ⟨⟨pt (yoneda.obj A) (T := b'.unop) (RP.objOf y').snd ≫ πA⟩⟩)
        (N := ⟨⟨w.unop ≫ pt (yoneda.obj A) (T := b.unop) (RP.objOf y).snd ≫ πA⟩⟩) haU'
    let m_w₁' : (ULift.up (Discrete.mk w₁') : (schemeStack W₁).toSchPseudofunctor.obj ⟨b'⟩) ⟶
          ⟨⟨(yoneda.obj W₁).map w w₁⟩⟩ :=
      homOfEq (yoneda.obj W₁) (T := b'.unop) (M := ⟨⟨w₁'⟩⟩) (N := ⟨⟨(yoneda.obj W₁).map w w₁⟩⟩) hw₁'
    let m_ub : (RP.objOf y).fst ⟶ ⟨⟨uMap.app b w₁⟩⟩ :=
      homOfEq Uₙ.obj (T := b.unop) (M := (RP.objOf y).fst) (N := ⟨⟨uMap.app b w₁⟩⟩) (hQ_u_eq b zx)
    let m_ub' : (RP.objOf y').fst ⟶ ⟨⟨uMap.app b' w₁'⟩⟩ :=
      homOfEq Uₙ.obj (T := b'.unop) (M := (RP.objOf y').fst) (N := ⟨⟨uMap.app b' w₁'⟩⟩) (hQ_u_eq b' zx')
    let m_unat : (ULift.up (Discrete.mk (Uₙ.obj.map w (uMap.app b w₁))) :
          (ofAlgSpace Uₙ).toSchPseudofunctor.obj ⟨b'⟩) ⟶ ⟨⟨uMap.app b' (w.unop ≫ w₁)⟩⟩ :=
      homOfEq Uₙ.obj (T := b'.unop) (M := ⟨⟨Uₙ.obj.map w (uMap.app b w₁)⟩⟩)
        (N := ⟨⟨uMap.app b' (w.unop ≫ w₁)⟩⟩)
        (ConcreteCategory.congr_hom (uMap.naturality w) w₁).symm
    refine CategoricalPullback.mkIso
      { hom := m_aU'
        inv := homOfEq (yoneda.obj aB.U) (T := b'.unop)
          (M := ⟨⟨w.unop ≫ pt (yoneda.obj A) (T := b.unop) (RP.objOf y).snd ≫ πA⟩⟩)
          (N := ⟨⟨pt (yoneda.obj A) (T := b'.unop) (RP.objOf y').snd ≫ πA⟩⟩) haU'.symm
        hom_inv_id := Discrete.hom_eq
        inv_hom_id := Discrete.hom_eq }
      { hom := m_w₁'
        inv := homOfEq (yoneda.obj W₁) (T := b'.unop) (M := ⟨⟨(yoneda.obj W₁).map w w₁⟩⟩)
          (N := ⟨⟨w₁'⟩⟩) hw₁'.symm
        hom_inv_id := Discrete.hom_eq
        inv_hom_id := Discrete.hom_eq }
      ?_
    have hθw := congrArg (·.fst) θ.hom.w
    have hmap_q := congrArg (·.fst) (twoFibreProduct_map_obj_iso_hom.{u, u + 1} q zA w (RP.objOf y))
    have hmap_aB := twoFibreProduct_map_obj_iso_hom.{u, u + 1} aB.map β w (EQ_obj b zx)
    have hzAnat : ((zA.naturality w.toLoc).hom.toNatTrans.app (RP.objOf y).snd).fst =
        (aB.map.naturality w.toLoc).hom.toNatTrans.app
          ⟨⟨pt (yoneda.obj A) (T := b.unop) (RP.objOf y).snd ≫ πA⟩⟩ := by
      have h0 : ((zA.naturality w.toLoc).hom.toNatTrans.app (RP.objOf y).snd).fst =
          (zA_fst.naturality w.toLoc).hom.toNatTrans.app (RP.objOf y).snd := rfl
      rw [h0]
      simp only [zA_fst, Pseudofunctor.StrongTrans.comp_naturality_hom_app]
      have h1 : ((SchemeMap πA).naturality w.toLoc).hom.toNatTrans.app (RP.objOf y).snd = 𝟙 _ :=
        Discrete.hom_eq
      change (aB.map.app ⟨b'⟩).toFunctor.map
          (((SchemeMap πA).naturality w.toLoc).hom.toNatTrans.app (RP.objOf y).snd) ≫
          (aB.map.naturality w.toLoc).hom.toNatTrans.app _ = _
      rw [h1, CategoryTheory.Functor.map_id, Category.id_comp]
      rfl
    have hβnat : (β.naturality w.toLoc).inv.toNatTrans.app ⟨⟨w₁⟩⟩ =
        ((q.naturality w.toLoc).inv.toNatTrans.app ⟨⟨uMap.app b w₁⟩⟩).fst ≫
          ((q.app ⟨b'⟩).toFunctor.map m_unat).fst := by
      simp only [β, Pseudofunctor.StrongTrans.comp_naturality_inv_app]
      have h1 : (((HodgeAtoms.Stack.ofPresheafHom uMap).naturality w.toLoc).inv.toNatTrans.app ⟨⟨w₁⟩⟩) =
          m_unat := Discrete.hom_eq
      change (𝟙 _ ≫ ((q.naturality w.toLoc).inv.toNatTrans.app ⟨⟨uMap.app b w₁⟩⟩).fst) ≫
          ((q.app ⟨b'⟩).toFunctor.map
            (((HodgeAtoms.Stack.ofPresheafHom uMap).naturality w.toLoc).inv.toNatTrans.app ⟨⟨w₁⟩⟩)).fst = _
      rw [h1, Category.id_comp]
    have hθinv : ((q.app ⟨b'⟩).toFunctor.map θ.hom.fst).fst ≫
        ((q.naturality w.toLoc).hom.toNatTrans.app (RP.objOf y).fst).fst ≫
        (B.toSchPseudofunctor.map w.toLoc).toFunctor.map (RP.objOf y).iso.hom.fst ≫
        ((zA.naturality w.toLoc).inv.toNatTrans.app (RP.objOf y).snd).fst =
      (RP.objOf y').iso.hom.fst ≫ (aB.map.app ⟨b'⟩).toFunctor.map m_aU' := by
      have hsd : ((zA.app ⟨b'⟩).toFunctor.map θ.hom.snd).fst =
          (aB.map.app ⟨b'⟩).toFunctor.map m_aU' := by
        have : ((SchemeMap πA).app ⟨b'⟩).toFunctor.map θ.hom.snd = m_aU' := Discrete.hom_eq
        exact congrArg (aB.map.app ⟨b'⟩).toFunctor.map this
      exact (congrArg (((q.app ⟨b'⟩).toFunctor.map θ.hom.fst).fst ≫ ·) hmap_q).symm.trans
        (hθw.trans (congrArg ((RP.objOf y').iso.hom.fst ≫ ·) hsd))
    have hqnat_u : (B.toSchPseudofunctor.map w.toLoc).toFunctor.map ((q.app ⟨b⟩).toFunctor.map m_ub).fst ≫
        ((q.naturality w.toLoc).inv.toNatTrans.app ⟨⟨uMap.app b w₁⟩⟩).fst =
        ((q.naturality w.toLoc).inv.toNatTrans.app (RP.objOf y).fst).fst ≫
        ((q.app ⟨b'⟩).toFunctor.map
          (((ofAlgSpace Uₙ).toSchPseudofunctor.map w.toLoc).toFunctor.map m_ub)).fst :=
      congrArg (·.fst) ((q.naturality w.toLoc).inv.toNatTrans.naturality m_ub)
    have hqnat_hi : ((q.naturality w.toLoc).hom.toNatTrans.app (RP.objOf y).fst).fst ≫
        ((q.naturality w.toLoc).inv.toNatTrans.app (RP.objOf y).fst).fst = 𝟙 _ :=
      congrArg (fun m => (m.toNatTrans.app (RP.objOf y).fst).fst) (q.naturality w.toLoc).hom_inv_id
    have hzAnat_ih : ((zA.naturality w.toLoc).inv.toNatTrans.app (RP.objOf y).snd).fst ≫
        ((zA.naturality w.toLoc).hom.toNatTrans.app (RP.objOf y).snd).fst = 𝟙 _ :=
      congrArg (fun m => (m.toNatTrans.app (RP.objOf y).snd).fst) (zA.naturality w.toLoc).inv_hom_id
    have hRP_hi : (RP.objOf y).iso.hom.fst ≫ (RP.objOf y).iso.inv.fst = 𝟙 _ :=
      congrArg (·.fst) (RP.objOf y).iso.hom_inv_id
    have hRP'_ih : (RP.objOf y').iso.inv.fst ≫ (RP.objOf y').iso.hom.fst = 𝟙 _ :=
      congrArg (·.fst) (RP.objOf y').iso.inv_hom_id
    have hu_eq : θ.hom.fst ≫
        ((ofAlgSpace Uₙ).toSchPseudofunctor.map w.toLoc).toFunctor.map m_ub ≫ m_unat =
        m_ub' ≫ ((HodgeAtoms.Stack.ofPresheafHom uMap).app ⟨b'⟩).toFunctor.map m_w₁' :=
      Discrete.hom_eq
    change (aB.map.app ⟨b'⟩).toFunctor.map m_aU' ≫
        (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} aB.map β w).obj (EQ_obj b zx)).iso.hom) =
      ((EQ_obj b' zx').iso.hom) ≫ (β.app ⟨b'⟩).toFunctor.map m_w₁'
    erw [hmap_aB]
    rw [hβnat, ← hzAnat]
    change (aB.map.app ⟨b'⟩).toFunctor.map m_aU' ≫
        ((zA.naturality w.toLoc).hom.toNatTrans.app (RP.objOf y).snd).fst ≫
        (B.toSchPseudofunctor.map w.toLoc).toFunctor.map
          ((RP.objOf y).iso.inv.fst ≫ ((q.app ⟨b⟩).toFunctor.map m_ub).fst) ≫
        (((q.naturality w.toLoc).inv.toNatTrans.app ⟨⟨uMap.app b w₁⟩⟩).fst ≫
          ((q.app ⟨b'⟩).toFunctor.map m_unat).fst) =
      ((RP.objOf y').iso.inv.fst ≫ ((q.app ⟨b'⟩).toFunctor.map m_ub').fst) ≫
        (β.app ⟨b'⟩).toFunctor.map m_w₁'
    simp only [CategoryTheory.Functor.map_comp, Category.assoc]
    calc
      _ = (RP.objOf y').iso.inv.fst ≫
            ((RP.objOf y').iso.hom.fst ≫ (aB.map.app ⟨b'⟩).toFunctor.map m_aU') ≫
            ((zA.naturality w.toLoc).hom.toNatTrans.app (RP.objOf y).snd).fst ≫
            (B.toSchPseudofunctor.map w.toLoc).toFunctor.map (RP.objOf y).iso.inv.fst ≫
            (B.toSchPseudofunctor.map w.toLoc).toFunctor.map (((q.app ⟨b⟩).toFunctor.map m_ub).fst) ≫
            ((q.naturality w.toLoc).inv.toNatTrans.app ⟨⟨uMap.app b w₁⟩⟩).fst ≫
            ((q.app ⟨b'⟩).toFunctor.map m_unat).fst := by
        erw [← Category.assoc (RP.objOf y').iso.inv.fst, ← Category.assoc (RP.objOf y').iso.inv.fst,
          hRP'_ih, Category.id_comp]
      _ = (RP.objOf y').iso.inv.fst ≫
            (((q.app ⟨b'⟩).toFunctor.map θ.hom.fst).fst ≫
              ((q.naturality w.toLoc).hom.toNatTrans.app (RP.objOf y).fst).fst ≫
              (B.toSchPseudofunctor.map w.toLoc).toFunctor.map (RP.objOf y).iso.hom.fst ≫
              ((zA.naturality w.toLoc).inv.toNatTrans.app (RP.objOf y).snd).fst) ≫
            ((zA.naturality w.toLoc).hom.toNatTrans.app (RP.objOf y).snd).fst ≫
            (B.toSchPseudofunctor.map w.toLoc).toFunctor.map (RP.objOf y).iso.inv.fst ≫
            (B.toSchPseudofunctor.map w.toLoc).toFunctor.map (((q.app ⟨b⟩).toFunctor.map m_ub).fst) ≫
            ((q.naturality w.toLoc).inv.toNatTrans.app ⟨⟨uMap.app b w₁⟩⟩).fst ≫
            ((q.app ⟨b'⟩).toFunctor.map m_unat).fst := by
        rw [← hθinv]
      _ = (RP.objOf y').iso.inv.fst ≫
            ((q.app ⟨b'⟩).toFunctor.map θ.hom.fst).fst ≫
            ((q.naturality w.toLoc).hom.toNatTrans.app (RP.objOf y).fst).fst ≫
            ((B.toSchPseudofunctor.map w.toLoc).toFunctor.map (((q.app ⟨b⟩).toFunctor.map m_ub).fst) ≫
              ((q.naturality w.toLoc).inv.toNatTrans.app ⟨⟨uMap.app b w₁⟩⟩).fst) ≫
            ((q.app ⟨b'⟩).toFunctor.map m_unat).fst := by
        simp only [Category.assoc]
        rw [← Category.assoc ((zA.naturality w.toLoc).inv.toNatTrans.app _).fst, hzAnat_ih,
          Category.id_comp, ← Category.assoc ((B.toSchPseudofunctor.map w.toLoc).toFunctor.map _),
          ← CategoryTheory.Functor.map_comp, hRP_hi, CategoryTheory.Functor.map_id, Category.id_comp]
      _ = (RP.objOf y').iso.inv.fst ≫
            ((q.app ⟨b'⟩).toFunctor.map θ.hom.fst).fst ≫
            ((q.naturality w.toLoc).hom.toNatTrans.app (RP.objOf y).fst).fst ≫
            (((q.naturality w.toLoc).inv.toNatTrans.app (RP.objOf y).fst).fst ≫
              ((q.app ⟨b'⟩).toFunctor.map
                (((ofAlgSpace Uₙ).toSchPseudofunctor.map w.toLoc).toFunctor.map m_ub)).fst) ≫
            ((q.app ⟨b'⟩).toFunctor.map m_unat).fst := by
        rw [hqnat_u]
      _ = (RP.objOf y').iso.inv.fst ≫
            ((q.app ⟨b'⟩).toFunctor.map θ.hom.fst).fst ≫
            ((q.app ⟨b'⟩).toFunctor.map
              (((ofAlgSpace Uₙ).toSchPseudofunctor.map w.toLoc).toFunctor.map m_ub)).fst ≫
            ((q.app ⟨b'⟩).toFunctor.map m_unat).fst := by
        simp only [Category.assoc]
        rw [← Category.assoc ((q.naturality w.toLoc).hom.toNatTrans.app _).fst, hqnat_hi,
          Category.id_comp]
      _ = _ := by
        have hcomp : ((q.app ⟨b'⟩).toFunctor.map θ.hom.fst).fst ≫
            ((q.app ⟨b'⟩).toFunctor.map
              (((ofAlgSpace Uₙ).toSchPseudofunctor.map w.toLoc).toFunctor.map m_ub)).fst ≫
            ((q.app ⟨b'⟩).toFunctor.map m_unat).fst =
            ((q.app ⟨b'⟩).toFunctor.map m_ub').fst ≫ (β.app ⟨b'⟩).toFunctor.map m_w₁' := by
          have hL : ((q.app ⟨b'⟩).toFunctor.map θ.hom.fst).fst ≫
              ((q.app ⟨b'⟩).toFunctor.map
                (((ofAlgSpace Uₙ).toSchPseudofunctor.map w.toLoc).toFunctor.map m_ub)).fst ≫
              ((q.app ⟨b'⟩).toFunctor.map m_unat).fst =
              ((q.app ⟨b'⟩).toFunctor.map (θ.hom.fst ≫
                ((ofAlgSpace Uₙ).toSchPseudofunctor.map w.toLoc).toFunctor.map m_ub ≫ m_unat)).fst := by
            rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]; rfl
          have hR : ((q.app ⟨b'⟩).toFunctor.map m_ub').fst ≫ (β.app ⟨b'⟩).toFunctor.map m_w₁' =
              ((q.app ⟨b'⟩).toFunctor.map
                (m_ub' ≫ ((HodgeAtoms.Stack.ofPresheafHom uMap).app ⟨b'⟩).toFunctor.map m_w₁')).fst := by
            rw [CategoryTheory.Functor.map_comp]; rfl
          exact hL.trans ((congrArg (fun k => ((q.app ⟨b'⟩).toFunctor.map k).fst) hu_eq).trans hR.symm)
        rw [hcomp]
  let RQ : SpaceRep aB.map β := ⟨Q, hQ, EQ, hEQ_equiv, hEQ_nat⟩
  have hRQ_base : RQ.toBase = pullback.snd pX a₁ := by
    ext b x
    exact RQ.toBase_app b x
  obtain ⟨e₁, he₁⟩ := space_representation_iso_over_base R₁ RQ
  obtain ⟨e₂, he₂⟩ := space_representation_iso_over_base R₂ RQ
  have hPullSm : HoldsViaSome @Smooth (pullback.snd pX a₁) := by
    rw [← hRQ_base]
    exact holdsViaSome_of_iso_over e₁ he₁ hR₁Sm
  have hPullSurj : HoldsViaSome @Surjective (pullback.snd pX a₁) := by
    rw [← hRQ_base]
    exact holdsViaSome_of_iso_over e₂ he₂ hR₂Surj
  exact holdsViaSome_smooth_of_pullback_atlas_cover hX RP.isAlgebraicSpace
    (pullback.snd f v₀) pX (RP.toBase ≫ yoneda.map πT) hpX_comm hP_toT_sm π₁
    hPullSm hPullSurj

end HodgeAtoms.Stack
