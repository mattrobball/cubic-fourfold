module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.restriction_map_to_space
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_point_space_presentation
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_point_local_lift
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space.api
import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas.is_algebraic_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.repEtale_to_repSmooth
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_modification_ofAlgSpace
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import StacksFrontier.AlgebraicGeometry.Stacks.PresheafFibredCategoryHomGluing
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition.homOfStrongTrans_app
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas.atlas_pullback_smooth_surj
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_every_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.etale_atlas_hom_ext
import TauCeti.CategoryTheory.Sites.Descent.Yoneda
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack.StacksBridge

universe u

/-- Existence half of the reverse comparison for maps to a space: a natural family of
sections over the big site extends to a morphism of stacks to the discrete stack of
the space. Step of
`def.stack_layer.stacks_bridge.stack_map_to_space_restriction_full`. -/
@[blueprint "def.stack_layer.stacks_bridge.stack_map_to_space_extend"]
theorem exists_stackHom_of_sect_map {S : Scheme.{u}}
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hS : B.Contains S) (X : StackOver S)
    (A : SmoothAtlas X.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
    (π : EtalePresentation R.space) (hAU : B.Contains A.U) (hπU : B.Contains π.U)
    (M : Over (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj S))
    (sect : ∀ a : ToBigFppfObj B S hS X,
      (spaceRestriction B S hS M.left.obj M.hom.hom).toFunctor.obj (op a.base))
    (hsect_map : ∀ {a b : ToBigFppfObj B S hS X} (m : a ⟶ b),
      sect a = (spaceRestriction B S hS M.left.obj M.hom.hom).toFunctor.map
        m.base.op (sect b)) :
    ∃ p : StackOver.Hom X (StackOver.ofAlgSpace M),
      ∀ a : ToBigFppfObj B S hS X, (sect a).1 =
        pt M.left.obj ((p.left.app (.mk (op a.base.left.obj))).toFunctor.obj a.fiber) := by
  have hYalg : IsAlgebraicStack (StackOver.ofAlgSpace M).X := by
    obtain ⟨U, p, hpE, hpS⟩ := algebraicSpace_hasEtaleAtlas M.left
    exact SmoothAtlas.isAlgebraicStack _ ⟨U, p, repEtale_to_repSmooth p hpE, hpS⟩
  have hatlas_iso : ∀ {T : Scheme.{u}} (s : T ⟶ A.U),
      ((X.X.toSchPseudofunctor.map s.op.toLoc).toFunctor.obj
        ((A.map.app (.mk (op A.U))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩))) ≅
      ((A.map.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) := by
    intro T s
    have h := (Cat.Hom.toNatIso (A.map.naturality s.op.toLoc)).app
      (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩)
    refine h.symm ≪≫ eqToIso (congrArg ((A.map.app (.mk (op T))).toFunctor.obj) ?_)
    apply pt_injective
    show pt (yoneda.obj A.U)
        (((CategoryTheory.Pseudofunctor.ofPresheaf (yoneda.obj A.U)).map
          s.op.toLoc).toFunctor.obj
            (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩)) = s
    rw [pt_map (yoneda.obj A.U) s (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩)]
    have hpt : pt (yoneda.obj A.U)
        (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩) = 𝟙 A.U := rfl
    rw [hpt]
    simp
  have hstr_atlas : ∀ {T : Scheme.{u}} (s : T ⟶ A.U),
      X.str ((A.map.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) = s ≫ X.atlasStr A := by
    intro T s
    calc X.str ((A.map.app (.mk (op T))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))
        = X.str ((X.X.toSchPseudofunctor.map s.op.toLoc).toFunctor.obj
            ((A.map.app (.mk (op A.U))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩))) :=
          hom_eq (yoneda.obj S)
            ((X.toBase.app (.mk (op T))).toFunctor.map (hatlas_iso s).inv)
      _ = s ≫ X.atlasStr A := str_pullback X s _
  let atlasObj : ∀ {V : Scheme.{u}}, B.Contains V → (V ⟶ A.U) → ToBigFppfObj B S hS X :=
    fun {V} hV s => ⟨⟨Stacks.AlgebraicGeometry.siteObject B S hS hV (s ≫ X.atlasStr A),
      (A.map.app (.mk (op V))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (V ⟶ A.U)) from ⟨⟨s⟩⟩)⟩, hstr_atlas s⟩
  set aU : ToBigFppfObj B S hS X := atlasObj hAU (𝟙 A.U) with haUdef
  set sU : M.left.obj.obj (op A.U) := (sect aU).1 with hsUdef
  have hsUstr : M.hom.hom.app (op A.U) sU = X.atlasStr A := by
    have h := (mem_spaceRestriction_iff B S hS M.left.obj M.hom.hom (op aU.base)
      (sect aU).1).1 (sect aU).2
    exact h.trans (Category.id_comp _)
  have hsect_atlas : ∀ {V : Scheme.{u}} (hV : B.Contains V) (s : V ⟶ A.U),
      (sect (atlasObj hV s)).1 = M.left.obj.map s.op sU := by
    intro V hV s
    let mbase : (Stacks.AlgebraicGeometry.siteObject B S hS hV (s ≫ X.atlasStr A)) ⟶
        (Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝟙 A.U ≫ X.atlasStr A)) :=
      Over.homMk (ObjectProperty.homMk s) (by
        apply ObjectProperty.hom_ext
        show s ≫ (𝟙 A.U ≫ X.atlasStr A) = (s ≫ X.atlasStr A) ≫ 𝟙 S
        simp only [Category.id_comp, Category.comp_id])
    let m : atlasObj hV s ⟶ aU :=
      show ToBigFppfHom (atlasObj hV s) aU from ⟨mbase, (hatlas_iso s).inv⟩
    have h := congrArg Subtype.val (hsect_map m)
    exact h
  set φU : yoneda.obj A.U ⟶ M.left.obj := yonedaEquiv.symm sU with hφUdef
  set ψ : (schemeStack A.U).toSchPseudofunctor.StrongTrans
      (StackOver.ofAlgSpace M).X.toSchPseudofunctor := ofPresheafHom φU with hψdef
  have hψpt' : ∀ {T : Scheme.{u}}
      (a : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))),
      pt M.left.obj ((ψ.app (.mk (op T))).toFunctor.obj a) =
        M.left.obj.map (pt (yoneda.obj A.U) a).op sU := by
    intro T a
    exact yonedaEquiv_symm_app_apply sU (op T) (pt (yoneda.obj A.U) a)
  have hψpt : ∀ {T : Scheme.{u}} (s : T ⟶ A.U),
      pt M.left.obj ((ψ.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) =
        M.left.obj.map s.op sU := by
    intro T s
    exact hψpt' (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)
  have hψstr : ∀ (T : Scheme.{u}) (h : T ⟶ A.U),
      (StackOver.ofAlgSpace M).str ((ψ.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h⟩⟩)) = h ≫ X.atlasStr A := by
    intro T h
    have h1 : (StackOver.ofAlgSpace M).str ((ψ.app (.mk (op T))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨h⟩⟩)) =
        M.hom.hom.app (op T) (M.left.obj.map h.op sU) :=
      (StackOver.ofAlgSpace_str M _).trans (congrArg _ (hψpt h))
    have h2 := M.hom.hom.naturality_apply h.op sU
    rw [hsUstr] at h2
    exact h1.trans h2
  have hπeq : ∀ r : R.space.obj (op π.U),
      M.left.obj.map (R.toSource.app (op π.U) r).op sU =
        M.left.obj.map (R.toBase.app (op π.U) r).op sU := by
    intro r
    set s₁ : π.U ⟶ A.U := R.toSource.app (op π.U) r with hs₁def
    set s₂ : π.U ⟶ A.U := R.toBase.app (op π.U) r with hs₂def
    have hf : (R.objOf r).fst =
        (show ULift.{u + 1} (Discrete (π.U ⟶ A.U)) from ⟨⟨s₁⟩⟩) :=
      pt_injective (R.toSource_app (op π.U) r).symm
    have hsnd : (R.objOf r).snd =
        (show ULift.{u + 1} (Discrete (π.U ⟶ A.U)) from ⟨⟨s₂⟩⟩) :=
      pt_injective (R.toBase_app (op π.U) r).symm
    let E : ((A.map.app (.mk (op π.U))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (π.U ⟶ A.U)) from ⟨⟨s₁⟩⟩)) ≅
        ((A.map.app (.mk (op π.U))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (π.U ⟶ A.U)) from ⟨⟨s₂⟩⟩)) :=
      eqToIso (congrArg ((A.map.app (.mk (op π.U))).toFunctor.obj) hf.symm) ≪≫
        (R.objOf r).iso ≪≫
        eqToIso (congrArg ((A.map.app (.mk (op π.U))).toFunctor.obj) hsnd)
    have hstr : s₁ ≫ X.atlasStr A = s₂ ≫ X.atlasStr A := by
      have h' : X.str ((A.map.app (.mk (op π.U))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (π.U ⟶ A.U)) from ⟨⟨s₁⟩⟩)) =
          X.str ((A.map.app (.mk (op π.U))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (π.U ⟶ A.U)) from ⟨⟨s₂⟩⟩)) :=
        hom_eq (yoneda.obj S) ((X.toBase.app (.mk (op π.U))).toFunctor.map E.hom)
      rw [hstr_atlas s₁, hstr_atlas s₂] at h'
      exact h'
    let mbase : (Stacks.AlgebraicGeometry.siteObject B S hS hπU (s₁ ≫ X.atlasStr A)) ⟶
        (Stacks.AlgebraicGeometry.siteObject B S hS hπU (s₂ ≫ X.atlasStr A)) :=
      Over.homMk (ObjectProperty.homMk (𝟙 π.U)) (by
        apply ObjectProperty.hom_ext
        show (𝟙 π.U) ≫ (s₂ ≫ X.atlasStr A) = (s₁ ≫ X.atlasStr A) ≫ 𝟙 S
        simp only [Category.id_comp, Category.comp_id]
        exact hstr.symm)
    let m : atlasObj hπU s₁ ⟶ atlasObj hπU s₂ :=
      show ToBigFppfHom (atlasObj hπU s₁) (atlasObj hπU s₂) from
        ⟨mbase, E.hom ≫ ((Cat.Hom.toNatIso
          (X.X.toSchPseudofunctor.mapId (.mk (op π.U)))).app _).inv⟩
    have h2 : (sect (atlasObj hπU s₁)).1 =
        M.left.obj.map (𝟙 π.U).op (sect (atlasObj hπU s₂)).1 :=
      congrArg Subtype.val (hsect_map m)
    rw [hsect_atlas hπU s₁, hsect_atlas hπU s₂] at h2
    simpa using h2
  have hαβ : R.toSource ≫ φU = R.toBase ≫ φU := by
    apply etaleAtlas_hom_ext π.isEtaleAtlas M.left.property.isSheaf
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, yonedaEquiv_comp]
    show φU.app (op π.U) (R.toSource.app (op π.U) (yonedaEquiv π.a)) =
      φU.app (op π.U) (R.toBase.app (op π.U) (yonedaEquiv π.a))
    exact (yonedaEquiv_symm_app_apply sU (op π.U)
      (R.toSource.app (op π.U) (yonedaEquiv π.a))).trans
      ((hπeq (yonedaEquiv π.a)).trans (yonedaEquiv_symm_app_apply sU (op π.U)
        (R.toBase.app (op π.U) (yonedaEquiv π.a))).symm)
  have hθpt : ∀ {T : Scheme.{u}}
      {a b : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))},
      ((A.map.app (.mk (op T))).toFunctor.obj a ≅
        (A.map.app (.mk (op T))).toFunctor.obj b) →
      pt M.left.obj ((ψ.app (.mk (op T))).toFunctor.obj a) =
        pt M.left.obj ((ψ.app (.mk (op T))).toFunctor.obj b) := by
    intro T a b e
    let c : CategoryTheory.Limits.CategoricalPullback (A.map.app (.mk (op T))).toFunctor
        (A.map.app (.mk (op T))).toFunctor := ⟨a, b, e⟩
    have hsrc : R.toSource.app (op T) (R.pointOf c) = pt (yoneda.obj A.U) a := by
      obtain ⟨δ⟩ : Nonempty (R.objOf (R.pointOf c) ≅ c) :=
        (R.pointOf_eq_iff).1 (R.pointOf_objOf (R.pointOf c))
      rw [R.toSource_app]
      exact Pseudofunctor.ofPresheaf.eq_of_hom δ.hom.fst
    have hbase : R.toBase.app (op T) (R.pointOf c) = pt (yoneda.obj A.U) b := by
      obtain ⟨δ⟩ : Nonempty (R.objOf (R.pointOf c) ≅ c) :=
        (R.pointOf_eq_iff).1 (R.pointOf_objOf (R.pointOf c))
      rw [R.toBase_app]
      exact Pseudofunctor.ofPresheaf.eq_of_hom δ.hom.snd
    have hα := congrArg (fun φ : R.space ⟶ M.left.obj =>
      φ.app (op T) (R.pointOf c)) hαβ
    simp only [NatTrans.comp_app, types_comp_apply] at hα
    rw [hsrc, hbase] at hα
    rw [hψpt' a, hψpt' b]
    exact (yonedaEquiv_symm_app_apply sU (op T) (pt (yoneda.obj A.U) a)).symm.trans
      (hα.trans (yonedaEquiv_symm_app_apply sU (op T) (pt (yoneda.obj A.U) b)))
  let θ : ∀ {T : Scheme.{u}}
      {a b : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))},
      ((A.map.app (.mk (op T))).toFunctor.obj a ≅
        (A.map.app (.mk (op T))).toFunctor.obj b) →
      ((ψ.app (.mk (op T))).toFunctor.obj a ≅
        (ψ.app (.mk (op T))).toFunctor.obj b) :=
    fun e => eqToIso (pt_injective (hθpt e))
  have hθnat : ∀ {T' T : Scheme.{u}} (fmap : T' ⟶ T)
      {a b : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))}
      (e : (A.map.app (.mk (op T))).toFunctor.obj a ≅
        (A.map.app (.mk (op T))).toFunctor.obj b),
      ((Cat.Hom.toNatIso (ψ.naturality fmap.op.toLoc)).app a).hom ≫
          ((StackOver.ofAlgSpace M).X.toSchPseudofunctor.map
            fmap.op.toLoc).toFunctor.map (θ e).hom =
        (θ ((Cat.Hom.toNatIso (A.map.naturality fmap.op.toLoc)).app a ≪≫
            ((X.X.toSchPseudofunctor.map fmap.op.toLoc).toFunctor.mapIso e) ≪≫
            ((Cat.Hom.toNatIso (A.map.naturality fmap.op.toLoc)).app b).symm)).hom ≫
          ((Cat.Hom.toNatIso (ψ.naturality fmap.op.toLoc)).app b).hom := by
    intro T' T fmap a b e
    have hsub : Subsingleton
        ((((schemeStack A.U).toSchPseudofunctor.map fmap.op.toLoc ≫
            ψ.app (.mk (op T'))).toFunctor.obj a) ⟶
          (((StackOver.ofAlgSpace M).X.toSchPseudofunctor.map fmap.op.toLoc).toFunctor.obj
            ((ψ.app (.mk (op T))).toFunctor.obj b))) :=
      inferInstanceAs (Subsingleton
        ((show ULift.{u + 1} (Discrete (M.left.obj.obj (op T'))) from _).down ⟶
          (show ULift.{u + 1} (Discrete (M.left.obj.obj (op T'))) from _).down))
    exact Subsingleton.elim _ _
  have hθcoc : ∀ {T : Scheme.{u}}
      {a b c : (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T))}
      (e₁ : (A.map.app (.mk (op T))).toFunctor.obj a ≅
        (A.map.app (.mk (op T))).toFunctor.obj b)
      (e₂ : (A.map.app (.mk (op T))).toFunctor.obj b ≅
        (A.map.app (.mk (op T))).toFunctor.obj c),
      θ (e₁ ≪≫ e₂) = θ e₁ ≪≫ θ e₂ := by
    intro T a b c e₁ e₂
    apply Iso.ext
    have hsub : Subsingleton
        (((ψ.app (.mk (op T))).toFunctor.obj a) ⟶
          ((ψ.app (.mk (op T))).toFunctor.obj c)) :=
      inferInstanceAs (Subsingleton
        ((show ULift.{u + 1} (Discrete (M.left.obj.obj (op T))) from _).down ⟶
          (show ULift.{u + 1} (Discrete (M.left.obj.obj (op T))) from _).down))
    exact Subsingleton.elim _ _
  obtain ⟨p, η, hηiso, hηθ⟩ :=
    exists_hom_of_atlasDescent_toStack A hYalg ψ hψstr θ hθnat hθcoc
  have hp_atlas_pt : ∀ {T : Scheme.{u}} (s : T ⟶ A.U),
      pt M.left.obj ((p.left.app (.mk (op T))).toFunctor.obj
        ((A.map.app (.mk (op T))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))) =
        M.left.obj.map s.op sU := by
    intro T s
    have hη := hom_eq M.left.obj ((η.app (.mk (op T))).toNatTrans.app
      (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))
    exact hη.trans (hψpt s)
  have hpt_pullback : ∀ (r : X.X.toSchPseudofunctor.StrongTrans
        (StackOver.ofAlgSpace M).X.toSchPseudofunctor) {T V : Scheme.{u}} (σ : V ⟶ T)
      (x : X.X.toSchPseudofunctor.obj (.mk (op T))),
      pt M.left.obj ((r.app (.mk (op V))).toFunctor.obj
          ((X.X.toSchPseudofunctor.map σ.op.toLoc).toFunctor.obj x)) =
        M.left.obj.map σ.op (pt M.left.obj ((r.app (.mk (op T))).toFunctor.obj x)) := by
    intro r T V σ x
    have hnat := (Cat.Hom.toNatIso (r.naturality σ.op.toLoc)).app x
    exact (hom_eq M.left.obj hnat.hom).trans (pt_map M.left.obj σ _)
  have hpt_iso : ∀ (r : X.X.toSchPseudofunctor.StrongTrans
        (StackOver.ofAlgSpace M).X.toSchPseudofunctor) {T : Scheme.{u}}
      {x y : X.X.toSchPseudofunctor.obj (.mk (op T))} (e : x ≅ y),
      pt M.left.obj ((r.app (.mk (op T))).toFunctor.obj x) =
        pt M.left.obj ((r.app (.mk (op T))).toFunctor.obj y) := by
    intro r T x y e
    exact hom_eq M.left.obj ((r.app (.mk (op T))).toFunctor.map e.hom)
  have hM : Presheaf.IsSheaf Scheme.fppfTopology M.left.obj := M.left.property.isSheaf
  have heq_of_cover : ∀ {T V : Scheme.{u}} (σ : V ⟶ T), Etale σ → Surjective σ →
      ∀ {s₁ s₂ : M.left.obj.obj (op T)},
        M.left.obj.map σ.op s₁ = M.left.obj.map σ.op s₂ → s₁ = s₂ := by
    intro T V σ hEt hSur s₁ s₂ h
    haveI := hEt
    haveI := hSur
    have hcov : Presieve.ofArrows (fun _ : PUnit.{u + 1} => V) (fun _ => σ) ∈
        Scheme.fppfPrecoverage T := by
      rw [Presieve.ofArrows_pUnit]
      exact Scheme.Hom.singleton_mem_fppfPrecoverage σ
    have hsep := (((isSheaf_iff_isSheaf_of_type Scheme.fppfTopology M.left.obj).1
      hM).isSeparated _ (Precoverage.generate_mem_toGrothendieck hcov))
    exact (Presieve.isSeparatedFor_iff_generate.2 hsep).ext (by
      rintro _ _ ⟨i⟩; exact h)
  have hfinal : ∀ a : ToBigFppfObj B S hS X, (sect a).1 =
      pt M.left.obj ((p.left.app (.mk (op a.base.left.obj))).toFunctor.obj a.fiber) := by
    intro a
    have hT : B.Contains a.base.left.obj := a.base.left.2
    let t : (schemeStack a.base.left.obj).toSchPseudofunctor.StrongTrans
        X.X.toSchPseudofunctor :=
      pointTrans X.X.toSchPseudofunctor a.base.left.obj a.fiber
    obtain ⟨cov, e, s, hcov, heEt, heSur, ⟨φ⟩⟩ :=
      exists_etale_local_lift_atlas B A hT t
    have hφ : ((X.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj a.fiber) ≅
        ((A.map.app (.mk (op cov))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (cov ⟶ A.U)) from ⟨⟨s⟩⟩)) := φ
    let â : ToBigFppfObj B S hS X :=
      ⟨⟨Stacks.AlgebraicGeometry.siteObject B S hS hcov (e ≫ a.base.hom.hom),
        (X.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj a.fiber⟩,
        (str_pullback X e a.fiber).trans (congrArg (e ≫ ·) a.str_eq)⟩
    let m1base : â.base ⟶ a.base :=
      Over.homMk (ObjectProperty.homMk e) (by
        apply ObjectProperty.hom_ext
        show e ≫ a.base.hom.hom = e ≫ a.base.hom.hom
        exact rfl)
    let m1 : â ⟶ a := show ToBigFppfHom â a from ⟨m1base, 𝟙 _⟩
    have hstrφ : e ≫ a.base.hom.hom = s ≫ X.atlasStr A := by
      have h' : X.str ((X.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj a.fiber) =
          X.str ((A.map.app (.mk (op cov))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (cov ⟶ A.U)) from ⟨⟨s⟩⟩)) :=
        hom_eq (yoneda.obj S) ((X.toBase.app (.mk (op cov))).toFunctor.map hφ.hom)
      rw [str_pullback X e a.fiber, a.str_eq, hstr_atlas s] at h'
      exact h'
    let m2base : â.base ⟶ (atlasObj hcov s).base :=
      Over.homMk (ObjectProperty.homMk (𝟙 cov)) (by
        apply ObjectProperty.hom_ext
        show (𝟙 cov) ≫ (s ≫ X.atlasStr A) = (e ≫ a.base.hom.hom) ≫ 𝟙 S
        simp only [Category.id_comp, Category.comp_id]
        exact hstrφ.symm)
    let m2 : â ⟶ atlasObj hcov s :=
      show ToBigFppfHom â (atlasObj hcov s) from
        ⟨m2base, hφ.hom ≫ ((Cat.Hom.toNatIso
          (X.X.toSchPseudofunctor.mapId (.mk (op cov)))).app _).inv⟩
    have h1 : (sect â).1 = M.left.obj.map e.op (sect a).1 :=
      congrArg Subtype.val (hsect_map m1)
    have h2 : (sect â).1 = M.left.obj.map (𝟙 cov).op (sect (atlasObj hcov s)).1 :=
      congrArg Subtype.val (hsect_map m2)
    rw [hsect_atlas hcov s] at h2
    have key1 : pt M.left.obj ((p.left.app (.mk (op cov))).toFunctor.obj
          ((X.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj a.fiber)) =
        M.left.obj.map e.op
          (pt M.left.obj ((p.left.app (.mk (op a.base.left.obj))).toFunctor.obj a.fiber)) :=
      hpt_pullback (p.left : X.X.toSchPseudofunctor.StrongTrans
        (StackOver.ofAlgSpace M).X.toSchPseudofunctor) e a.fiber
    have key2 : pt M.left.obj ((p.left.app (.mk (op cov))).toFunctor.obj
          ((X.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj a.fiber)) =
        M.left.obj.map s.op sU :=
      (hpt_iso (p.left : X.X.toSchPseudofunctor.StrongTrans
        (StackOver.ofAlgSpace M).X.toSchPseudofunctor) hφ).trans (hp_atlas_pt s)
    have hpeq : M.left.obj.map e.op (sect a).1 =
        M.left.obj.map e.op
          (pt M.left.obj ((p.left.app (.mk (op a.base.left.obj))).toFunctor.obj a.fiber)) := by
      rw [← h1, h2]
      simpa using key2.symm.trans key1
    exact heq_of_cover e heEt heSur hpeq
  exact ⟨p, hfinal⟩

end HodgeAtoms.Stack.StacksBridge
