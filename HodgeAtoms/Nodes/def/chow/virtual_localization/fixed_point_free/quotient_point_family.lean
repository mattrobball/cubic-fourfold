module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_descent_cover_isom_pointwise
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit_square
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_labelled_charts
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap
public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.api
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.chart_lift
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.labelled_automorphisms
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.stable_range_triv_forget
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.stackActionQuotientProjection.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_is_stack
import HodgeAtoms.Nodes.«def».stack_layer.equivariant_unit_functor
import HodgeAtoms.Nodes.«def».stack_layer.strong_trans_of_fibred_functor
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.pullMap_fac
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice_is_stack
import HodgeAtoms.Nodes.«def».stack_layer.trivial_torsor_functor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_groupoid
import StacksFrontier.AlgebraicGeometry.Stacks.CartesianAffinePresentation

public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor.CoGrothendieck
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
open StacksBridge HodgeAtoms.Nodes.«def».stack_layer.slice_extension
universe u

attribute [local instance] CategoryTheory.uliftCategory

set_option quotPrecheck false in
local notation "cartS[" P ", " h ", " a "]" =>
  (let f : Over.mk (h ≫ SliceExtension.g a) ⟶ Over.mk (SliceExtension.g a) := Over.homMk h rfl
   let x : (P).obj ⟨op (Over.mk (SliceExtension.g a))⟩ :=
     (SliceExtension.base_eq a).symm ▸ a.1.fiber
   let d := domainCartesianLift x f
   (Eq.mp (congrArg (fun b => d ⟶ Subtype.val b) (SliceExtension.mk_eta a))
     (cartesianLift x f) : d ⟶ Subtype.val a))

/-- The slice map of a quotient point compatible with a trivial-torsor point is the
composite with the base change. -/
theorem quotientPoint_sliceG {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (t : StackInGroupoids.Hom (schemeStack S) (quotientStackOver G.X (Over.mk (𝟙 S))).X)
    (ht : ∀ (T : Scheme.{u}) (x : T ⟶ S),
      ∃ e : (sliceExtensionTotalComparison (quotientSlice G.X (Over.mk (𝟙 S)))).obj
            ⟨T, (t.app ⟨op T⟩).toFunctor.obj ⟨⟨x⟩⟩⟩ ≅ (trivialTorsorFunctor G).obj (Over.mk x),
        ∃ h, (totalProj (quotientSlice G.X (Over.mk (𝟙 S)))).map e.hom = eqToHom h)
    {U : Scheme.{u}} (b : U ⟶ S)
    (c : StackInGroupoids.Hom (schemeStack U) (stackActionQuotient G X A).X)
    (θ : Nonempty (@Iso ((schemeStack U).toSchPseudofunctor ⟶
      (quotientStackOver G.X (Over.mk (𝟙 S))).X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (c.vcomp (stackActionQuotientForget G X A).left) ((schemeStackMap b).vcomp t)))
    (W : Over U) :
    SliceExtension.g ((c.app ⟨op W.left⟩).toFunctor.obj (mapObj W.hom)) = W.hom ≫ b := by
  let pres := stackActionQuotientSlicePresentation G X A
  let presEv := pres.2.val
  have hpres : presEv.functor ⋙ stackActionQuotientProjection G A =
      Pseudofunctor.CoGrothendieck.forget pres.1 := pres.2.property
  obtain ⟨θiso⟩ := θ
  have g_eq_of_hom : ∀ {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}} {T : Scheme.{u}}
      {a b' : (totalProj F).Fiber T} (φ : a ⟶ b'),
      SliceExtension.g a = SliceExtension.g b' := by
    intro F T a b' φ
    haveI := φ.2
    have hf := IsHomLift.fac' (totalProj F) (𝟙 T) φ.val
    change φ.val.base.left = eqToHom a.2 ≫ 𝟙 T ≫ eqToHom b'.2.symm at hf
    let φ' : Over.mk (SliceExtension.g a) ⟶ Over.mk (SliceExtension.g b') :=
      eqToHom (SliceExtension.base_eq a).symm ≫ φ.val.base ≫ eqToHom (SliceExtension.base_eq b')
    have hleft : φ'.left = 𝟙 T := by
      simp only [φ', Over.comp_left, Over.eqToHom_left, hf, Category.id_comp]
      change eqToHom a.2.symm ≫ eqToHom a.2 ≫ eqToHom b'.2.symm ≫ eqToHom b'.2 = 𝟙 T
      repeat rw [eqToHom_trans]
      simp
    have hw := Over.w φ'
    change φ'.left ≫ SliceExtension.g b' = SliceExtension.g a at hw
    simpa [hleft] using hw.symm
  have g_pull : ∀ {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}} {T' T : Scheme.{u}}
      (h : T' ⟶ T) (a : (totalProj F).Fiber T),
      SliceExtension.g (((sliceExtension F).map h.op.toLoc).toFunctor.obj a) =
        h ≫ SliceExtension.g a := by
    intro F T' T h a
    have hobj : ((sliceExtension F).map h.op.toLoc).toFunctor.obj a =
        (SliceExtension.pull h).obj a := rfl
    rw [hobj]
    have h1 : Over.mk (SliceExtension.g ((SliceExtension.pull h).obj a)) =
        Over.mk (h ≫ SliceExtension.g a) := by
      rw [← SliceExtension.base_eq]
    injection h1
  have hθ := (θiso.hom.as.app ⟨op W.left⟩).toNatTrans.app (mapObj W.hom)
  have htgt : (((schemeStackMap b).vcomp t).app ⟨op W.left⟩).toFunctor.obj (mapObj W.hom) =
      (t.app ⟨op W.left⟩).toFunctor.obj (mapObj (W.hom ≫ b)) := by
    show (t.app ⟨op W.left⟩).toFunctor.obj
        (((schemeStackMap b).app ⟨op W.left⟩).toFunctor.obj (mapObj W.hom)) = _
    rw [show ((schemeStackMap b).app ⟨op W.left⟩).toFunctor.obj (mapObj W.hom) =
      mapObj (W.hom ≫ b) from by
        rw [HodgeAtoms.schemeStackMap_def, mapObj_eq, mapObj_eq]; rfl]
  have hsrc : ((c.vcomp (stackActionQuotientForget G X A).left).app ⟨op W.left⟩).toFunctor.obj
      (mapObj W.hom) =
      ((stackActionQuotientForget G X A).left.app ⟨op W.left⟩).toFunctor.obj
        ((c.app ⟨op W.left⟩).toFunctor.obj (mapObj W.hom)) := rfl
  have hg1 : SliceExtension.g
      (((stackActionQuotientForget G X A).left.app ⟨op W.left⟩).toFunctor.obj
        ((c.app ⟨op W.left⟩).toFunctor.obj (mapObj W.hom))) =
      SliceExtension.g ((t.app ⟨op W.left⟩).toFunctor.obj (mapObj (W.hom ≫ b))) :=
    (congrArg SliceExtension.g hsrc).symm.trans
      ((g_eq_of_hom hθ).trans (congrArg SliceExtension.g htgt))
  have hg2 : SliceExtension.g ((t.app ⟨op W.left⟩).toFunctor.obj (mapObj (W.hom ≫ b))) =
      (W.hom ≫ b) ≫ SliceExtension.g ((t.app ⟨op S⟩).toFunctor.obj (mapObj (𝟙 S))) := by
    have happ := appCompIso t (W.hom ≫ b) (𝟙 S)
    have h2a : SliceExtension.g
        ((t.app ⟨op W.left⟩).toFunctor.obj (mapObj ((W.hom ≫ b) ≫ 𝟙 S))) =
        (W.hom ≫ b) ≫ SliceExtension.g ((t.app ⟨op S⟩).toFunctor.obj (mapObj (𝟙 S))) :=
      (g_eq_of_hom happ.hom).trans (g_pull (W.hom ≫ b) _)
    rwa [congrArg (t.app ⟨op W.left⟩).toFunctor.obj (congrArg mapObj (Category.comp_id _))]
      at h2a
  have hg3 : SliceExtension.g ((t.app ⟨op S⟩).toFunctor.obj (mapObj (𝟙 S))) = 𝟙 S := by
    obtain ⟨eS, hS, heS⟩ := ht S (𝟙 S)
    rw [show (sliceExtensionTotalComparison (quotientSlice G.X (Over.mk (𝟙 S)))).obj
        ⟨S, (t.app ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩⟩ =
        ((t.app ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩).val from rfl] at hS
    have hleftSeq : eS.hom.base.left = eqToHom hS := heS
    have htriv : ((trivialTorsorFunctor G).obj (Over.mk (𝟙 S))).base = Over.mk (𝟙 S) :=
      Functor.congr_obj (trivialTorsorFunctor_forget G) (Over.mk (𝟙 S))
    let φ' : Over.mk (SliceExtension.g ((t.app ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩)) ⟶
        Over.mk (𝟙 S) :=
      eqToHom (SliceExtension.base_eq _).symm ≫ eS.hom.base ≫ eqToHom htriv
    have hleft : φ'.left = 𝟙 S := by
      have s1 : φ'.left = (eqToHom (SliceExtension.base_eq _).symm).left ≫
          (eS.hom.base ≫ eqToHom htriv).left := Over.comp_left _ _
      have s2 : (eS.hom.base ≫ eqToHom htriv).left =
          eS.hom.base.left ≫ (eqToHom htriv).left := Over.comp_left _ _
      rw [s1, s2, Over.eqToHom_left, Over.eqToHom_left, hleftSeq]
      change eqToHom ((t.app ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩).2.symm ≫ eqToHom hS ≫
        eqToHom (congrArg Over.left htriv) = 𝟙 S
      repeat rw [eqToHom_trans]
      simp
    have hw := Over.w φ'
    change φ'.left ≫ 𝟙 S = SliceExtension.g ((t.app ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩) at hw
    have hw' : SliceExtension.g ((t.app ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩) = 𝟙 S := by
      simpa [hleft] using hw.symm
    rw [mapObj_eq]
    exact hw'
  have hg4 : SliceExtension.g
      (((stackActionQuotientForget G X A).left.app ⟨op W.left⟩).toFunctor.obj
        ((c.app ⟨op W.left⟩).toFunctor.obj (mapObj W.hom))) =
      SliceExtension.g ((c.app ⟨op W.left⟩).toFunctor.obj (mapObj W.hom)) := by
    have hT2 : ((stackActionQuotientForget G X A).left.app ⟨op W.left⟩).toFunctor.obj
        ((c.app ⟨op W.left⟩).toFunctor.obj (mapObj W.hom)) =
        ((StackOver.ofSliceMap
          (stackActionQuotient_isStack G X A pres.1 presEv hpres).1
          (fun V => by
            change IsGroupoid (QuotientStackObj G.X (Over.mk (𝟙 S)) V.unop)
            infer_instance)
          (stackActionQuotient_isStack G X A pres.1 presEv hpres).2
          (quotientSlice_isStack G.X (Over.mk (𝟙 S)))
          (stackActionQuotientSliceForget G X A)).left.app ⟨op W.left⟩).toFunctor.obj
          ((c.app ⟨op W.left⟩).toFunctor.obj (mapObj W.hom)) := rfl
    have mk_g' : ∀ {F' : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}} {T' : Scheme.{u}}
        (g' : T' ⟶ S) (x : F'.obj ⟨op (Over.mk g')⟩),
        SliceExtension.g (SliceExtension.mk g' x) = g' := by
      intro F' T' g' x
      have h1 : Over.mk (SliceExtension.g (SliceExtension.mk g' x)) = Over.mk g' := by
        rw [← SliceExtension.base_eq]
        rfl
      injection h1
    rw [hT2, ← SliceExtension.mk_eta ((c.app ⟨op W.left⟩).toFunctor.obj (mapObj W.hom)),
      StackOver.ofSliceMap_app_mk]
    simp only [mk_g']
  rw [← hg4, hg1, hg2, hg3, Category.comp_id]

/-- The torsor of a point of an action quotient whose image in the classifying stack is trivial
has a section. -/
theorem exists_section_of_quotient_point {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (t : StackInGroupoids.Hom (schemeStack S) (quotientStackOver G.X (Over.mk (𝟙 S))).X)
    (ht : ∀ (T : Scheme.{u}) (x : T ⟶ S),
      ∃ e : (sliceExtensionTotalComparison (quotientSlice G.X (Over.mk (𝟙 S)))).obj
            ⟨T, (t.app ⟨op T⟩).toFunctor.obj ⟨⟨x⟩⟩⟩ ≅ (trivialTorsorFunctor G).obj (Over.mk x),
        ∃ h, (totalProj (quotientSlice G.X (Over.mk (𝟙 S)))).map e.hom = eqToHom h)
    {U : Scheme.{u}} (b : U ⟶ S)
    (c : StackInGroupoids.Hom (schemeStack U) (stackActionQuotient G X A).X)
    (θ : Nonempty (@Iso ((schemeStack U).toSchPseudofunctor ⟶
      (quotientStackOver G.X (Over.mk (𝟙 S))).X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (c.vcomp (stackActionQuotientForget G X A).left) ((schemeStackMap b).vcomp t))) (y : StackActionQuotientTotal G A)
    (hy : (stackActionQuotientSlicePresentation G X A).2.val.functor.obj
      ((sliceExtensionTotalComparison (stackActionQuotientSlicePresentation G X A).1).obj
        ⟨U, (c.app ⟨op U⟩).toFunctor.obj (mapObj (𝟙 U))⟩) = y) :
    ∃ s : y.base.base ⟶ ((torsorTotalSpace G).obj y.base).X, s ≫ y.base.fiber.π = 𝟙 _ := by
  subst hy
  obtain ⟨θ⟩ := θ
  obtain ⟨a4, -⟩ := ht U b
  let pres := stackActionQuotientSlicePresentation G X A
  let BG := quotientSlice G.X (Over.mk (𝟙 S))
  have hb : ((schemeStackMap b).app ⟨op U⟩).toFunctor.obj (mapObj (𝟙 U)) = ⟨⟨b⟩⟩ := by
    have h1 : ((schemeStackMap b).app ⟨op U⟩).toFunctor.obj (mapObj (𝟙 U)) =
        mapObj (𝟙 U ≫ b) := by
      rw [HodgeAtoms.schemeStackMap_def, mapObj_eq, mapObj_eq]
      rfl
    rw [h1, Category.id_comp, mapObj_eq]
  let x : Pseudofunctor.CoGrothendieck (sliceExtension pres.1) :=
    ⟨U, (c.app ⟨op U⟩).toFunctor.obj (mapObj (𝟙 U))⟩
  let a1 := (stackActionQuotientSliceForgetTotalIso G X A).inv.app
    ((sliceExtensionTotalComparison pres.1).obj x)
  let a2 := (stackActionQuotientForgetTotalIso G X A).inv.app x
  let a3 := (sliceExtensionTotalComparison BG).map
    ((Pseudofunctor.CoGrothendieck.ι (sliceExtension BG) U).map
      ((θ.hom.as.app ⟨op U⟩).toNatTrans.app (mapObj (𝟙 U))))
  let a3' := (sliceExtensionTotalComparison BG).map
    ((Pseudofunctor.CoGrothendieck.ι (sliceExtension BG) U).map
      (eqToHom (congrArg (t.app ⟨op U⟩).toFunctor.obj hb)))
  let a := a1 ≫ a2 ≫ a3 ≫ a3' ≫ a4.hom
  exact torsor_exists_section G a ((trivialTorsorPointedFamily G).sec (Over.mk b))
    ((trivialTorsorPointedFamily G).sec_π (Over.mk b))

/-- The arrow of values of a map from a scheme over a restriction is the comparison of the
restricted value with the value of the restriction. -/
theorem coGrothendieck_map_schemePoint {U : Scheme.{u}} {F : SchPseudofunctor.{u}}
    (c : (schemeStack U).toSchPseudofunctor.StrongTrans F) {V W : Scheme.{u}} (g : V ⟶ W)
    (p : W ⟶ U) (h : mapObj (g ≫ p) =
      ((schemeStack U).toSchPseudofunctor.map g.op.toLoc).toFunctor.obj (mapObj p)) :
    (Pseudofunctor.CoGrothendieck.map c).map
        (⟨g, eqToHom h⟩ : (⟨V, mapObj (g ≫ p)⟩ :
          Pseudofunctor.CoGrothendieck (schemeStack U).toSchPseudofunctor) ⟶ ⟨W, mapObj p⟩) =
      (⟨g, (appCompIso c g p).hom⟩ :
        (⟨V, (c.app ⟨op V⟩).toFunctor.obj (mapObj (g ≫ p))⟩ : F.CoGrothendieck) ⟶
          ⟨W, (c.app ⟨op W⟩).toFunctor.obj (mapObj p)⟩) := by
  have h' : (c.app ⟨op V⟩).toFunctor.map (eqToHom h) ≫
      (c.naturality g.op.toLoc).hom.toNatTrans.app (mapObj p) = (appCompIso c g p).hom := by
    rw [appCompIso_hom, eqToHom_map]
  exact congrArg (fun y => (⟨g, y⟩ :
    (⟨V, (c.app ⟨op V⟩).toFunctor.obj (mapObj (g ≫ p))⟩ : F.CoGrothendieck) ⟶
      ⟨W, (c.app ⟨op W⟩).toFunctor.obj (mapObj p)⟩)) h'

/-- The values of a point of a slice pseudofunctor at the schemes over its source form a functor to a
category equivalent to the total category, lying over the base change of the source. -/
theorem exists_quotient_point_functor {S : Scheme.{u}}
    {H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}} {M : Type*} [Category* M]
    (E : Pseudofunctor.CoGrothendieck H ≌ M) (P : M ⥤ Over S)
    (hE : E.functor ⋙ P = Pseudofunctor.CoGrothendieck.forget H)
    {U : Scheme.{u}} (b : U ⟶ S)
    (c : (schemeStack U).toSchPseudofunctor.StrongTrans (sliceExtension H))
    (hg : ∀ W : Over U,
      SliceExtension.g ((c.app ⟨op W.left⟩).toFunctor.obj (mapObj W.hom)) = W.hom ≫ b) :
    ∃ (Y : Over U ⥤ M) (_ : Y ⋙ P = Over.map b)
      (v : ∀ W : Over U, Y.obj W ≅ (sliceExtensionTotalComparison H ⋙ E.functor).obj
        ((Pseudofunctor.CoGrothendieck.ι (sliceExtension H) W.left).obj
          ((c.app ⟨op W.left⟩).toFunctor.obj (mapObj W.hom)))),
      (∀ (W : Over U) {V : Scheme.{u}} (g : V ⟶ W.left),
        Y.map (Over.homMk g : Over.mk (g ≫ W.hom) ⟶ W) ≫ (v W).hom =
          (v (Over.mk (g ≫ W.hom))).hom ≫ (sliceExtensionTotalComparison H ⋙ E.functor).map
            (⟨g, (appCompIso c g W.hom).hom⟩ :
              ((Pseudofunctor.CoGrothendieck.ι (sliceExtension H) V).obj
          ((c.app ⟨op V⟩).toFunctor.obj (mapObj (g ≫ W.hom)))) ⟶
              ((Pseudofunctor.CoGrothendieck.ι (sliceExtension H) W.left).obj
          ((c.app ⟨op W.left⟩).toFunctor.obj (mapObj W.hom))))) ∧
      ∀ W, ∃ h, (P ⋙ Over.forget S).map (v W).hom = eqToHom h := by
  let C := fun W : Over U => (c.app ⟨op W.left⟩).toFunctor.obj (mapObj W.hom)
  have hsub : ∀ {T : Scheme.{u}}
      (x y : (schemeStack U).toSchPseudofunctor.obj ⟨op T⟩) (φ ψ : x ⟶ y), φ = ψ := by
    intro T x y φ ψ
    rcases x with ⟨⟨_⟩⟩; rcases y with ⟨⟨_⟩⟩; rcases φ with ⟨⟨_⟩⟩; rcases ψ with ⟨⟨_⟩⟩; rfl
  let D : Over U ⥤ Pseudofunctor.CoGrothendieck (schemeStack U).toSchPseudofunctor :=
    { obj W := ⟨W.left, mapObj W.hom⟩
      map := fun {W' W} f => ⟨f.left, eqToHom (congrArg mapObj f.w).symm ≫
        eqToHom (schemeStack_map_toLoc_mapObj f.left.op W.hom).symm⟩
      map_id W := by
        ext
        · rfl
        · exact hsub _ _ _ _
      map_comp f g := by
        ext
        · rfl
        · exact hsub _ _ _ _ }
  let Yc : Over U ⥤ M :=
    D ⋙ Pseudofunctor.CoGrothendieck.map c ⋙ sliceExtensionTotalComparison H ⋙ E.functor
  have hY : Yc ⋙ P = Over.map b := by
    have hobj : ∀ W : Over U, (Yc ⋙ P).obj W =
        (Over.map b).obj W := by
      intro W
      show (E.functor ⋙ P).obj ((C W).val) =
        Over.mk (W.hom ≫ b)
      rw [hE]
      show ((C W).val).base = Over.mk (W.hom ≫ b)
      exact (SliceExtension.base_eq (C W)).trans (congrArg Over.mk (hg W))
    have hE1 : ∀ {x y : Pseudofunctor.CoGrothendieck H} (φ : x ⟶ y),
        (P).map (E.functor.map φ) =
          eqToHom (Functor.congr_obj hE x) ≫
            (Pseudofunctor.CoGrothendieck.forget H).map φ ≫
              eqToHom (Functor.congr_obj hE y).symm := by
      intro x y φ
      exact Functor.congr_hom hE φ
    refine CategoryTheory.Functor.ext hobj ?_
    intro W' W f
    apply Over.OverMorphism.ext
    let CWf : (totalProj H).Fiber W.left := C W
    let k := (Pseudofunctor.CoGrothendieck.map c).map (D.map f)
    have hφleft : ((sliceExtensionTotalComparison H).map k).base.left =
        eqToHom (C W').2 ≫ f.left ≫ eqToHom (C W).2.symm := by
      have hk2 : (totalProj H).IsHomLift (𝟙 W'.left) k.fiber.val := k.fiber.2
      have hcartI : (totalProj H).IsHomLift f.left cartS[H, f.left, CWf] :=
        (SliceExtension.cart_isStronglyCartesian f.left CWf).toIsHomLift
      haveI : (totalProj H).IsHomLift (𝟙 W'.left ≫ f.left)
          (k.fiber.val ≫ cartS[H, f.left, CWf]) :=
        @IsHomLift.comp _ _ _ _ (totalProj H) _ _ _ _ _ _ (𝟙 W'.left) f.left
          k.fiber.val cartS[H, f.left, CWf] hk2 hcartI
      have hf := IsHomLift.fac' (totalProj H) (𝟙 W'.left ≫ f.left)
        (k.fiber.val ≫ cartS[H, f.left, CWf])
      change ((sliceExtensionTotalComparison H).map k).base.left =
        eqToHom (C W').2 ≫ (𝟙 W'.left ≫ f.left) ≫ eqToHom (C W).2.symm at hf
      simpa using hf
    show ((P).map
        (E.functor.map ((sliceExtensionTotalComparison H).map k))).left =
      (eqToHom (hobj W')).left ≫ f.left ≫ (eqToHom (hobj W).symm).left
    rw [hE1]
    simp only [Over.comp_left, Over.eqToHom_left, Pseudofunctor.CoGrothendieck.forget_map,
      Category.assoc]
    have step1 : (eqToHom (Functor.congr_obj hE
            ((sliceExtensionTotalComparison H).obj ⟨W'.left, C W'⟩))).left ≫
          (((sliceExtensionTotalComparison H).map k).base ≫
            eqToHom (Functor.congr_obj hE
              ((sliceExtensionTotalComparison H).obj ⟨W.left, C W⟩)).symm).left =
        (eqToHom (Functor.congr_obj hE
            ((sliceExtensionTotalComparison H).obj ⟨W'.left, C W'⟩))).left ≫
          (((sliceExtensionTotalComparison H).map k).base.left ≫
            (eqToHom (Functor.congr_obj hE
              ((sliceExtensionTotalComparison H).obj ⟨W.left, C W⟩)).symm).left) :=
      congrArg _ (Over.comp_left _ _)
    have step2 : (eqToHom (Functor.congr_obj hE
            ((sliceExtensionTotalComparison H).obj ⟨W'.left, C W'⟩))).left ≫
          (((sliceExtensionTotalComparison H).map k).base.left ≫
            (eqToHom (Functor.congr_obj hE
              ((sliceExtensionTotalComparison H).obj ⟨W.left, C W⟩)).symm).left) =
        (eqToHom (Functor.congr_obj hE
            ((sliceExtensionTotalComparison H).obj ⟨W'.left, C W'⟩))).left ≫
          ((eqToHom (C W').2 ≫ f.left ≫ eqToHom (C W).2.symm) ≫
            (eqToHom (Functor.congr_obj hE
              ((sliceExtensionTotalComparison H).obj ⟨W.left, C W⟩)).symm).left) := by
      rw [hφleft]
      rfl
    have step3 : (eqToHom (Functor.congr_obj hE
            ((sliceExtensionTotalComparison H).obj ⟨W'.left, C W'⟩))).left ≫
          ((eqToHom (C W').2 ≫ f.left ≫ eqToHom (C W).2.symm) ≫
            (eqToHom (Functor.congr_obj hE
              ((sliceExtensionTotalComparison H).obj ⟨W.left, C W⟩)).symm).left) =
        (eqToHom (hobj W')).left ≫ f.left ≫ (eqToHom (hobj W).symm).left := by
      rw [Over.eqToHom_left, Over.eqToHom_left, Over.eqToHom_left, Over.eqToHom_left]
      show eqToHom (congrArg Over.left (Functor.congr_obj hE ((C W').val))) ≫
          eqToHom (C W').2 ≫ f.left ≫ eqToHom (C W).2.symm ≫
          eqToHom (congrArg Over.left (Functor.congr_obj hE ((C W).val)).symm) =
        eqToHom (congrArg Over.left (hobj W')) ≫ f.left ≫
          eqToHom (congrArg (fun X : Over S => X.left) (hobj W).symm)
      simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
      rfl
    convert step1.trans (step2.trans step3) using 1
    · simp only [Over.eqToHom_left]
      exact Iff.rfl
  refine ⟨Yc, hY, fun W => Iso.refl _, ?_, fun W => ⟨rfl, CategoryTheory.Functor.map_id _ _⟩⟩
  intro W V g
  refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
  exact congrArg (sliceExtensionTotalComparison H ⋙ E.functor).map
    ((congrArg (fun y => (Pseudofunctor.CoGrothendieck.map c).map
      (⟨g, y⟩ : (⟨V, mapObj (g ≫ W.hom)⟩ :
        Pseudofunctor.CoGrothendieck (schemeStack U).toSchPseudofunctor) ⟶
          ⟨W.left, mapObj W.hom⟩)) (eqToHom_trans _ _)).trans
      (coGrothendieck_map_schemePoint c g W.hom
        (schemeStack_map_toLoc_mapObj g.op W.hom).symm))

/-- Naturality of an isomorphism of functors composed with isomorphisms compatible with a map. -/
theorem natural_comp_iso {D L M : Type*} [Category* D] [Category* L] [Category* M]
    (J : Lᵒᵖ ⥤ M) (Y : D ⥤ M) (Z : Dᵒᵖ ⥤ L) (e : Z.rightOp ⋙ J ≅ Y) {N : D → M}
    (v : ∀ d, Y.obj d ≅ N d) {d d' : D} (f : d ⟶ d') {n : N d ⟶ N d'}
    (h : Y.map f ≫ (v d').hom = (v d).hom ≫ n) :
    J.map (Z.map f.op).op ≫ (e.app d' ≪≫ v d').hom = (e.app d ≪≫ v d).hom ≫ n := by
  have h' : J.map (Z.map f.op).op ≫ e.hom.app d' = e.hom.app d ≫ Y.map f := e.hom.naturality f
  rw [Iso.trans_hom, Iso.trans_hom, Iso.app_hom, Iso.app_hom, Category.assoc, ← h,
    ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ (v d').hom) h'

/-- A point of a presented category that is a value of a chart by labelled objects gives a family of
labelled objects over its test schemes, and the automorphisms of the point are the vertical
automorphisms of the family. -/
theorem exists_labelled_family_of_presentation {S : Scheme.{u}}
    {H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}} {M : Type*} [Category* M]
    (E : Pseudofunctor.CoGrothendieck H ≌ M) (P : M ⥤ Over S)
    (hE : E.functor ⋙ P = Pseudofunctor.CoGrothendieck.forget H)
    {U : Scheme.{u}} (b : U ⟶ S)
    (c : (schemeStack U).toSchPseudofunctor.StrongTrans (sliceExtension H))
    (hg : ∀ W : Over U,
      SliceExtension.g ((c.app ⟨op W.left⟩).toFunctor.obj (mapObj W.hom)) = W.hom ≫ b)
    [P.IsFiberedInGroupoids] (hH : ∀ T : Scheme.{u}, IsGroupoid ((sliceExtension H).obj ⟨op T⟩))
    {G : Grp (Over S)} {X : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hF : ∀ V : (Over S)ᵒᵖ, IsGroupoid (X.obj ⟨V⟩))
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X)
    (Ψ : A.action.Grothendieckᵒᵖ ⥤ M) [Ψ.Full] [Ψ.Faithful]
    (hΨ : Ψ ⋙ P = (Pseudofunctor.Grothendieck.forget A.action ⋙
        Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))).op ⋙ unopUnop (Over S))
    (ess : ∃ z, Nonempty (Ψ.obj z ≅ E.functor.obj ((sliceExtensionTotalComparison H).obj
      ⟨U, (c.app ⟨op U⟩).toFunctor.obj (mapObj (𝟙 U))⟩))) :
    let C := fun W : Over U => (c.app ⟨op W.left⟩).toFunctor.obj (mapObj W.hom)
    ∃ (Z : (Over U)ᵒᵖ ⥤ A.action.Grothendieck)
      (_ : Z ⋙ Pseudofunctor.Grothendieck.forget A.action =
        (Over.map b).op ⋙ (yonedaGrp.obj G).singleObjSection.toFunctor)
      (α : ∀ W : Over U, (C W ≅ C W) → Aut (Z.obj (op W))),
      (∀ W, Function.Injective (α W)) ∧
      (∀ W r, (∃ i, α W i = r) ↔ r.asIso.hom.base.base = 𝟙 _) ∧
      (∀ (W : Over U) {V : Scheme.{u}} (g : V ⟶ W.left) (i : C W ≅ C W),
        (α W i).asIso.hom ≫ Z.map (Over.homMk g : Over.mk (g ≫ W.hom) ⟶ W).op =
          Z.map (Over.homMk g : Over.mk (g ≫ W.hom) ⟶ W).op ≫
            (α (Over.mk (g ≫ W.hom)) (transpIso (α := c) (β := c) (p := W.hom) (q := W.hom) g i)).asIso.hom) ∧
      ∃ e : Ψ.obj (op (Z.obj (op (Over.mk (𝟙 U))))) ≅
          E.functor.obj ((sliceExtensionTotalComparison H).obj
            ⟨U, C (Over.mk (𝟙 U))⟩),
        ∃ h, (P ⋙ Over.forget S).map e.hom = eqToHom h := by
  intro C
  obtain ⟨Y, hY, v, hv, hv'⟩ := exists_quotient_point_functor E P hE b c hg
  have hy : ∃ a, Nonempty (Y.obj (Over.mk (𝟙 U)) ≅ Ψ.obj a) := by
    obtain ⟨z, ⟨i⟩⟩ := ess
    exact ⟨z, ⟨v (Over.mk (𝟙 U)) ≪≫ i.symm⟩⟩
  obtain ⟨Z, hZ, e, he⟩ := exists_lift_labelled_chart A hF (P)
    Ψ hΨ (Over.map b) Y hY (Stacks.CategoryTheory.Over.isTerminalMkId U) hy
  have := sliceExtensionTotalComparison_isEquivalence H
  have hK : (sliceExtensionTotalComparison H ⋙ E.functor) ⋙
      P ⋙ Over.forget S =
        Pseudofunctor.CoGrothendieck.forget (sliceExtension H) :=
    (congrArg (sliceExtensionTotalComparison H ⋙ · ⋙ Over.forget S) hE).trans
      (totalComparison_forget H)
  obtain ⟨α, hα1, hα2, hα3⟩ := exists_labelled_automorphisms
    hH
    c (sliceExtensionTotalComparison H ⋙ E.functor)
    (P) (Over.forget S) hK Ψ Z (fun W => e.app W ≪≫ v W)
    (fun W V g => natural_comp_iso Ψ Y Z e v (Over.homMk g : Over.mk (g ≫ W.hom) ⟶ W) (hv W g))
  refine ⟨Z, hZ, α, hα1, fun W r => (hα2 W r).trans
    ((map_eq_id_iff_of_eq hΨ r.asIso.hom.op).trans
      ⟨fun h => Quiver.Hom.unop_inj h, fun h => congrArg Quiver.Hom.unop h⟩),
    hα3, e.app (Over.mk (𝟙 U)) ≪≫ v (Over.mk (𝟙 U)), ?_⟩
  have := he (Over.mk (𝟙 U))
  have h := IsHomLift.fac' (P)
    (𝟙 ((Over.map b).obj (Over.mk (𝟙 U)))) (e.hom.app (Over.mk (𝟙 U)))
  rw [Category.id_comp, eqToHom_trans] at h
  obtain ⟨h', hv''⟩ := hv' (Over.mk (𝟙 U))
  exact ⟨_, ((P ⋙ Over.forget S).map_comp _ _).trans
    ((congrArg₂ (· ≫ ·) ((congrArg (Over.forget S).map h).trans (eqToHom_map (Over.forget S) _))
      hv'').trans (eqToHom_trans _ _))⟩

/-- A point of an action quotient whose torsor is trivial gives a family of labelled objects over
its test schemes, and the automorphisms of the point are the vertical automorphisms of the family. -/
theorem exists_labelled_family_of_quotient_point {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (Ψ : A.action.Grothendieckᵒᵖ ⥤ StackActionQuotientTotal G A) [Ψ.Full] [Ψ.Faithful]
    (hΨ : Ψ ⋙ stackActionQuotientProjection G A =
      (Pseudofunctor.Grothendieck.forget A.action ⋙
        Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))).op ⋙ unopUnop (Over S))
    (ess : ∀ y : StackActionQuotientTotal G A,
      (∃ t : y.base.base ⟶ ((torsorTotalSpace G).obj y.base).X, t ≫ y.base.fiber.π = 𝟙 _) →
        ∃ z, Nonempty (Ψ.obj z ≅ y))
    (t : StackInGroupoids.Hom (schemeStack S) (quotientStackOver G.X (Over.mk (𝟙 S))).X)
    (ht : ∀ (T : Scheme.{u}) (x : T ⟶ S),
      ∃ e : (sliceExtensionTotalComparison (quotientSlice G.X (Over.mk (𝟙 S)))).obj
            ⟨T, (t.app ⟨op T⟩).toFunctor.obj ⟨⟨x⟩⟩⟩ ≅ (trivialTorsorFunctor G).obj (Over.mk x),
        ∃ h, (totalProj (quotientSlice G.X (Over.mk (𝟙 S)))).map e.hom = eqToHom h)
    {U : Scheme.{u}} (b : U ⟶ S)
    (c : StackInGroupoids.Hom (schemeStack U) (stackActionQuotient G X A).X)
    (θ : Nonempty (@Iso ((schemeStack U).toSchPseudofunctor ⟶
      (quotientStackOver G.X (Over.mk (𝟙 S))).X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (c.vcomp (stackActionQuotientForget G X A).left) ((schemeStackMap b).vcomp t))) :
    let C := fun W : Over U => (c.app ⟨op W.left⟩).toFunctor.obj (mapObj W.hom)
    ∃ (Z : (Over U)ᵒᵖ ⥤ A.action.Grothendieck)
      (_ : Z ⋙ Pseudofunctor.Grothendieck.forget A.action =
        (Over.map b).op ⋙ (yonedaGrp.obj G).singleObjSection.toFunctor)
      (α : ∀ W : Over U, (C W ≅ C W) → Aut (Z.obj (op W))),
      (∀ W, Function.Injective (α W)) ∧
      (∀ W r, (∃ i, α W i = r) ↔ r.asIso.hom.base.base = 𝟙 _) ∧
      (∀ (W : Over U) {V : Scheme.{u}} (g : V ⟶ W.left) (i : C W ≅ C W),
        (α W i).asIso.hom ≫ Z.map (Over.homMk g : Over.mk (g ≫ W.hom) ⟶ W).op =
          Z.map (Over.homMk g : Over.mk (g ≫ W.hom) ⟶ W).op ≫
            (α (Over.mk (g ≫ W.hom)) (transpIso (α := c) (β := c) (p := W.hom) (q := W.hom) g i)).asIso.hom) ∧
      ∃ e : Ψ.obj (op (Z.obj (op (Over.mk (𝟙 U))))) ≅
          (stackActionQuotientSlicePresentation G X A).2.val.functor.obj
            ((sliceExtensionTotalComparison (stackActionQuotientSlicePresentation G X A).1).obj
              ⟨U, C (Over.mk (𝟙 U))⟩),
        ∃ h, (stackActionQuotientProjection G A ⋙ Over.forget S).map e.hom = eqToHom h := by
  have hF : ∀ V : (Over S)ᵒᵖ, IsGroupoid (X.val.obj ⟨V⟩) := fun V => X.property.1 V
  have hfib : ∀ U' : Over S, IsGroupoid ((stackActionQuotientProjection G A).Fiber U') :=
    stackActionQuotientProjection_fibres_groupoid G A hF
  have : (stackActionQuotientProjection G A).IsFiberedInGroupoids :=
    Functor.IsFiberedInGroupoids.of_isGroupoid_fiber _
  exact exists_labelled_family_of_presentation (stackActionQuotientSlicePresentation G X A).2.val
    (stackActionQuotientProjection G A) (stackActionQuotientSlicePresentation G X A).2.property b c
    (quotientPoint_sliceG G X A t ht b c θ)
    (sliceExtension_isGroupoid (stackActionQuotient_isStack G X A
      (stackActionQuotientSlicePresentation G X A).1 (stackActionQuotientSlicePresentation G X A).2.val
      (stackActionQuotientSlicePresentation G X A).2.property).1) hF A Ψ hΨ
    (ess _ (exists_section_of_quotient_point G X A t ht b c θ _ rfl))

end HodgeAtoms.Stack
