module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
public import StacksFrontier.AlgebraicGeometry.Stacks.NormalizationBaseChange
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_presentation
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_point_representable
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_point_smooth_surjective
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat.api
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_map.api
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import StacksFrontier.AlgebraicGeometry.Stacks.ClosedSubsetSeparationAlgebraicStack
import StacksFrontier.CategoryTheory.FiberedInGroupoids.Representability.EquivalenceOverComp
import StacksFrontier.CategoryTheory.TwoYoneda.RepresentedPoint

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- The canonical smooth chart over `B` attached to `p`: packing `p` as a morphism of stacks
over `S` from the scheme stack of `U` over `S` (through `bU`), and restricting the
smooth atlas given by `p` to the big site `B`, gives a smooth chart `fB` from the scheme stack
of `U` over `B` to the algebraic stack associated to `Y`; under the restriction to `B`, `fB` is
2-isomorphic to the restriction of the packed morphism. -/
@[blueprint "def.stack_layer.users.chow_quotient.normalization_from_coarse_affine_library_comparison_project_model_chart.fibre_data_chart"]
theorem normalization_from_coarse_affine_library_comparison_project_model_chart_fibre_data_chart
    (S : Scheme.{u}) (Y : StackOver S)
    (U : Scheme.{u})
    (p : (schemeStack U).toSchPseudofunctor.StrongTrans Y.X.toSchPseudofunctor)
    (hpEt : IsRepresentableWith (HoldsViaSome @Etale) p)
    (hpSurj : IsRepresentableWith (HoldsViaSome @Surjective) p)
    (bU : U ⟶ S)
    (hbU : ∀ (T : Scheme.{u}) (h : T ⟶ U),
      Y.str ((p.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ U)) from ⟨⟨h⟩⟩)) = h ≫ bU)
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hS : B.Contains S)
    (h𝒳 : IsAlgebraicStack Y.X)
    (hA : ∃ (A : SmoothAtlas Y.X.toSchPseudofunctor)
      (R : SpaceRep A.map A.map) (π : EtalePresentation R.space),
      B.Contains A.U ∧ B.Contains π.U)
    (hBU : B.Contains U) :
    ∃ (pHom : StackOver.Hom ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩ Y)
      (fB : Stacks.AlgebraicGeometry.Stack.schemeStack.{u, u} B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) ⟶
        StacksBridge.toAlgebraicStack.{u, u} B _ hS _ h𝒳 hA)
      (eS : Stacks.StacksRepresentableCFG.EquivalenceOver
        ((StacksBridge.toCatFiberedInGroupoids B _ hS
          ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩).val.p)
        ((Stacks.AlgebraicGeometry.Stack.schemeStack.{u, u} B _ hS
          (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU)).val.val.p)),
      pHom.left = p ∧ Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsSmooth B _ hS fB ∧
        Nonempty (eS.hom.functor ⋙ Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor fB.hom ≅
          cast (congrArg
              (fun 𝒴 : Stacks.CategoryTheory.CatFiberedInGroupoids.{u, u, u + 1, u + 1}
                (Stacks.AlgebraicGeometry.BigFppfOver B S hS) =>
                (StacksBridge.toCatFiberedInGroupoids B _ hS
                  ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩).val.obj ⥤ 𝒴.val.obj)
              (StacksBridge.toAlgebraicStack_val B _ hS _ h𝒳 hA).symm)
            (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
              (StacksBridge.toCatFiberedInGroupoidsMap B _ hS pHom))) := by
  have hpSmooth : IsRepresentableWith (HoldsViaSome @Smooth) p := by
    obtain ⟨hF, hG, hrep⟩ := hpEt
    refine ⟨hF, hG, fun T t => ?_⟩
    obtain ⟨R, π, hπ⟩ := hrep T t
    exact ⟨R, π, inferInstanceAs (Smooth (yoneda.preimage (π.a ≫ R.toBase)))⟩
  let A : SmoothAtlas Y.X.toSchPseudofunctor := ⟨U, p, hpSmooth, hpSurj⟩
  have hStrA : Y.atlasStr A = bU := by
    have h := hbU U (𝟙 U)
    simpa using h
  subst hStrA
  let bA := Y.atlasStr A
  let Uover : StackOver S := ⟨schemeStack U, HodgeAtoms.schemeStackMap bA⟩
  have hUoverStr : ∀ (T : Scheme.{u}) (h : T ⟶ U),
      Uover.str (show (schemeStack U).toSchPseudofunctor.obj (.mk (op T)) from
        ⟨⟨h⟩⟩) = h ≫ bA := fun T h => rfl
  let pHom : StackOver.Hom Uover Y :=
    StackOver.Hom.mk' p (by
      intro T x
      obtain ⟨⟨h⟩⟩ := x
      rw [hUoverStr T h]
      exact hbU T h)
  let 𝒳B := StacksBridge.toCatFiberedInGroupoids B S hS Y
  let Uo : Stacks.AlgebraicGeometry.BigFppfOver B S hS := Stacks.AlgebraicGeometry.siteObject B S hS hBU bA
  let x : 𝒳B.val.p.Fiber Uo :=
    ⟨StacksBridge.toCatFiberedInGroupoidsObj B S hS
        (⟨⟨Uo, (A.map.app (.mk (op A.U))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩)⟩, rfl⟩ :
          StacksBridge.ToBigFppfObj B S hS Y),
      StacksBridge.toCatFiberedInGroupoids_p_obj B S hS _⟩
  let f₀ := Stacks.CategoryTheory.Functor.TwoYoneda.liftBased 𝒳B.val.p 𝒳B.isFiberedInGroupoids Uo x
  have hf₀ :=
    Stacks.CategoryTheory.Functor.TwoYoneda.liftBasedEvaluationIso 𝒳B.val.p 𝒳B.isFiberedInGroupoids Uo x
  have hrep : Stacks.AlgebraicGeometry.Stack.IsRepresentableByAlgebraicSpaces B S hS f₀ :=
    StacksBridge.isRepresentableByAlgebraicSpaces_atlasPoint B S hS Y hA A hBU f₀ ⟨hf₀⟩
  obtain ⟨_, hsmoothRel⟩ :=
    StacksBridge.hasRelativeProperty_atlasPoint B S hS Y h𝒳 hA A hBU f₀ ⟨hf₀⟩ hrep
  let Yraw : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, u} B S hS :=
    ⟨StacksBridge.toCatFiberedInGroupoids B S hS Y,
      StacksBridge.isAlgebraicStack_toCatFiberedInGroupoids.{u, u} B S hS Y h𝒳 hA⟩
  let fBraw : Stacks.AlgebraicGeometry.Stack.schemeStack.{u, u} B S hS Uo ⟶ Yraw :=
    Bicategory.InducedBicategory.mkHom (Bicategory.InducedBicategory.mkHom f₀)
  have hfBraw : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsSmooth B S hS fBraw :=
    Stacks.AlgebraicGeometry.Stack.isSmooth_of_isRelativelySmooth.{u, u} B S hS fBraw
      ⟨hrep, hsmoothRel⟩
  let eAlg : Yraw = StacksBridge.toAlgebraicStack.{u, u} B S hS Y h𝒳 hA :=
    (StacksBridge.toAlgebraicStack_eq.{u, u} B S hS Y h𝒳 hA).symm
  let fB : Stacks.AlgebraicGeometry.Stack.schemeStack.{u, u} B S hS Uo ⟶
      StacksBridge.toAlgebraicStack.{u, u} B S hS Y h𝒳 hA :=
    eAlg ▸ fBraw
  have hfB : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsSmooth B S hS fB :=
    Eq.rec (motive := fun (Z : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, u} B S hS)
        (h : Yraw = Z) =>
        Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsSmooth B S hS (h ▸ fBraw))
      hfBraw eAlg
  have hIso :
      ∃ eS : Stacks.StacksRepresentableCFG.EquivalenceOver
        ((StacksBridge.toCatFiberedInGroupoids B S hS Uover).val.p)
        ((Stacks.AlgebraicGeometry.Stack.schemeStack.{u, u} B S hS Uo).val.val.p),
        Nonempty (eS.hom.functor ⋙ Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor fB.hom ≅
          cast (congrArg
              (fun 𝒴 : Stacks.CategoryTheory.CatFiberedInGroupoids.{u, u, u + 1, u + 1}
                (Stacks.AlgebraicGeometry.BigFppfOver B S hS) =>
                (StacksBridge.toCatFiberedInGroupoids B S hS Uover).val.obj ⥤ 𝒴.val.obj)
              (StacksBridge.toAlgebraicStack_val B S hS Y h𝒳 hA).symm)
            (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
              (StacksBridge.toCatFiberedInGroupoidsMap B S hS pHom))) := by
    let src := StacksBridge.toCatFiberedInGroupoids B S hS Uover
    let tgtP := (Stacks.AlgebraicGeometry.Stack.schemeStack.{u, u} B S hS Uo).val.val.p
    let schemeOf (a : StacksBridge.ToBigFppfObj B S hS Uover) : a.base.left.obj ⟶ U :=
      a.fiber.down.as
    let siteArrow (a : StacksBridge.ToBigFppfObj B S hS Uover) : a.base.left ⟶ Uo.left :=
      ObjectProperty.homMk (schemeOf a)
    have hsite (a : StacksBridge.ToBigFppfObj B S hS Uover) :
        siteArrow a ≫ Uo.hom = a.base.hom := by
      apply ObjectProperty.hom_ext
      have hUhom : Uo.hom.hom = bA := rfl
      simp only [siteArrow, ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.homMk_hom,
        hUhom]
      have hfib : Uover.str a.fiber = schemeOf a ≫ bA := by
        have hη : a.fiber =
            (⟨⟨a.fiber.down.as⟩⟩ : ULift.{u + 1} (Discrete (a.base.left.obj ⟶ U))) := by
          cases a.fiber
          rfl
        rw [hη]
        exact hUoverStr a.base.left.obj a.fiber.down.as
      rw [← hfib]
      exact a.str_eq
    let sliceArrow (a : StacksBridge.ToBigFppfObj B S hS Uover) : a.base ⟶ Uo :=
      Over.homMk (siteArrow a) (hsite a)
    let F : StacksBridge.ToBigFppfObj B S hS Uover ⥤ Over Uo :=
      { obj a := Over.mk (sliceArrow a)
        map {a b} f := Over.homMk f.base (by
          ext
          simp only [sliceArrow, siteArrow, Over.comp_left, Over.mk_hom, Over.homMk_left,
            ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.homMk_hom]
          exact (Discrete.eq_of_hom f.fiber).symm)
        map_id a := by
          ext
          rfl
        map_comp {a b c} f g := by
          ext
          rfl }
    have hFover : F ⋙ Over.forget Uo = StacksBridge.toBigFppfProj B S hS Uover := by
      refine CategoryTheory.Functor.ext
        (fun a => (StacksBridge.toBigFppfProj_obj B S hS Uover a).symm) ?_
      intro a b f
      simp only [Functor.comp_map]
      rw [StacksBridge.toBigFppfProj_map]
      dsimp [F]
      simp [eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id]
    let G : Over Uo ⥤ StacksBridge.ToBigFppfObj B S hS Uover :=
      { obj q :=
          { base := q.left
            fiber := show (schemeStack U).toSchPseudofunctor.obj
                (.mk (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj q.left))) from
              ⟨⟨q.hom.left.hom⟩⟩
            str_eq := by
              rw [hUoverStr]
              have hw : q.hom.left ≫ Uo.hom = q.left.hom := Over.w q.hom
              apply congrArg (fun k => k.hom) at hw
              rw [ObjectProperty.FullSubcategory.comp_hom] at hw
              have hUh : Uo.hom.hom = bA := rfl
              rw [hUh] at hw
              exact hw }
        map {q r} φ :=
          ⟨φ.left, Discrete.eqToHom (by
            have hw : φ.left ≫ r.hom = q.hom := Over.w φ
            apply congrArg (fun k => k.left.hom) at hw
            rw [Over.comp_left, ObjectProperty.FullSubcategory.comp_hom] at hw
            exact hw.symm)⟩
        map_id q := by
          refine StacksBridge.ToBigFppfHom.ext (by rfl) ?_
          simp only [eqToHom_refl]
          exact Discrete.hom_eq
        map_comp {q r s} φ ψ := by
          refine StacksBridge.ToBigFppfHom.ext (by rfl) ?_
          simp only [eqToHom_refl]
          exact Discrete.hom_eq }
    have hGover : G ⋙ StacksBridge.toBigFppfProj B S hS Uover = Over.forget Uo := by
      refine CategoryTheory.Functor.ext
        (fun q => (StacksBridge.toBigFppfProj_obj B S hS Uover (G.obj q)).trans (by rfl)) ?_
      intro q r φ
      simp only [Functor.comp_map]
      rw [StacksBridge.toBigFppfProj_map]
      dsimp [G]
    let P : CategoryTheory.BasedCategory (Stacks.AlgebraicGeometry.BigFppfOver B S hS) :=
      { obj := StacksBridge.ToBigFppfObj B S hS Uover
        p := StacksBridge.toBigFppfProj B S hS Uover }
    have hval : src.val = P := StacksBridge.toCatFiberedInGroupoids_val B S hS Uover
    let e0 : Stacks.StacksRepresentableCFG.EquivalenceOver P.p tgtP :=
      { hom := ⟨F, hFover⟩
        inv := ⟨G, hGover⟩
        unitIso := NatIso.ofComponents
          (fun a => eqToIso (show G.obj (F.obj a) = a by rfl))
          (fun {a b} f => by
            simp only [NatIso.ofComponents_hom_app, eqToIso.hom, eqToHom_refl,
              Category.id_comp, Category.comp_id, Functor.id_map]
            refine StacksBridge.ToBigFppfHom.ext (by rfl) ?_
            exact Discrete.hom_eq)
        counitIso := NatIso.ofComponents
          (fun q => eqToIso (show F.obj (G.obj q) = q by rfl))
          (fun {q r} φ => by
            simp only [NatIso.ofComponents_hom_app, eqToIso.hom, eqToHom_refl,
              Category.id_comp, Category.comp_id, Functor.id_map]
            rfl)
        unit_over :=
          Stacks.StacksRepresentableCFG.whiskerRight_eq_eqToHom _ _ _ fun _ =>
            IsHomLift.id rfl
        counit_over :=
          Stacks.StacksRepresentableCFG.whiskerRight_eq_eqToHom _ _ _ fun _ =>
            IsHomLift.id rfl }
    let eS : Stacks.StacksRepresentableCFG.EquivalenceOver src.val.p tgtP :=
      hval.symm.rec (motive := fun C _ =>
        Stacks.StacksRepresentableCFG.EquivalenceOver C.p tgtP) e0
    refine ⟨eS, ?_⟩
    have heqToHomEq : ∀ {X X' Y Y' : Over Uo} (hX : X = X') (hY : Y = Y')
        {u : X ⟶ Y} {v : X' ⟶ Y'}, HEq u v →
        u = eqToHom hX ≫ v ≫ eqToHom hY.symm := by
      intro X X' Y Y' hX hY u v h
      cases hX; cases hY; cases h; simp
    have hcastObj : ∀ {C : BasedCategory (Stacks.AlgebraicGeometry.BigFppfOver B S hS)} (h : C = P)
        (J : C.obj ⥤ StacksBridge.ToBigFppfObj B S hS Uover)
        (hJ : HEq J (𝟭 (StacksBridge.ToBigFppfObj B S hS Uover))) (a : C.obj),
        cast (congrArg (fun C => C.obj) h) a = J.obj a := by
      intro C h J hJ a
      cases h
      rw [eq_of_heq hJ]
      rfl
    have hcastMap : ∀ {C : BasedCategory (Stacks.AlgebraicGeometry.BigFppfOver B S hS)} (h : C = P)
        (J : C.obj ⥤ StacksBridge.ToBigFppfObj B S hS Uover)
        (hJ : HEq J (𝟭 (StacksBridge.ToBigFppfObj B S hS Uover)))
        {a b : C.obj} (f : a ⟶ b),
        HEq (F.map (@Eq.rec (BasedCategory (Stacks.AlgebraicGeometry.BigFppfOver B S hS)) C
            (fun C' h' => cast (congrArg (fun C => C.obj) h') a ⟶
              cast (congrArg (fun C => C.obj) h') b) f P h)) (F.map (J.map f)) := by
      intro C h J hJ a b f
      cases h
      rw [eq_of_heq hJ]
      exact HEq.rfl
    have hobjCast : ∀ {C : BasedCategory (Stacks.AlgebraicGeometry.BigFppfOver B S hS)} (h : src.val = C)
        (e : Stacks.StacksRepresentableCFG.EquivalenceOver C.p tgtP) (a : src.val.obj),
        (show Stacks.StacksRepresentableCFG.EquivalenceOver src.val.p tgtP from
          h.symm.rec (motive := fun C _ => Stacks.StacksRepresentableCFG.EquivalenceOver C.p tgtP)
            e).hom.functor.obj a =
          (cast (congrArg (fun C => C.obj ⥤ Over Uo) h.symm) e.hom.functor).obj a := by
      intro C h e a
      cases h
      rfl
    have hfunCastObj : ∀ {C : BasedCategory (Stacks.AlgebraicGeometry.BigFppfOver B S hS)} (h : src.val = C)
        (J : C.obj ⥤ Over Uo) (a : src.val.obj),
        (cast (congrArg (fun C => C.obj ⥤ Over Uo) h.symm) J).obj a =
          J.obj (cast (congrArg (fun C => C.obj) h) a) := by
      intro C h J a
      cases h
      rfl
    have hcastFMap : ∀ {C : BasedCategory (Stacks.AlgebraicGeometry.BigFppfOver B S hS)} (h : src.val = C)
        (e : Stacks.StacksRepresentableCFG.EquivalenceOver C.p tgtP)
        {a b : src.val.obj} (f : a ⟶ b),
        HEq ((show Stacks.StacksRepresentableCFG.EquivalenceOver src.val.p tgtP from
            h.symm.rec (motive := fun C _ => Stacks.StacksRepresentableCFG.EquivalenceOver C.p tgtP)
              e).hom.functor.map f)
          (e.hom.functor.map (@Eq.rec (BasedCategory (Stacks.AlgebraicGeometry.BigFppfOver B S hS)) src.val
            (fun C' h' => cast (congrArg (fun C => C.obj) h') a ⟶
              cast (congrArg (fun C => C.obj) h') b) f C h)) := by
      intro C h e a b f
      cases h
      exact HEq.rfl
    have heSfun : eS.hom.functor =
        StacksBridge.toCatFiberedInGroupoidsToObj B S hS Uover ⋙ F := by
      have hobj : ∀ a, eS.hom.functor.obj a =
          (StacksBridge.toCatFiberedInGroupoidsToObj B S hS Uover ⋙ F).obj a := fun a =>
        (hobjCast hval e0 a).trans ((hfunCastObj hval F a).trans
          ((congrArg F.obj (hcastObj hval _
            (HodgeAtoms.Stack.StacksBridge.toCatFiberedInGroupoidsToObj_heq B S hS Uover) a)).trans
            rfl))
      refine CategoryTheory.Functor.ext hobj (fun {a b} f => ?_)
      exact heqToHomEq _ (hobj b) ((hcastFMap hval e0 f).trans
        ((hcastMap hval _
          (HodgeAtoms.Stack.StacksBridge.toCatFiberedInGroupoidsToObj_heq B S hS Uover) f).trans
          HEq.rfl))
    let GtY := StacksBridge.toCatFiberedInGroupoidsToObj B S hS Y
    let ENY : StacksBridge.ToBigFppfObj B S hS Y ⥤ 𝒳B.val.obj :=
      { obj b := StacksBridge.toCatFiberedInGroupoidsObj B S hS b
        map {b c} f := (Functor.FullyFaithful.ofFullyFaithful GtY).preimage
          (eqToHom (StacksBridge.toCatFiberedInGroupoidsToObj_obj B S hS b) ≫ f ≫
            eqToHom (StacksBridge.toCatFiberedInGroupoidsToObj_obj B S hS c).symm)
        map_id b := by
          apply (Functor.FullyFaithful.ofFullyFaithful GtY).map_injective
          rw [(Functor.FullyFaithful.ofFullyFaithful GtY).map_preimage,
            CategoryTheory.Functor.map_id]
          simp [eqToHom_trans]
        map_comp {b c d} f g := by
          apply (Functor.FullyFaithful.ofFullyFaithful GtY).map_injective
          rw [CategoryTheory.Functor.map_comp,
            (Functor.FullyFaithful.ofFullyFaithful GtY).map_preimage,
            (Functor.FullyFaithful.ofFullyFaithful GtY).map_preimage,
            (Functor.FullyFaithful.ofFullyFaithful GtY).map_preimage]
          simp [Category.assoc, eqToHom_trans] }
    have hENYobj : ∀ b, ENY.obj b = StacksBridge.toCatFiberedInGroupoidsObj B S hS b :=
      fun b => rfl
    have hENYmap : ∀ {b c} (f : b ⟶ c), GtY.map (ENY.map f) =
        eqToHom (StacksBridge.toCatFiberedInGroupoidsToObj_obj B S hS b) ≫ f ≫
          eqToHom (StacksBridge.toCatFiberedInGroupoidsToObj_obj B S hS c).symm :=
      fun f => (Functor.FullyFaithful.ofFullyFaithful GtY).map_preimage _
    have hENYGt : ENY ⋙ GtY = 𝟭 (StacksBridge.ToBigFppfObj B S hS Y) := by
      refine CategoryTheory.Functor.ext (fun b => ?_) (fun {b c} f => ?_)
      · rw [Functor.comp_obj, hENYobj]
        exact StacksBridge.toCatFiberedInGroupoidsToObj_obj B S hS b
      · simp only [Functor.comp_map, Functor.id_map, hENYmap, Category.comp_id, Category.id_comp]
    have hGtENY : GtY ⋙ ENY = 𝟭 𝒳B.val.obj := by
      refine CategoryTheory.Functor.ext (fun a => ?_) (fun {a b} α => ?_)
      · rw [Functor.comp_obj, hENYobj]
        exact StacksBridge.toCatFiberedInGroupoidsObj_toCatFiberedInGroupoidsToObj_obj B S hS a
      · apply (Functor.FullyFaithful.ofFullyFaithful GtY).map_injective
        simp only [Functor.comp_map, Functor.id_map, Functor.map_comp, hENYmap, eqToHom_map,
          Category.assoc, eqToHom_trans]
    have hENYover : ENY ⋙ 𝒳B.val.p = StacksBridge.toBigFppfProj B S hS Y := by
      have hcomp := StacksBridge.toCatFiberedInGroupoidsToObj_comp_proj B S hS Y
      calc ENY ⋙ 𝒳B.val.p
          = ENY ⋙ (GtY ⋙ StacksBridge.toBigFppfProj B S hS Y) := by rw [← hcomp]
        _ = (ENY ⋙ GtY) ⋙ StacksBridge.toBigFppfProj B S hS Y :=
            (Functor.assoc ENY GtY _).symm
        _ = StacksBridge.toBigFppfProj B S hS Y := by rw [hENYGt]; rfl
    let Ψ : BasedCategory.ofFunctor (Over.forget Uo) ⥤ᵇ BasedCategory.ofFunctor 𝒳B.val.p :=
      { toFunctor := G ⋙ StacksBridge.toBigFppfFunctor B S hS pHom ⋙ ENY
        w := by
          have h1 := StacksBridge.toBigFppfFunctor_comp_proj B S hS pHom
          calc (G ⋙ StacksBridge.toBigFppfFunctor B S hS pHom ⋙ ENY) ⋙ 𝒳B.val.p
              = G ⋙ StacksBridge.toBigFppfFunctor B S hS pHom ⋙ (ENY ⋙ 𝒳B.val.p) := by
                simp only [Functor.assoc]
            _ = G ⋙ StacksBridge.toBigFppfFunctor B S hS pHom ⋙
                  StacksBridge.toBigFppfProj B S hS Y := by rw [hENYover]
            _ = G ⋙ StacksBridge.toBigFppfProj B S hS Uover := by rw [h1]
            _ = Over.forget Uo := hGover }
    let xraw : StacksBridge.ToBigFppfObj B S hS Y :=
      ⟨⟨Uo, (A.map.app (.mk (Opposite.op A.U))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩)⟩, rfl⟩
    have hobjxval : x.val = StacksBridge.toCatFiberedInGroupoidsObj B S hS xraw := rfl
    have heU : (StacksBridge.toBigFppfFunctor B S hS pHom).obj
        (G.obj (Over.mk (𝟙 Uo))) = xraw := by
      rw [StacksBridge.toBigFppfFunctor_obj]
      rfl
    let ev := Stacks.CategoryTheory.Functor.twoYonedaEvaluation 𝒳B.val.p Uo
    haveI : ev.Full := Stacks.CategoryTheory.Functor.twoYonedaEvaluation_full 𝒳B.val.p 𝒳B.isFiberedInGroupoids Uo
    haveI : ev.Faithful := Stacks.CategoryTheory.Functor.twoYonedaEvaluation_faithful 𝒳B.val.p 𝒳B.isFiberedInGroupoids Uo
    have hevΦ : (ev.obj f₀).val =
        (Stacks.CategoryTheory.Functor.TwoYoneda.liftFunctor 𝒳B.val.p 𝒳B.isFiberedInGroupoids Uo x).obj
          (Over.mk (𝟙 Uo)) := rfl
    have hevΨ : (ev.obj Ψ).val = StacksBridge.toCatFiberedInGroupoidsObj B S hS
        ((StacksBridge.toBigFppfFunctor B S hS pHom).obj (G.obj (Over.mk (𝟙 Uo)))) := rfl
    have hφid : 𝒳B.val.p.IsHomLift (𝟙 Uo)
        (Stacks.CategoryTheory.Functor.TwoYoneda.chosenLift 𝒳B.val.p 𝒳B.isFiberedInGroupoids Uo x
          (Over.mk (𝟙 Uo))).φ :=
      (Stacks.CategoryTheory.Functor.TwoYoneda.chosenLift 𝒳B.val.p 𝒳B.isFiberedInGroupoids Uo x
        (Over.mk (𝟙 Uo))).isStronglyCartesian.toIsHomLift
    haveI := hφid
    haveI : IsGroupoid (𝒳B.val.p.Fiber Uo) := 𝒳B.isFiberedInGroupoids.fiber_isGroupoid Uo
    let isoΦ : ev.obj f₀ ≅ x :=
      eqToIso (Subtype.ext hevΦ) ≪≫ asIso (Functor.Fiber.homMk 𝒳B.val.p Uo
        (Stacks.CategoryTheory.Functor.TwoYoneda.chosenLift 𝒳B.val.p 𝒳B.isFiberedInGroupoids Uo x
          (Over.mk (𝟙 Uo))).φ) ≪≫ eqToIso (Subtype.ext rfl)
    let isoΨ : ev.obj Ψ ≅ x := eqToIso (Subtype.ext
      (hevΨ.trans ((congrArg (StacksBridge.toCatFiberedInGroupoidsObj B S hS) heU).trans
        hobjxval.symm)))
    let isoEv : ev.obj f₀ ≅ ev.obj Ψ := isoΦ ≪≫ isoΨ.symm
    let iBased : f₀ ≅ Ψ := ev.preimageIso isoEv
    let iNat : Stacks.CategoryTheory.Functor.TwoYoneda.liftFunctor 𝒳B.val.p 𝒳B.isFiberedInGroupoids Uo x ≅
        G ⋙ StacksBridge.toBigFppfFunctor B S hS pHom ⋙ ENY :=
      { hom := iBased.hom.toNatTrans
        inv := iBased.inv.toNatTrans
        hom_inv_id := by
          ext a
          exact congrArg (fun η => η.app a) iBased.hom_inv_id
        inv_hom_id := by
          ext a
          exact congrArg (fun η => η.app a) iBased.inv_hom_id }
    let GtU := StacksBridge.toCatFiberedInGroupoidsToObj B S hS Uover
    let i2 : (GtU ⋙ F) ⋙
        Stacks.CategoryTheory.Functor.TwoYoneda.liftFunctor 𝒳B.val.p 𝒳B.isFiberedInGroupoids Uo x ≅
        (GtU ⋙ F) ⋙ (G ⋙ (StacksBridge.toBigFppfFunctor B S hS pHom ⋙ ENY)) :=
      CategoryTheory.Functor.isoWhiskerLeft (GtU ⋙ F) iNat
    let i3 : (GtU ⋙ F) ⋙ (G ⋙ (StacksBridge.toBigFppfFunctor B S hS pHom ⋙ ENY)) ≅
        GtU ⋙ (StacksBridge.toBigFppfFunctor B S hS pHom ⋙ ENY) :=
      calc (GtU ⋙ F) ⋙ (G ⋙ (StacksBridge.toBigFppfFunctor B S hS pHom ⋙ ENY))
          ≅ ((GtU ⋙ (F ⋙ G)) ⋙ (StacksBridge.toBigFppfFunctor B S hS pHom ⋙ ENY)) :=
            eqToIso ((CategoryTheory.Functor.assoc GtU F _).trans
              ((congrArg (GtU ⋙ ·) (CategoryTheory.Functor.assoc F G _).symm).trans
                (CategoryTheory.Functor.assoc GtU (F ⋙ G) _).symm))
        _ ≅ ((GtU ⋙ 𝟭 _) ⋙ (StacksBridge.toBigFppfFunctor B S hS pHom ⋙ ENY)) :=
            CategoryTheory.Functor.isoWhiskerRight
              (CategoryTheory.Functor.isoWhiskerLeft GtU e0.unitIso.symm) _
        _ ≅ GtU ⋙ (StacksBridge.toBigFppfFunctor B S hS pHom ⋙ ENY) :=
            eqToIso ((CategoryTheory.Functor.assoc GtU (𝟭 _) _).trans
              (congrArg (· ⋙ _) (CategoryTheory.Functor.id_comp GtU)))
    let i1 : (GtU ⋙ F) ⋙
        Stacks.CategoryTheory.Functor.TwoYoneda.liftFunctor 𝒳B.val.p 𝒳B.isFiberedInGroupoids Uo x ≅
        GtU ⋙ (StacksBridge.toBigFppfFunctor B S hS pHom ⋙ ENY) := i2 ≪≫ i3
    have hfunR : Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
        (StacksBridge.toCatFiberedInGroupoidsMap B S hS pHom) =
        GtU ⋙ (StacksBridge.toBigFppfFunctor B S hS pHom ⋙ ENY) := by
      have hobjR : ∀ a, (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
          (StacksBridge.toCatFiberedInGroupoidsMap B S hS pHom)).obj a =
          (GtU ⋙ (StacksBridge.toBigFppfFunctor B S hS pHom ⋙ ENY)).obj a :=
        fun a => StacksBridge.homFunctor_toCatFiberedInGroupoidsMap_obj B S hS pHom a
      refine CategoryTheory.Functor.ext hobjR (fun {a b} f => ?_)
      apply (Functor.FullyFaithful.ofFullyFaithful GtY).map_injective
      have hL := CategoryTheory.Functor.congr_hom
        (StacksBridge.homFunctor_toCatFiberedInGroupoidsMap_comp_toObj B S hS pHom) f
      simp only [CategoryTheory.Functor.comp_map, CategoryTheory.Functor.map_comp, hENYmap,
        eqToHom_map, Category.assoc, eqToHom_trans, eqToHom_trans_assoc] at hL ⊢
      exact hL
    have hLiftRaw : Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor fBraw.hom =
        Stacks.CategoryTheory.Functor.TwoYoneda.liftFunctor 𝒳B.val.p 𝒳B.isFiberedInGroupoids Uo x := rfl
    have hLiftGen : ∀ {Z : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, u} B S hS}
        (h : Yraw = Z),
        Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor ((h ▸ fBraw).hom) =
          cast (congrArg (fun Z => Over Uo ⥤ Z.val.val.obj) h)
            (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor fBraw.hom) := by
      intro Z h
      cases h
      rfl
    have hLift : Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor fB.hom =
        cast (congrArg (fun 𝒴 : Stacks.CategoryTheory.CatFiberedInGroupoids.{u, u, u + 1, u + 1} (Stacks.AlgebraicGeometry.BigFppfOver B S hS) =>
          Over Uo ⥤ 𝒴.val.obj)
          (StacksBridge.toAlgebraicStack_val.{u, u} B S hS Y h𝒳 hA).symm)
          (Stacks.CategoryTheory.Functor.TwoYoneda.liftFunctor 𝒳B.val.p 𝒳B.isFiberedInGroupoids Uo x) := by
      have h1 := hLiftGen eAlg
      rw [hLiftRaw] at h1
      exact h1
    have castComp : ∀ {𝒴1 𝒴2 : Stacks.CategoryTheory.CatFiberedInGroupoids.{u, u, u + 1, u + 1} (Stacks.AlgebraicGeometry.BigFppfOver B S hS)} (e : 𝒴1 = 𝒴2)
        (A₀ : (StacksBridge.toCatFiberedInGroupoids B S hS Uover).val.obj ⥤ Over Uo)
        (L : Over Uo ⥤ 𝒴1.val.obj),
        cast (congrArg (fun 𝒴 => (StacksBridge.toCatFiberedInGroupoids B S hS Uover).val.obj ⥤
          𝒴.val.obj) e) (A₀ ⋙ L) =
          A₀ ⋙ cast (congrArg (fun 𝒴 => Over Uo ⥤ 𝒴.val.obj) e) L := by
      intro 𝒴1 𝒴2 e A₀ L
      cases e
      rfl
    have hL : eS.hom.functor ⋙ Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor fB.hom =
        cast (congrArg (fun 𝒴 : Stacks.CategoryTheory.CatFiberedInGroupoids.{u, u, u + 1, u + 1} (Stacks.AlgebraicGeometry.BigFppfOver B S hS) =>
          (StacksBridge.toCatFiberedInGroupoids B S hS Uover).val.obj ⥤ 𝒴.val.obj)
          (StacksBridge.toAlgebraicStack_val.{u, u} B S hS Y h𝒳 hA).symm)
          ((StacksBridge.toCatFiberedInGroupoidsToObj B S hS Uover ⋙ F) ⋙
            Stacks.CategoryTheory.Functor.TwoYoneda.liftFunctor 𝒳B.val.p 𝒳B.isFiberedInGroupoids Uo x) := by
      rw [heSfun, hLift]
      exact (castComp (StacksBridge.toAlgebraicStack_val.{u, u} B S hS Y h𝒳 hA).symm _ _).symm
    have hR : cast (congrArg (fun 𝒴 : Stacks.CategoryTheory.CatFiberedInGroupoids.{u, u, u + 1, u + 1} (Stacks.AlgebraicGeometry.BigFppfOver B S hS) =>
          (StacksBridge.toCatFiberedInGroupoids B S hS Uover).val.obj ⥤ 𝒴.val.obj)
          (StacksBridge.toAlgebraicStack_val.{u, u} B S hS Y h𝒳 hA).symm)
          (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
            (StacksBridge.toCatFiberedInGroupoidsMap B S hS pHom)) =
        cast (congrArg (fun 𝒴 : Stacks.CategoryTheory.CatFiberedInGroupoids.{u, u, u + 1, u + 1} (Stacks.AlgebraicGeometry.BigFppfOver B S hS) =>
          (StacksBridge.toCatFiberedInGroupoids B S hS Uover).val.obj ⥤ 𝒴.val.obj)
          (StacksBridge.toAlgebraicStack_val.{u, u} B S hS Y h𝒳 hA).symm)
          (StacksBridge.toCatFiberedInGroupoidsToObj B S hS Uover ⋙
            (StacksBridge.toBigFppfFunctor B S hS pHom ⋙ ENY)) :=
      congrArg _ hfunR
    have castIso : ∀ {𝒴1 𝒴2 : Stacks.CategoryTheory.CatFiberedInGroupoids.{u, u, u + 1, u + 1} (Stacks.AlgebraicGeometry.BigFppfOver B S hS)} (e : 𝒴1 = 𝒴2)
        {F0 G0 : (StacksBridge.toCatFiberedInGroupoids B S hS Uover).val.obj ⥤ 𝒴1.val.obj}
        (i : F0 ≅ G0),
        cast (congrArg (fun 𝒴 => (StacksBridge.toCatFiberedInGroupoids B S hS Uover).val.obj ⥤
          𝒴.val.obj) e) F0 ≅
          cast (congrArg (fun 𝒴 => (StacksBridge.toCatFiberedInGroupoids B S hS Uover).val.obj ⥤
            𝒴.val.obj) e) G0 := by
      intro 𝒴1 𝒴2 e F0 G0 i
      cases e
      exact i
    refine ⟨eqToIso hL ≪≫ castIso (StacksBridge.toAlgebraicStack_val.{u, u} B S hS Y h𝒳 hA).symm i1 ≪≫
      (eqToIso hR).symm⟩
  obtain ⟨eS, heS⟩ := hIso
  exact ⟨pHom, fB, eS, rfl, hfB, heS⟩

end HodgeAtoms.Stack.IntegralSubstack
