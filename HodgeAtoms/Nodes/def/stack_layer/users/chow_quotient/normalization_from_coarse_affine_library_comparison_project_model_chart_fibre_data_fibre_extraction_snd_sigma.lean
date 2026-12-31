module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
public import StacksFrontier.AlgebraicGeometry.Stacks.NormalizationBaseChange
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import StacksFrontier.CategoryTheory.TwoFibreProduct.Fibres
import StacksFrontier.Deformation.ArtinCriteria.RimSchlessingerEquivalenceOver
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat.api
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_library_comparison_project_model_chart_fibre_data_fibre_extraction_snd_sigma_natiso_left
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_map.api
import StacksFrontier.AlgebraicGeometry.Stacks.VersalChartSmoothBaseChange
import StacksFrontier.AlgebraicGeometry.Stacks.SetoidRepresentability
import StacksFrontier.AlgebraicGeometry.Stacks.RepresentingMapFibrewisePullback

public section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Second component up to the twist `σ`: for the functor built from the total equivalences, the compatibility of the total equivalence with the second projections (through `eS`, whose underlying scheme maps are postcomposition with `σ`) and the chart equality of projections give that the second component followed by `σ` is the normalization projection to `U`. -/
@[blueprint "def.stack_layer.users.chow_quotient.normalization_from_coarse_affine_library_comparison_project_model_chart.fibre_data_fibre_extraction_snd_sigma"]
theorem normalization_from_coarse_affine_library_comparison_project_model_chart_fibre_data_fibre_extraction_snd_sigma
    (K : Type u) [Field K]
    (X : StackOver (Spec (CommRingCat.of K))) (W : IntegralClosedSubstack X)
    (U : Scheme.{u})
    (p : (schemeStack U).toSchPseudofunctor.StrongTrans W.W.toStack.toSchPseudofunctor)
    (bU : U ⟶ Spec (CommRingCat.of K))
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hS : B.Contains (Spec (CommRingCat.of K)))
    (hBU : B.Contains U)
    (hUfin : ∀ V : U.Opens, IsCompact (V : Set U) → (irreducibleComponents V).Finite)
    (𝒳ν : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, u} B (Spec (CommRingCat.of K)) hS)
    (𝒳W : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, u} B (Spec (CommRingCat.of K)) hS)
    (ν : 𝒳ν ⟶ 𝒳W)
    (fB : Stacks.AlgebraicGeometry.Stack.schemeStack.{u, u} B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) ⟶ 𝒳W)
    (P : Stacks.CategoryTheory.Bicategory.TwoCommSq fB ν)
    (S : StackOver (Spec (CommRingCat.of K)))
    (νproj : StackOver.Hom S (W.W.toStackOver X))
    (pHom : StackOver.Hom ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩ (W.W.toStackOver X))
    (hpleft : pHom.left = p)
    (V : (Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS)ᵒᵖ ⥤ Type u)
    (hV : Stacks.AlgebraicGeometry.IsAlgebraicSpace B _ hS V)
    (eV : Stacks.StacksRepresentableCFG.EquivalenceOver P.pt.val.val.p
      (Stacks.CategoryTheory.presheafOfCategories (V ⋙ typeToCat)).p)
    (eIso : V ≅ yoneda.obj (Stacks.AlgebraicGeometry.Space.normSpace B _ hS
      (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin))
    (heq : eIso.hom ≫ yoneda.map (Stacks.AlgebraicGeometry.Space.normSpaceProj B _ hS
        (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin) =
      Stacks.AlgebraicGeometry.Stack.representingMap B _ hS P.pt.val
        (Stacks.AlgebraicGeometry.Stack.schemeStack.{u, u} B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU)).val V
        (yoneda.obj (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU)) eV
        (Stacks.CategoryTheory.PresheafOfCategories.sliceElementsEquivalenceOver (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU)) P.fst.hom)
    (E : Stacks.StacksRepresentableCFG.EquivalenceOver
      ((StacksBridge.toCatFiberedInGroupoids B _ hS
        (StackOver.twoFibreProduct νproj pHom)).val.p) P.pt.val.val.p)
    (eS : Stacks.StacksRepresentableCFG.EquivalenceOver
      ((StacksBridge.toCatFiberedInGroupoids B _ hS
        ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩).val.p)
      ((Stacks.AlgebraicGeometry.Stack.schemeStack.{u, u} B _ hS
        (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU)).val.val.p))
    (hcompat : Nonempty (E.hom.functor ⋙ Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor P.fst.hom ≅
      Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
          (StacksBridge.toCatFiberedInGroupoidsMap B _ hS
            (StackOver.twoFibreProductSnd νproj pHom)) ⋙ eS.hom.functor))
    (F : ∀ T : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS,
        Discrete (V.obj (op T)) ⥤ ((StacksBridge.toCatFiberedInGroupoids B _ hS (StackOver.twoFibreProduct νproj pHom)).val.p).Fiber T)
    (hFpin : ∀ (T : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS) (w : Discrete (V.obj (op T))),
        (F T).obj w = (((@IsDiscrete.equivalenceOfEquiv _ _ _ (Stacks.CategoryTheory.PresheafOfCategories.isDiscrete_fiber_discreteProjection V T) (Stacks.CategoryTheory.PresheafOfCategories.discreteFiberEquiv V T).symm).functor ⋙ Stacks.CategoryTheory.Functor.fiberMap (Stacks.CategoryTheory.presheafOfCategories (V ⋙ typeToCat)).p ((StacksBridge.toCatFiberedInGroupoids B _ hS (StackOver.twoFibreProduct νproj pHom)).val.p) (E.trans eV).inv.functor (E.trans eV).inv.w T)).obj w)
    (σ : Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU ⟶ Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU)
    (hσ : ∀ z : StacksBridge.ToBigFppfObj B _ hS ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩,
        (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map
            ((eS.hom.functor.obj (StacksBridge.toCatFiberedInGroupoidsObj B _ hS z)).hom) =
          cast (congrArg (fun S : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS => ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj S ⟶ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU))) (((Functor.congr_obj eS.hom.w (StacksBridge.toCatFiberedInGroupoidsObj B _ hS z)).trans (StacksBridge.toCatFiberedInGroupoids_p_obj B _ hS z)).symm)) (z.fiber.down.as ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map σ)) :
    ∀ (T : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS) (v : V.obj (op T)),
      ((((StacksBridge.toCatFiberedInGroupoidsToObj B _ hS
            (StackOver.twoFibreProduct νproj pHom)).obj
            ((F T).obj (Discrete.mk v)).val).fiber :
          (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left pHom.left).obj
            ⟨op (((StacksBridge.toCatFiberedInGroupoidsToObj B _ hS
              (StackOver.twoFibreProduct νproj pHom)).obj
              ((F T).obj (Discrete.mk v)).val).base).left.obj⟩).snd.down.as ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map σ) =
        cast (congrArg (fun S : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS => ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj S ⟶ U)) (((StacksBridge.toCatFiberedInGroupoids_p_obj_toObj B _ hS _).symm.trans ((F T).obj (Discrete.mk v)).property).symm)) ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map ((eIso.hom.app (op T) v) ≫ Stacks.AlgebraicGeometry.Space.normSpaceProj B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin)) := by
  intro T v
  obtain ⟨α⟩ := hcompat
  set a := (F T).obj (Discrete.mk v) with ha_def
  set z := (StacksBridge.toCatFiberedInGroupoidsToObj B _ hS
    (StackOver.twoFibreProduct νproj pHom)).obj a.val with hz_def
  set z2 := (StacksBridge.toBigFppfFunctor B _ hS
    (StackOver.twoFibreProductSnd νproj pHom)).obj z with hz2_def
  set w2 := (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
      (StacksBridge.toCatFiberedInGroupoidsMap B _ hS
        (StackOver.twoFibreProductSnd νproj pHom)) ⋙
      eS.hom.functor).obj a.val with hw2_def
  set u1 := E.hom.functor.obj a.val with hu1_def
  set w1 := (E.hom.functor ⋙ Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor P.fst.hom).obj a.val with hw1_def
  have hw2eq : w2 = eS.hom.functor.obj (StacksBridge.toCatFiberedInGroupoidsObj B _ hS z2) := by
    have key2 : (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
          (StacksBridge.toCatFiberedInGroupoidsMap B _ hS
            (StackOver.twoFibreProductSnd νproj pHom))).obj a.val =
        StacksBridge.toCatFiberedInGroupoidsObj B _ hS z2 := by
      rw [StacksBridge.homFunctor_toCatFiberedInGroupoidsMap_obj, ← hz_def, ← hz2_def]
    rw [hw2_def, Functor.comp_obj, key2]
  have haT : ((StacksBridge.toCatFiberedInGroupoids B _ hS
      (StackOver.twoFibreProduct νproj pHom)).val.p).obj a.val = T := a.property
  have hu1T : P.pt.val.val.p.obj u1 = T :=
    (Functor.congr_obj E.hom.w a.val).trans haT
  have hw1T : w1.left = T :=
    (Functor.congr_obj (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor_comp_p P.fst.hom) u1).trans hu1T
  have hzT : z.base = T := by
    have h := StacksBridge.toCatFiberedInGroupoids_p_obj_toObj B _ hS
      (𝒳 := StackOver.twoFibreProduct νproj pHom) a.val
    rw [haT] at h
    exact h.symm
  have hz2T : z2.base = T := by
    rw [hz2_def, StacksBridge.toBigFppfFunctor_obj_base]
    exact hzT
  have hw2T : w2.left = T := by
    rw [hw2eq]
    have h1 := Functor.congr_obj eS.hom.w (StacksBridge.toCatFiberedInGroupoidsObj B _ hS z2)
    have h2 := StacksBridge.toCatFiberedInGroupoids_p_obj B _ hS z2
    exact h1.trans (h2.trans hz2T)
  have hsecu1 : Stacks.CategoryTheory.PresheafOfCategories.sectionOfObj eV u1 hu1T = v := by
    have hsecTrans : Stacks.CategoryTheory.PresheafOfCategories.sectionOfObj (E.trans eV) a.val haT = v := by
      have hpin := hFpin T (Discrete.mk v)
      rw [← ha_def] at hpin
      have hval : a.val = (E.trans eV).inv.functor.obj
          (⟨T, Discrete.mk v⟩ : (Stacks.CategoryTheory.presheafOfCategories (V ⋙ typeToCat)).obj) := by
        rw [hpin]
        rfl
      have hφ : ((StacksBridge.toCatFiberedInGroupoids B _ hS
            (StackOver.twoFibreProduct νproj pHom)).val.p).IsHomLift (𝟙 T)
          (eqToHom hval) := by
        apply CategoryTheory.IsHomLift.of_fac' _ (𝟙 T) (eqToHom hval) haT
          ((Functor.congr_obj (E.trans eV).inv.w _).trans rfl)
        rw [eqToHom_map, Category.id_comp, eqToHom_trans]
      exact (Stacks.CategoryTheory.PresheafOfCategories.sectionOfObj_eq_of_hom (E.trans eV) haT
        ((Functor.congr_obj (E.trans eV).inv.w _).trans rfl) (eqToHom hval) hφ).trans
        (Stacks.CategoryTheory.PresheafOfCategories.sectionOfObj_inv_obj (E.trans eV) _)
    rw [← hsecTrans]
    exact (Stacks.CategoryTheory.PresheafOfCategories.sectionOfObj_trans E eV a.val haT).symm
  have hg : (Stacks.AlgebraicGeometry.Stack.representingMap B _ hS P.pt.val
        (Stacks.AlgebraicGeometry.Stack.schemeStack.{u, u} B _ hS
          (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU)).val V
        (yoneda.obj (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU)) eV
        (Stacks.CategoryTheory.PresheafOfCategories.sliceElementsEquivalenceOver (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU))
        P.fst.hom).app (op T) v =
      (eIso.hom.app (op T) v) ≫
        Stacks.AlgebraicGeometry.Space.normSpaceProj B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin := by
    have h2 : ((eIso.hom ≫ yoneda.map
          (Stacks.AlgebraicGeometry.Space.normSpaceProj B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin)).app
          (op T)) v =
        (Stacks.AlgebraicGeometry.Stack.representingMap B _ hS P.pt.val
          (Stacks.AlgebraicGeometry.Stack.schemeStack.{u, u} B _ hS
            (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU)).val V
          (yoneda.obj (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU)) eV
          (Stacks.CategoryTheory.PresheafOfCategories.sliceElementsEquivalenceOver (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU))
          P.fst.hom).app (op T) v := by
      rw [heq]
    simpa using h2.symm
  have hsecw1 : Stacks.CategoryTheory.PresheafOfCategories.sectionOfObj
        (Stacks.CategoryTheory.PresheafOfCategories.sliceElementsEquivalenceOver (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU))
        w1 hw1T =
      (eIso.hom.app (op T) v) ≫
        Stacks.AlgebraicGeometry.Space.normSpaceProj B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin := by
    have hrep := Stacks.AlgebraicGeometry.Stack.representingMap_app_sectionOfObj
      (eA := eV)
      (eB := Stacks.CategoryTheory.PresheafOfCategories.sliceElementsEquivalenceOver (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU))
      P.fst.hom u1 hu1T
    rw [hsecu1, hg] at hrep
    exact hrep.symm
  have hsecw1' : Stacks.CategoryTheory.PresheafOfCategories.sectionOfObj
        (Stacks.CategoryTheory.PresheafOfCategories.sliceElementsEquivalenceOver (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU))
        w1 hw1T = eqToHom hw1T.symm ≫ w1.hom :=
    Stacks.AlgebraicGeometry.Stack.sectionOfObj_sliceElementsEquivalenceOver w1 hw1T
  have hsecw2' : Stacks.CategoryTheory.PresheafOfCategories.sectionOfObj
        (Stacks.CategoryTheory.PresheafOfCategories.sliceElementsEquivalenceOver (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU))
        w2 hw2T = eqToHom hw2T.symm ≫ w2.hom :=
    Stacks.AlgebraicGeometry.Stack.sectionOfObj_sliceElementsEquivalenceOver w2 hw2T
  have hF1 : (E.hom.functor ⋙ Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor P.fst.hom) ⋙
        Over.forget (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) =
      ((StacksBridge.toCatFiberedInGroupoids B _ hS
        (StackOver.twoFibreProduct νproj pHom)).val.p) :=
    calc (E.hom.functor ⋙ Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor P.fst.hom) ⋙
          Over.forget (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU)
        = E.hom.functor ⋙ (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor P.fst.hom ⋙
            Over.forget (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU)) := Functor.assoc _ _ _
      _ = E.hom.functor ⋙ P.pt.val.val.p :=
          congrArg (E.hom.functor ⋙ ·) (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor_comp_p P.fst.hom)
      _ = ((StacksBridge.toCatFiberedInGroupoids B _ hS
            (StackOver.twoFibreProduct νproj pHom)).val.p) := E.hom.w
  have hF2 : (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
        (StacksBridge.toCatFiberedInGroupoidsMap B _ hS
          (StackOver.twoFibreProductSnd νproj pHom)) ⋙ eS.hom.functor) ⋙
        Over.forget (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) =
      ((StacksBridge.toCatFiberedInGroupoids B _ hS
        (StackOver.twoFibreProduct νproj pHom)).val.p) :=
    calc (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
          (StacksBridge.toCatFiberedInGroupoidsMap B _ hS
            (StackOver.twoFibreProductSnd νproj pHom)) ⋙ eS.hom.functor) ⋙
          Over.forget (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU)
        = Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
            (StacksBridge.toCatFiberedInGroupoidsMap B _ hS
              (StackOver.twoFibreProductSnd νproj pHom)) ⋙
            (eS.hom.functor ⋙ Over.forget (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU)) := Functor.assoc _ _ _
      _ = Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
            (StacksBridge.toCatFiberedInGroupoidsMap B _ hS
              (StackOver.twoFibreProductSnd νproj pHom)) ⋙
            ((StacksBridge.toCatFiberedInGroupoids B _ hS
              ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩).val.p) :=
          congrArg (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
            (StacksBridge.toCatFiberedInGroupoidsMap B _ hS
              (StackOver.twoFibreProductSnd νproj pHom)) ⋙ ·) eS.hom.w
      _ = ((StacksBridge.toCatFiberedInGroupoids B _ hS
            (StackOver.twoFibreProduct νproj pHom)).val.p) :=
          Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor_comp_p _
  have hpSource : ((StacksBridge.toCatFiberedInGroupoids B _ hS
        (StackOver.twoFibreProduct νproj pHom)).val.p).IsFibered :=
    ((↑(StacksBridge.toCatFiberedInGroupoids B _ hS
        (StackOver.twoFibreProduct νproj pHom)) :
      Stacks.CategoryTheory.CatFiberedInGroupoids (Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS)).property).isFibered
  have hαleft := natIsoOverLeftEqToHom K B hS
    ((StacksBridge.toCatFiberedInGroupoids B _ hS
      (StackOver.twoFibreProduct νproj pHom)).val.p)
    hpSource hF1 hF2 α a.val
  have hαw : w1.hom = (α.hom.app a.val).left ≫ w2.hom := (α.hom.app a.val).w.symm
  have hgeq : (eIso.hom.app (op T) v) ≫
        Stacks.AlgebraicGeometry.Space.normSpaceProj B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin =
      eqToHom hw2T.symm ≫ w2.hom := by
    rw [← hsecw1, hsecw1', hαw, hαleft]
    simp [eqToHom_trans]
  have hσz2 := hσ z2
  have hbase : z2.base = z.base := StacksBridge.toBigFppfFunctor_obj_base B _ hS _ z
  have hfibHEq : HEq z2.fiber z.fiber.snd := by
    have h := StacksBridge.toBigFppfFunctor_obj_fiber B _ hS
      (StackOver.twoFibreProductSnd νproj pHom) z
    refine h.trans ?_
    simp only [StackOver.twoFibreProductSnd, Over.homMk_left,
      TauCeti.Stack.twoFiberProduct.snd_app_toFunctor]
    exact HEq.rfl
  have cast_heq' : ∀ {α β : Type u} (h : α = β) (x : α), HEq (cast h x) x := by
    intro α β h x
    cases h
    exact HEq.rfl
  have hw2hom : w2.hom =
      cast (congrArg (fun S : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS =>
        (S ⟶ Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU))
        (congrArg (fun o : Over (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) => o.left) hw2eq).symm)
        (eS.hom.functor.obj (StacksBridge.toCatFiberedInGroupoidsObj B _ hS z2)).hom := by
    apply eq_of_heq
    apply HEq.trans _ (cast_heq' _ _).symm
    exact hw2eq ▸ HEq.rfl
  have hdown2 : ∀ {S1 S2 : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS} (hSeq : S1 = S2)
      {x : (⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩ :
        StackOver (Spec (CommRingCat.of K))).X.toSchPseudofunctor.obj
          (.mk (op S1.left.obj))}
      {y : (⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩ :
        StackOver (Spec (CommRingCat.of K))).X.toSchPseudofunctor.obj
          (.mk (op S2.left.obj))},
      HEq x y → x.down.as ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map σ =
        cast (congrArg (fun S : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS =>
          ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj S ⟶ U)) hSeq.symm)
          (y.down.as ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map σ) := by
    intro S1 S2 hSeq x y h
    subst hSeq
    obtain rfl : x = y := eq_of_heq h
    simp
  have hz2fibCast : z2.fiber.down.as ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map σ =
      cast (congrArg (fun S : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS =>
        ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj S ⟶ U)) hbase.symm)
        (z.fiber.snd.down.as ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map σ) :=
    hdown2 hbase hfibHEq
  have hcastmap : ∀ {S T : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS} (h : S = T)
      (f : T ⟶ Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU),
      (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map
          (cast (congrArg (fun S : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS =>
            (S ⟶ Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU)) h.symm) f) =
        cast (congrArg (fun S : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS =>
            ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj S ⟶
              (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU))) h.symm)
          ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map f) := by
    intro S T h f
    cases h
    rfl
  have hcast : ∀ {X Y : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS} (h : X = Y)
      {Z : Scheme.{u}} (m : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj X ⟶ Z),
      cast (congrArg (fun S : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS =>
        ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj S ⟶ Z)) h) m =
        eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj h.symm) ≫ m := by
    intro X Y h Z m
    cases h
    simp
  have hcast2 : ∀ {X : Scheme.{u}} (h : X = X) {Z : Scheme.{u}} (m : X ⟶ Z),
      eqToHom h ≫ m = m := by
    intro X h Z m
    cases h
    simp
  have hgoal : T = z.base :=
    ((StacksBridge.toCatFiberedInGroupoids_p_obj_toObj B _ hS a.val).symm.trans
      a.property).symm
  have he : (eS.hom.functor.obj (StacksBridge.toCatFiberedInGroupoidsObj B _ hS z2)).left =
      z2.base :=
    (Functor.congr_obj eS.hom.w (StacksBridge.toCatFiberedInGroupoidsObj B _ hS z2)).trans
      (StacksBridge.toCatFiberedInGroupoids_p_obj B _ hS z2)
  have hcm := hcastmap (congrArg (fun o : Over (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) => o.left) hw2eq)
    (eS.hom.functor.obj (StacksBridge.toCatFiberedInGroupoidsObj B _ hS z2)).hom
  have hcm' : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map
        (cast (congrArg (fun S : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS =>
          (S ⟶ Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU))
          (congrArg (fun o : Over (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) => o.left) hw2eq).symm)
          (eS.hom.functor.obj (StacksBridge.toCatFiberedInGroupoidsObj B _ hS z2)).hom) =
      eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj
        (congrArg (fun o : Over (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) => o.left) hw2eq)) ≫
        (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map
          (eS.hom.functor.obj (StacksBridge.toCatFiberedInGroupoidsObj B _ hS z2)).hom :=
    hcm.trans (hcast (congrArg (fun o : Over (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) => o.left) hw2eq).symm _)
  have hσz2' : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map
        ((eS.hom.functor.obj (StacksBridge.toCatFiberedInGroupoidsObj B _ hS z2)).hom) =
      eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj he) ≫
        (z2.fiber.down.as ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map σ) :=
    hσz2.trans (hcast he.symm _)
  have hz2fibCast' : z2.fiber.down.as ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map σ =
      eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj hbase) ≫
        (z.fiber.snd.down.as ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map σ) :=
    hz2fibCast.trans (hcast hbase.symm _)
  rw [hcast hgoal, hgeq, Functor.map_comp, hw2hom, hcm', hσz2', hz2fibCast']
  simp only [← Category.assoc, eqToHom_trans, hcast2, eqToHom_map]
  rfl

end HodgeAtoms.Stack.IntegralSubstack
