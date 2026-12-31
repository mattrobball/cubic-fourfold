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

public section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Fibre equivalence from the total equivalences over `B` alone: the composite of the discrete-fibre equivalence for `V` with the fibre functor of the inverse total equivalence is, at every test object `T`, an equivalence from the discrete category on `V(T)` to the fibre over `T` of the restriction to `B` of `S ×_W h_U`, natural in `T` for the fibred pullback. -/
@[blueprint "def.stack_layer.users.chow_quotient.normalization_from_coarse_affine_library_comparison_project_model_chart.fibre_data_fibre_extraction_fibre_equiv"]
theorem normalization_from_coarse_affine_library_comparison_project_model_chart_fibre_data_fibre_extraction_fibre_equiv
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
            (StackOver.twoFibreProductSnd νproj pHom)) ⋙ eS.hom.functor)) :
    ∃ F : ∀ T : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS,
        Discrete (V.obj (op T)) ⥤
          ((StacksBridge.toCatFiberedInGroupoids B _ hS (StackOver.twoFibreProduct νproj pHom)).val.p).Fiber T,
      (∀ T, (F T).IsEquivalence) ∧
      (∀ (T : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS) (w : Discrete (V.obj (op T))),
        (F T).obj w = (((@IsDiscrete.equivalenceOfEquiv _ _ _ (Stacks.CategoryTheory.PresheafOfCategories.isDiscrete_fiber_discreteProjection V T) (Stacks.CategoryTheory.PresheafOfCategories.discreteFiberEquiv V T).symm).functor ⋙ Stacks.CategoryTheory.Functor.fiberMap (Stacks.CategoryTheory.presheafOfCategories (V ⋙ typeToCat)).p ((StacksBridge.toCatFiberedInGroupoids B _ hS (StackOver.twoFibreProduct νproj pHom)).val.p) (E.trans eV).inv.functor (E.trans eV).inv.w T)).obj w) ∧
      (∀ {T T' : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS} (k : T ⟶ T'),
        Nonempty ((Discrete.functor (fun v => Discrete.mk (V.map k.op v)) ⋙ F T) ≅
          (F T' ⋙ @Stacks.CategoryTheory.Functor.IsFibered.fiberPullback _ _ _ _ _
            ((StacksBridge.toCatFiberedInGroupoids B _ hS
              (StackOver.twoFibreProduct νproj pHom)).property.isFibered) T' T k))) := by
  use fun T => (@IsDiscrete.equivalenceOfEquiv _ _ _
      (Stacks.CategoryTheory.PresheafOfCategories.isDiscrete_fiber_discreteProjection V T)
      (Stacks.CategoryTheory.PresheafOfCategories.discreteFiberEquiv V T).symm).functor ⋙
    Stacks.CategoryTheory.Functor.fiberMap (Stacks.CategoryTheory.presheafOfCategories (V ⋙ typeToCat)).p
      ((StacksBridge.toCatFiberedInGroupoids B _ hS
        (StackOver.twoFibreProduct νproj pHom)).val.p) (E.trans eV).inv.functor
      (E.trans eV).inv.w T
  refine ⟨?_, ?_, ?_⟩
  · intro T
    have hA : ((@IsDiscrete.equivalenceOfEquiv _ _ _
        (Stacks.CategoryTheory.PresheafOfCategories.isDiscrete_fiber_discreteProjection V T)
        (Stacks.CategoryTheory.PresheafOfCategories.discreteFiberEquiv V T).symm).functor).IsEquivalence :=
      (@IsDiscrete.equivalenceOfEquiv _ _ _
        (Stacks.CategoryTheory.PresheafOfCategories.isDiscrete_fiber_discreteProjection V T)
        (Stacks.CategoryTheory.PresheafOfCategories.discreteFiberEquiv V T).symm).isEquivalence_functor
    have hB : (Stacks.CategoryTheory.Functor.fiberMap (Stacks.CategoryTheory.presheafOfCategories (V ⋙ typeToCat)).p
        ((StacksBridge.toCatFiberedInGroupoids B _ hS
          (StackOver.twoFibreProduct νproj pHom)).val.p) (E.trans eV).inv.functor
        (E.trans eV).inv.w T).IsEquivalence :=
      Stacks.Deformation.Artin.isEquivalence_fiberMap_of_equivalenceOver (E.trans eV).symm T
    haveI := hA
    haveI := hB
    infer_instance
  · intro T w
    rfl
  · intro T T' k
    refine ⟨NatIso.ofComponents (fun w => ?_) ?_⟩
    · haveI : ((StacksBridge.toCatFiberedInGroupoids B _ hS
            (StackOver.twoFibreProduct νproj pHom)).val.p).IsFibered :=
          ((StacksBridge.toCatFiberedInGroupoids B _ hS
            (StackOver.twoFibreProduct νproj pHom)).property.isFibered)
      set a' := ((@IsDiscrete.equivalenceOfEquiv _ _ _
          (Stacks.CategoryTheory.PresheafOfCategories.isDiscrete_fiber_discreteProjection V T')
          (Stacks.CategoryTheory.PresheafOfCategories.discreteFiberEquiv V T').symm).functor).obj w with ha'def
      set a := ((@IsDiscrete.equivalenceOfEquiv _ _ _
          (Stacks.CategoryTheory.PresheafOfCategories.isDiscrete_fiber_discreteProjection V T)
          (Stacks.CategoryTheory.PresheafOfCategories.discreteFiberEquiv V T).symm).functor).obj
          ((Discrete.functor (fun v => Discrete.mk (V.map k.op v))).obj w) with hadef
      set pb := (((Stacks.CategoryTheory.Functor.chosenPullbacks (Stacks.CategoryTheory.PresheafOfCategories.discreteProjection V))).pullbackFunctor k).obj a' with hpbdef
      have ha'_eq : Stacks.CategoryTheory.PresheafOfCategories.discreteFiberEquiv V T' a' = w.as := by
        rw [ha'def]
        show Stacks.CategoryTheory.PresheafOfCategories.discreteFiberEquiv V T'
            (((@IsDiscrete.equivalenceOfEquiv _ _ _
              (Stacks.CategoryTheory.PresheafOfCategories.isDiscrete_fiber_discreteProjection V T')
              (Stacks.CategoryTheory.PresheafOfCategories.discreteFiberEquiv V T').symm).functor).obj
                (Discrete.mk w.as)) = w.as
        rw [IsDiscrete.equivalenceOfEquiv_functor_obj]
        exact Equiv.apply_symm_apply _ _
      have ha_eq : Stacks.CategoryTheory.PresheafOfCategories.discreteFiberEquiv V T a = V.map k.op w.as := by
        rw [hadef]
        simp
      have hpb_eq : Stacks.CategoryTheory.PresheafOfCategories.discreteFiberEquiv V T pb = V.map k.op w.as := by
        rw [Stacks.CategoryTheory.PresheafOfCategories.discreteFiberEquiv_eq_map_of_isHomLift V k a' pb
          (Functor.IsPreFibered.pullbackMap a'.property k)
          (Functor.IsPreFibered.pullbackMap.IsCartesian a'.property k).toIsHomLift, ha'_eq]
      have hab : a = pb :=
        (Stacks.CategoryTheory.PresheafOfCategories.discreteFiberEquiv V T).injective (ha_eq.trans hpb_eq.symm)
      have hval : a.val = pb.val := congrArg Subtype.val hab
      have hpbval : pb.val = Functor.IsPreFibered.pullbackObj a'.property k := rfl
      have hGa' : ((StacksBridge.toCatFiberedInGroupoids B _ hS
            (StackOver.twoFibreProduct νproj pHom)).val.p).obj
            ((E.trans eV).inv.functor.obj a'.val) = T' := by
        have h := congrArg (fun F : ((Stacks.CategoryTheory.presheafOfCategories (V ⋙ typeToCat)).obj) ⥤
            Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS => F.obj a'.val) (E.trans eV).inv.w
        exact h.trans a'.property
      have hstrong : ((Stacks.CategoryTheory.presheafOfCategories (V ⋙ typeToCat)).p).IsStronglyCartesian k
          (Functor.IsPreFibered.pullbackMap a'.property k) := inferInstance
      haveI hΦstrong : ((StacksBridge.toCatFiberedInGroupoids B _ hS
            (StackOver.twoFibreProduct νproj pHom)).val.p).IsStronglyCartesian k
          ((E.trans eV).inv.functor.map
            (Functor.IsPreFibered.pullbackMap a'.property k)) :=
        Stacks.CategoryTheory.Equivalence.isStronglyCartesian_map_functor
          ((E.trans eV).toEquivalence.symm)
          ((StacksBridge.toCatFiberedInGroupoids B _ hS
            (StackOver.twoFibreProduct νproj pHom)).val.p) (E.trans eV).inv.w k _ hstrong
      have hlift1 : ((StacksBridge.toCatFiberedInGroupoids B _ hS
            (StackOver.twoFibreProduct νproj pHom)).val.p).IsHomLift (𝟙 T)
          (Functor.IsCartesian.domainUniqueUpToIso
            ((StacksBridge.toCatFiberedInGroupoids B _ hS
              (StackOver.twoFibreProduct νproj pHom)).val.p) k
            (Functor.IsPreFibered.pullbackMap hGa' k)
            ((E.trans eV).inv.functor.map
              (Functor.IsPreFibered.pullbackMap a'.property k))).hom :=
        inferInstance
      have ha0 : ((StacksBridge.toCatFiberedInGroupoids B _ hS
            (StackOver.twoFibreProduct νproj pHom)).val.p).obj
            ((E.trans eV).inv.functor.obj a.val) = T := by
        have h := congrArg (fun F : ((Stacks.CategoryTheory.presheafOfCategories (V ⋙ typeToCat)).obj) ⥤
            Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS => F.obj a.val) (E.trans eV).inv.w
        exact h.trans a.property
      have hb0 : ((StacksBridge.toCatFiberedInGroupoids B _ hS
            (StackOver.twoFibreProduct νproj pHom)).val.p).obj
            ((E.trans eV).inv.functor.obj
              (Functor.IsPreFibered.pullbackObj a'.property k)) = T := by
        have h := congrArg (fun F : ((Stacks.CategoryTheory.presheafOfCategories (V ⋙ typeToCat)).obj) ⥤
            Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS =>
            F.obj (Functor.IsPreFibered.pullbackObj a'.property k)) (E.trans eV).inv.w
        exact h.trans (Functor.IsPreFibered.pullbackObj_proj a'.property k)
      have hlift0 : ((StacksBridge.toCatFiberedInGroupoids B _ hS
            (StackOver.twoFibreProduct νproj pHom)).val.p).IsHomLift (𝟙 T)
          (eqToIso (congrArg (E.trans eV).inv.functor.obj (hval.trans hpbval))).hom := by
        show ((StacksBridge.toCatFiberedInGroupoids B _ hS
            (StackOver.twoFibreProduct νproj pHom)).val.p).IsHomLift (𝟙 T)
          (eqToHom (congrArg (E.trans eV).inv.functor.obj (hval.trans hpbval)))
        exact CategoryTheory.IsHomLift.of_fac' _ _ _ ha0 hb0 (by
          simp only [CategoryTheory.eqToHom_map, CategoryTheory.eqToHom_trans,
            CategoryTheory.Category.id_comp, CategoryTheory.Category.comp_id])
      haveI := hlift0
      haveI := hlift1
      have hlift : ((StacksBridge.toCatFiberedInGroupoids B _ hS
            (StackOver.twoFibreProduct νproj pHom)).val.p).IsHomLift (𝟙 T)
          (((eqToIso (congrArg (E.trans eV).inv.functor.obj (hval.trans hpbval))).trans
            (Functor.IsCartesian.domainUniqueUpToIso
              ((StacksBridge.toCatFiberedInGroupoids B _ hS
                (StackOver.twoFibreProduct νproj pHom)).val.p) k
              (Functor.IsPreFibered.pullbackMap hGa' k)
              ((E.trans eV).inv.functor.map
                (Functor.IsPreFibered.pullbackMap a'.property k)))).hom) := by
        show ((StacksBridge.toCatFiberedInGroupoids B _ hS
              (StackOver.twoFibreProduct νproj pHom)).val.p).IsHomLift (𝟙 T)
            ((eqToIso (congrArg (E.trans eV).inv.functor.obj (hval.trans hpbval))).hom ≫
              (Functor.IsCartesian.domainUniqueUpToIso
                ((StacksBridge.toCatFiberedInGroupoids B _ hS
                  (StackOver.twoFibreProduct νproj pHom)).val.p) k
                (Functor.IsPreFibered.pullbackMap hGa' k)
                ((E.trans eV).inv.functor.map
                  (Functor.IsPreFibered.pullbackMap a'.property k))).hom)
        infer_instance
      exact Stacks.CategoryTheory.Functor.fiberIsoOfLift _
        ((eqToIso (congrArg (E.trans eV).inv.functor.obj (hval.trans hpbval))).trans
          (Functor.IsCartesian.domainUniqueUpToIso
            ((StacksBridge.toCatFiberedInGroupoids B _ hS
              (StackOver.twoFibreProduct νproj pHom)).val.p) k
            (Functor.IsPreFibered.pullbackMap hGa' k)
            ((E.trans eV).inv.functor.map
              (Functor.IsPreFibered.pullbackMap a'.property k)))) hlift
    · intro w w' φ
      obtain rfl : w = w' := Discrete.ext φ.eq
      have hφ : φ = 𝟙 w := Subsingleton.elim φ (𝟙 w)
      subst hφ
      simp

end HodgeAtoms.Stack.IntegralSubstack
