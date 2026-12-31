module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat.api
public import StacksFrontier.AlgebraicGeometry.Stacks.RepresentedTwoFibreProduct
import StacksFrontier.AlgebraicGeometry.Stacks.RepresentingMapFibrewisePullback
public import StacksFrontier.AlgebraicGeometry.Stacks.SchemePullbackTwoFibreProduct
public import StacksFrontier.AlgebraicGeometry.Stacks.PresheafFibredCategoryTwoFibreProduct
import StacksFrontier.AlgebraicGeometry.Stacks.ChowChangeOfBaseCarryBack
import StacksFrontier.AlgebraicGeometry.Stacks.DenseTestValuative.SchemeTwoCells
import StacksFrontier.AlgebraicGeometry.Stacks.VersalChartSmoothBaseChange
import StacksFrontier.CategoryTheory.TwoYoneda.Basic
import StacksFrontier.CategoryTheory.TwoYoneda.RepresentedPoint

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open CategoryTheory.Limits
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.StacksBridge

universe u w

/-- The section named by a composite into an algebraic space stack is the representing map
applied to the section named by the first factor. -/
theorem sq_section_comp_schemeStack (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) {F : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : Stacks.AlgebraicGeometry.IsAlgebraicSpace B S hS F) {V : Stacks.AlgebraicGeometry.BigFppfOver B S hS}
    {Qcat : Stacks.CategoryTheory.CatFiberedInGroupoids.{u, u, u + 1, u + 1} (Stacks.AlgebraicGeometry.BigFppfOver B S hS)}
    (ψ : Qcat ⟶ Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS V)
    (k : Stacks.AlgebraicGeometry.Stack.schemeStack.{u, w} B S hS V ⟶
      Stacks.AlgebraicGeometry.Stack.algebraicSpaceStack.{u, w} B S hS F hF)
    (x : Qcat.val.obj) :
    Stacks.CategoryTheory.PresheafOfCategories.sectionOfBasedFunctor (ψ ≫ k.hom).hom.toFunctor
        (ψ ≫ k.hom).hom.w x =
      (Stacks.AlgebraicGeometry.Stack.representingMap B S hS (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS V) (Stacks.AlgebraicGeometry.Stack.fibredCategory B S hS F)
        (yoneda.obj V) F (Stacks.CategoryTheory.PresheafOfCategories.sliceElementsEquivalenceOver V)
        (Stacks.StacksRepresentableCFG.EquivalenceOver.refl _) k.hom).app (op (Qcat.val.p.obj x))
        (Stacks.CategoryTheory.PresheafOfCategories.sectionOfObj
          (Stacks.CategoryTheory.PresheafOfCategories.sliceElementsEquivalenceOver V)
          (ψ.hom.toFunctor.obj x) (Functor.congr_obj ψ.hom.w x)) := by
  let y : (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS V).val.p.Fiber (Qcat.val.p.obj x) :=
    ⟨ψ.hom.toFunctor.obj x, Functor.congr_obj ψ.hom.w x⟩
  have h := Stacks.AlgebraicGeometry.Stack.representingMap_app_sectionOfObj
    (Stacks.CategoryTheory.PresheafOfCategories.sliceElementsEquivalenceOver V)
    (Stacks.StacksRepresentableCFG.EquivalenceOver.refl _) k.hom y.val y.property
  have h2 : Stacks.CategoryTheory.PresheafOfCategories.sectionOfObj
        (Stacks.StacksRepresentableCFG.EquivalenceOver.refl _)
        (k.hom.hom.toFunctor.obj y.val)
        ((congrArg (fun G => G.obj y.val) k.hom.hom.w).trans y.property) =
      Stacks.CategoryTheory.PresheafOfCategories.sectionOfBasedFunctor (ψ ≫ k.hom).hom.toFunctor
        (ψ ≫ k.hom).hom.w x := by
    simp only [Stacks.CategoryTheory.PresheafOfCategories.sectionOfObj, Stacks.CategoryTheory.PresheafOfCategories.sectionOfBasedFunctor]
    rfl
  exact h2.trans h.symm


/-- The square of scheme stacks over two maps into an algebraic space stack, attached to a
pullback square of the representing presheaves, is a 2-fibre product: given a pullback square
of representing presheaves `yoneda WB → yoneda U, yoneda Ac → F`, the square of scheme stacks
built from `r`, `projA` and the two maps into the algebraic space stack of `F` is a
two-fibre product in algebraic stacks over the site. -/
@[blueprint "def.stack_layer.stacks_bridge.proper_map_to_space_common_atlas_square"]
theorem exists_iso_isTwoFibreProduct_schemeSquare (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) {F : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : Stacks.AlgebraicGeometry.IsAlgebraicSpace B S hS F)
    {U Ac WB : Stacks.AlgebraicGeometry.BigFppfOver B S hS}
    (g : Stacks.AlgebraicGeometry.Stack.schemeStack.{u, w} B S hS U ⟶
      Stacks.AlgebraicGeometry.Stack.algebraicSpaceStack.{u, w} B S hS F hF)
    (k : Stacks.AlgebraicGeometry.Stack.schemeStack.{u, w} B S hS Ac ⟶
      Stacks.AlgebraicGeometry.Stack.algebraicSpaceStack.{u, w} B S hS F hF)
    (r : WB ⟶ U) (projA : WB ⟶ Ac)
    (hpb : IsPullback (yoneda.map r) (yoneda.map projA)
      (Stacks.AlgebraicGeometry.Stack.representingMap B S hS
        (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS U)
        (Stacks.AlgebraicGeometry.Stack.fibredCategory B S hS F)
        (yoneda.obj U) F (Stacks.CategoryTheory.PresheafOfCategories.sliceElementsEquivalenceOver U)
        (Stacks.StacksRepresentableCFG.EquivalenceOver.refl _) g.hom)
      (Stacks.AlgebraicGeometry.Stack.representingMap B S hS
        (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS Ac)
        (Stacks.AlgebraicGeometry.Stack.fibredCategory B S hS F)
        (yoneda.obj Ac) F (Stacks.CategoryTheory.PresheafOfCategories.sliceElementsEquivalenceOver Ac)
        (Stacks.StacksRepresentableCFG.EquivalenceOver.refl _) k.hom)) :
    ∃ iso : Stacks.AlgebraicGeometry.Stack.schemeStackMap.{u, w} B S hS r ≫ g ≅
        Stacks.AlgebraicGeometry.Stack.schemeStackMap.{u, w} B S hS projA ≫ k,
      Nonempty (Stacks.CategoryTheory.Bicategory.IsTwoFibreProduct
        (⟨Stacks.AlgebraicGeometry.Stack.schemeStack.{u, w} B S hS WB,
          Stacks.AlgebraicGeometry.Stack.schemeStackMap.{u, w} B S hS r,
          Stacks.AlgebraicGeometry.Stack.schemeStackMap.{u, w} B S hS projA, iso⟩ :
          Stacks.CategoryTheory.Bicategory.TwoCommSq g k)) := by
  have hsecEq : ∀ {T : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (m : T ⟶ WB),
      (Stacks.AlgebraicGeometry.Stack.representingMap B S hS (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS U) (Stacks.AlgebraicGeometry.Stack.fibredCategory B S hS F)
          (yoneda.obj U) F (Stacks.CategoryTheory.PresheafOfCategories.sliceElementsEquivalenceOver U)
          (Stacks.StacksRepresentableCFG.EquivalenceOver.refl _) g.hom).app (op T) (m ≫ r) =
        (Stacks.AlgebraicGeometry.Stack.representingMap B S hS (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS Ac) (Stacks.AlgebraicGeometry.Stack.fibredCategory B S hS F)
          (yoneda.obj Ac) F (Stacks.CategoryTheory.PresheafOfCategories.sliceElementsEquivalenceOver Ac)
          (Stacks.StacksRepresentableCFG.EquivalenceOver.refl _) k.hom).app (op T) (m ≫ projA) := by
    intro T m
    have h := congrFun (congrArg (fun η => η.app (op T)) hpb.w) m
    simp only [NatTrans.comp_app] at h
    exact h
  have eqToHom_self : ∀ {X : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (h : X = X), eqToHom h = 𝟙 X := by
    intro X h
    cases h
    rfl
  have hsecMap : ∀ {V W' : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (s : W' ⟶ V) {T : Stacks.AlgebraicGeometry.BigFppfOver B S hS}
      (m : T ⟶ W')
      (h : ((Stacks.AlgebraicGeometry.Stack.schemeFibredCategoryMap B S hS s).hom.toFunctor ⋙
          (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS V).val.p).obj (Over.mk m) =
        (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS W').val.p.obj (Over.mk m)),
      Stacks.CategoryTheory.PresheafOfCategories.sectionOfObj (Stacks.CategoryTheory.PresheafOfCategories.sliceElementsEquivalenceOver V)
          ((Stacks.AlgebraicGeometry.Stack.schemeFibredCategoryMap B S hS s).hom.toFunctor.obj
            (Over.mk m)) h = m ≫ s := by
    intro V W' s T m h
    have key := Stacks.AlgebraicGeometry.Stack.sectionOfObj_sliceElementsEquivalenceOver
      (Over.mk (m ≫ s)) (show (Over.mk (m ≫ s)).left = T from rfl)
    simp only [eqToHom_self, Category.id_comp] at key
    exact key
  have hsecObj_eq : ∀ {U' : Stacks.AlgebraicGeometry.BigFppfOver B S hS}
      {𝒳 : Stacks.CategoryTheory.CatFiberedInGroupoids.{u, u, u + 1, u + 1} (Stacks.AlgebraicGeometry.BigFppfOver B S hS)}
      (Φ : 𝒳 ⟶ Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS U') (x : 𝒳.val.obj),
      Stacks.CategoryTheory.PresheafOfCategories.sectionOfObj (Stacks.CategoryTheory.PresheafOfCategories.sliceElementsEquivalenceOver U')
          (Φ.hom.toFunctor.obj x) (Functor.congr_obj Φ.hom.w x) =
        Stacks.CategoryTheory.PresheafOfCategories.sectionOfBasedFunctor
          (Φ.hom.toFunctor ⋙ (Stacks.CategoryTheory.PresheafOfCategories.sliceElementsEquivalenceOver U').hom.functor)
          ((congrArg (Φ.hom.toFunctor ⋙ ·)
            (Stacks.CategoryTheory.PresheafOfCategories.sliceElementsEquivalenceOver U').hom.w).trans Φ.hom.w) x := by
    intro U' 𝒳 Φ x
    simp only [Stacks.CategoryTheory.PresheafOfCategories.sectionOfObj,
      Stacks.CategoryTheory.PresheafOfCategories.sectionOfBasedFunctor]
    rfl
  have hsecObj_map : ∀ {V W' : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (s : W' ⟶ V)
      {𝒳 : Stacks.CategoryTheory.CatFiberedInGroupoids.{u, u, u + 1, u + 1} (Stacks.AlgebraicGeometry.BigFppfOver B S hS)}
      (Φ : 𝒳 ⟶ Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS W') (x : 𝒳.val.obj),
      Stacks.CategoryTheory.PresheafOfCategories.sectionOfObj (Stacks.CategoryTheory.PresheafOfCategories.sliceElementsEquivalenceOver V)
          ((Φ ≫ Stacks.AlgebraicGeometry.Stack.schemeFibredCategoryMap B S hS s).hom.toFunctor.obj x)
          (Functor.congr_obj
            (Φ ≫ Stacks.AlgebraicGeometry.Stack.schemeFibredCategoryMap B S hS s).hom.w x) =
        (yoneda.map s).app (op (𝒳.val.p.obj x))
          (Stacks.CategoryTheory.PresheafOfCategories.sectionOfObj
            (Stacks.CategoryTheory.PresheafOfCategories.sliceElementsEquivalenceOver W')
            (Φ.hom.toFunctor.obj x) (Functor.congr_obj Φ.hom.w x)) := by
    intro V W' s 𝒳 Φ x
    have e1 := Stacks.AlgebraicGeometry.Stack.sectionOfObj_sliceElementsEquivalenceOver
      ((Φ ≫ Stacks.AlgebraicGeometry.Stack.schemeFibredCategoryMap B S hS s).hom.toFunctor.obj x)
      (show ((Φ ≫ Stacks.AlgebraicGeometry.Stack.schemeFibredCategoryMap B S hS s).hom.toFunctor.obj x).left =
          𝒳.val.p.obj x from
        Functor.congr_obj (Φ ≫ Stacks.AlgebraicGeometry.Stack.schemeFibredCategoryMap B S hS s).hom.w x)
    have e2 := Stacks.AlgebraicGeometry.Stack.sectionOfObj_sliceElementsEquivalenceOver
      (Φ.hom.toFunctor.obj x)
      (show (Φ.hom.toFunctor.obj x).left = 𝒳.val.p.obj x from
        Functor.congr_obj Φ.hom.w x)
    rw [e1, e2]
    show eqToHom _ ≫ ((Φ ≫ Stacks.AlgebraicGeometry.Stack.schemeFibredCategoryMap B S hS s).hom.toFunctor.obj x).hom =
      (eqToHom _ ≫ (Φ.hom.toFunctor.obj x).hom) ≫ s
    rw [Category.assoc]
    rfl
  have objEqN : ∀ x : (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS WB).val.obj,
      (Stacks.AlgebraicGeometry.Stack.schemeFibredCategoryMap B S hS r ≫ g.hom).hom.toFunctor.obj x =
        (Stacks.AlgebraicGeometry.Stack.schemeFibredCategoryMap B S hS projA ≫ k.hom).hom.toFunctor.obj x := by
    intro x
    show (Stacks.AlgebraicGeometry.Stack.schemeFibredCategoryMap B S hS r ≫ g.hom).hom.obj
        (Over.mk x.hom) =
      (Stacks.AlgebraicGeometry.Stack.schemeFibredCategoryMap B S hS projA ≫ k.hom).hom.obj
        (Over.mk x.hom)
    rw [Stacks.AlgebraicGeometry.Stack.obj_eq_mk_section B S hS
        (Stacks.AlgebraicGeometry.Stack.schemeFibredCategoryMap B S hS r ≫ g.hom) (Over.mk x.hom),
      Stacks.AlgebraicGeometry.Stack.obj_eq_mk_section B S hS
        (Stacks.AlgebraicGeometry.Stack.schemeFibredCategoryMap B S hS projA ≫ k.hom) (Over.mk x.hom),
      sq_section_comp_schemeStack B S hS hF
        (Stacks.AlgebraicGeometry.Stack.schemeFibredCategoryMap B S hS r) g (Over.mk x.hom),
      sq_section_comp_schemeStack B S hS hF
        (Stacks.AlgebraicGeometry.Stack.schemeFibredCategoryMap B S hS projA) k (Over.mk x.hom),
      hsecMap, hsecMap]
    congr 1
    exact congrArg Discrete.mk (hsecEq x.hom)
  have hisoN : Stacks.AlgebraicGeometry.Stack.schemeStackMap.{u, w} B S hS r ≫ g ≅
      Stacks.AlgebraicGeometry.Stack.schemeStackMap.{u, w} B S hS projA ≫ k := by
    refine Bicategory.InducedBicategory.isoMk (Bicategory.InducedBicategory.isoMk ?_)
    refine BasedNatIso.mkNatIso (NatIso.ofComponents (fun x => eqToIso (objEqN x)) ?_) ?_
    · intro x y u
      rcases x with ⟨Tx, -, mx⟩
      rcases y with ⟨Ty, -, my⟩
      refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ ?_ (Discrete.hom_eq)
      have hb1 : ∀ z : (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS WB).val.obj,
          ((Stacks.AlgebraicGeometry.Stack.schemeFibredCategoryMap B S hS r ≫ g.hom).hom.toFunctor.obj z).base =
            (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS WB).val.p.obj z :=
        fun z => Functor.congr_obj
          (Stacks.AlgebraicGeometry.Stack.schemeFibredCategoryMap B S hS r ≫ g.hom).hom.w z
      have hb2 : ∀ z : (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS WB).val.obj,
          ((Stacks.AlgebraicGeometry.Stack.schemeFibredCategoryMap B S hS projA ≫ k.hom).hom.toFunctor.obj z).base =
            (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS WB).val.p.obj z :=
        fun z => Functor.congr_obj
          (Stacks.AlgebraicGeometry.Stack.schemeFibredCategoryMap B S hS projA ≫ k.hom).hom.w z
      have h1 : ((Stacks.AlgebraicGeometry.Stack.schemeFibredCategoryMap B S hS r ≫ g.hom).hom.toFunctor.map u).base =
          eqToHom (hb1 _) ≫ u.left ≫ eqToHom (hb1 _).symm := by
        have h := Functor.congr_hom (Stacks.AlgebraicGeometry.Stack.schemeFibredCategoryMap B S hS r ≫ g.hom).hom.w u
        simp only [Functor.comp_map] at h
        exact h
      have h2 : ((Stacks.AlgebraicGeometry.Stack.schemeFibredCategoryMap B S hS projA ≫ k.hom).hom.toFunctor.map u).base =
          eqToHom (hb2 _) ≫ u.left ≫ eqToHom (hb2 _).symm := by
        have h := Functor.congr_hom (Stacks.AlgebraicGeometry.Stack.schemeFibredCategoryMap B S hS projA ≫ k.hom).hom.w u
        simp only [Functor.comp_map] at h
        exact h
      have compBase : ∀ {a b c : (Stacks.AlgebraicGeometry.Stack.fibredCategory B S hS F).val.obj}
          (f : a ⟶ b) (g : b ⟶ c), (f ≫ g).base = f.base ≫ g.base :=
        fun f g => rfl
      have eqToIsoHomBase : ∀ {a b : (Stacks.AlgebraicGeometry.Stack.fibredCategory B S hS F).val.obj}
          (h : a = b), ((eqToIso h).hom).base =
            eqToHom (congrArg Pseudofunctor.CoGrothendieck.base h) :=
        fun h => by cases h; rfl
      calc ((Stacks.AlgebraicGeometry.Stack.schemeFibredCategoryMap B S hS r ≫ g.hom).hom.toFunctor.map u).base ≫
            (eqToIso (objEqN _)).hom.base
          = (eqToHom (hb1 _) ≫ u.left ≫ eqToHom (hb1 _).symm) ≫
              eqToHom (congrArg Pseudofunctor.CoGrothendieck.base (objEqN _)) := by
            rw [h1, eqToIsoHomBase]
        _ = eqToHom (hb1 _) ≫ u.left ≫ eqToHom (hb1 _).symm ≫
              eqToHom (congrArg Pseudofunctor.CoGrothendieck.base (objEqN _)) := by
            exact (Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))
        _ = (eqToIso (objEqN _)).hom.base ≫
              ((Stacks.AlgebraicGeometry.Stack.schemeFibredCategoryMap B S hS projA ≫ k.hom).hom.toFunctor.map u).base := by
            rw [eqToIsoHomBase, h2]
            simp only [Category.assoc, eqToHom_trans]
            simp only [← Category.assoc, eqToHom_trans]
    · intro x
      refine CategoryTheory.IsHomLift.of_fac' (Stacks.AlgebraicGeometry.Stack.fibredCategory B S hS F).val.p (𝟙 x.left)
        (eqToHom (objEqN x)) ?_ ?_ ?_
      · exact congrArg (fun z => (Stacks.AlgebraicGeometry.Stack.fibredCategory B S hS F).val.p.obj z)
          (Stacks.AlgebraicGeometry.Stack.obj_eq_mk_section B S hS (Stacks.AlgebraicGeometry.Stack.schemeFibredCategoryMap B S hS r ≫ g.hom) x)
      · exact congrArg (fun z => (Stacks.AlgebraicGeometry.Stack.fibredCategory B S hS F).val.p.obj z)
          (Stacks.AlgebraicGeometry.Stack.obj_eq_mk_section B S hS (Stacks.AlgebraicGeometry.Stack.schemeFibredCategoryMap B S hS projA ≫ k.hom) x)
      · rw [eqToHom_map]
        simp only [Category.id_comp, Category.comp_id]
        exact (eqToHom_trans _ _).symm
  refine ⟨hisoN, ⟨?_⟩⟩
  apply Stacks.CategoryTheory.Bicategory.isTwoFibreProduct_of_underlying
  have key : ∀ (P : Stacks.CategoryTheory.Bicategory.TwoCommSq g.hom k.hom) (x : P.pt.val.obj),
      (Stacks.AlgebraicGeometry.Stack.representingMap B S hS (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS U) (Stacks.AlgebraicGeometry.Stack.fibredCategory B S hS F)
          (yoneda.obj U) F (Stacks.CategoryTheory.PresheafOfCategories.sliceElementsEquivalenceOver U)
          (Stacks.StacksRepresentableCFG.EquivalenceOver.refl _) g.hom).app (op (P.pt.val.p.obj x))
          (Stacks.CategoryTheory.PresheafOfCategories.sectionOfObj (Stacks.CategoryTheory.PresheafOfCategories.sliceElementsEquivalenceOver U)
            (P.fst.hom.toFunctor.obj x) (Functor.congr_obj P.fst.hom.w x)) =
        (Stacks.AlgebraicGeometry.Stack.representingMap B S hS (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS Ac) (Stacks.AlgebraicGeometry.Stack.fibredCategory B S hS F)
          (yoneda.obj Ac) F (Stacks.CategoryTheory.PresheafOfCategories.sliceElementsEquivalenceOver Ac)
          (Stacks.StacksRepresentableCFG.EquivalenceOver.refl _) k.hom).app (op (P.pt.val.p.obj x))
          (Stacks.CategoryTheory.PresheafOfCategories.sectionOfObj (Stacks.CategoryTheory.PresheafOfCategories.sliceElementsEquivalenceOver Ac)
            (P.snd.hom.toFunctor.obj x) (Functor.congr_obj P.snd.hom.w x)) := by
    intro P x
    have hP : P.fst ≫ g.hom = P.snd ≫ k.hom :=
      Stacks.AlgebraicGeometry.Stack.hom_eq_of_hom₂ B S hS P.iso.hom
    rw [← sq_section_comp_schemeStack B S hS hF P.fst g x,
      ← sq_section_comp_schemeStack B S hS hF P.snd k x]
    exact Stacks.CategoryTheory.PresheafOfCategories.sectionOfBasedFunctor_congr _ _ _ _ (by rw [hP])
  let mk : ∀ P : Stacks.CategoryTheory.Bicategory.TwoCommSq g.hom k.hom,
      Stacks.CategoryTheory.Bicategory.TwoCommSq.PreHom P
        (⟨Stacks.AlgebraicGeometry.Stack.schemeStack.{u, w} B S hS WB,
          Stacks.AlgebraicGeometry.Stack.schemeStackMap.{u, w} B S hS r,
          Stacks.AlgebraicGeometry.Stack.schemeStackMap.{u, w} B S hS projA, hisoN⟩ :
          Stacks.CategoryTheory.Bicategory.TwoCommSq g k).underlying := by
    intro P
    have hpT : ∀ x : P.pt.val.obj,
        (yoneda.map r).app (op (P.pt.val.p.obj x))
            (Stacks.AlgebraicGeometry.Stack.pullbackElement hpb _ _ (key P x)) =
          Stacks.CategoryTheory.PresheafOfCategories.sectionOfObj (Stacks.CategoryTheory.PresheafOfCategories.sliceElementsEquivalenceOver U)
            (P.fst.hom.toFunctor.obj x) (Functor.congr_obj P.fst.hom.w x) :=
      fun x => Stacks.AlgebraicGeometry.Stack.pullbackElement_fst hpb _ _ (key P x)
    have hqT : ∀ x : P.pt.val.obj,
        (yoneda.map projA).app (op (P.pt.val.p.obj x))
            (Stacks.AlgebraicGeometry.Stack.pullbackElement hpb _ _ (key P x)) =
          Stacks.CategoryTheory.PresheafOfCategories.sectionOfObj
            (Stacks.CategoryTheory.PresheafOfCategories.sliceElementsEquivalenceOver Ac)
            (P.snd.hom.toFunctor.obj x) (Functor.congr_obj P.snd.hom.w x) :=
      fun x => Stacks.AlgebraicGeometry.Stack.pullbackElement_snd hpb _ _ (key P x)
    have hsTmap : ∀ {x y : P.pt.val.obj} (u : x ⟶ y),
        (yoneda.obj WB).map (P.pt.val.p.map u).op
            (Stacks.AlgebraicGeometry.Stack.pullbackElement hpb _ _ (key P y)) =
          Stacks.AlgebraicGeometry.Stack.pullbackElement hpb _ _ (key P x) := by
      intro x y u
      refine Stacks.AlgebraicGeometry.Stack.element_ext hpb ?_ ?_
      · rw [NatTrans.naturality_apply (yoneda.map r) (P.pt.val.p.map u).op
          (Stacks.AlgebraicGeometry.Stack.pullbackElement hpb _ _ (key P y)), hpT, hpT,
          hsecObj_eq, hsecObj_eq]
        exact Stacks.CategoryTheory.PresheafOfCategories.sectionOfBasedFunctor_map _ _ u
      · rw [NatTrans.naturality_apply (yoneda.map projA) (P.pt.val.p.map u).op
          (Stacks.AlgebraicGeometry.Stack.pullbackElement hpb _ _ (key P y)), hqT, hqT,
          hsecObj_eq, hsecObj_eq]
        exact Stacks.CategoryTheory.PresheafOfCategories.sectionOfBasedFunctor_map _ _ u
    let homBF : P.pt.val ⥤ᵇ (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS WB).val :=
      BasedFunctor.comp
        (Stacks.AlgebraicGeometry.Stack.basedFunctorOfSections
          (fun x => Stacks.AlgebraicGeometry.Stack.pullbackElement hpb _ _ (key P x)) hsTmap).hom
        ⟨(Stacks.CategoryTheory.PresheafOfCategories.sliceElementsEquivalenceOver WB).inv.functor,
          (Stacks.CategoryTheory.PresheafOfCategories.sliceElementsEquivalenceOver WB).inv.w⟩
    have objEqFst : ∀ x : P.pt.val.obj, P.fst.hom.toFunctor.obj x =
        ((Bicategory.InducedBicategory.mkHom homBF ≫
          Stacks.AlgebraicGeometry.Stack.schemeFibredCategoryMap B S hS r).hom.toFunctor.obj x) := by
      intro x
      have hsecx : Stacks.CategoryTheory.PresheafOfCategories.sectionOfObj
            (Stacks.CategoryTheory.PresheafOfCategories.sliceElementsEquivalenceOver U)
            (P.fst.hom.toFunctor.obj x) (Functor.congr_obj P.fst.hom.w x) =
          (Stacks.AlgebraicGeometry.Stack.pullbackElement hpb _ _ (key P x)) ≫ r :=
        (hpT x).symm
      obtain ⟨Tx, m1, hPx⟩ : ∃ (Tx : Stacks.AlgebraicGeometry.BigFppfOver B S hS) (m1 : Tx ⟶ U),
          P.fst.hom.toFunctor.obj x = Over.mk m1 :=
        ⟨(P.fst.hom.toFunctor.obj x).left, (P.fst.hom.toFunctor.obj x).hom, rfl⟩
      have hb : Tx = P.pt.val.p.obj x := by
        have hh : (P.fst.hom.toFunctor.obj x).left = P.pt.val.p.obj x :=
          Functor.congr_obj P.fst.hom.w x
        rw [hPx] at hh
        exact hh
      subst hb
      have hsec1 : Stacks.CategoryTheory.PresheafOfCategories.sectionOfObj
            (Stacks.CategoryTheory.PresheafOfCategories.sliceElementsEquivalenceOver U)
            (P.fst.hom.toFunctor.obj x) (Functor.congr_obj P.fst.hom.w x) = m1 := by
        rw [hsecObj_eq]
        simp only [Functor.comp_obj, Stacks.CategoryTheory.PresheafOfCategories.sectionOfBasedFunctor]
        exact (Stacks.CategoryTheory.PresheafOfCategories.elementOf_congr
          (Functor.congr_obj ((congrArg (P.fst.hom.toFunctor ⋙ ·)
            (Stacks.CategoryTheory.PresheafOfCategories.sliceElementsEquivalenceOver U).hom.w).trans P.fst.hom.w) x) rfl
          (by rw [hPx]; rfl)).trans
          (Stacks.CategoryTheory.PresheafOfCategories.elementOf_mk _ _ _)
      show P.fst.hom.toFunctor.obj x =
        Over.mk ((Stacks.AlgebraicGeometry.Stack.pullbackElement hpb _ _ (key P x)) ≫ r)
      exact hPx.trans (congrArg Over.mk (hsec1.symm.trans hsecx))
    have objEqSnd : ∀ x : P.pt.val.obj, P.snd.hom.toFunctor.obj x =
        ((Bicategory.InducedBicategory.mkHom homBF ≫
          Stacks.AlgebraicGeometry.Stack.schemeFibredCategoryMap B S hS projA).hom.toFunctor.obj x) := by
      intro x
      have hsecx : Stacks.CategoryTheory.PresheafOfCategories.sectionOfObj
            (Stacks.CategoryTheory.PresheafOfCategories.sliceElementsEquivalenceOver Ac)
            (P.snd.hom.toFunctor.obj x) (Functor.congr_obj P.snd.hom.w x) =
          (Stacks.AlgebraicGeometry.Stack.pullbackElement hpb _ _ (key P x)) ≫ projA :=
        (hqT x).symm
      obtain ⟨Tx, m1, hPx⟩ : ∃ (Tx : Stacks.AlgebraicGeometry.BigFppfOver B S hS) (m1 : Tx ⟶ Ac),
          P.snd.hom.toFunctor.obj x = Over.mk m1 :=
        ⟨(P.snd.hom.toFunctor.obj x).left, (P.snd.hom.toFunctor.obj x).hom, rfl⟩
      have hb : Tx = P.pt.val.p.obj x := by
        have hh : (P.snd.hom.toFunctor.obj x).left = P.pt.val.p.obj x :=
          Functor.congr_obj P.snd.hom.w x
        rw [hPx] at hh
        exact hh
      subst hb
      have hsec1 : Stacks.CategoryTheory.PresheafOfCategories.sectionOfObj
            (Stacks.CategoryTheory.PresheafOfCategories.sliceElementsEquivalenceOver Ac)
            (P.snd.hom.toFunctor.obj x) (Functor.congr_obj P.snd.hom.w x) = m1 := by
        rw [hsecObj_eq]
        simp only [Functor.comp_obj, Stacks.CategoryTheory.PresheafOfCategories.sectionOfBasedFunctor]
        exact (Stacks.CategoryTheory.PresheafOfCategories.elementOf_congr
          (Functor.congr_obj ((congrArg (P.snd.hom.toFunctor ⋙ ·)
            (Stacks.CategoryTheory.PresheafOfCategories.sliceElementsEquivalenceOver Ac).hom.w).trans P.snd.hom.w) x) rfl
          (by rw [hPx]; rfl)).trans
          (Stacks.CategoryTheory.PresheafOfCategories.elementOf_mk _ _ _)
      show P.snd.hom.toFunctor.obj x =
        Over.mk ((Stacks.AlgebraicGeometry.Stack.pullbackElement hpb _ _ (key P x)) ≫ projA)
      exact hPx.trans (congrArg Over.mk (hsec1.symm.trans hsecx))
    have hFx : ∀ x : P.pt.val.obj, (P.fst.hom.toFunctor.obj x).left =
        P.pt.val.p.obj x :=
      fun x => Functor.congr_obj P.fst.hom.w x
    have hGx : ∀ x : P.pt.val.obj,
        (((Bicategory.InducedBicategory.mkHom homBF ≫
          Stacks.AlgebraicGeometry.Stack.schemeFibredCategoryMap B S hS r).hom.toFunctor).obj x).left =
          P.pt.val.p.obj x := by
      intro x
      have h : ((Bicategory.InducedBicategory.mkHom homBF ≫
            Stacks.AlgebraicGeometry.Stack.schemeFibredCategoryMap B S hS r).hom.toFunctor ⋙
              (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS U).val.p).obj x =
          P.pt.val.p.obj x :=
        Functor.congr_obj
          (Bicategory.InducedBicategory.mkHom homBF ≫ Stacks.AlgebraicGeometry.Stack.schemeFibredCategoryMap B S hS r).hom.w x
      exact h
    have hEqFst : P.fst = Bicategory.InducedBicategory.mkHom homBF ≫
        Stacks.AlgebraicGeometry.Stack.schemeFibredCategoryMap B S hS r := by
      apply Bicategory.InducedBicategory.hom_ext
      apply Stacks.CategoryTheory.BasedCategory.BasedFunctor.ext'
      refine CategoryTheory.Functor.ext objEqFst ?_
      intro x y u
      apply Over.OverMorphism.ext
      have hf : (P.fst.hom.toFunctor.map u).left =
          eqToHom (hFx x) ≫ (P.pt.val.p.map u) ≫ eqToHom (hFx y).symm := by
        have h := Functor.congr_hom P.fst.hom.w u
        simp only [Functor.comp_map] at h
        exact h
      have hg : (((Bicategory.InducedBicategory.mkHom homBF ≫
            Stacks.AlgebraicGeometry.Stack.schemeFibredCategoryMap B S hS r).hom.toFunctor).map u).left =
          eqToHom (hGx x) ≫ (P.pt.val.p.map u) ≫ eqToHom (hGx y).symm := by
        have h := Functor.congr_hom
          (Bicategory.InducedBicategory.mkHom homBF ≫ Stacks.AlgebraicGeometry.Stack.schemeFibredCategoryMap B S hS r).hom.w u
        simp only [Functor.comp_map] at h
        exact h
      show (P.fst.hom.toFunctor.map u).left =
        (eqToHom (objEqFst x) ≫
          ((Bicategory.InducedBicategory.mkHom homBF ≫
            Stacks.AlgebraicGeometry.Stack.schemeFibredCategoryMap B S hS r).hom.toFunctor.map u) ≫
          eqToHom (objEqFst y).symm).left
      calc (P.fst.hom.toFunctor.map u).left
          = eqToHom (hFx x) ≫ (P.pt.val.p.map u) ≫ eqToHom (hFx y).symm := hf
        _ = (eqToHom (objEqFst x)).left ≫
              (((Bicategory.InducedBicategory.mkHom homBF ≫
                Stacks.AlgebraicGeometry.Stack.schemeFibredCategoryMap B S hS r).hom.toFunctor).map u).left ≫
              (eqToHom (objEqFst y).symm).left := by
          have e1 : (eqToHom (objEqFst x)).left =
              eqToHom (congrArg Over.left (objEqFst x)) :=
            Comma.eqToHom_left _ _ _ _ (objEqFst x)
          have e1' : (eqToHom (objEqFst y).symm).left =
              eqToHom (congrArg Over.left (objEqFst y)).symm :=
            Comma.eqToHom_left _ _ _ _ (objEqFst y).symm
          rw [e1, e1', hg]
          simp only [Category.assoc, eqToHom_trans]
          simp only [← Category.assoc, eqToHom_trans]
        _ = (eqToHom (objEqFst x) ≫
              ((Bicategory.InducedBicategory.mkHom homBF ≫
                Stacks.AlgebraicGeometry.Stack.schemeFibredCategoryMap B S hS r).hom.toFunctor.map u) ≫
              eqToHom (objEqFst y).symm).left := by
          exact (congrArg _ (Over.comp_left _ _).symm).trans (Over.comp_left _ _).symm
    have hFy : ∀ x : P.pt.val.obj, (P.snd.hom.toFunctor.obj x).left =
        P.pt.val.p.obj x :=
      fun x => Functor.congr_obj P.snd.hom.w x
    have hGy : ∀ x : P.pt.val.obj,
        (((Bicategory.InducedBicategory.mkHom homBF ≫
          Stacks.AlgebraicGeometry.Stack.schemeFibredCategoryMap B S hS projA).hom.toFunctor).obj x).left =
          P.pt.val.p.obj x := by
      intro x
      have h : ((Bicategory.InducedBicategory.mkHom homBF ≫
            Stacks.AlgebraicGeometry.Stack.schemeFibredCategoryMap B S hS projA).hom.toFunctor ⋙
              (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS Ac).val.p).obj x =
          P.pt.val.p.obj x :=
        Functor.congr_obj
          (Bicategory.InducedBicategory.mkHom homBF ≫ Stacks.AlgebraicGeometry.Stack.schemeFibredCategoryMap B S hS projA).hom.w x
      exact h
    have hEqSnd : P.snd = Bicategory.InducedBicategory.mkHom homBF ≫
        Stacks.AlgebraicGeometry.Stack.schemeFibredCategoryMap B S hS projA := by
      apply Bicategory.InducedBicategory.hom_ext
      apply Stacks.CategoryTheory.BasedCategory.BasedFunctor.ext'
      refine CategoryTheory.Functor.ext objEqSnd ?_
      intro x y u
      apply Over.OverMorphism.ext
      have hf : (P.snd.hom.toFunctor.map u).left =
          eqToHom (hFy x) ≫ (P.pt.val.p.map u) ≫ eqToHom (hFy y).symm := by
        have h := Functor.congr_hom P.snd.hom.w u
        simp only [Functor.comp_map] at h
        exact h
      have hg : (((Bicategory.InducedBicategory.mkHom homBF ≫
            Stacks.AlgebraicGeometry.Stack.schemeFibredCategoryMap B S hS projA).hom.toFunctor).map u).left =
          eqToHom (hGy x) ≫ (P.pt.val.p.map u) ≫ eqToHom (hGy y).symm := by
        have h := Functor.congr_hom
          (Bicategory.InducedBicategory.mkHom homBF ≫ Stacks.AlgebraicGeometry.Stack.schemeFibredCategoryMap B S hS projA).hom.w u
        simp only [Functor.comp_map] at h
        exact h
      show (P.snd.hom.toFunctor.map u).left =
        (eqToHom (objEqSnd x) ≫
          ((Bicategory.InducedBicategory.mkHom homBF ≫
            Stacks.AlgebraicGeometry.Stack.schemeFibredCategoryMap B S hS projA).hom.toFunctor.map u) ≫
          eqToHom (objEqSnd y).symm).left
      calc (P.snd.hom.toFunctor.map u).left
          = eqToHom (hFy x) ≫ (P.pt.val.p.map u) ≫ eqToHom (hFy y).symm := hf
        _ = (eqToHom (objEqSnd x)).left ≫
              (((Bicategory.InducedBicategory.mkHom homBF ≫
                Stacks.AlgebraicGeometry.Stack.schemeFibredCategoryMap B S hS projA).hom.toFunctor).map u).left ≫
              (eqToHom (objEqSnd y).symm).left := by
          have e1 : (eqToHom (objEqSnd x)).left =
              eqToHom (congrArg Over.left (objEqSnd x)) :=
            Comma.eqToHom_left _ _ _ _ (objEqSnd x)
          have e1' : (eqToHom (objEqSnd y).symm).left =
              eqToHom (congrArg Over.left (objEqSnd y)).symm :=
            Comma.eqToHom_left _ _ _ _ (objEqSnd y).symm
          rw [e1, e1', hg]
          simp only [Category.assoc, eqToHom_trans]
          simp only [← Category.assoc, eqToHom_trans]
        _ = (eqToHom (objEqSnd x) ≫
              ((Bicategory.InducedBicategory.mkHom homBF ≫
                Stacks.AlgebraicGeometry.Stack.schemeFibredCategoryMap B S hS projA).hom.toFunctor.map u) ≫
              eqToHom (objEqSnd y).symm).left := by
          exact (congrArg _ (Over.comp_left _ _).symm).trans (Over.comp_left _ _).symm
    exact ⟨Bicategory.InducedBicategory.mkHom homBF, eqToIso hEqFst, eqToIso hEqSnd,
      (Stacks.AlgebraicGeometry.Stack.subsingleton_hom₂ B S hS _ _).elim _ _⟩
  refine IsTerminal.ofUniqueHom (fun P => Quotient.mk _ (mk P)) fun P A => ?_
  induction A using Quotient.inductionOn with
  | h A =>
    refine (Quotient.sound ?_).symm
    have hsecA : ∀ x : P.pt.val.obj,
        Stacks.CategoryTheory.PresheafOfCategories.sectionOfObj (Stacks.CategoryTheory.PresheafOfCategories.sliceElementsEquivalenceOver WB)
          (A.hom.hom.toFunctor.obj x) (Functor.congr_obj A.hom.hom.w x) =
          Stacks.AlgebraicGeometry.Stack.pullbackElement hpb _ _ (key P x) := by
      intro x
      have h1 : (yoneda.map r).app (op (P.pt.val.p.obj x))
            (Stacks.CategoryTheory.PresheafOfCategories.sectionOfObj
              (Stacks.CategoryTheory.PresheafOfCategories.sliceElementsEquivalenceOver WB)
              (A.hom.hom.toFunctor.obj x) (Functor.congr_obj A.hom.hom.w x)) =
          (yoneda.map r).app (op (P.pt.val.p.obj x))
            (Stacks.AlgebraicGeometry.Stack.pullbackElement hpb _ _ (key P x)) := by
        have hobj' : (A.hom ≫
              (Stacks.AlgebraicGeometry.Stack.schemeStackMap.{u, w} B S hS r).hom).hom.toFunctor.obj x =
            P.fst.hom.toFunctor.obj x :=
          (congrArg (fun Φ => Φ.hom.toFunctor.obj x)
            (Stacks.AlgebraicGeometry.Stack.eq_of_iso_schemeFibredCategory B S hS A.isoFst)).symm
        calc (yoneda.map r).app (op (P.pt.val.p.obj x))
              (Stacks.CategoryTheory.PresheafOfCategories.sectionOfObj
                (Stacks.CategoryTheory.PresheafOfCategories.sliceElementsEquivalenceOver WB)
                (A.hom.hom.toFunctor.obj x) (Functor.congr_obj A.hom.hom.w x))
            = Stacks.CategoryTheory.PresheafOfCategories.sectionOfObj
                (Stacks.CategoryTheory.PresheafOfCategories.sliceElementsEquivalenceOver U)
                ((A.hom ≫ (Stacks.AlgebraicGeometry.Stack.schemeStackMap.{u, w} B S hS r).hom).hom.toFunctor.obj x)
                (Functor.congr_obj
                  (A.hom ≫ (Stacks.AlgebraicGeometry.Stack.schemeStackMap.{u, w} B S hS r).hom).hom.w x) :=
              (hsecObj_map r A.hom x).symm
          _ = Stacks.CategoryTheory.PresheafOfCategories.sectionOfObj
                (Stacks.CategoryTheory.PresheafOfCategories.sliceElementsEquivalenceOver U)
                (P.fst.hom.toFunctor.obj x) (Functor.congr_obj P.fst.hom.w x) := by
              rw [hsecObj_eq (A.hom ≫ (Stacks.AlgebraicGeometry.Stack.schemeStackMap.{u, w} B S hS r).hom) x,
                hsecObj_eq P.fst x]
              exact Stacks.CategoryTheory.PresheafOfCategories.sectionOfBasedFunctor_congr _ _ _ _
                (by show (Stacks.CategoryTheory.PresheafOfCategories.sliceElementsEquivalenceOver U).hom.functor.obj ((A.hom ≫ (Stacks.AlgebraicGeometry.Stack.schemeStackMap.{u, w} B S hS r).hom).hom.toFunctor.obj x) = (Stacks.CategoryTheory.PresheafOfCategories.sliceElementsEquivalenceOver U).hom.functor.obj (P.fst.hom.toFunctor.obj x); rw [hobj'])
          _ = (yoneda.map r).app (op (P.pt.val.p.obj x))
                (Stacks.AlgebraicGeometry.Stack.pullbackElement hpb _ _ (key P x)) :=
              (Stacks.AlgebraicGeometry.Stack.pullbackElement_fst hpb _ _ (key P x)).symm
      have h2 : (yoneda.map projA).app (op (P.pt.val.p.obj x))
            (Stacks.CategoryTheory.PresheafOfCategories.sectionOfObj
              (Stacks.CategoryTheory.PresheafOfCategories.sliceElementsEquivalenceOver WB)
              (A.hom.hom.toFunctor.obj x) (Functor.congr_obj A.hom.hom.w x)) =
          (yoneda.map projA).app (op (P.pt.val.p.obj x))
            (Stacks.AlgebraicGeometry.Stack.pullbackElement hpb _ _ (key P x)) := by
        have hobj' : (A.hom ≫
              (Stacks.AlgebraicGeometry.Stack.schemeStackMap.{u, w} B S hS projA).hom).hom.toFunctor.obj x =
            P.snd.hom.toFunctor.obj x :=
          (congrArg (fun Φ => Φ.hom.toFunctor.obj x)
            (Stacks.AlgebraicGeometry.Stack.eq_of_iso_schemeFibredCategory B S hS A.isoSnd)).symm
        calc (yoneda.map projA).app (op (P.pt.val.p.obj x))
              (Stacks.CategoryTheory.PresheafOfCategories.sectionOfObj
                (Stacks.CategoryTheory.PresheafOfCategories.sliceElementsEquivalenceOver WB)
                (A.hom.hom.toFunctor.obj x) (Functor.congr_obj A.hom.hom.w x))
            = Stacks.CategoryTheory.PresheafOfCategories.sectionOfObj
                (Stacks.CategoryTheory.PresheafOfCategories.sliceElementsEquivalenceOver Ac)
                ((A.hom ≫ (Stacks.AlgebraicGeometry.Stack.schemeStackMap.{u, w} B S hS projA).hom).hom.toFunctor.obj x)
                (Functor.congr_obj
                  (A.hom ≫ (Stacks.AlgebraicGeometry.Stack.schemeStackMap.{u, w} B S hS projA).hom).hom.w x) :=
              (hsecObj_map projA A.hom x).symm
          _ = Stacks.CategoryTheory.PresheafOfCategories.sectionOfObj
                (Stacks.CategoryTheory.PresheafOfCategories.sliceElementsEquivalenceOver Ac)
                (P.snd.hom.toFunctor.obj x) (Functor.congr_obj P.snd.hom.w x) := by
              rw [hsecObj_eq (A.hom ≫ (Stacks.AlgebraicGeometry.Stack.schemeStackMap.{u, w} B S hS projA).hom) x,
                hsecObj_eq P.snd x]
              exact Stacks.CategoryTheory.PresheafOfCategories.sectionOfBasedFunctor_congr _ _ _ _
                (by show (Stacks.CategoryTheory.PresheafOfCategories.sliceElementsEquivalenceOver Ac).hom.functor.obj ((A.hom ≫ (Stacks.AlgebraicGeometry.Stack.schemeStackMap.{u, w} B S hS projA).hom).hom.toFunctor.obj x) = (Stacks.CategoryTheory.PresheafOfCategories.sliceElementsEquivalenceOver Ac).hom.functor.obj (P.snd.hom.toFunctor.obj x); rw [hobj'])
          _ = (yoneda.map projA).app (op (P.pt.val.p.obj x))
                (Stacks.AlgebraicGeometry.Stack.pullbackElement hpb _ _ (key P x)) :=
              (Stacks.AlgebraicGeometry.Stack.pullbackElement_snd hpb _ _ (key P x)).symm
      exact Stacks.AlgebraicGeometry.Stack.element_ext hpb h1 h2
    have objEqA : ∀ x : P.pt.val.obj,
        (mk P).hom.hom.toFunctor.obj x = A.hom.hom.toFunctor.obj x := by
      intro x
      have hsecx : Stacks.CategoryTheory.PresheafOfCategories.sectionOfObj
            (Stacks.CategoryTheory.PresheafOfCategories.sliceElementsEquivalenceOver WB)
            (A.hom.hom.toFunctor.obj x) (Functor.congr_obj A.hom.hom.w x) =
          Stacks.AlgebraicGeometry.Stack.pullbackElement hpb _ _ (key P x) := hsecA x
      obtain ⟨Tx, mA, hAx⟩ : ∃ (Tx : Stacks.AlgebraicGeometry.BigFppfOver B S hS) (mA : Tx ⟶ WB),
          A.hom.hom.toFunctor.obj x = Over.mk mA :=
        ⟨(A.hom.hom.toFunctor.obj x).left, (A.hom.hom.toFunctor.obj x).hom, rfl⟩
      have hb : Tx = P.pt.val.p.obj x := by
        have hh : (A.hom.hom.toFunctor.obj x).left = P.pt.val.p.obj x :=
          Functor.congr_obj A.hom.hom.w x
        rw [hAx] at hh
        exact hh
      subst hb
      have hsec1 : Stacks.CategoryTheory.PresheafOfCategories.sectionOfObj
            (Stacks.CategoryTheory.PresheafOfCategories.sliceElementsEquivalenceOver WB)
            (A.hom.hom.toFunctor.obj x) (Functor.congr_obj A.hom.hom.w x) = mA := by
        rw [hsecObj_eq A.hom x]
        simp only [Functor.comp_obj, Stacks.CategoryTheory.PresheafOfCategories.sectionOfBasedFunctor]
        exact (Stacks.CategoryTheory.PresheafOfCategories.elementOf_congr
          (Functor.congr_obj ((congrArg (A.hom.hom.toFunctor ⋙ ·)
            (Stacks.CategoryTheory.PresheafOfCategories.sliceElementsEquivalenceOver WB).hom.w).trans A.hom.hom.w) x) rfl
          (by rw [hAx]; rfl)).trans
          (Stacks.CategoryTheory.PresheafOfCategories.elementOf_mk _ _ _)
      show Over.mk (Stacks.AlgebraicGeometry.Stack.pullbackElement hpb _ _ (key P x)) =
        A.hom.hom.toFunctor.obj x
      exact (congrArg Over.mk (hsecx.symm.trans hsec1)).trans hAx.symm
    have hFx2 : ∀ x : P.pt.val.obj, ((mk P).hom.hom.toFunctor.obj x).left =
        P.pt.val.p.obj x :=
      fun x => Functor.congr_obj (mk P).hom.hom.w x
    have hGx2 : ∀ x : P.pt.val.obj, (A.hom.hom.toFunctor.obj x).left =
        P.pt.val.p.obj x :=
      fun x => Functor.congr_obj A.hom.hom.w x
    have hhom : (mk P).hom = A.hom := by
      apply Bicategory.InducedBicategory.hom_ext
      apply Stacks.CategoryTheory.BasedCategory.BasedFunctor.ext'
      refine CategoryTheory.Functor.ext objEqA ?_
      intro x y u
      apply Over.OverMorphism.ext
      have hf : ((mk P).hom.hom.toFunctor.map u).left =
          eqToHom (hFx2 x) ≫ (P.pt.val.p.map u) ≫ eqToHom (hFx2 y).symm := by
        have h := Functor.congr_hom (mk P).hom.hom.w u
        simp only [Functor.comp_map] at h
        exact h
      have hg : (A.hom.hom.toFunctor.map u).left =
          eqToHom (hGx2 x) ≫ (P.pt.val.p.map u) ≫ eqToHom (hGx2 y).symm := by
        have h := Functor.congr_hom A.hom.hom.w u
        simp only [Functor.comp_map] at h
        exact h
      show ((mk P).hom.hom.toFunctor.map u).left =
        (eqToHom (objEqA x) ≫ A.hom.hom.toFunctor.map u ≫ eqToHom (objEqA y).symm).left
      calc ((mk P).hom.hom.toFunctor.map u).left
          = eqToHom (hFx2 x) ≫ (P.pt.val.p.map u) ≫ eqToHom (hFx2 y).symm := hf
        _ = (eqToHom (objEqA x)).left ≫ (A.hom.hom.toFunctor.map u).left ≫
              (eqToHom (objEqA y).symm).left := by
          have e1 : (eqToHom (objEqA x)).left =
              eqToHom (congrArg Over.left (objEqA x)) :=
            Comma.eqToHom_left _ _ _ _ (objEqA x)
          have e1' : (eqToHom (objEqA y).symm).left =
              eqToHom (congrArg Over.left (objEqA y)).symm :=
            Comma.eqToHom_left _ _ _ _ (objEqA y).symm
          rw [e1, e1', hg]
          simp only [Category.assoc, eqToHom_trans]
          simp only [← Category.assoc, eqToHom_trans]
        _ = (eqToHom (objEqA x) ≫ A.hom.hom.toFunctor.map u ≫
              eqToHom (objEqA y).symm).left := by
          exact (congrArg _ (Over.comp_left _ _).symm).trans (Over.comp_left _ _).symm
    exact ⟨eqToIso hhom, (Stacks.AlgebraicGeometry.Stack.subsingleton_hom₂_schemeFibredCategory B S hS _ _).elim _ _,
      (Stacks.AlgebraicGeometry.Stack.subsingleton_hom₂_schemeFibredCategory B S hS _ _).elim _ _⟩

end HodgeAtoms.Stack.StacksBridge
