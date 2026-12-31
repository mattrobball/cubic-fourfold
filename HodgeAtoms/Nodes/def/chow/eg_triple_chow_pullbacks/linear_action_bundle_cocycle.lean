module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_good_pair
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_linear_action.api
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_mixed_quotient
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_linearized_vector_bundle.api
public import HodgeAtoms.Nodes.«def».stack_layer.stack_vector_bundle_projection.api
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_vector_bundle
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientToBase
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_scheme
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic
import TauCeti.AlgebraicGeometry.Sites.Big.Module
import TauCeti.AlgebraicGeometry.VectorBundle.Rank
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

public import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.linear_action_bundle_torus
public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory CartesianMonoidalCategory
open TauCeti TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v w u₁ v₁

attribute [local instance] CategoryTheory.uliftCategory
section LinearizedBundle

lemma freeBigSections_bijective {X : Scheme.{u}} (I : Type u) [Fintype I]
    (T : Over X) :
    Function.Bijective
      (Fintype.linearCombination Γ(T.left, ⊤) fun i : I =>
        T.hom.pullbackSectionsLE (FiniteLocallyFreeSheaf.free X I).obj ⊤ ⊤ le_top
          ((SheafOfModules.freeSection (R := X.ringCatSheaf) i).eval (op ⊤))) := by
  let L := FiniteLocallyFreeSheaf.free X I
  let eIso : (SheafOfModules.pullback T.hom.toRingCatSheafHom).obj
        (SheafOfModules.free (R := X.ringCatSheaf) I) ≅
      SheafOfModules.free (R := T.left.ringCatSheaf) I :=
    SheafOfModules.pullbackObjFreeIso T.hom.toRingCatSheafHom I
  let eT : ((SheafOfModules.pullback T.hom.toRingCatSheafHom).obj
        (SheafOfModules.free (R := X.ringCatSheaf) I)).val.obj (op ⊤) ≅
      (SheafOfModules.free (R := T.left.ringCatSheaf) I).val.obj (op ⊤) :=
    { hom := eIso.hom.val.app (op ⊤)
      inv := eIso.inv.val.app (op ⊤)
      hom_inv_id := congrArg (fun φ => φ.val.app (op ⊤)) eIso.hom_inv_id
      inv_hom_id := congrArg (fun φ => φ.val.app (op ⊤)) eIso.inv_hom_id }
  have heT_sec : ∀ i : I,
      eT.hom (T.hom.pullbackSectionsLE L.obj ⊤ ⊤ le_top
        ((SheafOfModules.freeSection (R := X.ringCatSheaf) i).eval (op ⊤))) =
      (SheafOfModules.freeSection (R := T.left.ringCatSheaf) i).eval (op ⊤) := by
    intro i
    have hunit_one :
        (SheafOfModules.pullbackObjUnitToUnit T.hom.toRingCatSheafHom).val.app (op ⊤)
          (T.hom.pullbackSections (𝟙_ X.Modules) ⊤ (1 : Γ(X, ⊤))) = (1 : Γ(T.left, ⊤)) := by
      have h := congrArg (fun φ => φ.val.app (op ⊤) (1 : Γ(X, ⊤)))
        (SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
          T.hom.toRingCatSheafHom)
      rw [Adjunction.homEquiv_unit] at h
      exact (congrArg (fun x =>
          (SheafOfModules.pullbackObjUnitToUnit T.hom.toRingCatSheafHom).val.app (op ⊤) x)
        (Scheme.Hom.pullbackSections_apply T.hom (𝟙_ X.Modules) ⊤ (1 : Γ(X, ⊤)))).trans
        (h.trans (map_one T.hom.appTop.hom))
    have h1 : T.hom.pullbackSectionsLE L.obj ⊤ ⊤ le_top
        ((SheafOfModules.freeSection (R := X.ringCatSheaf) i).eval (op ⊤)) =
        (((Scheme.Modules.pullback T.hom).map (SheafOfModules.ιFree (R := X.ringCatSheaf) i)).val.app (op ⊤))
          (T.hom.pullbackSections (𝟙_ X.Modules) ⊤ (1 : Γ(X, ⊤))) := by
      rw [← Scheme.Hom.pullbackSectionsLE_self T.hom (𝟙_ X.Modules) ⊤ (1 : Γ(X, ⊤))]
      exact (Scheme.Hom.pullbackSectionsLE_naturality T.hom (𝟙_ X.Modules) ⊤ ⊤ le_top
        (SheafOfModules.ιFree (R := X.ringCatSheaf) i) (1 : Γ(X, ⊤))).symm
    rw [h1]
    have hcomp := SheafOfModules.pullback_map_ιFree_comp_pullbackObjFreeIso_hom
      (φ := T.hom.toRingCatSheafHom) (I := I) i
    have happ := congrArg (fun φ => φ.val.app (op ⊤)
      (T.hom.pullbackSections (𝟙_ X.Modules) ⊤ (1 : Γ(X, ⊤)))) hcomp
    have hlhs : eT.hom ((((Scheme.Modules.pullback T.hom).map
          (SheafOfModules.ιFree (R := X.ringCatSheaf) i)).val.app (op ⊤))
        (T.hom.pullbackSections (𝟙_ X.Modules) ⊤ (1 : Γ(X, ⊤)))) =
      (((SheafOfModules.pullback T.hom.toRingCatSheafHom).map
          (SheafOfModules.ιFree (R := X.ringCatSheaf) i) ≫ eIso.hom).val.app (op ⊤))
        (T.hom.pullbackSections (𝟙_ X.Modules) ⊤ (1 : Γ(X, ⊤))) := rfl
    rw [hlhs, happ]
    change (SheafOfModules.ιFree (R := T.left.ringCatSheaf) i).val.app (op ⊤)
      ((SheafOfModules.pullbackObjUnitToUnit T.hom.toRingCatSheafHom).val.app (op ⊤)
        (T.hom.pullbackSections (𝟙_ X.Modules) ⊤ (1 : Γ(X, ⊤)))) = _
    rw [hunit_one]
    rfl
  have hbij_free : Function.Bijective
      (Fintype.linearCombination Γ(T.left, ⊤) fun i : I =>
        (SheafOfModules.freeSection (R := T.left.ringCatSheaf) i).eval (op ⊤)) := by
    let hb := TauCeti.SheafOfModules.freeBasis (R := T.left.sheaf) I (op ⊤)
    have hfun : (⇑(Fintype.linearCombination Γ(T.left, ⊤) fun i : I =>
        (SheafOfModules.freeSection (R := T.left.ringCatSheaf) i).eval (op ⊤))) =
        ⇑hb.equivFun.symm := by
      funext a
      rw [Fintype.linearCombination_apply, hb.equivFun_symm_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact congrArg (a i • ·) (TauCeti.SheafOfModules.freeBasis_apply (R := T.left.sheaf) I (op ⊤) i).symm
    rw [hfun]
    exact hb.equivFun.symm.bijective
  have hbij_eT : Function.Bijective eT.hom := by
    have : IsIso eT.hom := eT.isIso_hom
    exact ConcreteCategory.bijective_of_isIso eT.hom
  have hbij_comp : Function.Bijective (eT.hom ∘ Fintype.linearCombination Γ(T.left, ⊤) fun i : I =>
      T.hom.pullbackSectionsLE L.obj ⊤ ⊤ le_top
        ((SheafOfModules.freeSection (R := X.ringCatSheaf) i).eval (op ⊤))) := by
    have hfun_eq : (⇑eT.hom ∘ ⇑(Fintype.linearCombination Γ(T.left, ⊤) fun i : I =>
        T.hom.pullbackSectionsLE L.obj ⊤ ⊤ le_top
          ((SheafOfModules.freeSection (R := X.ringCatSheaf) i).eval (op ⊤)))) =
      ⇑(Fintype.linearCombination Γ(T.left, ⊤) fun i : I =>
        (SheafOfModules.freeSection (R := T.left.ringCatSheaf) i).eval (op ⊤)) := by
      funext a
      change eT.hom.hom ((Fintype.linearCombination Γ(T.left, ⊤) fun i : I =>
        T.hom.pullbackSectionsLE L.obj ⊤ ⊤ le_top
          ((SheafOfModules.freeSection (R := X.ringCatSheaf) i).eval (op ⊤))) a) = _
      rw [Fintype.linearCombination_apply, Fintype.linearCombination_apply]
      erw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      erw [map_smul]
      exact congrArg (a i • ·) (heT_sec i)
    rw [hfun_eq]
    exact hbij_free
  exact hbij_comp.of_comp_left hbij_eT.injective

/-- Helper: `toPt : V ⟶ Over.mk (𝟙 S)` is `G`-equivariant for any `G`-action on `V`. -/
theorem toPoint_isModHom {S : Scheme.{u}} (G : Grp (Over S))
    (V : Over S) [ModObj (M := G.X) V] :
    @IsModHom (Over S) _ _ _ _ _ G.X _ V (Over.mk (𝟙 S)) _ (ModObj.trivialAction G.X (Over.mk (𝟙 S)))
      (Over.homMk V.hom (Category.comp_id _) : V ⟶ Over.mk (𝟙 S)) := by
  let _ : ModObj G.X (Over.mk (𝟙 S)) := ModObj.trivialAction G.X (Over.mk (𝟙 S))
  let toPt : V ⟶ Over.mk (𝟙 S) := Over.homMk V.hom (Category.comp_id _)
  refine ⟨?_⟩
  apply Over.OverMorphism.ext
  have h1 := Over.w (γ[G.X, V] ≫ toPt)
  have h2 := Over.w ((G.X ◁ toPt) ≫ γ[G.X, Over.mk (𝟙 S)])
  simpa [toPt] using h1.trans h2.symm

def linearActionCoords {S : Scheme.{u}} (r : ℕ) (U : Over S) :
    (U ⟶ Over.mk ((AffineSpace (ULift.{u} (Fin r)) S) ↘ S)) ≃
      (ULift.{u} (Fin r) → Γ(U.left, ⊤)) where
  toFun v :=
    let _ : U.left.Over S := ⟨U.hom⟩
    AffineSpace.homOverEquiv S ⟨v.left, ⟨v.w⟩⟩
  invFun s :=
    Over.homMk (AffineSpace.homOfVector U.hom s) (AffineSpace.homOfVector_over U.hom s)
  left_inv v := by
    apply Over.OverMorphism.ext
    let _ : U.left.Over S := ⟨U.hom⟩
    exact congrArg Subtype.val ((AffineSpace.homOverEquiv S).left_inv ⟨v.left, ⟨v.w⟩⟩)
  right_inv s := by
    let _ : U.left.Over S := ⟨U.hom⟩
    exact (AffineSpace.homOverEquiv S).right_inv s

lemma linearActionCoords_comp {S : Scheme.{u}} (r : ℕ)
    {U₁ U₂ : Over S} (u : U₁ ⟶ U₂)
    (v : U₂ ⟶ Over.mk ((AffineSpace (ULift.{u} (Fin r)) S) ↘ S)) (i : ULift.{u} (Fin r)) :
    linearActionCoords r U₁ (u ≫ v) i = u.left.appTop (linearActionCoords r U₂ v i) := by
  change (u.left ≫ v.left).appTop (AffineSpace.coord S i) =
    u.left.appTop (v.left.appTop (AffineSpace.coord S i))
  rw [Scheme.Hom.comp_appTop]
  rfl

def linearActionMatrix {S : Scheme.{u}} (G : Grp (Over S)) (r : ℕ)
    (action : ModObj (M := G.X) (Over.mk ((AffineSpace (ULift.{u} (Fin r)) S) ↘ S)))
    (hlin : EdidinGrahamLinearAction S G.X r action)
    (U : Over S) (g : U ⟶ G.X) :
    (ULift.{u} (Fin r) → Γ(U.left, ⊤)) →ₗ[Γ(U.left, ⊤)] (ULift.{u} (Fin r) → Γ(U.left, ⊤)) :=
  Classical.choose ((EdidinGrahamLinearAction.iff_exists_linearMap.mp hlin) U g)

lemma linearActionMatrix_coords {S : Scheme.{u}} (G : Grp (Over S)) (r : ℕ)
    (action : ModObj (M := G.X) (Over.mk ((AffineSpace (ULift.{u} (Fin r)) S) ↘ S)))
    (hlin : EdidinGrahamLinearAction S G.X r action)
    (U : Over S) (g : U ⟶ G.X)
    (v : U ⟶ Over.mk ((AffineSpace (ULift.{u} (Fin r)) S) ↘ S)) :
    linearActionMatrix G r action hlin U g (linearActionCoords r U v) =
      linearActionCoords r U (letI := action; g • v) :=
  Classical.choose_spec ((EdidinGrahamLinearAction.iff_exists_linearMap.mp hlin) U g) v

lemma linearActionMatrix_one {S : Scheme.{u}} (G : Grp (Over S)) (r : ℕ)
    (action : ModObj (M := G.X) (Over.mk ((AffineSpace (ULift.{u} (Fin r)) S) ↘ S)))
    (hlin : EdidinGrahamLinearAction S G.X r action)
    (U : Over S) (s : ULift.{u} (Fin r) → Γ(U.left, ⊤)) :
    linearActionMatrix G r action hlin U (1 : U ⟶ G.X) s = s := by
  let _ := action
  rw [← (linearActionCoords r U).apply_symm_apply s, linearActionMatrix_coords, one_smul]

lemma linearActionMatrix_mul {S : Scheme.{u}} (G : Grp (Over S)) (r : ℕ)
    (action : ModObj (M := G.X) (Over.mk ((AffineSpace (ULift.{u} (Fin r)) S) ↘ S)))
    (hlin : EdidinGrahamLinearAction S G.X r action)
    (U : Over S) (g₁ g₂ : U ⟶ G.X) (s : ULift.{u} (Fin r) → Γ(U.left, ⊤)) :
    linearActionMatrix G r action hlin U (g₁ * g₂) s =
      linearActionMatrix G r action hlin U g₁ (linearActionMatrix G r action hlin U g₂ s) := by
  let _ := action
  rw [← (linearActionCoords r U).apply_symm_apply s, linearActionMatrix_coords, mul_smul,
    ← linearActionMatrix_coords, ← linearActionMatrix_coords]

lemma linearActionMatrix_nat {S : Scheme.{u}} (G : Grp (Over S)) (r : ℕ)
    (action : ModObj (M := G.X) (Over.mk ((AffineSpace (ULift.{u} (Fin r)) S) ↘ S)))
    (hlin : EdidinGrahamLinearAction S G.X r action)
    {U₁ U₂ : Over S} (u : U₁ ⟶ U₂) (g : U₂ ⟶ G.X)
    (s : ULift.{u} (Fin r) → Γ(U₂.left, ⊤)) :
    (fun i => u.left.appTop (linearActionMatrix G r action hlin U₂ g s i)) =
      linearActionMatrix G r action hlin U₁ (u ≫ g) (fun i => u.left.appTop (s i)) := by
  let _ := action
  let v := (linearActionCoords r U₂).symm s
  have hs : linearActionCoords r U₂ v = s := (linearActionCoords r U₂).apply_symm_apply s
  have huv : (fun i => u.left.appTop (s i)) = linearActionCoords r U₁ (u ≫ v) := by
    funext i; rw [← hs, linearActionCoords_comp]
  rw [huv, linearActionMatrix_coords, ← hs, linearActionMatrix_coords]
  funext i
  rw [← linearActionCoords_comp, ModObj.comp_smul]

lemma grpHom_comp_inv {S : Scheme.{u}} (G : Grp (Over S))
    {U₁ U₂ : Over S} (u : U₁ ⟶ U₂) (g : U₂ ⟶ G.X) :
    (u ≫ g)⁻¹ = u ≫ g⁻¹ := by
  apply mul_right_cancel (b := u ≫ g)
  rw [inv_mul_cancel]
  symm
  have hmul : (u ≫ g⁻¹) * (u ≫ g) = u ≫ (g⁻¹ * g) := by
    change lift (u ≫ g⁻¹) (u ≫ g) ≫ μ[G.X] = u ≫ lift g⁻¹ g ≫ μ[G.X]
    rw [← Category.assoc, CartesianMonoidalCategory.comp_lift]
  have hone : u ≫ (1 : U₂ ⟶ G.X) = 1 := by
    change u ≫ toUnit _ ≫ η[G.X] = toUnit _ ≫ η[G.X]
    rw [← Category.assoc, comp_toUnit]
  rw [hmul, inv_mul_cancel, hone]

def deloopedGrpElem {S : Scheme.{u}} (G : Grp (Over S))
    {x y : Grothendieck (deloopedPresheaf (yonedaGrp.obj G))}
    (φ : x ⟶ y) : y.base.unop ⟶ G.X :=
  φ.fiber

lemma deloopedGrpElem_id {S : Scheme.{u}} (G : Grp (Over S))
    (x : Grothendieck (deloopedPresheaf (yonedaGrp.obj G))) :
    deloopedGrpElem G (𝟙 x) = (1 : x.base.unop ⟶ G.X) := by
  have h (a b : SingleObj (x.base.unop ⟶ G.X)) (e : a = b) :
      (eqToHom e : a ⟶ b) = (1 : x.base.unop ⟶ G.X) := by subst e; rfl
  change (show x.base.unop ⟶ G.X from
    Grothendieck.Hom.fiber (F := deloopedPresheaf (yonedaGrp.obj G)) (𝟙 x)) = 1
  erw [Grothendieck.id_fiber, h]

lemma deloopedGrpElem_comp {S : Scheme.{u}} (G : Grp (Over S))
    {x y z : Grothendieck (deloopedPresheaf (yonedaGrp.obj G))}
    (φ : x ⟶ y) (ψ : y ⟶ z) :
    deloopedGrpElem G (φ ≫ ψ) =
      deloopedGrpElem G ψ * (ψ.base.unop ≫ deloopedGrpElem G φ) := by
  have h (a b : SingleObj (z.base.unop ⟶ G.X)) (e : a = b) :
      (eqToHom e : a ⟶ b) = (1 : z.base.unop ⟶ G.X) := by subst e; rfl
  change (show z.base.unop ⟶ G.X from (φ ≫ ψ).fiber) = _
  erw [Grothendieck.comp_fiber, SingleObj.comp_as_mul, SingleObj.comp_as_mul, h]
  exact mul_one _

abbrev ptOverFunctorOf {S : Scheme.{u}} (G : Grp (Over S))
    (Q_pt : Grothendieck (deloopedPresheaf (yonedaGrp.obj G)) ⥤ Type u) :
    ((Q_pt ⋙ discreteCat.{u, u + 1}).toPseudofunctor').Grothendieckᵒᵖ ⥤ Over S :=
  (Pseudofunctor.Grothendieck.forget ((Q_pt ⋙ discreteCat.{u, u + 1}).toPseudofunctor') ⋙
    Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))).op ⋙ unopUnop _

abbrev ptGrothGrpElemOf {S : Scheme.{u}} (G : Grp (Over S))
    (Q_pt : Grothendieck (deloopedPresheaf (yonedaGrp.obj G)) ⥤ Type u)
    {x y : ((Q_pt ⋙ discreteCat.{u, u + 1}).toPseudofunctor').Grothendieck}
    (φ : x ⟶ y) : (ptOverFunctorOf G Q_pt).obj (op y) ⟶ G.X :=
  deloopedGrpElem G φ.base

lemma ptGrothGrpElemOf_id {S : Scheme.{u}} (G : Grp (Over S))
    (Q_pt : Grothendieck (deloopedPresheaf (yonedaGrp.obj G)) ⥤ Type u)
    (x : ((Q_pt ⋙ discreteCat.{u, u + 1}).toPseudofunctor').Grothendieck) :
    ptGrothGrpElemOf G Q_pt (𝟙 x) = (1 : (ptOverFunctorOf G Q_pt).obj (op x) ⟶ G.X) :=
  deloopedGrpElem_id G x.base

lemma ptGrothGrpElemOf_comp {S : Scheme.{u}} (G : Grp (Over S))
    (Q_pt : Grothendieck (deloopedPresheaf (yonedaGrp.obj G)) ⥤ Type u)
    {x y z : ((Q_pt ⋙ discreteCat.{u, u + 1}).toPseudofunctor').Grothendieck}
    (φ : x ⟶ y) (ψ : y ⟶ z) :
    ptGrothGrpElemOf G Q_pt (φ ≫ ψ) =
      ptGrothGrpElemOf G Q_pt ψ * ((ptOverFunctorOf G Q_pt).map ψ.op ≫ ptGrothGrpElemOf G Q_pt φ) :=
  deloopedGrpElem_comp G φ.base ψ.base

/-- The cocycle presheaf of modules. Abbrev (transparent) so that the unit and counit
constructions in downstream modules unfold it definitionally. -/
abbrev cocyclePresheaf {S : Scheme.{u}} (G : Grp (Over S)) (r : ℕ)
    {C : Type v} [Category.{w} C]
    (F : Cᵒᵖ ⥤ Over S)
    (g : ∀ {x y : C}, (x ⟶ y) → (F.obj (op y) ⟶ G.X))
    (hg_id : ∀ x : C, g (𝟙 x) = (1 : F.obj (op x) ⟶ G.X))
    (hg_comp : ∀ {x y z : C} (φ : x ⟶ y) (ψ : y ⟶ z),
      g (φ ≫ ψ) = g ψ * (F.map ψ.op ≫ g φ))
    (L : ∀ (U : Over S), (U ⟶ G.X) →
      (ULift.{u} (Fin r) → Γ(U.left, ⊤)) →ₗ[Γ(U.left, ⊤)] (ULift.{u} (Fin r) → Γ(U.left, ⊤)))
    (hL_one : ∀ U s, L U (1 : U ⟶ G.X) s = s)
    (hL_mul : ∀ U g₁ g₂ s, L U (g₁ * g₂) s = L U g₁ (L U g₂ s))
    (hL_nat : ∀ {U₁ U₂ : Over S} (u : U₁ ⟶ U₂) (g : U₂ ⟶ G.X)
      (s : ULift.{u} (Fin r) → Γ(U₂.left, ⊤)),
      (fun i => u.left.appTop (L U₂ g s i)) = L U₁ (u ≫ g) (fun i => u.left.appTop (s i))) :
    PresheafOfModules.{u}
      ((F ⋙ Over.forget S).op ⋙ Scheme.Γ ⋙ forget₂ CommRingCat RingCat) :=
  let R := (F ⋙ Over.forget S).op ⋙ Scheme.Γ ⋙ forget₂ CommRingCat RingCat
  { obj := fun X => ModuleCat.of (R.obj X) (ULift.{u} (Fin r) → R.obj X)
    map := fun {X Y} φ =>
      ModuleCat.semilinearMapAddEquiv (R.map φ).hom
        (ModuleCat.of (R.obj X) (ULift.{u} (Fin r) → R.obj X))
        (ModuleCat.of (R.obj Y) (ULift.{u} (Fin r) → R.obj Y))
        { toFun := fun s =>
            (L (F.obj Y.unop) (g φ.unop.unop)
              (fun i => (F.map φ.unop).left.appTop (s i)) : ULift.{u} (Fin r) → R.obj Y)
          map_add' := fun s₁ s₂ => by
            have hadd : (fun i => (F.map φ.unop).left.appTop ((s₁ + s₂) i)) =
                (fun i => (F.map φ.unop).left.appTop (s₁ i)) +
                  (fun i => (F.map φ.unop).left.appTop (s₂ i)) := by
              funext i; exact map_add (F.map φ.unop).left.appTop.hom (s₁ i) (s₂ i)
            change L _ _ (fun i => (F.map φ.unop).left.appTop ((s₁ + s₂) i)) = _
            rw [hadd, map_add]
            rfl
          map_smul' := fun c s => by
            have hsmul : (fun i => (F.map φ.unop).left.appTop ((c • s) i)) =
                (F.map φ.unop).left.appTop c • (fun i => (F.map φ.unop).left.appTop (s i)) := by
              funext i; exact map_mul (F.map φ.unop).left.appTop.hom c (s i)
            change L _ _ (fun i => (F.map φ.unop).left.appTop ((c • s) i)) = _
            rw [hsmul, LinearMap.map_smul]
            rfl }
    map_id := fun X => by
      apply ModuleCat.hom_ext
      refine LinearMap.ext fun (s : ULift.{u} (Fin r) → R.obj X) => ?_
      change L (F.obj X.unop) (g (𝟙 X.unop.unop))
        (fun i => (F.map (𝟙 X.unop)).left.appTop (s i)) = s
      rw [hg_id, hL_one, F.map_id]
      funext i
      change (Scheme.Hom.appTop (𝟙 (F.obj X.unop).left)) (s i) = s i
      simp; rfl
    map_comp := fun {X Y Z} φ ψ => by
      apply ModuleCat.hom_ext
      refine LinearMap.ext fun (s : ULift.{u} (Fin r) → R.obj X) => ?_
      change L (F.obj Z.unop) (g (φ.unop.unop ≫ ψ.unop.unop))
          (fun i => (F.map (ψ.unop ≫ φ.unop)).left.appTop (s i)) =
        L (F.obj Z.unop) (g ψ.unop.unop)
          (fun i => (F.map ψ.unop).left.appTop
            (L (F.obj Y.unop) (g φ.unop.unop)
              (fun j => (F.map φ.unop).left.appTop (s j)) i))
      rw [hg_comp, hL_mul, hL_nat, F.map_comp]
      congr 2 }

lemma cocyclePresheaf_locallyFree {S : Scheme.{u}} (G : Grp (Over S)) (r : ℕ)
    {C : Type v} [Category.{w} C]
    (F : Cᵒᵖ ⥤ Over S)
    (g : ∀ {x y : C}, (x ⟶ y) → (F.obj (op y) ⟶ G.X))
    (hg_id : ∀ x : C, g (𝟙 x) = (1 : F.obj (op x) ⟶ G.X))
    (hg_comp : ∀ {x y z : C} (φ : x ⟶ y) (ψ : y ⟶ z),
      g (φ ≫ ψ) = g ψ * (F.map ψ.op ≫ g φ))
    (L : ∀ (U : Over S), (U ⟶ G.X) →
      (ULift.{u} (Fin r) → Γ(U.left, ⊤)) →ₗ[Γ(U.left, ⊤)] (ULift.{u} (Fin r) → Γ(U.left, ⊤)))
    (hL_one : ∀ U s, L U (1 : U ⟶ G.X) s = s)
    (hL_mul : ∀ U g₁ g₂ s, L U (g₁ * g₂) s = L U g₁ (L U g₂ s))
    (hL_nat : ∀ {U₁ U₂ : Over S} (u : U₁ ⟶ U₂) (g : U₂ ⟶ G.X)
      (s : ULift.{u} (Fin r) → Γ(U₂.left, ⊤)),
      (fun i => u.left.appTop (L U₂ g s i)) = L U₁ (u ≫ g) (fun i => u.left.appTop (s i))) :
    let p := F ⋙ Over.forget S
    let R := p.op ⋙ Scheme.Γ ⋙ forget₂ CommRingCat RingCat
    ∀ x : Cᵒᵖ, ∃ M : FiniteLocallyFreeSheaf (p.obj x),
      (∀ t : p.obj x, M.rank t = r) ∧
      Nonempty ((PresheafOfModules.pushforward₀ (Over.forget x) R).obj
          (cocyclePresheaf G r F g hg_id hg_comp L hL_one hL_mul hL_nat) ≅
        (PresheafOfModules.pushforward₀ (Over.post p (X := x)) _).obj M.obj.bigPresheaf) := by
  intro p R x
  let E := cocyclePresheaf G r F g hg_id hg_comp L hL_one hL_mul hL_nat
  let M : FiniteLocallyFreeSheaf (p.obj x) :=
    FiniteLocallyFreeSheaf.free (p.obj x) (ULift.{u} (Fin r))
  refine ⟨M, fun t => ?_, ⟨?_⟩⟩
  · rw [FiniteLocallyFreeSheaf.rank_free_apply, Nat.card_eq_fintype_card,
      Fintype.card_ulift, Fintype.card_fin]
  · let Φ : ∀ (w : Over x),
        (ULift.{u} (Fin r) → Γ((F.obj w.left).left, ⊤)) →ₗ[Γ((F.obj w.left).left, ⊤)]
          Γ((Scheme.Modules.pullback ((Over.post p (X := x)).obj w).hom).obj M.obj, ⊤) :=
      fun w =>
        Fintype.linearCombination Γ((F.obj w.left).left, ⊤) fun i : ULift.{u} (Fin r) =>
          ((Over.post p (X := x)).obj w).hom.pullbackSectionsLE M.obj ⊤ ⊤ le_top
            ((SheafOfModules.freeSection (R := (p.obj x).ringCatSheaf) i).eval (op ⊤))
    let invL : ∀ (w : Over x),
        (ULift.{u} (Fin r) → Γ((F.obj w.left).left, ⊤)) →ₗ[Γ((F.obj w.left).left, ⊤)]
          (ULift.{u} (Fin r) → Γ((F.obj w.left).left, ⊤)) :=
      fun w => L (F.obj w.left) (g w.hom.unop)⁻¹
    let fwdL : ∀ (w : Over x),
        (ULift.{u} (Fin r) → Γ((F.obj w.left).left, ⊤)) →ₗ[Γ((F.obj w.left).left, ⊤)]
          (ULift.{u} (Fin r) → Γ((F.obj w.left).left, ⊤)) :=
      fun w => L (F.obj w.left) (g w.hom.unop)
    let compEquiv : ∀ (w : Over x),
        (ULift.{u} (Fin r) → Γ((F.obj w.left).left, ⊤)) ≃ₗ[Γ((F.obj w.left).left, ⊤)]
          Γ((Scheme.Modules.pullback ((Over.post p (X := x)).obj w).hom).obj M.obj, ⊤) :=
      fun w =>
        LinearEquiv.ofBijective
          ((Φ w).comp (invL w))
          ((freeBigSections_bijective (ULift.{u} (Fin r)) ((Over.post p (X := x)).obj w)).comp
            (Function.bijective_iff_has_inverse.mpr
              ⟨fwdL w,
                fun s => by
                  dsimp only [fwdL, invL]
                  rw [← hL_mul, mul_inv_cancel, hL_one],
                fun s => by
                  dsimp only [fwdL, invL]
                  rw [← hL_mul, inv_mul_cancel, hL_one]⟩))
    let compIso : ∀ (w : (Over x)ᵒᵖ),
        ((PresheafOfModules.pushforward₀ (Over.forget x) R).obj E).obj w ≅
          ((PresheafOfModules.pushforward₀ (Over.post p (X := x)) _).obj M.obj.bigPresheaf).obj w :=
      fun w => (compEquiv w.unop).toModuleIso
    refine PresheafOfModules.isoMk compIso (fun {w₂ w₁} h => ?_)
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun (s : ULift.{u} (Fin r) → Γ((F.obj w₂.unop.left).left, ⊤)) => ?_
    have hfac : w₂.unop.hom.unop ≫ h.unop.left.unop = w₁.unop.hom.unop :=
      congrArg Quiver.Hom.unop (Over.w h.unop)
    have hgrp : g w₁.unop.hom.unop =
        g h.unop.left.unop * (F.map h.unop.left ≫ g w₂.unop.hom.unop) := by
      rw [← hfac, hg_comp]; rfl
    have hgrp_inv : (g w₁.unop.hom.unop)⁻¹ * g h.unop.left.unop =
        F.map h.unop.left ≫ (g w₂.unop.hom.unop)⁻¹ := by
      rw [hgrp, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one, grpHom_comp_inv]
    have hstep1 :
        L (F.obj w₁.unop.left) (g w₁.unop.hom.unop)⁻¹
          (L (F.obj w₁.unop.left) (g h.unop.left.unop)
            (fun i => (F.map h.unop.left).left.appTop (s i))) =
        fun i => (F.map h.unop.left).left.appTop
          (L (F.obj w₂.unop.left) (g w₂.unop.hom.unop)⁻¹ s i) := by
      rw [← hL_mul, hgrp_inv, ← hL_nat]
    have hrhs_eq :
        ((compIso w₂).hom ≫
          ((PresheafOfModules.pushforward₀ (Over.post p (X := x)) _).obj M.obj.bigPresheaf).map h).hom s =
        Scheme.Modules.bigSectionsRestrict M.obj ((Over.post p (X := x)).map h.unop)
          (Φ w₂.unop (L (F.obj w₂.unop.left) (g w₂.unop.hom.unop)⁻¹ s)) :=
      Scheme.Modules.bigPresheaf_map_apply M.obj ((Over.post p (X := x)).map h.unop) _
    change Φ w₁.unop (L (F.obj w₁.unop.left) (g w₁.unop.hom.unop)⁻¹
          (L (F.obj w₁.unop.left) (g h.unop.left.unop)
            (fun i => (F.map h.unop.left).left.appTop (s i)))) =
        ((compIso w₂).hom ≫
          ((PresheafOfModules.pushforward₀ (Over.post p (X := x)) _).obj M.obj.bigPresheaf).map h).hom s
    rw [hrhs_eq, hstep1]
    dsimp only [Φ]
    rw [Fintype.linearCombination_apply, Fintype.linearCombination_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    erw [map_smulₛₗ, Scheme.Modules.bigSectionsRestrict_pullbackSectionsLE]
    rfl

/-- Forward functor of the cocycle equivalence. Abbrev (transparent) so that the unit
construction in the downstream module unfolds it definitionally. -/
abbrev cocycleEquivFwd {S : Scheme.{u}} (G : Grp (Over S)) (r : ℕ)
    (Q_V Q_pt : Grothendieck (deloopedPresheaf (yonedaGrp.obj G)) ⥤ Type u)
    (hSub : ∀ x, Subsingleton (Q_pt.obj x))
    (hPt : ∀ x, Q_pt.obj x)
    (coords : ∀ x, Q_V.obj x ≃ (ULift.{u} (Fin r) → Γ(x.base.unop.left, ⊤)))
    (L : ∀ (U : Over S), (U ⟶ G.X) →
      (ULift.{u} (Fin r) → Γ(U.left, ⊤)) →ₗ[Γ(U.left, ⊤)] (ULift.{u} (Fin r) → Γ(U.left, ⊤)))
    (hcoords_map : ∀ {x y : Grothendieck (deloopedPresheaf (yonedaGrp.obj G))} (φ : x ⟶ y)
      (v : Q_V.obj x),
      coords y (Q_V.map φ v) =
        L y.base.unop (deloopedGrpElem G φ) (fun i => φ.base.unop.left.appTop (coords x v i)))
    (hL_one : ∀ U s, L U (1 : U ⟶ G.X) s = s)
    (hL_mul : ∀ U g₁ g₂ s, L U (g₁ * g₂) s = L U g₁ (L U g₂ s))
    (hL_nat : ∀ {U₁ U₂ : Over S} (u : U₁ ⟶ U₂) (g : U₂ ⟶ G.X)
      (s : ULift.{u} (Fin r) → Γ(U₂.left, ⊤)),
      (fun i => u.left.appTop (L U₂ g s i)) = L U₁ (u ≫ g) (fun i => u.left.appTop (s i))) :
    let P_V := (Q_V ⋙ discreteCat.{u, u + 1}).toPseudofunctor'
    let P_pt := (Q_pt ⋙ discreteCat.{u, u + 1}).toPseudofunctor'
    let E := cocyclePresheaf G r (ptOverFunctorOf G Q_pt) (ptGrothGrpElemOf G Q_pt)
      (ptGrothGrpElemOf_id G Q_pt) (fun φ ψ => ptGrothGrpElemOf_comp G Q_pt φ ψ)
      L hL_one hL_mul hL_nat
    let Sec := opOp P_pt.Grothendieck ⋙ E.presheaf ⋙ forget AddCommGrpCat
    P_V.Grothendieck ⥤ Sec.Elements :=
  let P_pt := (Q_pt ⋙ discreteCat.{u, u + 1}).toPseudofunctor'
  let E := cocyclePresheaf G r (ptOverFunctorOf G Q_pt) (ptGrothGrpElemOf G Q_pt)
    (ptGrothGrpElemOf_id G Q_pt) (fun φ ψ => ptGrothGrpElemOf_comp G Q_pt φ ψ)
    L hL_one hL_mul hL_nat
  let Sec := opOp P_pt.Grothendieck ⋙ E.presheaf ⋙ forget AddCommGrpCat
  { obj := fun a =>
      Functor.elementsMk Sec
        ⟨a.base, ULift.up (Discrete.mk (hPt a.base))⟩
        (coords a.base a.fiber.down.as)
    map := fun {a b} φ =>
      ⟨⟨φ.base, discreteCat_hom_of_eq ((hSub b.base).elim _ _)⟩, by
        have hfib : Q_V.map φ.base a.fiber.down.as = b.fiber.down.as :=
          Discrete.eq_of_hom φ.fiber
        change L b.base.base.unop (deloopedGrpElem G φ.base)
          (fun i => φ.base.base.unop.left.appTop (coords a.base a.fiber.down.as i)) =
          coords b.base b.fiber.down.as
        rw [← hcoords_map φ.base a.fiber.down.as, hfib]⟩
    map_id := fun _ => by
      apply Functor.Elements.Hom.ext
      exact Pseudofunctor.Grothendieck.Hom.ext _ _ rfl (Discrete.hom_eq)
    map_comp := fun _ _ => by
      apply Functor.Elements.Hom.ext
      exact Pseudofunctor.Grothendieck.Hom.ext _ _ rfl (Discrete.hom_eq) }

/-- Backward functor of the cocycle equivalence. Abbrev (transparent) so that the unit
and counit constructions in downstream modules unfold it definitionally. -/
abbrev cocycleEquivBwd {S : Scheme.{u}} (G : Grp (Over S)) (r : ℕ)
    (Q_V Q_pt : Grothendieck (deloopedPresheaf (yonedaGrp.obj G)) ⥤ Type u)
    (coords : ∀ x, Q_V.obj x ≃ (ULift.{u} (Fin r) → Γ(x.base.unop.left, ⊤)))
    (L : ∀ (U : Over S), (U ⟶ G.X) →
      (ULift.{u} (Fin r) → Γ(U.left, ⊤)) →ₗ[Γ(U.left, ⊤)] (ULift.{u} (Fin r) → Γ(U.left, ⊤)))
    (hcoords_map : ∀ {x y : Grothendieck (deloopedPresheaf (yonedaGrp.obj G))} (φ : x ⟶ y)
      (v : Q_V.obj x),
      coords y (Q_V.map φ v) =
        L y.base.unop (deloopedGrpElem G φ) (fun i => φ.base.unop.left.appTop (coords x v i)))
    (hL_one : ∀ U s, L U (1 : U ⟶ G.X) s = s)
    (hL_mul : ∀ U g₁ g₂ s, L U (g₁ * g₂) s = L U g₁ (L U g₂ s))
    (hL_nat : ∀ {U₁ U₂ : Over S} (u : U₁ ⟶ U₂) (g : U₂ ⟶ G.X)
      (s : ULift.{u} (Fin r) → Γ(U₂.left, ⊤)),
      (fun i => u.left.appTop (L U₂ g s i)) = L U₁ (u ≫ g) (fun i => u.left.appTop (s i))) :
    let P_V := (Q_V ⋙ discreteCat.{u, u + 1}).toPseudofunctor'
    let P_pt := (Q_pt ⋙ discreteCat.{u, u + 1}).toPseudofunctor'
    let E := cocyclePresheaf G r (ptOverFunctorOf G Q_pt) (ptGrothGrpElemOf G Q_pt)
      (ptGrothGrpElemOf_id G Q_pt) (fun φ ψ => ptGrothGrpElemOf_comp G Q_pt φ ψ)
      L hL_one hL_mul hL_nat
    let Sec := opOp P_pt.Grothendieck ⋙ E.presheaf ⋙ forget AddCommGrpCat
    Sec.Elements ⥤ P_V.Grothendieck :=
  { obj := fun y =>
      ⟨y.1.base, ULift.up (Discrete.mk ((coords y.1.base).symm y.2))⟩
    map := fun {y z} φ =>
      ⟨φ.1.base, discreteCat_hom_of_eq (by
        let vy : ULift.{u} (Fin r) → Γ(y.1.base.base.unop.left, ⊤) := y.2
        let vz : ULift.{u} (Fin r) → Γ(z.1.base.base.unop.left, ⊤) := z.2
        apply (coords z.1.base).injective
        change coords z.1.base (Q_V.map φ.1.base ((coords y.1.base).symm vy)) =
          coords z.1.base ((coords z.1.base).symm vz)
        rw [hcoords_map φ.1.base ((coords y.1.base).symm vy)]
        simp only [Equiv.apply_symm_apply]
        exact φ.2)⟩
    map_id := fun _ =>
      Pseudofunctor.Grothendieck.Hom.ext _ _ rfl (Discrete.hom_eq)
    map_comp := fun _ _ =>
      Pseudofunctor.Grothendieck.Hom.ext _ _ rfl (Discrete.hom_eq) }


lemma schemeActionPoints_linear_coords {S : Scheme.{u}} (G : Grp (Over S)) (r : ℕ)
    (action : ModObj (M := G.X) (Over.mk ((AffineSpace (ULift.{u} (Fin r)) S) ↘ S)))
    (hlin : EdidinGrahamLinearAction S G.X r action)
    {x y : Grothendieck (deloopedPresheaf (yonedaGrp.obj G))} (φ : x ⟶ y)
    (v : (let _ := action;
      schemeActionPoints G (Over.mk ((AffineSpace (ULift.{u} (Fin r)) S) ↘ S))).obj x) :
    linearActionCoords r y.base.unop
      ((let _ := action;
        schemeActionPoints G (Over.mk ((AffineSpace (ULift.{u} (Fin r)) S) ↘ S))).map φ v) =
    linearActionMatrix G r action hlin y.base.unop (deloopedGrpElem G φ)
      (fun i => φ.base.unop.left.appTop (linearActionCoords r x.base.unop v i)) := by
  let _ := action
  have hpull : (fun i => φ.base.unop.left.appTop (linearActionCoords r x.base.unop v i)) =
      linearActionCoords r y.base.unop (φ.base.unop ≫ v) := by
    funext i; exact (linearActionCoords_comp r φ.base.unop v i).symm
  rw [hpull, linearActionMatrix_coords]
  rfl

end LinearizedBundle

end HodgeAtoms.Stack
