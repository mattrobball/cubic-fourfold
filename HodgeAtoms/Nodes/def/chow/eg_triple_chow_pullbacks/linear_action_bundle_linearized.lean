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
public import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.linear_action_bundle_unit
public import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.linear_action_bundle_counit
public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory CartesianMonoidalCategory
open TauCeti TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v w u₁ v₁

attribute [local instance] CategoryTheory.uliftCategory
section LinearizedBundle

private lemma cocyclePresheaf_equiv {S : Scheme.{u}} (G : Grp (Over S)) (r : ℕ)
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
      (fun i => u.left.appTop (L U₂ g s i)) = L U₁ (u ≫ g) (fun i => u.left.appTop (s i)))
    (f' : (Q_V ⋙ discreteCat.{u, u + 1}).toPseudofunctor' ⟶
      (Q_pt ⋙ discreteCat.{u, u + 1}).toPseudofunctor') :
    let P_V := (Q_V ⋙ discreteCat.{u, u + 1}).toPseudofunctor'
    let P_pt := (Q_pt ⋙ discreteCat.{u, u + 1}).toPseudofunctor'
    let E := cocyclePresheaf G r (ptOverFunctorOf G Q_pt) (ptGrothGrpElemOf G Q_pt)
      (ptGrothGrpElemOf_id G Q_pt) (fun φ ψ => ptGrothGrpElemOf_comp G Q_pt φ ψ)
      L hL_one hL_mul hL_nat
    let Sec := opOp P_pt.Grothendieck ⋙ E.presheaf ⋙ forget AddCommGrpCat
    ∃ e : P_V.Grothendieck ≌ Sec.Elements,
      e.functor ⋙ Functor.Elements.π Sec = Pseudofunctor.Grothendieck.map f' := by
  let P_V := (Q_V ⋙ discreteCat.{u, u + 1}).toPseudofunctor'
  let P_pt := (Q_pt ⋙ discreteCat.{u, u + 1}).toPseudofunctor'
  let E := cocyclePresheaf G r (ptOverFunctorOf G Q_pt) (ptGrothGrpElemOf G Q_pt)
    (ptGrothGrpElemOf_id G Q_pt) (fun φ ψ => ptGrothGrpElemOf_comp G Q_pt φ ψ)
    L hL_one hL_mul hL_nat
  let Sec := opOp P_pt.Grothendieck ⋙ E.presheaf ⋙ forget AddCommGrpCat
  let e : P_V.Grothendieck ≌ Sec.Elements :=
    CategoryTheory.Equivalence.mk
      (cocycleEquivFwd G r Q_V Q_pt hSub hPt coords L hcoords_map hL_one hL_mul hL_nat)
      (cocycleEquivBwd G r Q_V Q_pt coords L hcoords_map hL_one hL_mul hL_nat)
      (cocycleEquivUnit G r Q_V Q_pt hSub hPt coords L hcoords_map hL_one hL_mul hL_nat)
      (cocycleEquivCounit G r Q_V Q_pt hSub hPt coords L hcoords_map hL_one hL_mul hL_nat)
  refine ⟨e, ?_⟩
  have hobj : ∀ a : P_V.Grothendieck,
      (e.functor ⋙ Functor.Elements.π Sec).obj a =
      (Pseudofunctor.Grothendieck.map f').obj a := fun a => by
    rcases h : (Pseudofunctor.Grothendieck.map f').obj a with ⟨b, ⟨⟨fib⟩⟩⟩
    have hb : a.base = b := congrArg Pseudofunctor.Grothendieck.base h
    subst hb
    exact congrArg (fun u => (⟨a.base, ULift.up (Discrete.mk u)⟩ : P_pt.Grothendieck))
      ((hSub a.base).elim _ _)
  refine CategoryTheory.Functor.ext hobj (fun a b φ => ?_)
  refine Pseudofunctor.Grothendieck.Hom.ext _ _ ?_ (Discrete.hom_eq)
  have hbase_id : ∀ {u v : P_pt.Grothendieck} (he : u = v) (hb : u.base = v.base),
      (eqToHom he).base = eqToHom hb := fun he _ => by subst he; rfl
  have h1 : (eqToHom (hobj a)).base = 𝟙 a.base := by
    have hba : ((e.functor ⋙ Functor.Elements.π Sec).obj a).base =
        ((Pseudofunctor.Grothendieck.map f').obj a).base := rfl
    exact (hbase_id (hobj a) hba).trans (eqToHom_refl a.base hba)
  have h2 : (eqToHom (hobj b).symm).base = 𝟙 b.base := by
    have hbb : ((Pseudofunctor.Grothendieck.map f').obj b).base =
        ((e.functor ⋙ Functor.Elements.π Sec).obj b).base := rfl
    exact (hbase_id (hobj b).symm hbb).trans (eqToHom_refl b.base hbb)
  change φ.base = (eqToHom (hobj a)).base ≫ φ.base ≫ (eqToHom (hobj b).symm).base
  rw [h1, h2]
  exact (Category.id_comp φ.base).symm.trans (congrArg (𝟙 a.base ≫ ·) (Category.comp_id φ.base).symm)


/-- An Edidin–Graham linear action of a group scheme `G` on `𝔸^r_S` defines a coherently
linearized rank-`r` vector bundle over `Point = Over.mk (𝟙 S)`. -/
theorem linearAction_isCoherentActionLinearizedVectorBundle
    {S : Scheme.{u}} (G : Grp (Over S)) (r : ℕ)
    (action : ModObj (M := G.X) (Over.mk ((AffineSpace (ULift.{u} (Fin r)) S) ↘ S)))
    (hlin : EdidinGrahamLinearAction S G.X r action)
    {FV Fpt : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (AV : CoherentGroupPresheafAction (yonedaGrp.obj G) FV)
    (Apt : CoherentGroupPresheafAction (yonedaGrp.obj G) Fpt)
    (hAV : AV.action =
      (schemeActionPoints G (Over.mk ((AffineSpace (ULift.{u} (Fin r)) S) ↘ S)) ⋙
        discreteCat.{u, u + 1}).toPseudofunctor')
    (hApt : Apt.action =
      (schemeActionPoints G (Over.mk (𝟙 S)) ⋙ discreteCat.{u, u + 1}).toPseudofunctor')
    (f : AV.action ⟶ Apt.action)
    (_hf : f = eqToHom hAV ≫
      @schemeActionMapStrongTrans S G
        (Over.mk ((AffineSpace (ULift.{u} (Fin r)) S) ↘ S)) (Over.mk (𝟙 S))
        action (ModObj.trivialAction G.X (Over.mk (𝟙 S)))
        (Over.homMk ((AffineSpace (ULift.{u} (Fin r)) S) ↘ S) (Category.comp_id _) :
          Over.mk ((AffineSpace (ULift.{u} (Fin r)) S) ↘ S) ⟶ Over.mk (𝟙 S))
        (@toPoint_isModHom S G (Over.mk ((AffineSpace (ULift.{u} (Fin r)) S) ↘ S)) action) ≫
      eqToHom hApt.symm) :
    IsCoherentActionLinearizedVectorBundle G f r := by
  rw [IsCoherentActionLinearizedVectorBundle.iff, actionTotalTestScheme_eq]
  let _ := action
  let V : Over S := Over.mk ((AffineSpace (ULift.{u} (Fin r)) S) ↘ S)
  let Pt : Over S := Over.mk (𝟙 S)
  suffices hGen : ∀ (P_V P_pt : LocallyDiscrete
      (Grothendieck (deloopedPresheaf (yonedaGrp.obj G))) ⥤ᵖ Cat.{u, u + 1})
      (_eV : P_V = (schemeActionPoints G V ⋙ discreteCat.{u, u + 1}).toPseudofunctor')
      (_ept : P_pt = (schemeActionPoints G Pt ⋙ discreteCat.{u, u + 1}).toPseudofunctor')
      (f₀ : P_V ⟶ P_pt),
      let p : P_pt.Grothendieckᵒᵖ ⥤ Scheme.{u} :=
        (Pseudofunctor.Grothendieck.forget P_pt ⋙
          Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G)) ⋙
          (Over.forget S).op).op ⋙ unopUnop _
      let R := p.op ⋙ Scheme.Γ ⋙ forget₂ CommRingCat RingCat
      ∃ E : PresheafOfModules.{u} R,
        (∀ x : P_pt.Grothendieckᵒᵖ, ∃ L : FiniteLocallyFreeSheaf (p.obj x),
          (∀ t : p.obj x, L.rank t = r) ∧
          Nonempty ((PresheafOfModules.pushforward₀ (Over.forget x) R).obj E ≅
            (PresheafOfModules.pushforward₀ (Over.post p (X := x)) _).obj L.obj.bigPresheaf)) ∧
        let Sec := opOp P_pt.Grothendieck ⋙ E.presheaf ⋙ forget AddCommGrpCat
        ∃ e : P_V.Grothendieck ≌ Sec.Elements,
          e.functor ⋙ Functor.Elements.π Sec = Pseudofunctor.Grothendieck.map f₀ by
    exact hGen AV.action Apt.action hAV hApt f
  rintro _ _ rfl rfl f₀
  let Q_V := schemeActionPoints G V
  let Q_pt := schemeActionPoints G Pt
  exact ⟨cocyclePresheaf G r (ptOverFunctorOf G Q_pt) (ptGrothGrpElemOf G Q_pt)
      (ptGrothGrpElemOf_id G Q_pt) (fun φ ψ => ptGrothGrpElemOf_comp G Q_pt φ ψ)
      (linearActionMatrix G r action hlin)
      (linearActionMatrix_one G r action hlin) (linearActionMatrix_mul G r action hlin)
      (linearActionMatrix_nat G r action hlin),
    cocyclePresheaf_locallyFree G r (ptOverFunctorOf G Q_pt) (ptGrothGrpElemOf G Q_pt)
      (ptGrothGrpElemOf_id G Q_pt) (fun φ ψ => ptGrothGrpElemOf_comp G Q_pt φ ψ)
      (linearActionMatrix G r action hlin)
      (linearActionMatrix_one G r action hlin) (linearActionMatrix_mul G r action hlin)
      (linearActionMatrix_nat G r action hlin),
    cocyclePresheaf_equiv G r Q_V Q_pt
      (fun x => ⟨fun a b => Over.mkIdTerminal.hom_ext a b⟩)
      (fun x => Over.homMk x.base.unop.hom (Category.comp_id _))
      (fun x => linearActionCoords r x.base.unop)
      (linearActionMatrix G r action hlin)
      (fun φ v => schemeActionPoints_linear_coords G r action hlin φ v)
      (linearActionMatrix_one G r action hlin) (linearActionMatrix_mul G r action hlin)
      (linearActionMatrix_nat G r action hlin) f₀⟩

end LinearizedBundle

end HodgeAtoms.Stack
