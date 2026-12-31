module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
import Mathlib.CategoryTheory.Sites.Subsheaf
import TauCeti.AlgebraicGeometry.Sites.Fpqc
import StacksFrontier.CategoryTheory.Bicategory.CoGrothendieckInverseImage
import StacksFrontier.AlgebraicGeometry.ProjectiveBundle.OverQuotientBaseChange
import StacksFrontier.AlgebraicGeometry.Spaces.ChartModuleRestrictionSliceCoherence
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.projectiveCompletionProjPair

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

section ProjectiveCompletionData

attribute [local instance] CategoryTheory.uliftCategory

variable {S : Scheme.{u}} (X : StackOver S) (hX : IsDeligneMumford X.X)
  {r : ℕ} (E : StackFiniteLocallyFreeModule X.X)
  (hE : ∀ (x : X.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (E.pullback x).rank t = r)











/-- The arrow of test points of `P_X(E ⊕ 𝒪_X)` over `f : x' ⟶ x` between the points given by
a section `s` over `x` and by its pullback along `f`, lying over `f` under the projection. -/
theorem projectiveCompletionPointOfSection_arrow
    {x' x : X.X.toSchPseudofunctor.CoGrothendieck} (f : x' ⟶ x)
    (s : (stackProjectiveBundleSections hX (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E)) (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1) (stackFiniteLocallyFree_biprod_unit_rank E hE))).obj (op x)) :
    ∃ pf : projectiveCompletionPointOfSection X hX E hE x'
        ((stackProjectiveBundleSections hX (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E)) (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1) (stackFiniteLocallyFree_biprod_unit_rank E hE))).map f.op s) ⟶
      projectiveCompletionPointOfSection X hX E hE x s,
      ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj X hX (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E)) (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1) (stackFiniteLocallyFree_biprod_unit_rank E hE))).left)).map pf = f ∧ pf.base = f.base := by
  have hcomp : (Pseudofunctor.CoGrothendieck.ι X.X.toSchPseudofunctor x'.base).map f.fiber ≫
        Pseudofunctor.CoGrothendieck.cartesianLift (F := X.X.toSchPseudofunctor) x.fiber
          f.base = f :=
    Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.ι_map_fiber_comp_cartesianLift f
  have hdisc : (stackProjectiveBundleSections hX (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E)) (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1) (stackFiniteLocallyFree_biprod_unit_rank E hE))).map f.op s =
      (stackProjectiveBundleSections hX (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E)) (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1) (stackFiniteLocallyFree_biprod_unit_rank E hE))).map ((Pseudofunctor.CoGrothendieck.ι X.X.toSchPseudofunctor x'.base).map f.fiber).op
        ((stackProjectiveBundleSections hX (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E)) (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1) (stackFiniteLocallyFree_biprod_unit_rank E hE))).map
          (Pseudofunctor.CoGrothendieck.cartesianLift (F := X.X.toSchPseudofunctor) x.fiber
            f.base).op s) := by
    erw [← Functor.map_comp_apply, ← op_comp, hcomp]
    rfl
  let pf : projectiveCompletionPointOfSection X hX E hE x' ((stackProjectiveBundleSections hX (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E)) (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1) (stackFiniteLocallyFree_biprod_unit_rank E hE))).map f.op s) ⟶
      projectiveCompletionPointOfSection X hX E hE x s := by
    refine Pseudofunctor.CoGrothendieck.Hom.mk f.base ⟨f.fiber, ?_⟩
    apply eqToHom
    exact congrArg ULift.up (congrArg Discrete.mk hdisc)
  have hPmap : ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj X hX (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E)) (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1) (stackFiniteLocallyFree_biprod_unit_rank E hE))).left)).map pf = f := by
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ ?_ ?_
    · rfl
    · erw [Pseudofunctor.CoGrothendieck.map_map_fiber]
      change f.fiber ≫ 𝟙 _ = f.fiber ≫ eqToHom _
      simp
  exact ⟨pf, hPmap, rfl⟩

/-- Base change of the tautological inclusion at the point of `P_X(E ⊕ 𝒪_X)` given by a section
`s` over `x`: along `f : x' ⟶ x`, the pullback of `L_y ⟶ (E ⊕ 𝒪)_x` followed by the transition
isomorphism of `E ⊕ 𝒪_X` is, up to an isomorphism `f^* L_y ≅ L_{y'}`, the tautological inclusion
at the point `y'` given by the pulled-back section. -/
theorem projectiveCompletionTautInclAtPoint_naturality
    {x' x : X.X.toSchPseudofunctor.CoGrothendieck} (f : x' ⟶ x)
    (s : (stackProjectiveBundleSections hX
      (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E))
      (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1)
        (stackFiniteLocallyFree_biprod_unit_rank E hE))).obj (op x)) :
    ∃ (eL : (Scheme.Modules.pullback f.base).obj
        ((projectiveCompletionTaut X hX E hE).line.pullback
          (projectiveCompletionPointOfSection X hX E hE x s)).obj ≅
        ((projectiveCompletionTaut X hX E hE).line.pullback
          (projectiveCompletionPointOfSection X hX E hE x'
            ((stackProjectiveBundleSections hX
              (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E))
              (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1)
                (stackFiniteLocallyFree_biprod_unit_rank E hE))).map f.op s))).obj),
      (Scheme.Modules.pullback f.base).map
          (tautologicalInclAtPoint X hX (projectiveCompletionBundle X E)
            (stackFiniteLocallyFree_biprod_unit_rank E hE)
            (projectiveCompletionPointOfSection X hX E hE x s)) ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base
          ((projectiveCompletionBundle X E).pullback x)).symm ≫
        (stackFiniteLocallyFree_trans (projectiveCompletionBundle X E) f).hom.hom =
      eL.hom ≫ tautologicalInclAtPoint X hX (projectiveCompletionBundle X E)
        (stackFiniteLocallyFree_biprod_unit_rank E hE)
        (projectiveCompletionPointOfSection X hX E hE x'
          ((stackProjectiveBundleSections hX
            (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E))
            (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1)
              (stackFiniteLocallyFree_biprod_unit_rank E hE))).map f.op s)) := by
  let F : StackFiniteLocallyFreeModule X.X := projectiveCompletionBundle X E
  let hF : ∀ (x : X.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = r + 1 := stackFiniteLocallyFree_biprod_unit_rank E hE
  let F_et := stackFiniteLocallyFree_toEtale F
  let hF_et := stackFiniteLocallyFree_toEtale_hasRank hX F (r + 1) hF
  let Y := projectiveCompletionPointOfSection X hX E hE x s
  let Yp := projectiveCompletionPointOfSection X hX E hE x'
    ((stackProjectiveBundleSections hX F_et hF_et).map f.op s)
  let Taut := tautologicalLineObj X hX F_et hF_et Y
  obtain ⟨pf, hPmap, hpfbase⟩ := projectiveCompletionPointOfSection_arrow X hX E hE f s
  have hbc' : (tautologicalLineTrans X hX F_et hF_et pf).hom.hom ≫
        tautologicalInclAtPoint X hX F hF Yp =
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj pf.base Taut) ≫
        (Scheme.Modules.pullback pf.base).map (tautologicalInclAtPoint X hX F hF Y) ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj pf.base
          (F.pullback (stackProjTestPoint X hX F_et hF_et Y))).symm ≫
        (stackFiniteLocallyFree_trans F
          ((Pseudofunctor.CoGrothendieck.map
            (stackProjectiveBundleProj X hX F_et hF_et).left).map pf)).hom.hom := by
    have h := tautologicalInclAtPoint_baseChange X hX F hF pf
    dsimp only at h
    exact h
  have hT1 : (tautologicalLineTrans X hX F_et hF_et pf).hom.hom ≫
        (tautologicalLineTrans X hX F_et hF_et pf).inv.hom = 𝟙 _ :=
    congrArg (fun φ => φ.hom) (tautologicalLineTrans X hX F_et hF_et pf).hom_inv_id
  have hT2 : (tautologicalLineTrans X hX F_et hF_et pf).inv.hom ≫
        (tautologicalLineTrans X hX F_et hF_et pf).hom.hom = 𝟙 _ :=
    congrArg (fun φ => φ.hom) (tautologicalLineTrans X hX F_et hF_et pf).inv_hom_id
  refine ⟨⟨eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base Taut).symm ≫
      eqToHom (congrArg (fun g => ((FiniteLocallyFreeSheaf.pullback g).obj Taut).obj) hpfbase.symm) ≫
        (tautologicalLineTrans X hX F_et hF_et pf).hom.hom,
    (tautologicalLineTrans X hX F_et hF_et pf).inv.hom ≫
      eqToHom (congrArg (fun g => ((FiniteLocallyFreeSheaf.pullback g).obj Taut).obj) hpfbase) ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base Taut), ?_, ?_⟩, ?_⟩
  · have x1 : (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base Taut).symm ≫
          eqToHom (congrArg (fun g => ((FiniteLocallyFreeSheaf.pullback g).obj Taut).obj) hpfbase.symm) ≫
            (tautologicalLineTrans X hX F_et hF_et pf).hom.hom) ≫
        ((tautologicalLineTrans X hX F_et hF_et pf).inv.hom ≫
          eqToHom (congrArg (fun g => ((FiniteLocallyFreeSheaf.pullback g).obj Taut).obj) hpfbase) ≫
            eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base Taut)) =
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base Taut).symm ≫
          (eqToHom (congrArg (fun g => ((FiniteLocallyFreeSheaf.pullback g).obj Taut).obj) hpfbase.symm) ≫
            (tautologicalLineTrans X hX F_et hF_et pf).hom.hom) ≫
            ((tautologicalLineTrans X hX F_et hF_et pf).inv.hom ≫
              eqToHom (congrArg (fun g => ((FiniteLocallyFreeSheaf.pullback g).obj Taut).obj) hpfbase) ≫
                eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base Taut)) :=
      Category.assoc _ _ _
    have x2 : eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base Taut).symm ≫
          (eqToHom (congrArg (fun g => ((FiniteLocallyFreeSheaf.pullback g).obj Taut).obj) hpfbase.symm) ≫
            (tautologicalLineTrans X hX F_et hF_et pf).hom.hom) ≫
            ((tautologicalLineTrans X hX F_et hF_et pf).inv.hom ≫
              eqToHom (congrArg (fun g => ((FiniteLocallyFreeSheaf.pullback g).obj Taut).obj) hpfbase) ≫
                eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base Taut)) =
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base Taut).symm ≫
          (eqToHom (congrArg (fun g => ((FiniteLocallyFreeSheaf.pullback g).obj Taut).obj) hpfbase.symm) ≫
            ((tautologicalLineTrans X hX F_et hF_et pf).hom.hom ≫
              ((tautologicalLineTrans X hX F_et hF_et pf).inv.hom ≫
                eqToHom (congrArg (fun g => ((FiniteLocallyFreeSheaf.pullback g).obj Taut).obj) hpfbase) ≫
                  eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base Taut)))) :=
      congrArg (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base Taut).symm ≫ ·)
        (Category.assoc _ _ _)
    have x3 : eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base Taut).symm ≫
          (eqToHom (congrArg (fun g => ((FiniteLocallyFreeSheaf.pullback g).obj Taut).obj) hpfbase.symm) ≫
            ((tautologicalLineTrans X hX F_et hF_et pf).hom.hom ≫
              ((tautologicalLineTrans X hX F_et hF_et pf).inv.hom ≫
                eqToHom (congrArg (fun g => ((FiniteLocallyFreeSheaf.pullback g).obj Taut).obj) hpfbase) ≫
                  eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base Taut)))) =
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base Taut).symm ≫
          eqToHom (congrArg (fun g => ((FiniteLocallyFreeSheaf.pullback g).obj Taut).obj) hpfbase.symm) ≫
            (((tautologicalLineTrans X hX F_et hF_et pf).hom.hom ≫
              (tautologicalLineTrans X hX F_et hF_et pf).inv.hom) ≫
              (eqToHom (congrArg (fun g => ((FiniteLocallyFreeSheaf.pullback g).obj Taut).obj) hpfbase) ≫
                eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base Taut))) :=
      congrArg (fun m => eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base Taut).symm ≫
        eqToHom (congrArg (fun g => ((FiniteLocallyFreeSheaf.pullback g).obj Taut).obj) hpfbase.symm) ≫ m)
        (Category.assoc _ _ _).symm
    have a2 : eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base Taut).symm ≫
          eqToHom (congrArg (fun g => ((FiniteLocallyFreeSheaf.pullback g).obj Taut).obj) hpfbase.symm) ≫
            (((tautologicalLineTrans X hX F_et hF_et pf).hom.hom ≫
              (tautologicalLineTrans X hX F_et hF_et pf).inv.hom) ≫
              (eqToHom (congrArg (fun g => ((FiniteLocallyFreeSheaf.pullback g).obj Taut).obj) hpfbase) ≫
                eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base Taut))) =
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base Taut).symm ≫
          eqToHom (congrArg (fun g => ((FiniteLocallyFreeSheaf.pullback g).obj Taut).obj) hpfbase.symm) ≫
            (eqToHom (congrArg (fun g => ((FiniteLocallyFreeSheaf.pullback g).obj Taut).obj) hpfbase) ≫
              eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base Taut)) :=
      (congrArg (fun m => eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base Taut).symm ≫
        eqToHom (congrArg (fun g => ((FiniteLocallyFreeSheaf.pullback g).obj Taut).obj) hpfbase.symm) ≫
          (m ≫ (eqToHom (congrArg (fun g => ((FiniteLocallyFreeSheaf.pullback g).obj Taut).obj) hpfbase) ≫
            eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base Taut)))) hT1).trans
        (congrArg (fun m => eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base Taut).symm ≫
          eqToHom (congrArg (fun g => ((FiniteLocallyFreeSheaf.pullback g).obj Taut).obj) hpfbase.symm) ≫ m)
          (Category.id_comp _))
    have htrp : eqToHom (congrArg (fun g => ((FiniteLocallyFreeSheaf.pullback g).obj Taut).obj) hpfbase.symm) ≫
        eqToHom (congrArg (fun g => ((FiniteLocallyFreeSheaf.pullback g).obj Taut).obj) hpfbase) = 𝟙 _ :=
      (eqToHom_trans _ _).trans (eqToHom_refl _ _)
    have a3 : eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base Taut).symm ≫
          eqToHom (congrArg (fun g => ((FiniteLocallyFreeSheaf.pullback g).obj Taut).obj) hpfbase.symm) ≫
            (eqToHom (congrArg (fun g => ((FiniteLocallyFreeSheaf.pullback g).obj Taut).obj) hpfbase) ≫
              eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base Taut)) =
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base Taut).symm ≫
          eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base Taut) := by
      erw [← Category.assoc
        (eqToHom (congrArg (fun g => ((FiniteLocallyFreeSheaf.pullback g).obj Taut).obj) hpfbase.symm))
        (eqToHom (congrArg (fun g => ((FiniteLocallyFreeSheaf.pullback g).obj Taut).obj) hpfbase))
        (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base Taut)), htrp, Category.id_comp]
      rfl
    have a4 : eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base Taut).symm ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base Taut) = 𝟙 _ :=
      (eqToHom_trans _ _).trans (eqToHom_refl _ _)
    exact x1.trans (x2.trans (x3.trans (a2.trans (a3.trans a4))))
  · have x1 : ((tautologicalLineTrans X hX F_et hF_et pf).inv.hom ≫
          eqToHom (congrArg (fun g => ((FiniteLocallyFreeSheaf.pullback g).obj Taut).obj) hpfbase) ≫
            eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base Taut)) ≫
        (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base Taut).symm ≫
          eqToHom (congrArg (fun g => ((FiniteLocallyFreeSheaf.pullback g).obj Taut).obj) hpfbase.symm) ≫
            (tautologicalLineTrans X hX F_et hF_et pf).hom.hom) =
        (tautologicalLineTrans X hX F_et hF_et pf).inv.hom ≫
          ((eqToHom (congrArg (fun g => ((FiniteLocallyFreeSheaf.pullback g).obj Taut).obj) hpfbase) ≫
            eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base Taut)) ≫
            (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base Taut).symm ≫
              eqToHom (congrArg (fun g => ((FiniteLocallyFreeSheaf.pullback g).obj Taut).obj) hpfbase.symm) ≫
                (tautologicalLineTrans X hX F_et hF_et pf).hom.hom)) :=
      Category.assoc _ _ _
    have x2 : (tautologicalLineTrans X hX F_et hF_et pf).inv.hom ≫
          ((eqToHom (congrArg (fun g => ((FiniteLocallyFreeSheaf.pullback g).obj Taut).obj) hpfbase) ≫
            eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base Taut)) ≫
            (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base Taut).symm ≫
              eqToHom (congrArg (fun g => ((FiniteLocallyFreeSheaf.pullback g).obj Taut).obj) hpfbase.symm) ≫
                (tautologicalLineTrans X hX F_et hF_et pf).hom.hom)) =
        (tautologicalLineTrans X hX F_et hF_et pf).inv.hom ≫
          (eqToHom (congrArg (fun g => ((FiniteLocallyFreeSheaf.pullback g).obj Taut).obj) hpfbase) ≫
            (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base Taut) ≫
              (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base Taut).symm ≫
                eqToHom (congrArg (fun g => ((FiniteLocallyFreeSheaf.pullback g).obj Taut).obj) hpfbase.symm) ≫
                  (tautologicalLineTrans X hX F_et hF_et pf).hom.hom))) :=
      congrArg ((tautologicalLineTrans X hX F_et hF_et pf).inv.hom ≫ ·) (Category.assoc _ _ _)
    have x3 : (tautologicalLineTrans X hX F_et hF_et pf).inv.hom ≫
          (eqToHom (congrArg (fun g => ((FiniteLocallyFreeSheaf.pullback g).obj Taut).obj) hpfbase) ≫
            (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base Taut) ≫
              (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base Taut).symm ≫
                eqToHom (congrArg (fun g => ((FiniteLocallyFreeSheaf.pullback g).obj Taut).obj) hpfbase.symm) ≫
                  (tautologicalLineTrans X hX F_et hF_et pf).hom.hom))) =
        (tautologicalLineTrans X hX F_et hF_et pf).inv.hom ≫
          eqToHom (congrArg (fun g => ((FiniteLocallyFreeSheaf.pullback g).obj Taut).obj) hpfbase) ≫
            ((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base Taut) ≫
              eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base Taut).symm) ≫
              (eqToHom (congrArg (fun g => ((FiniteLocallyFreeSheaf.pullback g).obj Taut).obj) hpfbase.symm) ≫
                (tautologicalLineTrans X hX F_et hF_et pf).hom.hom)) :=
      congrArg (fun m => (tautologicalLineTrans X hX F_et hF_et pf).inv.hom ≫ m) (Category.assoc _ _ _).symm
    have hi : eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base Taut) ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base Taut).symm = 𝟙 _ :=
      (eqToHom_trans _ _).trans (eqToHom_refl _ _)
    have a2 : (tautologicalLineTrans X hX F_et hF_et pf).inv.hom ≫
          eqToHom (congrArg (fun g => ((FiniteLocallyFreeSheaf.pullback g).obj Taut).obj) hpfbase) ≫
            ((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base Taut) ≫
              eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base Taut).symm) ≫
              (eqToHom (congrArg (fun g => ((FiniteLocallyFreeSheaf.pullback g).obj Taut).obj) hpfbase.symm) ≫
                (tautologicalLineTrans X hX F_et hF_et pf).hom.hom)) =
        (tautologicalLineTrans X hX F_et hF_et pf).inv.hom ≫
          eqToHom (congrArg (fun g => ((FiniteLocallyFreeSheaf.pullback g).obj Taut).obj) hpfbase) ≫
            (eqToHom (congrArg (fun g => ((FiniteLocallyFreeSheaf.pullback g).obj Taut).obj) hpfbase.symm) ≫
              (tautologicalLineTrans X hX F_et hF_et pf).hom.hom) :=
      (congrArg (fun m => (tautologicalLineTrans X hX F_et hF_et pf).inv.hom ≫
        eqToHom (congrArg (fun g => ((FiniteLocallyFreeSheaf.pullback g).obj Taut).obj) hpfbase) ≫
          (m ≫ (eqToHom (congrArg (fun g => ((FiniteLocallyFreeSheaf.pullback g).obj Taut).obj) hpfbase.symm) ≫
            (tautologicalLineTrans X hX F_et hF_et pf).hom.hom))) hi).trans
        (congrArg (fun m => (tautologicalLineTrans X hX F_et hF_et pf).inv.hom ≫
          eqToHom (congrArg (fun g => ((FiniteLocallyFreeSheaf.pullback g).obj Taut).obj) hpfbase) ≫ m)
          (Category.id_comp _))
    have htr : eqToHom (congrArg (fun g => ((FiniteLocallyFreeSheaf.pullback g).obj Taut).obj) hpfbase) ≫
        eqToHom (congrArg (fun g => ((FiniteLocallyFreeSheaf.pullback g).obj Taut).obj) hpfbase.symm) = 𝟙 _ :=
      (eqToHom_trans _ _).trans (eqToHom_refl _ _)
    have a3 : (tautologicalLineTrans X hX F_et hF_et pf).inv.hom ≫
          eqToHom (congrArg (fun g => ((FiniteLocallyFreeSheaf.pullback g).obj Taut).obj) hpfbase) ≫
            (eqToHom (congrArg (fun g => ((FiniteLocallyFreeSheaf.pullback g).obj Taut).obj) hpfbase.symm) ≫
              (tautologicalLineTrans X hX F_et hF_et pf).hom.hom) =
        (tautologicalLineTrans X hX F_et hF_et pf).inv.hom ≫
          (tautologicalLineTrans X hX F_et hF_et pf).hom.hom := by
      rw [← Category.assoc
        (eqToHom (congrArg (fun g => ((FiniteLocallyFreeSheaf.pullback g).obj Taut).obj) hpfbase))
        (eqToHom (congrArg (fun g => ((FiniteLocallyFreeSheaf.pullback g).obj Taut).obj) hpfbase.symm))
        (tautologicalLineTrans X hX F_et hF_et pf).hom.hom, htr, Category.id_comp]
    exact x1.trans (x2.trans (x3.trans (a2.trans (a3.trans hT2))))
  · symm
    have hPobj : ((Pseudofunctor.CoGrothendieck.map
        (stackProjectiveBundleProj X hX F_et hF_et).left).obj Y) = x := rfl
    have b1 : (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base Taut).symm ≫
          eqToHom (congrArg (fun g => ((FiniteLocallyFreeSheaf.pullback g).obj Taut).obj) hpfbase.symm) ≫
            (tautologicalLineTrans X hX F_et hF_et pf).hom.hom) ≫
        tautologicalInclAtPoint X hX F hF Yp =
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base Taut).symm ≫
          (eqToHom (congrArg (fun g => ((FiniteLocallyFreeSheaf.pullback g).obj Taut).obj) hpfbase.symm) ≫
            ((tautologicalLineTrans X hX F_et hF_et pf).hom.hom ≫
              tautologicalInclAtPoint X hX F hF Yp)) :=
      (Category.assoc _ _ _).trans (congrArg
        (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base Taut).symm ≫ ·) (Category.assoc _ _ _))
    have b2 : eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base Taut).symm ≫
          (eqToHom (congrArg (fun g => ((FiniteLocallyFreeSheaf.pullback g).obj Taut).obj) hpfbase.symm) ≫
            ((tautologicalLineTrans X hX F_et hF_et pf).hom.hom ≫
              tautologicalInclAtPoint X hX F hF Yp)) =
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base Taut).symm ≫
          eqToHom (congrArg (fun g => ((FiniteLocallyFreeSheaf.pullback g).obj Taut).obj) hpfbase.symm) ≫
            (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj pf.base Taut) ≫
              ((Scheme.Modules.pullback pf.base).map (tautologicalInclAtPoint X hX F hF Y) ≫
                eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj pf.base
                  (F.pullback (stackProjTestPoint X hX F_et hF_et Y))).symm ≫
                (stackFiniteLocallyFree_trans F
                  ((Pseudofunctor.CoGrothendieck.map
                    (stackProjectiveBundleProj X hX F_et hF_et).left).map pf)).hom.hom)) :=
      congrArg (fun m => eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base Taut).symm ≫
        eqToHom (congrArg (fun g => ((FiniteLocallyFreeSheaf.pullback g).obj Taut).obj) hpfbase.symm) ≫ m) hbc'
    have b34 : eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base Taut).symm ≫
          eqToHom (congrArg (fun g => ((FiniteLocallyFreeSheaf.pullback g).obj Taut).obj) hpfbase.symm) ≫
            (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj pf.base Taut) ≫
              ((Scheme.Modules.pullback pf.base).map (tautologicalInclAtPoint X hX F hF Y) ≫
                eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj pf.base
                  (F.pullback (stackProjTestPoint X hX F_et hF_et Y))).symm ≫
                (stackFiniteLocallyFree_trans F
                  ((Pseudofunctor.CoGrothendieck.map
                    (stackProjectiveBundleProj X hX F_et hF_et).left).map pf)).hom.hom)) =
        eqToHom (congrArg (fun g => (Scheme.Modules.pullback g).obj Taut.obj) hpfbase.symm) ≫
          ((Scheme.Modules.pullback pf.base).map (tautologicalInclAtPoint X hX F hF Y) ≫
            eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj pf.base
              (F.pullback (stackProjTestPoint X hX F_et hF_et Y))).symm ≫
            (stackFiniteLocallyFree_trans F
              ((Pseudofunctor.CoGrothendieck.map
                (stackProjectiveBundleProj X hX F_et hF_et).left).map pf)).hom.hom) :=
      ((Category.assoc _ _ _).symm.trans
        ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ ((Scheme.Modules.pullback pf.base).map (tautologicalInclAtPoint X hX F hF Y) ≫
            eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj pf.base
              (F.pullback (stackProjTestPoint X hX F_et hF_et Y))).symm ≫
            (stackFiniteLocallyFree_trans F
              ((Pseudofunctor.CoGrothendieck.map
                (stackProjectiveBundleProj X hX F_et hF_et).left).map pf)).hom.hom))
            ((Category.assoc _ _ _).trans
              ((congrArg (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base Taut).symm ≫ ·)
                (eqToHom_trans _ _)).trans (eqToHom_trans _ _))))))
    have c1 : eqToHom (congrArg (fun g => (Scheme.Modules.pullback g).obj Taut.obj) hpfbase.symm) ≫ (Scheme.Modules.pullback pf.base).map (tautologicalInclAtPoint X hX F hF Y) = (Scheme.Modules.pullback f.base).map (tautologicalInclAtPoint X hX F hF Y) ≫ eqToHom (congrArg (fun g => (Scheme.Modules.pullback g).obj (F.pullback x).obj) hpfbase.symm) := by
      have hn := ((Scheme.Modules.pullbackCongr hpfbase.symm).hom.naturality
        (tautologicalInclAtPoint X hX F hF Y)).symm
      erw [Stacks.RelativeProj.pullbackCongr_hom_app, Stacks.RelativeProj.pullbackCongr_hom_app] at hn
      exact hn
    have c2 : eqToHom (congrArg (fun g => (Scheme.Modules.pullback g).obj (F.pullback x).obj) hpfbase.symm) ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj pf.base (F.pullback (stackProjTestPoint X hX F_et hF_et Y))).symm = eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (F.pullback x)).symm ≫ eqToHom (congrArg (fun g => ((FiniteLocallyFreeSheaf.pullback g).obj (F.pullback x)).obj) hpfbase.symm) :=
      (eqToHom_trans _ _).trans (eqToHom_trans _ _).symm
    have hheq : HEq (stackFiniteLocallyFree_trans F ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj X hX F_et hF_et).left).map pf)).hom.hom (stackFiniteLocallyFree_trans F f).hom.hom :=
      Eq.rec (motive := fun a _ => ∀ pf' : (projectiveCompletionPointOfSection X hX E hE x' ((stackProjectiveBundleSections hX (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E)) (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1) (stackFiniteLocallyFree_biprod_unit_rank E hE))).map f.op s) ⟶ projectiveCompletionPointOfSection X hX E hE x s), ∀ h : ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj X hX (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E)) (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1) (stackFiniteLocallyFree_biprod_unit_rank E hE))).left).map pf') = a, HEq (stackFiniteLocallyFree_trans F ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj X hX (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E)) (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1) (stackFiniteLocallyFree_biprod_unit_rank E hE))).left).map pf')).hom.hom (stackFiniteLocallyFree_trans F a).hom.hom)
        (fun pf' h => by rw [h]) hPmap pf hPmap
    have h1 : HEq (eqToHom (congrArg (fun g => ((FiniteLocallyFreeSheaf.pullback g).obj (F.pullback x)).obj) hpfbase.symm) ≫ (stackFiniteLocallyFree_trans F ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj X hX F_et hF_et).left).map pf)).hom.hom) (stackFiniteLocallyFree_trans F ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj X hX F_et hF_et).left).map pf)).hom.hom :=
      Eq.rec (motive := fun g _ => ∀ h : pf.base = g, HEq (eqToHom (congrArg (fun g => ((FiniteLocallyFreeSheaf.pullback g).obj (F.pullback x)).obj) h.symm) ≫ (stackFiniteLocallyFree_trans F ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj X hX F_et hF_et).left).map pf)).hom.hom) (stackFiniteLocallyFree_trans F ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj X hX F_et hF_et).left).map pf)).hom.hom)
        (fun h => (Category.id_comp _).heq) hpfbase hpfbase
    have c3 : eqToHom (congrArg (fun g => ((FiniteLocallyFreeSheaf.pullback g).obj (F.pullback x)).obj) hpfbase.symm) ≫ (stackFiniteLocallyFree_trans F ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj X hX F_et hF_et).left).map pf)).hom.hom = (stackFiniteLocallyFree_trans F f).hom.hom ≫ 𝟙 _ :=
      (eq_of_heq (h1.trans hheq)).trans (Category.comp_id _).symm
    have step1 : eqToHom (congrArg (fun g => (Scheme.Modules.pullback g).obj Taut.obj) hpfbase.symm) ≫ ((Scheme.Modules.pullback pf.base).map (tautologicalInclAtPoint X hX F hF Y) ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj pf.base (F.pullback (stackProjTestPoint X hX F_et hF_et Y))).symm ≫ (stackFiniteLocallyFree_trans F ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj X hX F_et hF_et).left).map pf)).hom.hom) =
        (Scheme.Modules.pullback f.base).map (tautologicalInclAtPoint X hX F hF Y) ≫ (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (F.pullback x)).symm ≫ (eqToHom (congrArg (fun g => ((FiniteLocallyFreeSheaf.pullback g).obj (F.pullback x)).obj) hpfbase.symm) ≫ (stackFiniteLocallyFree_trans F ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj X hX F_et hF_et).left).map pf)).hom.hom)) :=
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj pf.base (F.pullback (stackProjTestPoint X hX F_et hF_et Y))).symm ≫ (stackFiniteLocallyFree_trans F ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj X hX F_et hF_et).left).map pf)).hom.hom)) c1)).trans
        ((Category.assoc _ _ _).trans (congrArg ((Scheme.Modules.pullback f.base).map (tautologicalInclAtPoint X hX F hF Y) ≫ ·)
          ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ (stackFiniteLocallyFree_trans F ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj X hX F_et hF_et).left).map pf)).hom.hom) c2).trans (Category.assoc _ _ _)))))
    have b5 : eqToHom (congrArg (fun g => (Scheme.Modules.pullback g).obj Taut.obj) hpfbase.symm) ≫ ((Scheme.Modules.pullback pf.base).map (tautologicalInclAtPoint X hX F hF Y) ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj pf.base (F.pullback (stackProjTestPoint X hX F_et hF_et Y))).symm ≫ (stackFiniteLocallyFree_trans F ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj X hX F_et hF_et).left).map pf)).hom.hom) =
        (Scheme.Modules.pullback f.base).map (tautologicalInclAtPoint X hX F hF Y) ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (F.pullback x)).symm ≫ (stackFiniteLocallyFree_trans F f).hom.hom :=
      step1.trans ((congrArg (fun m => (Scheme.Modules.pullback f.base).map (tautologicalInclAtPoint X hX F hF Y) ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (F.pullback x)).symm ≫ m) c3).trans
        (congrArg (fun m => (Scheme.Modules.pullback f.base).map (tautologicalInclAtPoint X hX F hF Y) ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (F.pullback x)).symm ≫ m) (Category.comp_id _)))
    exact b1.trans (b2.trans (b34.trans b5))

end ProjectiveCompletionData

end HodgeAtoms.Stack
