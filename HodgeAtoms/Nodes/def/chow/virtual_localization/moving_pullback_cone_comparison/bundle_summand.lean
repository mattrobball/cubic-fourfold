module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_finite_locally_free_module
public import Mathlib.CategoryTheory.Comma.Arrow
public import Mathlib.CategoryTheory.Retract
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.vector_bundle_dual_exact
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
import Mathlib.CategoryTheory.Idempotents.Basic
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.Sheaf
import StacksFrontier.Topology.Sheaves.RecoveryExtend.FiniteLocallyFreeRetract
import TauCeti.AlgebraicGeometry.Sites.Big.FullyFaithful

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- The images of two split idempotents which are isomorphic as arrows are isomorphic. -/
theorem nonempty_iso_of_retract_arrow {C : Type*} [Category* C] {A' A B' B : C}
    (i : A' ⟶ A) (p : A ⟶ A') (hi : i ≫ p = 𝟙 _) (j : B' ⟶ B) (q : B ⟶ B') (hj : j ≫ q = 𝟙 _)
    (e : A ≅ B) (h : e.hom ≫ q ≫ j = (p ≫ i) ≫ e.hom) : Nonempty (A' ≅ B') := by
  have h' : (q ≫ j) ≫ e.inv = e.inv ≫ p ≫ i := by
    rw [← cancel_epi e.hom, ← Category.assoc, h]
    simp
  refine ⟨⟨i ≫ e.hom ≫ q, j ≫ e.inv ≫ p, ?_, ?_⟩⟩
  · calc (i ≫ e.hom ≫ q) ≫ j ≫ e.inv ≫ p
      _ = i ≫ (e.hom ≫ q ≫ j) ≫ e.inv ≫ p := by simp only [Category.assoc]
      _ = 𝟙 _ := by rw [h]; simp [hi]
  · calc (j ≫ e.inv ≫ p) ≫ i ≫ e.hom ≫ q
      _ = j ≫ (e.inv ≫ p ≫ i) ≫ e.hom ≫ q := by simp only [Category.assoc]
      _ = 𝟙 _ := by rw [← h']; simp [hj]

/-- A retract of a finite locally free module on a scheme is finite locally free. -/
theorem isFiniteLocallyFree_of_retract_scheme {X : Scheme.{u}} {A B : X.Modules}
    (ρ : Retract A B) (hB : Scheme.Modules.isFiniteLocallyFree X B) :
    Scheme.Modules.isFiniteLocallyFree X A := by
  have : ∀ x : X.toTopCat, IsLocalRing (ToType (X.sheaf.presheaf.stalk x)) := fun x =>
    inferInstanceAs (IsLocalRing (X.presheaf.stalk x))
  have h : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} A :=
    Stacks.SheafOfModules.isFiniteLocallyFree_of_retract (O := X.sheaf) ⟨ρ⟩
      ((Stacks.AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFree_iff _).mp
        (SmoothAmbientConeGeometry.isFiniteLocallyFree_stacks_of_tauCeti hB))
  obtain ⟨q, hq₁, hq₂⟩ := h.exists_isFiniteLocallyFreeData
  exact (SheafOfModules.isFiniteLocallyFree_iff_exists_isLocallyFreeData_isFiniteType
    (R := X.sheaf) A).2 ⟨q, hq₁, hq₂⟩

/-- An idempotent endomorphism of a bundle on a stack splits: its image is a bundle. -/
theorem exists_bundle_of_idempotent {X : StackInGroupoids.{u}} (M : StackFiniteLocallyFreeModule X)
    (ε : M.carrier ⟶ M.carrier) (hε : ε ≫ ε = ε) :
    ∃ (N : StackFiniteLocallyFreeModule X) (i : N.carrier ⟶ M.carrier)
      (q : M.carrier ⟶ N.carrier), i ≫ q = 𝟙 _ ∧ q ≫ i = ε := by
  have : IsIdempotentComplete (SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf
      (StackBigFlatSite.structureSheaf X.toSchPseudofunctor X.isGroupoid))) :=
    (Idempotents.isIdempotentComplete_iff_idempotents_have_kernels _).2 fun _ _ _ => inferInstance
  obtain ⟨N, i, q, hi, hq⟩ := IsIdempotentComplete.idempotents_split M.carrier ε hε
  have key (x : X.toSchPseudofunctor.CoGrothendieck) : ∃ P : FiniteLocallyFreeSheaf x.base,
      Nonempty ((PresheafOfModules.pushforward₀ (Over.forget x) _).obj N.val ≅
        (PresheafOfModules.pushforward₀ (Over.post (forget X.toSchPseudofunctor) (X := x)) _).obj
          P.obj.bigPresheaf) := by
    let f : (M.pullback x).obj ⟶ (M.pullback x).obj := (stackFiniteLocallyFree_pullbackHom ε x).hom
    have hf : f ≫ f = f := by
      have h := stackFiniteLocallyFree_pullbackHom_comp ε ε x
      rw [hε] at h
      exact (congrArg (fun g => g.hom) h).symm
    obtain ⟨P, j, r, hj, hr⟩ := IsIdempotentComplete.idempotents_split (M.pullback x).obj f hf
    refine ⟨⟨P, isFiniteLocallyFree_of_retract_scheme ⟨j, r, hj⟩ (M.pullback x).property⟩, ?_⟩
    let U := SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf
        (StackBigFlatSite.structureSheaf X.toSchPseudofunctor X.isGroupoid)) ⋙
      PresheafOfModules.pushforward₀ (Over.forget x) _
    let V := Scheme.bigPresheafFunctor x.base ⋙
      PresheafOfModules.pushforward₀ (Over.post (forget X.toSchPseudofunctor) (X := x)) _
    refine nonempty_iso_of_retract_arrow (U.map i) (U.map q) ?_ (V.map j) (V.map r) ?_
      (M.pullbackIso x) ?_
    · exact (U.map_comp i q).symm.trans ((congrArg U.map hi).trans (U.map_id N))
    · exact (V.map_comp j r).symm.trans ((congrArg V.map hj).trans (V.map_id P))
    · rw [← V.map_comp, hr, ← U.map_comp, hq]
      apply PresheafOfModules.hom_ext
      intro w
      refine ModuleCat.hom_ext (LinearMap.ext fun s => ?_)
      have h := stackFiniteLocallyFree_pullbackHom_arrowApp ε w.unop.hom
        ((M.pullbackIso x).hom.app w s)
      have hs : (M.pullbackIso x).inv.app w ((M.pullbackIso x).hom.app w s) = s :=
        ConcreteCategory.congr_hom
          (congrArg (fun g => g.app w) (M.pullbackIso x).hom_inv_id) s
      refine (Scheme.bigPresheafFunctor_map_app_apply f (Over.mk w.unop.hom.base) _).trans
        (h.trans ?_)
      exact congrArg (fun z => (M.pullbackIso x).hom.app w (ε.val.app (op w.unop.left) z)) hs
  choose P e using key
  exact ⟨⟨N, P, fun x => (e x).some⟩, i, q, hi, hq⟩

end HodgeAtoms.Stack
