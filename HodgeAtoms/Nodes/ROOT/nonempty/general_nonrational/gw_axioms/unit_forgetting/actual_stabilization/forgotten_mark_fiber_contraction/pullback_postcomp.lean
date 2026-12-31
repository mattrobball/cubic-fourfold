module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fibre_transport
import TauCeti.AlgebraicGeometry.Curves.StableMaps.Category
import TauCeti.AlgebraicGeometry.Curves.StableMaps.Contracted.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
import StacksFrontier.AlgebraicGeometry.Spaces.RelativeMorphism

public section

open CategoryTheory AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- Base change of a forgotten-mark fibre contraction along `g : T ⟶ S`, with the base-changed
target `V ×_S T` replaced by an isomorphic scheme `W` over `T`, is again a forgotten-mark fibre
contraction. -/
theorem isForgottenMarkFiberContraction_pullback_postcomp {V S T W : Scheme.{u}}
    {q : V ⟶ S} {n m : ℕ} {F : PrestableMap q n} {G : PrestableMap q m} (x : Fin n)
    {ρ : F.curve.total ⟶ G.curve.total} {hρ : ρ ≫ G.curve.toBase = F.curve.toBase}
    (hfiber : IsForgottenMarkFiberContraction F G x ρ hρ) (g : T ⟶ S) {r : W ⟶ T}
    (h : Limits.pullback q g ⟶ W) [IsIso h] (hh : h ≫ r = Limits.pullback.snd q g)
    {hρg : Limits.pullback.map F.curve.toBase g G.curve.toBase g ρ (𝟙 _) (𝟙 _)
        (by simpa using hρ.symm) (by simp) ≫ ((G.pullback g).postcomp h hh).curve.toBase =
      ((F.pullback g).postcomp h hh).curve.toBase} :
    IsForgottenMarkFiberContraction ((F.pullback g).postcomp h hh)
      ((G.pullback g).postcomp h hh) x
      (Limits.pullback.map F.curve.toBase g G.curve.toBase g ρ (𝟙 _) (𝟙 _)
        (by simpa using hρ.symm) (by simp)) hρg := by
  refine (isForgottenMarkFiberContraction_iff _ _ _ _ _).2 ?_
  intro K _ _ t
  have H := (isForgottenMarkFiberContraction_iff F G x ρ hρ).1 hfiber K (t ≫ g)
  set pm : Limits.pullback (Limits.pullback.snd q g) t ⟶ Limits.pullback r t :=
    Limits.pullback.map (Limits.pullback.snd q g) t r t h (𝟙 _) (𝟙 T)
      (by simp [hh]) (by simp) with hpmdef
  have : IsIso pm := by rw [hpmdef]; infer_instance
  have hmapA : (((F.pullback g).postcomp h hh).pullback t).map =
      ((F.pullback g).pullback t).map ≫ pm := by
    apply Limits.pullback.hom_ext
    · erw [PrestableMap.pullback_map_fst, PrestableMap.postcomp_map, Category.assoc, hpmdef,
        Stacks.CategoryTheory.Limits.pullback.map_fst]
      exact ((PrestableMap.pullback_map_fst_assoc (F.pullback g) t h).trans
        (Category.assoc _ _ _)).symm
    · erw [PrestableMap.w, Category.assoc, hpmdef, Stacks.CategoryTheory.Limits.pullback.map_snd, Category.comp_id,
        PrestableMap.w]
      rfl
  have hmapA' : (F.curve.pullbackCompIso g t).hom.hom ≫ (F.pullback (t ≫ g)).map =
      ((F.pullback g).pullback t).map ≫ (pullbackLeftPullbackSndIso q g t).hom := by
    have h1 := (PrestableMap.pullbackCompIso F g t).hom.hom_comp_map
    simp only [PrestableMap.pullbackCompIso_hom_curve, PrestableMap.postcomp_map] at h1
    exact h1
  set hW := CategoryTheory.inv pm ≫ (pullbackLeftPullbackSndIso q g t).hom with hWdef
  have hWinj : Function.Injective hW := by
    intro y z hyz
    have h1 := congrArg (⇑(CategoryTheory.inv hW)) hyz
    simpa [← Scheme.Hom.comp_apply] using h1
  have hmapW : (((F.pullback g).postcomp h hh).pullback t).map ≫ hW =
      (F.curve.pullbackCompIso g t).hom.hom ≫ (F.pullback (t ≫ g)).map := by
    rw [hmapA', hWdef]
    erw [hmapA, Category.assoc, IsIso.hom_inv_id_assoc]
    rfl
  refine forgottenMarkFibre_transport x (((F.pullback g).postcomp h hh).pullback t)
    (F.pullback (t ≫ g)) _ _ (F.curve.pullbackCompIso g t) hW hWinj hmapW
    (pullbackLeftPullbackSndIso G.curve.toBase g t) ?_ H
  rw [PointedPrestableFamily.pullbackCompIso_hom_hom]
  show Limits.pullback.map (Limits.pullback.snd F.curve.toBase g) t
      (Limits.pullback.snd G.curve.toBase g) t
      (Limits.pullback.map F.curve.toBase g G.curve.toBase g ρ (𝟙 _) (𝟙 _) _ _) (𝟙 _) (𝟙 _) _ _ ≫
      (pullbackLeftPullbackSndIso G.curve.toBase g t).hom =
    (pullbackLeftPullbackSndIso F.curve.toBase g t).hom ≫
      Limits.pullback.map F.curve.toBase (t ≫ g) G.curve.toBase (t ≫ g) ρ (𝟙 _) (𝟙 _) _ _
  apply Limits.pullback.hom_ext <;> simp

end HodgeAtoms
