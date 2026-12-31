module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.general_etale_ideal.naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.terminal_kernel

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».c.square_zero_thickening (IsSquareZeroThickening)

namespace HodgeAtoms.Stack

universe u

local notation "O(" X ")" => ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack X)))
local notation "I(" X ")" => schemeEtaleObj X (𝟙 X)
set_option quotPrecheck false in
local notation "Morph" i:max =>
  inducedEtaleRingedToposMorphism (schemeStackMap i) (schemeStack_isDeligneMumford _)
    (schemeStack_isDeligneMumford _)
set_option quotPrecheck false in
local notation "Struct" T:max => structureSheafCommRing (schemeStack T).toSchPseudofunctor

/-- The sum of the two module maps on comparison ideals is surjective on terminal sections when the
maps on global kernels cover every pair of kernel elements. -/
theorem affineObstruction_sum_surjective
    {U V W P : Scheme.{u}} [IsAffine U] [IsAffine V] [IsAffine W] [IsAffine P]
    (i : U ⟶ V) (j : U ⟶ W) (l : U ⟶ P)
    (b : V ⟶ P) (c : W ⟶ P)
    (hb : 𝟙 U ≫ l = i ≫ b) (hc : 𝟙 U ≫ l = j ≫ c)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (O(U)))]
    (hpair : ∀ x : RingHom.ker i.appTop.hom, ∀ y : RingHom.ker j.appTop.hom,
      ∃! z : RingHom.ker l.appTop.hom,
        b.appTop.hom z.val = x.val ∧ c.appTop.hom z.val = y.val)
    (ei : RingHom.ker i.appTop.hom ≃ (comparisonIdeal i).val.obj (op (I(U))))
    (ej : RingHom.ker j.appTop.hom ≃ (comparisonIdeal j).val.obj (op (I(U))))
    (el : RingHom.ker l.appTop.hom ≃ (comparisonIdeal l).val.obj (op (I(U))))
    (g : comparisonIdeal l ⟶ comparisonIdeal i)
    (k : comparisonIdeal l ⟶ comparisonIdeal j)
    (hg : ∀ z : RingHom.ker l.appTop.hom,
      g.val.app (op (I(U))) (el z) = ei ⟨b.appTop.hom z.val, appTop_ker_map hb z⟩)
    (hk : ∀ z : RingHom.ker l.appTop.hom,
      k.val.app (op (I(U))) (el z) = ej ⟨c.appTop.hom z.val, appTop_ker_map hc z⟩)
    (N : SheafOfModules.{u + 1} (O(U)))
    (e : comparisonIdeal i ≅ N) (d : comparisonIdeal j ≅ N) :
    Function.Surjective ((g ≫ e.hom + k ≫ d.hom).val.app (op (I(U)))) := by
  have hadd : ∀ {M N' : SheafOfModules.{u + 1} (O(U))} (f₁ f₂ : M ⟶ N')
      (t : M.val.obj (op (I(U)))),
      ((f₁ + f₂).val.app (op (I(U)))) t =
        f₁.val.app (op (I(U))) t + f₂.val.app (op (I(U))) t := by
    intro M N' f₁ f₂ t
    rw [SheafOfModules.add_val, PresheafOfModules.add_app]
    exact (congrArg (fun l => l t)
      (ModuleCat.hom_add (f₁.val.app (op (I(U)))) (f₂.val.app (op (I(U)))))).trans
        (LinearMap.add_apply _ _ t)
  have hcomp : ∀ {M N' Q : SheafOfModules.{u + 1} (O(U))}
      (a : M ⟶ N') (b' : N' ⟶ Q) (t : M.val.obj (op (I(U)))),
      ((a ≫ b').val.app (op (I(U)))) t =
        b'.val.app (op (I(U))) (a.val.app (op (I(U))) t) := by
    intro M N' Q a b' t
    rw [SheafOfModules.comp_val, PresheafOfModules.comp_app]
    exact ModuleCat.comp_apply _ _ t
  intro w
  have he_cancel : e.hom.val.app (op (I(U))) (e.inv.val.app (op (I(U))) w) = w := by
    have h := congrArg (fun m : N ⟶ N => (m.val.app (op (I(U)))).hom w) e.inv_hom_id
    simp only [Stacks.SheafOfModules.comp_val_app_hom_apply, SheafOfModules.id_val,
      PresheafOfModules.id_app, ModuleCat.hom_id, LinearMap.id_apply] at h
    exact h
  let x : RingHom.ker i.appTop.hom := ei.symm (e.inv.val.app (op (I(U))) w)
  have hx : ei x = e.inv.val.app (op (I(U))) w := ei.apply_symm_apply _
  let y : RingHom.ker j.appTop.hom := ej.symm 0
  have hy : ej y = 0 := ej.apply_symm_apply 0
  obtain ⟨z, hz, -⟩ := hpair x y
  refine ⟨el z, ?_⟩
  have hgx : g.val.app (op (I(U))) (el z) = e.inv.val.app (op (I(U))) w := by
    rw [hg z]
    have hsub : (⟨b.appTop.hom z.val, appTop_ker_map hb z⟩ : RingHom.ker i.appTop.hom) = x :=
      Subtype.ext hz.1
    rw [hsub, hx]
  have hky : k.val.app (op (I(U))) (el z) = ej y := by
    rw [hk z]
    have hsub : (⟨c.appTop.hom z.val, appTop_ker_map hc z⟩ : RingHom.ker j.appTop.hom) = y :=
      Subtype.ext hz.2
    rw [hsub]
  have hd0 : d.hom.val.app (op (I(U))) (ej y) = 0 := by
    rw [hy]
    exact map_zero _
  calc
    ((g ≫ e.hom + k ≫ d.hom).val.app (op (I(U)))) (el z)
        = (g ≫ e.hom).val.app (op (I(U))) (el z) +
            (k ≫ d.hom).val.app (op (I(U))) (el z) := hadd _ _ _
    _ = e.hom.val.app (op (I(U))) (g.val.app (op (I(U))) (el z)) +
          d.hom.val.app (op (I(U))) (k.val.app (op (I(U))) (el z)) := by
        rw [hcomp g e.hom, hcomp k d.hom]
    _ = e.hom.val.app (op (I(U))) (e.inv.val.app (op (I(U))) w) +
          d.hom.val.app (op (I(U))) (ej y) := by rw [hgx, hky]
    _ = e.hom.val.app (op (I(U))) (e.inv.val.app (op (I(U))) w) + 0 := by rw [hd0]
    _ = w := by rw [he_cancel, add_zero]

end HodgeAtoms.Stack
