module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.torus_chart.api
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.torus_weight_chart_orthogonality.monomial_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points.api
open TauCeti.SheafOfModules (ringCatSheaf)
public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "T(" k "," r ")" => TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))

local notation "Torus" => T(ℂ,1)
local notation "SpecC" => Spec (CommRingCat.of ℂ)
open MonoidalClosed MonoidalCategory
local notation "wt" => Fin 1 →₀ ℤ
local notation "sc" M:max p:max b:max => Scheme.Modules.globalSectionsSmul M
  ((p).appTop ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ((2 : ℂ) ^ ((b) 0))))

open Opposite


open scoped Classical
set_option warn.classDefReducibility false in
attribute [local instance] _root_.Child1

/-- The coordinate of the image of the point two after change of torus. -/
theorem bigJFixed_isogeny_value
    (s : 𝟙_ (Over SpecC) ⟶ (Torus).X)
    (hs : (TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := ULift (Fin 1))
      (ClosedPointAction.baseIso.hom ≫ s) ⟨0⟩).val = 2)
    (b : Torus ⟶ Torus) (χ : ULift.{0} (Fin 1) →₀ ℤ)
    (hb : b ≫ TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
      (Finsupp.single (ULift.up (0 : Fin 1)) (1 : ℤ)) =
      TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ) χ) :
    let t := s ≫ b.hom.hom ≫
      (TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
        (Finsupp.single (⟨0⟩ : ULift.{0} (Fin 1)) (1 : ℤ))).hom.hom ≫
      (TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := Fin 1)
        (((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)).toAddEquiv.trans
          (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))).toMultiplicative.toMonoidHom)).hom.hom
    (ClosedPointAction.pointsEquiv t).val = (2 : ℂ) ^ (χ (ULift.up (0 : Fin 1))) := by
  intro t
  have ht := ClosedPointAction.schemePointsMulEquiv_baseIso_pointsEquiv_symm
    (ClosedPointAction.pointsEquiv t)
  rw [MulEquiv.symm_apply_apply] at ht
  let ψ := ((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)).toAddEquiv.trans
          (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))).toMultiplicative.toMonoidHom
  have hψ : TauCeti.SplitTorus.cocharEquiv ψ 0 = 1 := by
    rw [TauCeti.SplitTorus.cocharEquiv_apply]
    change (Finsupp.single (0 : Fin 1) (1 : ℤ)) 0 = 1
    exact Finsupp.single_eq_same
  have hmap := congrArg (fun f => f.hom.hom) hb
  change b.hom.hom ≫ _ = _ at hmap
  have ht' : t = s ≫ (TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ) χ).hom.hom ≫
      (TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := Fin 1) ψ).hom.hom := by
    dsimp only [t]
    rw [← Category.assoc b.hom.hom, hmap]
  rw [← ht, ht', ← Category.assoc, ← Category.assoc,
    TauCeti.SplitTorus.schemePointsMulEquiv_cocharacterGroupSchemeMap, hψ, zpow_one,
    TauCeti.SplitTorus.multiplicativeGroupSchemePointsMulEquiv_characterGroupSchemeMap]
  have hχ : χ = Finsupp.single (ULift.up (0 : Fin 1)) (χ (ULift.up 0)) := by
    refine Finsupp.ext fun j => ?_
    rw [Subsingleton.elim j (ULift.up 0), Finsupp.single_eq_same]
  conv_lhs => rw [hχ, Finsupp.prod_single_index (by simp)]
  rw [Units.val_zpow_eq_zpow_val, hs]

end HodgeAtoms
