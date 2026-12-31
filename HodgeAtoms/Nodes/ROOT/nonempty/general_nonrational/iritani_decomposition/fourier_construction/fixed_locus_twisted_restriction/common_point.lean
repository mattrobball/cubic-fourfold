module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.lifted_separating_point

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj
open MonoidalCategory Opposite

namespace HodgeAtoms.Stack

set_option quotPrecheck false

local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin 1))
local notation "SpecC" => Spec (CommRingCat.of ℂ)
local notation "Iso₀" => splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))
local notation "chr" => TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
  (Finsupp.single (⟨0⟩ : ULift.{0} (Fin 1)) (1 : ℤ))
local notation "cochr" => TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := Fin 1)
  (((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)).toAddEquiv.trans
    (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))).toMultiplicative.toMonoidHom)


/-- One point at coordinate two realizes every character value on the auxiliary
torus and the corresponding coordinate after any chosen cover. -/
theorem bigJFixed_common_point :
    ∃ z : Over.mk (𝟙 SpecC) ⟶ (splitTorusOver SpecC (ULift.{0} (Fin 1))).X,
      (∀ v : Fin 1 → ℤ, (Scheme.Γ.map z.left.op) (splitTorusMonomial SpecC v) =
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ((2 : ℂ) ^ v 0)) ∧
      ∀ (b : Torus ⟶ Torus) (χ : ULift.{0} (Fin 1) →₀ ℤ),
        b ≫ chr = TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ) χ →
        (ClosedPointAction.pointsEquiv
          ((z ≫ (Iso₀).hom.hom.hom) ≫ b.hom.hom ≫ (chr).hom.hom ≫ (cochr).hom.hom)).val =
            (2 : ℂ) ^ (χ (ULift.up (0 : Fin 1))) := by
  let s : 𝟙_ (Over SpecC) ⟶ (Torus).X := ClosedPointAction.baseIso.inv ≫
    (TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := ULift (Fin 1))).symm
      (fun _ => Units.mk0 (2 : ℂ) (by norm_num))
  have hs : (TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := ULift (Fin 1))
      (ClosedPointAction.baseIso.hom ≫ s) ⟨0⟩).val = 2 := by
    rw [show ClosedPointAction.baseIso.hom ≫ s = _ from
      Iso.hom_inv_id_assoc ClosedPointAction.baseIso _, MulEquiv.apply_symm_apply]
    rfl
  have hio : (Iso₀).inv.hom.hom ≫ (Iso₀).hom.hom.hom = 𝟙 _ :=
    congrArg (fun f => f.hom.hom) (Iso₀).inv_hom_id
  have hts : (s ≫ (Iso₀).inv.hom.hom) ≫ (Iso₀).hom.hom.hom = s := by
    rw [Category.assoc, hio, Category.comp_id]
  refine ⟨s ≫ (Iso₀).inv.hom.hom, ?_, ?_⟩
  · intro v
    let f := (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)).symm v
    have eq : (fun i => f i) = v := (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)).apply_symm_apply _
    have hv := bigJFixed_point_value s hs f
    rw [eq,show f 0 = v 0 from congrFun eq 0] at hv
    exact hv
  · intro b χ hb
    rw [hts]
    exact bigJFixed_isogeny_value s hs b χ hb

end HodgeAtoms.Stack
