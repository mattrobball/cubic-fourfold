module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.isogeny_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_value
import Mathlib.Analysis.Complex.Norm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.restricted_translation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.lifted_torus_action_surjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.masterJ_isBigJPoint.stage_api.api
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


local notation "T₀" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

/-- The two successive changes of torus with fixed composite yield
the same translation on the original scheme. -/
theorem bigJFixed_lift_translation (Y : Over SpecC) [ModObj (T₀).X Y]
    (z : 𝟙_ (Over SpecC) ⟶ (splitTorusOver SpecC (ULift.{0} (Fin 1))).X)
    (σ δ ρ : Torus ⟶ Torus) (h : σ ≫ δ = ρ) :
    let t := z ≫ (Iso₀).hom.hom.hom
    let a := (SemiCartesianMonoidalCategory.toUnit Y ≫ ((t ≫ ρ.hom.hom) ≫
      (chr ≫ cochr).hom.hom)) • (𝟙 Y)
    letI : ModObj (Torus).X Y := liftedTorusModObj Y
    letI : ModObj (Torus).X Y := Mod.scalarRestriction δ.hom.hom Y
    (SemiCartesianMonoidalCategory.toUnit Y ≫ (t ≫ σ.hom.hom)) • (𝟙 Y) = a := by
  intro t a
  rw [liftedTorusModObj_def]
  letI : ModObj (Torus).X Y := Mod.scalarRestriction (chr ≫ cochr).hom.hom Y
  refine (bigJFixed_restricted_translation Torus Torus δ Y (t ≫ σ.hom.hom)).trans ?_
  rw [Category.assoc,← Grp.comp_hom_hom,h]
  exact bigJFixed_restricted_translation T₀ Torus (chr ≫ cochr) Y (t ≫ ρ.hom.hom)
end HodgeAtoms.Stack
