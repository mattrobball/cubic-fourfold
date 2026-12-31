module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.isogeny_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_value
import Mathlib.Analysis.Complex.Norm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.restricted_translation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.lifted_torus_action_surjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.masterJ_isBigJPoint.stage_api.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.lift_translation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.scheme_translation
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


open scoped Bicategory Pseudofunctor.StrongTrans
local notation "St" => StackInGroupoids.toSchPseudofunctor
set_option cleanup.letToHave false in
/-- On the marked action with an additional identity restriction,
the lifted point section realizes the same translation as on the original target. -/
theorem bigJFixed_lift_section (Y : Over SpecC) [ModObj (T₀).X Y]
    (z : 𝟙_ (Over SpecC) ⟶ (splitTorusOver SpecC (ULift.{0} (Fin 1))).X)
    (σ δ ρ : Torus ⟶ Torus) (h : σ ≫ δ = ρ) :
    let t := z ≫ (Iso₀).hom.hom.hom
    let a := (SemiCartesianMonoidalCategory.toUnit Y ≫ ((t ≫ ρ.hom.hom) ≫
      (chr ≫ cochr).hom.hom)) • (𝟙 Y)
    letI : ModObj (Torus).X Y := liftedTorusModObj Y
    letI : ModObj (Torus).X Y := Mod.scalarRestriction δ.hom.hom Y

    letI : ModObj (Torus).X Y := Mod.scalarRestriction (𝟙 Torus : Torus ⟶ Torus).hom.hom Y
    let M : StackOver SpecC := ⟨schemeStack Y.left,schemeStackMap Y.hom⟩
    let act := (schemeTargetAction Torus Y).choose
    let u := schemeStackMap a.left
    ∃ (w : St M.X ⟶ St (groupSchemeActionProduct (Torus).X M).X)
      (_ep : w ≫ groupSchemeActionProjectionPseudofunctor (Torus).X M ≅ 𝟙 (St M.X)),
      w.vcomp (actFst (G := (Torus).X) M.toBase) =
        M.toBase.vcomp (schemeStackMap (t ≫ σ.hom.hom).left) ∧
      Nonempty ((w ≫ act.smul : St M.X ⟶ St M.X) ≅ u) ∧
      Nonempty ((u ≫ M.toBase : St M.X ⟶ St (schemeStack SpecC)) ≅ M.toBase ≫ 𝟙 _) := by
  intro t a
  have eq := bigJFixed_lift_translation Y z σ δ ρ h
  let : ModObj (Torus).X Y := liftedTorusModObj Y
  let : ModObj (Torus).X Y := Mod.scalarRestriction δ.hom.hom Y
  have eid := bigJFixed_restricted_translation Torus Torus (𝟙 Torus) Y (t ≫ σ.hom.hom)
  dsimp only at eid
  have eh := Grp.id_hom_hom Torus
  have ec : (t ≫ σ.hom.hom) ≫ (𝟙 Torus : Torus ⟶ Torus).hom.hom = t ≫ σ.hom.hom := by
    rw [eh,Category.comp_id]
  rw [ec] at eid
  let : ModObj (Torus).X Y := Mod.scalarRestriction (𝟙 Torus : Torus ⟶ Torus).hom.hom Y
  have et : (SemiCartesianMonoidalCategory.toUnit Y ≫ (t ≫ σ.hom.hom)) • (𝟙 Y) = a :=
    eid.trans eq
  rw [← et]
  exact bigJFixed_scheme_translation Torus Y (t ≫ σ.hom.hom)
end HodgeAtoms.Stack
