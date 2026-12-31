module

public import Mathlib.Analysis.Complex.Basic
public import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.dual_weight_support
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "G₁" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))
local notation "H" => MonoidAlgebra ℂ (TauCeti.SplitTorus.characterGroup (Fin 1))

/-- The inclusion of a weight summand intertwines the linearization with
multiplication by the character, as a map of modules on the action product. -/
theorem bigJFixed_weight_inclusion {X : Scheme.{0}} (p : X ⟶ S)
    (E : X.Modules) :
    letI : ModObj G₁ (Over.mk p) := ModObj.trivialAction _ _
    ∀ (L : CoherentLinearizationGeneral (G := G₁) p E)
      (D : CharacterWeightDecomposition p E L rfl) (b : ℤ),
    let q := (snd G₁ (Over.mk p)).left
    let π := (fst G₁ (Over.mk p)).left
    let χ := Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) b)
    let w := π.appTop ((TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
      (TauCeti.SplitTorus.characterGroup (Fin 1))).symm ▸
        (Scheme.ΓSpecIso (CommRingCat.of H)).inv (MonoidAlgebra.single χ (1 : ℂ)))
    let m := (Scheme.Modules.pullback q).map (D.summand b).ι
    m ≫ L.pullbackIso.hom =
      m ≫ Scheme.Modules.globalSectionsSmul ((Scheme.Modules.pullback q).obj E) w := by
  let : ModObj G₁ (Over.mk p) := ModObj.trivialAction _ _
  intro L D b q π χ w m
  apply pullback_hom_ext_of_affineOpens q
  intro U hU t
  have he := linearization_pullbackSections_summand_incl_apply p E L rfl D b U hU t
  have hm : m.app (q ⁻¹ᵁ U) (q.pullbackSections _ U t) =
      q.pullbackSections E U (Scheme.Modules.Hom.app (D.summand b).ι U t) :=
    Scheme.Hom.pullbackSections_naturality q _ U _ t
  rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app,
    ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hm,
    Scheme.Modules.globalSectionsSmul_app]
  exact he

end HodgeAtoms
