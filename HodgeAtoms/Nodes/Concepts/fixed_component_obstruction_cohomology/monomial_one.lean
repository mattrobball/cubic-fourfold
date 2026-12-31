module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_monomial_sections.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_monomial.api

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

/-- Multiplication by the zero monomial on the product of the split torus and a stack is the
identity of the structure module. -/
theorem splitTorusMonomialMultiplication_one {S : Scheme.{u}} (Y : StackOver S) {r : ℕ} :
    splitTorusMonomialMultiplication Y (r := r) (0 : Fin r → ℤ) = 𝟙 _ := by
  let T := splitTorusOver S (ULift.{u} (Fin r))
  let P := (groupSchemeActionProduct T.X Y).X
  let R := structurePresheaf P.toSchPseudofunctor
  let J := etaleTopology P.toSchPseudofunctor
  let F := ringCatSheaf (structureSheafCommRing P.toSchPseudofunctor)
  obtain ⟨b, hb1, hb2⟩ := splitTorusMonomialMultiplication_spec Y (r := r) (0 : Fin r → ℤ)
  have happ1 : ∀ {X Y : Scheme.{u}} (f : X ⟶ Y),
      (ConcreteCategory.hom (Scheme.Hom.appTop f)) (1 : Γ(Y, ⊤)) = 1 := by
    intro X Y f
    exact map_one _
  have hb_one : ∀ (U : AlgebraicSpaceEtaleObject P.toSchPseudofunctor @Etale),
      b.val (op U) = 1 := by
    intro U
    apply Subtype.ext
    funext j
    rw [hb1 U j]
    rw [splitTorusMonomial_zero_eq_one S (r := r)]
    exact happ1 _
  apply (SheafOfModules.unit F).unitHomEquiv.injective
  apply PresheafOfModules.sections_ext
  intro U
  rw [hb2 U, SheafOfModules.unitHomEquiv_apply_coe, hb_one U.unop]
  simp only [map_one]
  rfl

end HodgeAtoms
