module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.relative_differential_base_change
public import HodgeAtoms.Nodes.def.chow.virtual_localization.coherent_fixed_conormal_existence.section_laws
public import HodgeAtoms.Nodes.change.stack_section_cotangent_module.api
import HodgeAtoms.Nodes.def.chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.Concepts.dm_relative_differential_chain_rule
import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_square

public noncomputable section
open CategoryTheory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u
set_option backward.isDefEq.respectTransparency false
local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b
set_option quotPrecheck false in
local notation "Ω[" p ", " b ", " x "]" =>
  (sheafDifferentialPair (inducedEtaleRingedToposMorphism p b x).structureMap).1

variable {B C D X Y Z : StackInGroupoids.{u}}
    (b : IsDeligneMumford B) (x : IsDeligneMumford X)
    (c : IsDeligneMumford C) (y : IsDeligneMumford Y)
    (p : StackInGroupoids.Hom X B) (q : StackInGroupoids.Hom Y C)
    (s : StackInGroupoids.Hom C B) (g : StackInGroupoids.Hom Y X)
    (cart : IsTwoCartesian g q p s)

/-- The base change isomorphism carrying the universal derivation to the pulled back one. -/
def cartesianDifferentialIso :
    (dmModulePullback g x y).obj Ω[p, b, x] ≅ Ω[q, c, y] :=
  (dmRelativeDifferentialBaseChange b x c y p q s g cart).exists.choose

/-- The chosen comparison sends the differential of a function to that of its pullback. -/
theorem cartesianDifferentialIso_spec :
    DmRelativeDifferentialOnSections b x c y p q g
      (cartesianDifferentialIso b x c y p q s g cart).hom :=
  (dmRelativeDifferentialBaseChange b x c y p q s g cart).exists.choose_spec

/-- Differential base change commutes with a triangle of Cartesian squares whose
two maps of total spaces agree up to the indicated two-isomorphism. -/
theorem cartesianDifferentialIso_triangle
    (d : IsDeligneMumford D) (z : IsDeligneMumford Z)
    (r : StackInGroupoids.Hom Z D)
    (t : StackInGroupoids.Hom D C) (f : StackInGroupoids.Hom Z Y)
    (cart' : IsTwoCartesian f r q t)
    (u₀ : StackInGroupoids.Hom D B) (k : StackInGroupoids.Hom Z X)
    (cart'' : IsTwoCartesian k r p u₀) (η : Cell(Z, X; k, f.vcomp g)) :
    (cartesianDifferentialIso b x d z p r u₀ k cart'').hom =
      (etalePullbackTwoIso x z η).hom.app Ω[p, b, x] ≫
      (dmModulePullbackComp f g z y x).inv.app Ω[p, b, x] ≫
      (dmModulePullback f y z).map (cartesianDifferentialIso b x c y p q s g cart).hom ≫
      (cartesianDifferentialIso c y d z q r t f cart').hom := by
  obtain ⟨cell⟩ := IsTwoCartesian.twoCell cart''
  apply (dmRelativeDifferentialOnSquare b x d z p r k u₀ cell).unique
  · exact cartesianDifferentialIso_spec b x d z p r u₀ k cart''
  · exact dmRelativeDifferentialOnSections_twoIso b x d z p r η _
      (dmRelativeDifferentialChainRule d c b z y x r q p f g
        (cartesianDifferentialIso_spec c y d z q r t f cart')
        (cartesianDifferentialIso_spec b x c y p q s g cart))

variable (σ : StackInGroupoids.Hom B X) (τ : StackInGroupoids.Hom C Y)
    (mark : Cell(C, X; s.vcomp σ, τ.vcomp g))

/-- Transport the section restriction using the specified comparison of marked sections. -/
def sectionChartPullback :
    (dmModulePullback s b c).obj (stackSectionCotangentModule b x p σ) ≅
      stackSectionCotangentModule c y q τ :=
  (dmModulePullback s b c).mapIso (eqToIso (stackSectionCotangentModule_eq b x p σ)) ≪≫
    (dmModulePullbackComp s σ c b x).app Ω[p, b, x] ≪≫
    (etalePullbackTwoIso x c mark).app Ω[p, b, x] ≪≫
    (dmModulePullbackComp τ g c y x).symm.app Ω[p, b, x] ≪≫
    (dmModulePullback τ y c).mapIso (cartesianDifferentialIso b x c y p q s g cart) ≪≫
    eqToIso (stackSectionCotangentModule_eq c y q τ).symm

/-- Formula for the section comparison in terms of the specified differential map. -/
theorem sectionChartPullback_hom :
    (sectionChartPullback b x c y p q s g cart σ τ mark).hom =
      (dmModulePullback s b c).map (eqToHom (stackSectionCotangentModule_eq b x p σ)) ≫
      (dmModulePullbackComp s σ c b x).hom.app Ω[p, b, x] ≫
      (etalePullbackTwoIso x c mark).hom.app Ω[p, b, x] ≫
      (dmModulePullbackComp τ g c y x).inv.app Ω[p, b, x] ≫
      (dmModulePullback τ y c).map (cartesianDifferentialIso b x c y p q s g cart).hom ≫
      eqToHom (stackSectionCotangentModule_eq c y q τ).symm := by
  unfold sectionChartPullback
  rfl

end HodgeAtoms.Stack
