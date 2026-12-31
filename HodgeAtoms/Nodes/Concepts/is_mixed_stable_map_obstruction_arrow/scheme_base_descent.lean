module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_etale
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.etale_conormal_square.descent_square
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry MonoidalCategory Bicategory
open CategoryTheory.Sheaf
open TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

local notation "Ring[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "St" Z:max => StackInGroupoids.toSchPseudofunctor Z
local notation "StMap" p:arg => HodgeAtoms.Stack.ofPresheafHom (yoneda.map p)


set_option backward.isDefEq.respectTransparency false
theorem isIso_descent_etale_of_comp_eq
    {X Y : StackInGroupoids.{u}} {Z : Scheme.{u}} (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (hS : IsAlgebraicStack (schemeStack Z)) (f : StackInGroupoids.Hom X (schemeStack Z)) (f' : StackInGroupoids.Hom Y (schemeStack Z))
    (g : StackInGroupoids.Hom Y X) (hg : IsRepresentableWith (HoldsViaSome @Etale) g)
    (hcomp : g.vcomp f = f')
    (e : g ≫ f ≅ f' ≫ 𝟙 (schemeStack Z).toSchPseudofunctor)
    (A : RelativeDmCotangentPresentation f) (B : RelativeDmCotangentPresentation f')
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (Ring[X])))] [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (Ring[Y])))] :
    IsIso (RelativeDmCotangentDescent hX hY hS hS f f' g (𝟙 (schemeStack Z).toSchPseudofunctor) e A B).val := by
  subst hcomp
  have he : e = (Bicategory.rightUnitor (a := Y.toSchPseudofunctor) (b := (schemeStack Z).toSchPseudofunctor)
      (g.vcomp f)).symm  := iso_to_schemeStack_eq (S := Y) (T := Z) _ _
  rw [he]
  exact relativeDmCotangent_etale_isIso hX hY hS f g hg A B

end HodgeAtoms.Stack
