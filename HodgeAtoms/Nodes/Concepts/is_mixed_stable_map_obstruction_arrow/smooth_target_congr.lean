module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.etale_conormal_square.descent_square

public section

namespace HodgeAtoms.Stack

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "EtaleRing" X:max => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "St" Z:max => StackInGroupoids.toSchPseudofunctor Z
local notation "StMap" p:arg => HodgeAtoms.Stack.ofPresheafHom (yoneda.map p)

/-- Changing the base comparison morphism `h₁ : S ⟶ schemeStack B` by an invertible 2-cell
`β : h₁ ≅ h₂` does not change `smoothTargetRelativeDifferential`. -/
theorem smoothTargetRelativeDifferential_congr_h
    {Y B : Scheme.{u}} (p : Y ⟶ B) [hSmooth : Smooth p]
    (hY : IsDeligneMumford (schemeStack Y)) (hB : IsDeligneMumford (schemeStack B))
    (b : SmoothAtlas (schemeStack B).toSchPseudofunctor)
    {X S : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S)
    (f : St X ⟶ St S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor)
    (h₁ h₂ : St S ⟶ St (schemeStack B)) (β : h₁ ≅ h₂)
    (F : St X ⟶ St (schemeStack Y))
    (e₁ : F ≫ StMap p ≅ f ≫ h₁) (e₂ : F ≫ StMap p ≅ f ≫ h₂)
    [locY : HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing (schemeStack Y))))]
    [locX : HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing X)))] :
    (@smoothTargetRelativeDifferential Y B p hSmooth hY hB b X S hX hS f hf a h₁ F e₁ locY locX).val =
    (@smoothTargetRelativeDifferential Y B p hSmooth hY hB b X S hX hS f hf a h₂ F e₂ locY locX).val := by
  have hh : h₁ = h₂ := hom_schemeStack_eq_of_iso (X := S) (S := B) β
  subst h₂
  have he : e₁ = e₂ := iso_to_schemeStack_eq (S := X) (T := B) e₁ e₂
  subst e₂
  rfl

end HodgeAtoms.Stack
