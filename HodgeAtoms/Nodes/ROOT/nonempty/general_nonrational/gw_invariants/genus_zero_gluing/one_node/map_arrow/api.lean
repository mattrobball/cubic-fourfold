module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_arrow
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_arrow

public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] smallEtaleHasDerivedCategory

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- The unfolding of the obstruction-arrow predicate for a family of maps. -/
theorem isMapObstructionArrow_iff {Y S : Scheme.{u}} (y : Y ⟶ S) [Smooth y]
    {M U B C : StackInGroupoids.{u}} (p : StackInGroupoids.Hom M B)
    (q : StackInGroupoids.Hom C B) (π : StackInGroupoids.Hom U M) (ρ : StackInGroupoids.Hom U C)
    (e : Cell(U, B; π.vcomp p, ρ.vcomp q)) (hM : IsDeligneMumford M) (hB : IsAlgebraicStack B)
    (h : StackInGroupoids.Hom C (schemeStack S)) (F : StackInGroupoids.Hom U (schemeStack Y))
    (P : RelativeDmCotangentPresentation p) {E : DerivedCategory (DifferentialStackModules M)}
    (φ : E ⟶ P.cotangentObject hM hB) :
    IsMapObstructionArrow y p q π ρ e hM hB h F P φ ↔
  ∃ (hU : IsDeligneMumford U) (hC : IsAlgebraicStack C)
    (hρ : IsRepresentableWith (fun _ _ _ => True) ρ)
    (eF : Cell(U, schemeStack S; F.vcomp (schemeStackMap y), ρ.vcomp h))
    (tr : SchemeNodalTraceFamily.{u}) (system : NodalTraceDescentSystem tr)
    (hc : hasAffineNodalSchemeCharts π) (a : SmoothAtlas B.toSchPseudofunctor)
    (a' : SmoothAtlas C.toSchPseudofunctor) (aS : SmoothAtlas (schemeStack S).toSchPseudofunctor),
    IsNormalizedSchemeTraceFamily tr ∧ nodalTraceOnCompositeSchemeTests π p hU hM hc system ∧
    StableMapObstructionComplexWith y p q π ρ e hM hU hB hC hρ h F eF system hc
      (fun condition => condition a a' aS)
      (fun _ I E' ψ => ∃ (hP : P = I) (i : E ≅ E'),
        i.hom ≫ ψ = φ ≫ eqToHom (congrArg (fun R => R.cotangentObject hM hB) hP)) := by
  rfl

end HodgeAtoms.Stack
