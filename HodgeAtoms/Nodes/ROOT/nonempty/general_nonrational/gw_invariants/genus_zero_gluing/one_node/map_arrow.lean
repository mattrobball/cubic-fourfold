module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_slice
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift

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

/-- An arrow `φ : E ⟶ L_{M/B}` is the obstruction arrow of the family of maps `F : U ⟶ Y` on the curves
`π : U ⟶ M` pulled back from `q : C ⟶ B`: up to an isomorphism `E` is the direct image of the pulled-back
differentials of `Y` twisted by the dualizing line, and `φ` is the arrow built from the differential
of `F` and a normalized trace. -/
def IsMapObstructionArrow {Y S : Scheme.{u}} (y : Y ⟶ S) [Smooth y]
    {M U B C : StackInGroupoids.{u}} (p : StackInGroupoids.Hom M B)
    (q : StackInGroupoids.Hom C B) (π : StackInGroupoids.Hom U M) (ρ : StackInGroupoids.Hom U C)
    (e : Cell(U, B; π.vcomp p, ρ.vcomp q)) (hM : IsDeligneMumford M) (hB : IsAlgebraicStack B)
    (h : StackInGroupoids.Hom C (schemeStack S)) (F : StackInGroupoids.Hom U (schemeStack Y))
    (P : RelativeDmCotangentPresentation p) {E : DerivedCategory (DifferentialStackModules M)}
    (φ : E ⟶ P.cotangentObject hM hB) : Prop :=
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
        i.hom ≫ ψ = φ ≫ eqToHom (congrArg (fun R => R.cotangentObject hM hB) hP))

/-- The arrow `φ : E ⟶ L_{M/B}` is the obstruction arrow of a family of maps `F` on the curves
`C ⟶ B` pulled back to `M`. -/
abbrev IsFamilyObstructionArrow {Y S : Scheme.{u}} (y : Y ⟶ S) [Smooth y]
    {M B C : StackInGroupoids.{u}} (p : StackInGroupoids.Hom M B) (q : StackInGroupoids.Hom C B)
    (hM : IsDeligneMumford M) (hB : IsAlgebraicStack B)
    (h : StackInGroupoids.Hom C (schemeStack S))
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y))
    (P : RelativeDmCotangentPresentation p) {E : DerivedCategory (DifferentialStackModules M)}
    (φ : E ⟶ P.cotangentObject hM hB) : Prop :=
  IsMapObstructionArrow y p q (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p q)
    (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p q) (twoFibreProductComm p q) hM hB h F P φ

end HodgeAtoms.Stack
