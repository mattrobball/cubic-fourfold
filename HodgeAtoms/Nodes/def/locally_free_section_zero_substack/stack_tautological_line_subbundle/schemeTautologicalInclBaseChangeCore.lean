module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeTautologicalIncl
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeTautologicalInclBaseChangeAssembly
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.dualizedBasechange

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

local notation3 (prettyPrint := false) "δ[" A ", " B "] " f:max =>
  (ObjectProperty.homMk ((MonoidalClosed.pre
      (InducedCategory.Hom.hom (show A ⟶ B from f))).app (𝟙_ _)) :
    FiniteLocallyFreeSheaf.dual B ⟶ FiniteLocallyFreeSheaf.dual A)

/-- The base-change square for tautological inclusions over an arbitrary commutative square of
schemes: from the dual equations of the two inclusions, the compatibility of the degree-one
quotients with an isomorphism `ψ` of the twisting sheaves, and the dual `lam` of `ψ⁻¹`, one gets
the inclusion square. All data are abstract, so no projective bundle is unfolded. -/
theorem schemeTautologicalInclBaseChangeCore {P P' T T' : Scheme.{u}} (F : P' ⟶ P) (π : P ⟶ T)
    (π' : P' ⟶ T') (g : T' ⟶ T) (hsq : F ≫ π = π' ≫ g) (E : FiniteLocallyFreeSheaf T)
    (E' : FiniteLocallyFreeSheaf T') (e : (FiniteLocallyFreeSheaf.pullback g).obj E ≅ E')
    {L O : FiniteLocallyFreeSheaf P} {L' O' : FiniteLocallyFreeSheaf P'}
    (iE : L ⟶ (FiniteLocallyFreeSheaf.pullback π).obj E)
    (iE' : L' ⟶ (FiniteLocallyFreeSheaf.pullback π').obj E')
    (Q : (FiniteLocallyFreeSheaf.pullback π).obj E.dual ⟶ O)
    (Q' : (FiniteLocallyFreeSheaf.pullback π').obj E'.dual ⟶ O')
    (h₁ : L = O.dual) (h₂ : L' = O'.dual)
    (dinc : (FiniteLocallyFreeSheaf.pullbackDualIso π E).hom ≫
        FiniteLocallyFreeSheaf.dualFunctor.map
          (X := Opposite.op ((FiniteLocallyFreeSheaf.pullback π).obj E)) (Y := Opposite.op L)
          iE.op =
      Q ≫ (FiniteLocallyFreeSheaf.evalIso O).hom ≫
        FiniteLocallyFreeSheaf.dualFunctor.map
          (X := Opposite.op O.dual) (Y := Opposite.op L) (eqToHom h₁).op)
    (dinc' : (FiniteLocallyFreeSheaf.pullbackDualIso π' E').hom ≫
        FiniteLocallyFreeSheaf.dualFunctor.map
          (X := Opposite.op ((FiniteLocallyFreeSheaf.pullback π').obj E')) (Y := Opposite.op L')
          iE'.op =
      Q' ≫ (FiniteLocallyFreeSheaf.evalIso O').hom ≫
        FiniteLocallyFreeSheaf.dualFunctor.map
          (X := Opposite.op O'.dual) (Y := Opposite.op L') (eqToHom h₂).op)
    (ψ : (FiniteLocallyFreeSheaf.pullback F).obj O ≅ O')
    (s : O' ⟶ (FiniteLocallyFreeSheaf.pullback F).obj O) (hs : s = ψ.inv)
    (hQ : (FiniteLocallyFreeSheaf.pullback F).map Q ≫ ψ.hom =
      (FiniteLocallyFreeSheaf.pullbackComp F π).hom.app E.dual ≫
        (eqToIso (congrArg (fun k => (FiniteLocallyFreeSheaf.pullback k).obj E.dual) hsq)).hom ≫
        (FiniteLocallyFreeSheaf.pullbackComp π' g).inv.app E.dual ≫
        (FiniteLocallyFreeSheaf.pullback π').map
          ((FiniteLocallyFreeSheaf.pullbackDualIso g E).hom ≫
            δ[E', (FiniteLocallyFreeSheaf.pullback g).obj E] e.inv) ≫ Q')
    (lam : (FiniteLocallyFreeSheaf.pullback F).obj L ⟶ L')
    (hlam : lam = (FiniteLocallyFreeSheaf.pullback F).map (eqToHom h₁) ≫
      (FiniteLocallyFreeSheaf.pullbackDualIso F O).hom ≫
      δ[O', (FiniteLocallyFreeSheaf.pullback F).obj O] s ≫ eqToHom h₂.symm) :
    lam ≫ iE' =
      (FiniteLocallyFreeSheaf.pullback F).map iE ≫
        (FiniteLocallyFreeSheaf.pullbackComp F π).hom.app E ≫
        eqToHom (congrArg (fun k => (FiniteLocallyFreeSheaf.pullback k).obj E) hsq) ≫
        (FiniteLocallyFreeSheaf.pullbackComp π' g).inv.app E ≫
        (FiniteLocallyFreeSheaf.pullback π').map e.hom := by
  have dconv : ∀ {Z : Scheme.{u}} {A B : FiniteLocallyFreeSheaf Z} (f : A ⟶ B),
      FiniteLocallyFreeSheaf.dualFunctor.map (X := Opposite.op B) (Y := Opposite.op A) f.op =
        δ[A, B] f := by
    intro Z A B f
    apply ObjectProperty.hom_ext
    simp only [ObjectProperty.homMk_hom, FiniteLocallyFreeSheaf.dualFunctor_map_hom]
    rfl
  let c : (FiniteLocallyFreeSheaf.pullback F).obj ((FiniteLocallyFreeSheaf.pullback π).obj E) ≅
      (FiniteLocallyFreeSheaf.pullback π').obj E' :=
    (FiniteLocallyFreeSheaf.pullbackComp F π).app E ≪≫
      eqToIso (congrArg (fun k => (FiniteLocallyFreeSheaf.pullback k).obj E) hsq) ≪≫
      ((FiniteLocallyFreeSheaf.pullbackComp π' g).app E).symm ≪≫
      (FiniteLocallyFreeSheaf.pullback π').mapIso e
  have hc : c.inv = (FiniteLocallyFreeSheaf.pullback π').map e.inv ≫
      (FiniteLocallyFreeSheaf.pullbackComp π' g).hom.app E ≫
      (eqToIso (congrArg (fun k => (FiniteLocallyFreeSheaf.pullback k).obj E) hsq)).inv ≫
      (FiniteLocallyFreeSheaf.pullbackComp F π).inv.app E := rfl
  have hK := dualized_basechange F π π' g hsq E E' e c hc
  have hr' := schemeTautologicalInclBaseChangeAssembly F iE iE'
    (FiniteLocallyFreeSheaf.pullbackDualIso π E) (FiniteLocallyFreeSheaf.pullbackDualIso π' E')
    Q Q' h₁ h₂ dinc dinc' c ψ s hs
    ((FiniteLocallyFreeSheaf.pullbackComp F π).hom.app E.dual ≫
        (eqToIso (congrArg (fun k => (FiniteLocallyFreeSheaf.pullback k).obj E.dual) hsq)).hom ≫
        (FiniteLocallyFreeSheaf.pullbackComp π' g).inv.app E.dual ≫
        (FiniteLocallyFreeSheaf.pullback π').map
          ((FiniteLocallyFreeSheaf.pullbackDualIso g E).hom ≫
            δ[E', (FiniteLocallyFreeSheaf.pullback g).obj E] e.inv))
    (by simpa only [Category.assoc] using hQ)
    (by simpa only [Category.assoc] using hK) lam
    (by rw [← dconv] at hlam; exact hlam)
  exact hr'

end HodgeAtoms.Stack
