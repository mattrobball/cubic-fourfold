module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeTautologicalIncl
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.dualizedSquare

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

/-- A dualized quotient square transports the corresponding inclusion square for any morphism
obtained by dualizing the base isomorphism. -/
theorem schemeTautologicalInclBaseChangeAssembly {X Y : Scheme.{u}} (F : Y ⟶ X)
    {L V Ed O : FiniteLocallyFreeSheaf X} {L' V' Ed' O' : FiniteLocallyFreeSheaf Y}
    (iE : L ⟶ V) (iE' : L' ⟶ V')
    (pE : Ed ≅ V.dual) (pE' : Ed' ≅ V'.dual)
    (Q : Ed ⟶ O) (Q' : Ed' ⟶ O') (h₁ : L = O.dual) (h₂ : L' = O'.dual)
    (dinc : pE.hom ≫ FiniteLocallyFreeSheaf.dualFunctor.map
        (X := Opposite.op V) (Y := Opposite.op L) iE.op =
      Q ≫ (FiniteLocallyFreeSheaf.evalIso O).hom ≫
        FiniteLocallyFreeSheaf.dualFunctor.map
          (X := Opposite.op O.dual) (Y := Opposite.op L) (eqToHom h₁).op)
    (dinc' : pE'.hom ≫ FiniteLocallyFreeSheaf.dualFunctor.map
        (X := Opposite.op V') (Y := Opposite.op L') iE'.op =
      Q' ≫ (FiniteLocallyFreeSheaf.evalIso O').hom ≫
        FiniteLocallyFreeSheaf.dualFunctor.map
          (X := Opposite.op O'.dual) (Y := Opposite.op L') (eqToHom h₂).op)
    (c : (FiniteLocallyFreeSheaf.pullback F).obj V ≅ V')
    (ψ : (FiniteLocallyFreeSheaf.pullback F).obj O ≅ O')
    (s : O' ⟶ (FiniteLocallyFreeSheaf.pullback F).obj O)
    (hs : s = ψ.inv)
    (r : (FiniteLocallyFreeSheaf.pullback F).obj Ed ⟶ Ed')
    (hQ : (FiniteLocallyFreeSheaf.pullback F).map Q ≫ ψ.hom = r ≫ Q')
    (hr : (FiniteLocallyFreeSheaf.pullback F).map pE.hom ≫
        (FiniteLocallyFreeSheaf.pullbackDualIso F V).hom ≫
        δ[V', (FiniteLocallyFreeSheaf.pullback F).obj V] c.inv = r ≫ pE'.hom)
    (lam : (FiniteLocallyFreeSheaf.pullback F).obj L ⟶ L')
    (hlam : lam =
      (FiniteLocallyFreeSheaf.pullback F).map (eqToHom h₁) ≫
        (FiniteLocallyFreeSheaf.pullbackDualIso F O).hom ≫
        FiniteLocallyFreeSheaf.dualFunctor.map
          (X := Opposite.op ((FiniteLocallyFreeSheaf.pullback F).obj O))
          (Y := Opposite.op O') s.op ≫ (eqToIso h₂).inv) :
    lam ≫ iE' = (FiniteLocallyFreeSheaf.pullback F).map iE ≫ c.hom := by
  have dconv : ∀ {Z : Scheme.{u}} {A B : FiniteLocallyFreeSheaf Z} (f : A ⟶ B),
      FiniteLocallyFreeSheaf.dualFunctor.map (X := Opposite.op B) (Y := Opposite.op A) f.op =
        δ[A, B] f := by
    intro Z A B f
    apply ObjectProperty.hom_ext
    simp only [ObjectProperty.homMk_hom, FiniteLocallyFreeSheaf.dualFunctor_map_hom]
    rfl
  have dinc'' : δ[L, V] iE = pE.inv ≫ Q ≫
      (FiniteLocallyFreeSheaf.evalIso O).hom ≫
        δ[L, O.dual] (eqToIso h₁).hom := by
    rw [← dconv, ← dconv]
    exact (Iso.eq_inv_comp pE).2 dinc
  have dinc''' : δ[L', V'] iE' = pE'.inv ≫ Q' ≫
      (FiniteLocallyFreeSheaf.evalIso O').hom ≫
        δ[L', O'.dual] (eqToIso h₂).hom := by
    rw [← dconv, ← dconv]
    exact (Iso.eq_inv_comp pE').2 dinc'
  rw [hlam, hs, dconv]
  exact dualized_square F iE iE' pE pE' Q Q' (eqToIso h₁) (eqToIso h₂)
    dinc'' dinc''' c ψ r hQ hr

end HodgeAtoms.Stack
