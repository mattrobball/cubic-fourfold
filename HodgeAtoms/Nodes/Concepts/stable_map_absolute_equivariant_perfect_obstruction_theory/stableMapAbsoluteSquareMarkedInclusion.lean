module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution
public import HodgeAtoms.Nodes.Concepts.equivariant_perfect_obstruction_theory_public.E
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.stableMapEquivariantFibreModel
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.stableMapAbsoluteSquareAmplitude
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.equivariant_square
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom.api

public section
open CategoryTheory Limits Pretriangulated AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- A pair of equivariant arrows over the smooth base gives a marked absolute obstruction theory whose projection to the relative theory is equivariant. -/
theorem stableMapAbsoluteSquareMarkedInclusion
    (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over (Spec (.of ℂ)))) (hT : IsSplitTorusOver T) [ModObj T.X Y.over]
    [IsAffineHom T.X.hom] [Smooth T.X.hom] [LocallyOfFinitePresentation T.X.hom]
    (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (act : TorusStableMapPostcompositionAction Y T hT n β) :
    letI := degreeStableMapProperty_isClosed Y n β
    let S := Spec (CommRingCat.of ℂ)
    let M := stableMapDMRealization Y n β
    let base : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
    let a := act.descendedAction
    let _projection := groupSchemeActionProjectionPseudofunctor T.X M
    ∀ {B : StackInGroupoids.{0}} (g : StackInGroupoids.Hom M.X B)
      (h : StackInGroupoids.Hom B (schemeStack S)) (hf : M.toBase = g.vcomp h)
      (hM : IsDeligneMumford M.X) (hB : IsAlgebraicStack B) (hS : IsAlgebraicStack base.X)
      (rel : RelativePerfectObstructionTheory g hM hB) (pF : RelativeDmCotangentPresentation M.toBase)
      (trans : StackCotangentTransitivityForComposite g h hM hB hS rel.presentation (hf ▸ pF))
      (_hsmooth : SmoothAlgebraicStackOfDimension (⟨B,h⟩ : StackOver S) ((n : ℤ) - 3))
      (actS : DmStackGroupAction (G := T.X) base.X base.toBase)
      (m : EquivariantDmStackMorphism M.X base.X M.toBase base.toBase M.toBase a actS)
      (hG : IsDeligneMumford (groupSchemeActionProduct T.X M).X)
      (hGS : IsAlgebraicStack (groupSchemeActionProduct T.X base).X)
      (et : (hf ▸ pF : RelativeDmCotangentPresentation (g.vcomp h)).cotangentObject hM hS =
        pF.cotangentObject hM hS)
      (hTriple : IsDeligneMumford (tripDom (G := T.X) M.toBase))
      (dE : EquivariantActionGroupoidDescent S T.X hM a (DerivedCategory.Q.obj rel.resolution)
        hG (smallEtaleHasDerivedCategory _) hTriple (smallEtaleHasDerivedCategory _))
      (dL : EquivariantActionGroupoidDescent S T.X hM a
        (rel.presentation.cotangentObject hM hB) hG (smallEtaleHasDerivedCategory _)
        hTriple (smallEtaleHasDerivedCategory _)),
      IsEquivariantDerivedHom hM a dE dL rel.morphism →
      (∀ P : RelativeDmCotangentPresentation m.onProduct,
        IsEquivariantDerivedHom hM a
          (dmCotangentActionDescent m hM hS hG hGS pF P (inferInstance : Flat T.X.hom) hTriple)
          dL (eqToHom et.symm ≫ relativeDmCotangentChangeBaseMap h _ trans.chartComparison hM hB hS)) →
      ∃ (abs : StableMapAbsoluteObstructionTheory g h M.toBase hf hM hB hS rel pF trans)
        (pot : EquivariantPerfectObstructionTheory (X := M) (Y := base) m hM hS hG hGS
          (inferInstance : Flat T.X.hom))
        (marked : pot.underlying.presentation = pF)
        (j : pot.E ≅ abs.homotopyFiber.fiber),
        pot.underlying.morphism ≫ eqToHom (congrArg (fun A : RelativeDmCotangentPresentation M.toBase =>
          A.cotangentObject hM hS) marked) = j.hom ≫ abs.morphism ≫ eqToHom et ∧
        IsEquivariantDerivedHom hM a pot.sourceDescent dE
          (j.hom ≫ abs.homotopyFiber.inclusion) := by
  intro S M base a projection B g h hf hM hB hS rel pF trans hsmooth actS m hG hGS et
    hTriple dE dL hφ hr
  obtain ⟨K, i, u, δ, desc, C, lin, nat, mark, qc, bd, square, hs, hi, hu⟩ :=
    stableMapEquivariantFibreModel Y T hT n β act g h hf hM hB hS rel pF trans hsmooth
      actS m hG hGS et hTriple dE dL hφ hr
  have amp := stableMapAbsoluteSquareAmplitude Y n β g h hf hM hB hS rel pF trans hsmooth
    K i u δ hs
  obtain ⟨abs, pot, marked, j, hj, l, hl, he⟩ :=
    stableMapEquivariantPOT_of_absoluteSquareMarked Y T hT n β act g h hf hM hB hS rel pF trans
      actS m hG hGS et K i u δ hs hTriple desc C lin nat mark qc bd amp square hu
  refine ⟨abs, pot, marked, j, hj, ?_⟩
  rw [he]
  rw [isEquivariantDerivedHom_iff] at hi hl ⊢
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, hi, ← Category.assoc, hl,
    Category.assoc]

end HodgeAtoms
