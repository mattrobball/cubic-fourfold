module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution
public import HodgeAtoms.Nodes.Concepts.equivariant_perfect_obstruction_theory_public.E
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.absolute_square
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.repack.api

public section
open CategoryTheory Limits Pretriangulated AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Complete a linearized distinguished square on the stable-map stack to a marked
equivariant absolute obstruction theory. -/
theorem stableMapEquivariantPOT_of_absoluteSquareMarked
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
    let projection := groupSchemeActionProjectionPseudofunctor T.X M
    ∀ {B : StackInGroupoids.{0}} (g : StackInGroupoids.Hom M.X B)
      (h : StackInGroupoids.Hom B (schemeStack S)) (hf : M.toBase = g.vcomp h)
      (hM : IsDeligneMumford M.X) (hB : IsAlgebraicStack B) (hS : IsAlgebraicStack base.X)
      (rel : RelativePerfectObstructionTheory g hM hB) (pF : RelativeDmCotangentPresentation M.toBase)
      (trans : StackCotangentTransitivityForComposite g h hM hB hS rel.presentation (hf ▸ pF))
      (actS : DmStackGroupAction (G := T.X) base.X base.toBase)
      (m : EquivariantDmStackMorphism M.X base.X M.toBase base.toBase M.toBase a actS)
      (hG : IsDeligneMumford (groupSchemeActionProduct T.X M).X)
      (hGS : IsAlgebraicStack (groupSchemeActionProduct T.X base).X)
      (et : (hf ▸ pF : RelativeDmCotangentPresentation (g.vcomp h)).cotangentObject hM hS =
        pF.cotangentObject hM hS)
      (K : DerivedCategory (DifferentialStackModules M.X))
      (i : K ⟶ DerivedCategory.Q.obj rel.resolution)
      (u : K ⟶ (hf ▸ pF : RelativeDmCotangentPresentation (g.vcomp h)).cotangentObject hM hS)
      (δ : rel.presentation.cotangentObject hM hB ⟶ K⟦(1 : ℤ)⟧),
      Triangle.mk (biprod.lift i u) (biprod.desc rel.morphism
        (-(relativeDmCotangentChangeBaseMap h _ trans.chartComparison hM hB hS))) δ ∈ distTriang _ →
    ∀ (hTriple : IsDeligneMumford (tripDom (G := T.X) M.toBase))
      (desc : EquivariantActionGroupoidDescent S T.X hM a K hG (smallEtaleHasDerivedCategory _)
        hTriple (smallEtaleHasDerivedCategory _))
      (C : CochainComplex (DifferentialStackModules M.X) ℤ)
      (linearization : ∀ j : ℤ, DmStackModuleLinearization S T.X hM a hG hTriple (C.X j))
      (naturality : ∀ j : ℤ,
        (dmModulePullback projection hM hG).map (C.d j (j + 1)) ≫
            (linearization (j + 1)).lin.hom =
          (linearization j).lin.hom ≫ (dmModulePullback a.smul hM hG).map (C.d j (j + 1)))
      (marking : DerivedCategory.Q.obj C ≅ K),
      (∀ j, (SheafOfModules.isQuasicoherent
        (ringCatSheaf (structureSheafCommRing M.X.toSchPseudofunctor))) (C.X j)) →
      (∃ j : ℤ, C.IsStrictlyLE j) →
      PerfectAmplitudeComplex M.X hM K →
      CochainPresentationCompatSquare hM a hG hTriple desc C linearization naturality marking →
      (∀ P : RelativeDmCotangentPresentation m.onProduct,
        IsEquivariantDerivedHom hM a desc
          (dmCotangentActionDescent m hM hS hG hGS pF P (inferInstance : Flat T.X.hom) hTriple)
          (u ≫ eqToHom et)) →
      ∃ (abs : StableMapAbsoluteObstructionTheory g h M.toBase hf hM hB hS rel pF trans)
        (pot : EquivariantPerfectObstructionTheory (X := M) (Y := base) m hM hS hG hGS
          (inferInstance : Flat T.X.hom))
        (marked : pot.underlying.presentation = pF)
        (j : pot.E ≅ abs.homotopyFiber.fiber),
        pot.underlying.morphism ≫ eqToHom (congrArg (fun A : RelativeDmCotangentPresentation M.toBase =>
          A.cotangentObject hM hS) marked) = j.hom ≫ abs.morphism ≫ eqToHom et ∧
        ∃ l : pot.E ≅ K, IsEquivariantDerivedHom hM a pot.sourceDescent desc l.hom ∧
          j.hom ≫ abs.homotopyFiber.inclusion = l.hom ≫ i := by
  intro S M base a projection B g h hf hM hB hS rel pF trans actS m hG hGS et K i u δ hs
    hTriple desc C lin nat marking qc bd amp square he
  obtain ⟨abs, e, hi, ha, h₀, h₁⟩ := stableMapAbsolute_of_fibreSquare g h M.toBase hf hM hB hS
    rel pF trans i u δ hs
  obtain ⟨P, l, hl⟩ := stableMapEquivariantTwoTermResolution Y T hT n β act K hTriple desc
    C lin nat marking qc bd amp square
  have : IsIso ((DerivedCategory.homologyFunctor _ 0).map (u ≫ eqToHom et)) := by
    rw [Functor.map_comp]
    infer_instance
  have : Epi ((DerivedCategory.homologyFunctor _ (-1)).map (u ≫ eqToHom et)) := by
    rw [Functor.map_comp]
    infer_instance
  obtain ⟨pot, marked, j, hj, hjd⟩ := equivariantPOT_of_markedPresentationWithDescent (X := M) (Y := base)
    m hM hS hG hGS (inferInstance : Flat T.X.hom) pF (u ≫ eqToHom et) desc he P l hl
  refine ⟨abs, pot, marked, j ≪≫ e, ?_, j, hjd, ?_⟩
  · rw [hj, Iso.trans_hom, Category.assoc, ← Category.assoc e.hom, ha]

  · rw [Iso.trans_hom, Category.assoc, hi]

/-- Complete a linearized distinguished square on the stable-map stack to a marked
equivariant absolute obstruction theory. -/
theorem stableMapEquivariantPOT_of_absoluteSquare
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
    let projection := groupSchemeActionProjectionPseudofunctor T.X M
    ∀ {B : StackInGroupoids.{0}} (g : StackInGroupoids.Hom M.X B)
      (h : StackInGroupoids.Hom B (schemeStack S)) (hf : M.toBase = g.vcomp h)
      (hM : IsDeligneMumford M.X) (hB : IsAlgebraicStack B) (hS : IsAlgebraicStack base.X)
      (rel : RelativePerfectObstructionTheory g hM hB) (pF : RelativeDmCotangentPresentation M.toBase)
      (trans : StackCotangentTransitivityForComposite g h hM hB hS rel.presentation (hf ▸ pF))
      (actS : DmStackGroupAction (G := T.X) base.X base.toBase)
      (m : EquivariantDmStackMorphism M.X base.X M.toBase base.toBase M.toBase a actS)
      (hG : IsDeligneMumford (groupSchemeActionProduct T.X M).X)
      (hGS : IsAlgebraicStack (groupSchemeActionProduct T.X base).X)
      (et : (hf ▸ pF : RelativeDmCotangentPresentation (g.vcomp h)).cotangentObject hM hS =
        pF.cotangentObject hM hS)
      (K : DerivedCategory (DifferentialStackModules M.X))
      (i : K ⟶ DerivedCategory.Q.obj rel.resolution)
      (u : K ⟶ (hf ▸ pF : RelativeDmCotangentPresentation (g.vcomp h)).cotangentObject hM hS)
      (δ : rel.presentation.cotangentObject hM hB ⟶ K⟦(1 : ℤ)⟧),
      Triangle.mk (biprod.lift i u) (biprod.desc rel.morphism
        (-(relativeDmCotangentChangeBaseMap h _ trans.chartComparison hM hB hS))) δ ∈ distTriang _ →
    ∀ (hTriple : IsDeligneMumford (tripDom (G := T.X) M.toBase))
      (desc : EquivariantActionGroupoidDescent S T.X hM a K hG (smallEtaleHasDerivedCategory _)
        hTriple (smallEtaleHasDerivedCategory _))
      (C : CochainComplex (DifferentialStackModules M.X) ℤ)
      (linearization : ∀ j : ℤ, DmStackModuleLinearization S T.X hM a hG hTriple (C.X j))
      (naturality : ∀ j : ℤ,
        (dmModulePullback projection hM hG).map (C.d j (j + 1)) ≫
            (linearization (j + 1)).lin.hom =
          (linearization j).lin.hom ≫ (dmModulePullback a.smul hM hG).map (C.d j (j + 1)))
      (marking : DerivedCategory.Q.obj C ≅ K),
      (∀ j, (SheafOfModules.isQuasicoherent
        (ringCatSheaf (structureSheafCommRing M.X.toSchPseudofunctor))) (C.X j)) →
      (∃ j : ℤ, C.IsStrictlyLE j) →
      PerfectAmplitudeComplex M.X hM K →
      CochainPresentationCompatSquare hM a hG hTriple desc C linearization naturality marking →
      (∀ P : RelativeDmCotangentPresentation m.onProduct,
        IsEquivariantDerivedHom hM a desc
          (dmCotangentActionDescent m hM hS hG hGS pF P (inferInstance : Flat T.X.hom) hTriple)
          (u ≫ eqToHom et)) →
      ∃ (abs : StableMapAbsoluteObstructionTheory g h M.toBase hf hM hB hS rel pF trans)
        (pot : EquivariantPerfectObstructionTheory (X := M) (Y := base) m hM hS hG hGS
          (inferInstance : Flat T.X.hom))
        (marked : pot.underlying.presentation = pF)
        (j : pot.E ≅ abs.homotopyFiber.fiber),
        pot.underlying.morphism ≫ eqToHom (congrArg (fun A : RelativeDmCotangentPresentation M.toBase =>
          A.cotangentObject hM hS) marked) = j.hom ≫ abs.morphism ≫ eqToHom et := by
  intro S M base a projection B g h hf hM hB hS rel pF trans actS m hG hGS et K i u δ hs
    hTriple desc C lin nat marking qc bd amp square he
  obtain ⟨abs, E, marked, j, hj, _⟩ :=
    stableMapEquivariantPOT_of_absoluteSquareMarked Y T hT n β act g h hf hM hB hS rel
      pF trans actS m hG hGS et K i u δ hs hTriple desc C lin nat marking qc bd amp square he
  exact ⟨abs, E, marked, j, hj⟩

end HodgeAtoms
