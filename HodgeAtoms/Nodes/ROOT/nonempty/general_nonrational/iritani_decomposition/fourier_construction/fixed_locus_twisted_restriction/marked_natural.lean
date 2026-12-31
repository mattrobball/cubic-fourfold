module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.relative_cotangent_base_change
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.stableMapMarkedSquareAssembly.api
public import HodgeAtoms.Nodes.Concepts.is_natural_stable_map_obstruction_theory
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.marked_arrows
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with.api
public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans MonoidalCategory

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "GTor(" r ")" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))

set_option quotPrecheck false
local notation "base₀" => (⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩ : StackOver S)
local notation "h₀" => (schemeStack_isDeligneMumford S).isAlgebraicStack

/-- A natural stable-map obstruction theory with an equivariant projection to the relative
complex on its universal stable-map square. Both properties refer to the same theory. -/
structure IsMarkedNaturalStableMapObstructionTheory (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over S)) (hT : IsSplitTorusOver T) [ModObj T.X Y.over] {r : ℕ} (ρ : GTor(r) ⟶ T) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {act : DmStackGroupAction (G := (GTor(r)).X) (stableMapDMRealization Y n β).X
      (stableMapDMRealization Y n β).toBase}
    {actS : DmStackGroupAction (G := (GTor(r)).X) (base₀).X (base₀).toBase}
    {m : EquivariantDmStackMorphism (stableMapDMRealization Y n β).X (base₀).X
      (stableMapDMRealization Y n β).toBase (base₀).toBase (stableMapDMRealization Y n β).toBase act actS}
    (E : EquivariantPerfectObstructionTheory (X := stableMapDMRealization Y n β) (Y := base₀)
      m (stableMapDMRealization_properties.{0} Y n β).2.2.2.1 h₀
      (groupSchemeActionProduct_isDeligneMumford (GTor(r)) (stableMapDMRealization Y n β)
        (stableMapDMRealization_properties.{0} Y n β).2.2.2.1)
      (groupSchemeActionProduct_isDeligneMumford (GTor(r)) base₀ (schemeStack_isDeligneMumford S)).isAlgebraicStack
      (inferInstance : Flat (GTor(r)).X.hom)) : Prop where
  /-- The usual naturality, including all associated targets. -/
  natural : IsNaturalStableMapObstructionTheory Y T hT ρ n β E
  /-- The relative descent comes from postcomposition on this evaluation chart. -/
  source :
    letI : ModObj (GTor(r)).X Y.over := CategoryTheory.Mod.scalarRestriction ρ.hom.hom Y.over
    let M := stableMapDMRealization Y n β
    let hM := (stableMapDMRealization_properties.{0} Y n β).2.2.2.1
    let hG := groupSchemeActionProduct_isDeligneMumford (GTor(r)) M hM
    let transport {f f' : StackInGroupoids.Hom M.X (schemeStack S)}
        (eqn : f = f') (P : RelativeDmCotangentPresentation f) :
        (eqn ▸ P : RelativeDmCotangentPresentation f').cotangentObject hM h₀ =
          P.cotangentObject hM h₀ := by cases eqn; rfl
    stableMapUniversalSquareWith Y n β (some (fun {B C} g q =>
      letI := degreeStableMapProperty_isClosed Y n β
      ∃ (D : StableMapRelativePOTData Y.structureMap ((n : ℤ) - 3)
          M g q (TauCeti.Stack.twoFiberProduct.fst g q) (TauCeti.Stack.twoFiberProduct.snd g q)
          (twoFibreProductComm g q)
          (fun h F => IsUniversalStableMapTargetAbsoluteLift Y n β g q h F))
        (hf : M.toBase = g.vcomp D.b)
        (pF : RelativeDmCotangentPresentation M.toBase)
        (trans : StackCotangentTransitivityForComposite g D.b D.hM D.hB h₀
          D.pot.presentation (hf ▸ pF))
        (abs : StableMapAbsoluteObstructionTheory g D.b M.toBase hf D.hM D.hB h₀ D.pot pF trans)
        (marked : E.underlying.presentation = pF)
        (j : E.E ≅ abs.homotopyFiber.fiber)
        (dE : EquivariantActionGroupoidDescent S (GTor(r)).X hM act (DerivedCategory.Q.obj D.pot.resolution)
          hG (smallEtaleHasDerivedCategory _) E.linearization.hTriple (smallEtaleHasDerivedCategory _)),
        @AbsoluteChartEvaluation Y n β (degreeStableMapProperty_isClosed Y n β)
          (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y n β)
          (HilbertGraph.homologicalDegreeComponent_isStack.{0} Y n β) B C g q D.b D.h D.F ∧
        (let U := StackInGroupoids.twoFiberProduct g q
         let π : StackInGroupoids.Hom U M.X := TauCeti.Stack.twoFiberProduct.fst g q
              ∃ (p : StackInGroupoids.Hom M.X B)
                (ψ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
                  (F := M.X.toSchPseudofunctor) (G := B.toSchPseudofunctor)) g p)
                (hi : act.smul.vcomp p = (groupSchemeActionProjectionPseudofunctor (GTor(r)).X M).vcomp p)
                (K : TwoFiberProductActionPackage (M := M) (B := B) (C := C) g p q ψ act hi)
                (mF : EquivariantDmStackMorphism U (schemeStack Y.scheme) (π.vcomp M.toBase)
                  (schemeStackMap Y.structureMap) D.F K.action (schemeTargetAction (GTor(r)) Y.over).choose),
                IsMarkedPostcompositionSource (GTor(r)) hG E.linearization.hTriple D K.projection mF dE) ∧
        HEq D.b (sliceToBase (prestableCurveStack n S)) ∧
        pF.base = schemeStackSmoothAtlas S ∧
        E.underlying.morphism ≫ eqToHom (congrArg (fun A : RelativeDmCotangentPresentation M.toBase =>
          A.cotangentObject hM h₀) marked) = j.hom ≫ abs.morphism ≫ eqToHom (transport hf pF) ∧
        IsEquivariantDerivedHom hM act E.sourceDescent dE (j.hom ≫ abs.homotopyFiber.inclusion)))

/-- Forget the chart and keep the equivariant projection on the same square. -/
theorem IsMarkedNaturalStableMapObstructionTheory.projection
    {Y : SmoothProjectiveComplexVariety}
    {T : Grp (Over S)} {hT : IsSplitTorusOver T} [ModObj T.X Y.over] {r : ℕ} {ρ : GTor(r) ⟶ T} {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    {act : DmStackGroupAction (G := (GTor(r)).X) (stableMapDMRealization Y n β).X
      (stableMapDMRealization Y n β).toBase}
    {actS : DmStackGroupAction (G := (GTor(r)).X) (base₀).X (base₀).toBase}
    {m : EquivariantDmStackMorphism (stableMapDMRealization Y n β).X (base₀).X
      (stableMapDMRealization Y n β).toBase (base₀).toBase (stableMapDMRealization Y n β).toBase act actS}
    {E : EquivariantPerfectObstructionTheory (X := stableMapDMRealization Y n β) (Y := base₀)
      m (stableMapDMRealization_properties.{0} Y n β).2.2.2.1 h₀
      (groupSchemeActionProduct_isDeligneMumford (GTor(r)) (stableMapDMRealization Y n β)
        (stableMapDMRealization_properties.{0} Y n β).2.2.2.1)
      (groupSchemeActionProduct_isDeligneMumford (GTor(r)) base₀ (schemeStack_isDeligneMumford S)).isAlgebraicStack
      (inferInstance : Flat (GTor(r)).X.hom)}
    (h : IsMarkedNaturalStableMapObstructionTheory Y T hT ρ n β E) :
    let M := stableMapDMRealization Y n β
    let hM := (stableMapDMRealization_properties.{0} Y n β).2.2.2.1
    let hG := groupSchemeActionProduct_isDeligneMumford (GTor(r)) M hM
    let transport {f f' : StackInGroupoids.Hom M.X (schemeStack S)}
        (eqn : f = f') (P : RelativeDmCotangentPresentation f) :
        (eqn ▸ P : RelativeDmCotangentPresentation f').cotangentObject hM h₀ =
          P.cotangentObject hM h₀ := by cases eqn; rfl
    stableMapUniversalSquareWith Y n β (some (fun {_B _C} g q =>
      letI := degreeStableMapProperty_isClosed Y n β
      ∃ (D : StableMapRelativePOTData Y.structureMap ((n : ℤ) - 3)
          M g q (TauCeti.Stack.twoFiberProduct.fst g q) (TauCeti.Stack.twoFiberProduct.snd g q)
          (twoFibreProductComm g q)
          (fun h F => IsUniversalStableMapTargetAbsoluteLift Y n β g q h F))
        (hf : M.toBase = g.vcomp D.b)
        (pF : RelativeDmCotangentPresentation M.toBase)
        (trans : StackCotangentTransitivityForComposite g D.b D.hM D.hB h₀
          D.pot.presentation (hf ▸ pF))
        (abs : StableMapAbsoluteObstructionTheory g D.b M.toBase hf D.hM D.hB h₀ D.pot pF trans)
        (marked : E.underlying.presentation = pF)
        (j : E.E ≅ abs.homotopyFiber.fiber)
        (dE : EquivariantActionGroupoidDescent S (GTor(r)).X hM act (DerivedCategory.Q.obj D.pot.resolution)
          hG (smallEtaleHasDerivedCategory _) E.linearization.hTriple (smallEtaleHasDerivedCategory _)),
        HEq D.b (sliceToBase (prestableCurveStack n S)) ∧
        pF.base = schemeStackSmoothAtlas S ∧
        E.underlying.morphism ≫ eqToHom (congrArg (fun A : RelativeDmCotangentPresentation M.toBase =>
          A.cotangentObject hM h₀) marked) = j.hom ≫ abs.morphism ≫ eqToHom (transport hf pF) ∧
        IsEquivariantDerivedHom hM act E.sourceDescent dE (j.hom ≫ abs.homotopyFiber.inclusion))) := by
  intro M hM hG transport
  refine stableMapUniversalSquareWith_mono_slice Y n β ?_ h.source
  intro hBG hBS hCG hCS g q _ _ hex
  obtain ⟨D,hf,pF,trans,abs,mark,j,dE,_,_,rest⟩ := hex
  exact ⟨D,hf,pF,trans,abs,mark,j,dE,rest⟩

end HodgeAtoms
