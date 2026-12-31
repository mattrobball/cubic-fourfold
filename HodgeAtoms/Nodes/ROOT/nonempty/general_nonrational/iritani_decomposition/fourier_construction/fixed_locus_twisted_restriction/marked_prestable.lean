module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_natural
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fix_scalar
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.prestable_theory
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with.api
public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans MonoidalCategory

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "GTor(" r ")" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))

set_option quotPrecheck false
local notation "base₀" => (⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩ : StackOver S)
local notation "h₀" => (schemeStack_isDeligneMumford S).isAlgebraicStack

/-- On restricting by the identity, the marked equivariant theory yields
a prestable theory retaining both the marked source and the absolute arrow. -/
theorem bigJFixed_marked_prestable (Y : SmoothProjectiveComplexVariety)
    {r : ℕ} (hT : IsSplitTorusOver (GTor(r))) [a : ModObj (GTor(r)).X Y.over] (n : ℕ)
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
      (inferInstance : Flat (GTor(r)).X.hom))
    (h : IsMarkedNaturalStableMapObstructionTheory Y (GTor(r)) hT (𝟙 _) n β E) :
    let M := stableMapDMRealization Y n β
    let hM := (stableMapDMRealization_properties.{0} Y n β).2.2.2.1
    let hG := groupSchemeActionProduct_isDeligneMumford (GTor(r)) M hM
    let transport {f f' : StackInGroupoids.Hom M.X (schemeStack S)}
        (eqn : f = f') (P : RelativeDmCotangentPresentation f) :
        (eqn ▸ P : RelativeDmCotangentPresentation f').cotangentObject hM h₀ =
          P.cotangentObject hM h₀ := by cases eqn; rfl
    ∃ A : PrestableTheory Y n β,
      let B := A.B
      let C := A.C
      let g := A.p
      let q := A.q
      let D := A.theory
      letI := degreeStableMapProperty_isClosed Y n β
      ∃ (hf : M.toBase = g.vcomp D.b)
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
        IsEquivariantDerivedHom hM act E.sourceDescent dE (j.hom ≫ abs.homotopyFiber.inclusion) := by
  have hsrc := h.source
  have hid : CategoryTheory.Mod.scalarRestriction (𝟙 (GTor(r)) : GTor(r) ⟶ GTor(r)).hom.hom Y.over = a :=
    bigJFixed_scalar_id (GTor(r)) Y.over
  rw [hid] at hsrc
  rw [stableMapUniversalSquareWith_eq] at hsrc
  rcases hsrc with ⟨p₀, mp, hBG, hBS, hCG, hCS, iM, iB, iC, p, q, b, ib, ip, iq, hData⟩
  rcases hData with ⟨hiM, hiB, hiC, hDM, hB, hC, hFaith, hRepP, hRepQ, hFamily, hComp, hP⟩
  obtain ⟨D,rest⟩ := hP
  refine ⟨⟨(StackOver.ofSlice (prestableCurveStack n (Spec (.of ℂ))) hBG hBS).X,
    (StackOver.ofSlice ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) hCG hCS).X, p,q,D,?_⟩,rest⟩
  intro U hU
  rw [stableMapUniversalSquareWith_eq]
  exact ⟨p₀, mp, hBG, hBS, hCG, hCS, iM, iB, iC, p, q, b, ib, ip, iq,
    hiM, hiB, hiC, hDM, hB, hC, hFaith, hRepP, hRepQ, hFamily, hComp, hU⟩
end HodgeAtoms.Stack
