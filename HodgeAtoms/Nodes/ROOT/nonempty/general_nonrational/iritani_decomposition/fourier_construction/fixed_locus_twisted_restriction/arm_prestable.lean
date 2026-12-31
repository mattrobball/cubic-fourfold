module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_prestable
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_cell
public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans MonoidalCategory

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "GTor(" r ")" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))

set_option quotPrecheck false
local notation "base₀" => (⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩ : StackOver S)
local notation "h₀" => (schemeStack_isDeligneMumford S).isAlgebraicStack

/-- Extract the prestable data on the original absolute presentation,
including its actual arrow and the marked postcomposition action. -/
theorem bigJFixed_arm_prestable (Y : SmoothProjectiveComplexVariety)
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
    ∃ (A : PrestableTheory Y n β) (_ : A.CurveModel),
      let B := A.B
      let C := A.C
      let g := A.p
      let q := A.q
      let D := A.theory
      letI := degreeStableMapProperty_isClosed Y n β
      ∃ (hf : M.toBase = g.vcomp D.b)
        (trans : StackCotangentTransitivityForComposite g D.b D.hM D.hB h₀
          D.pot.presentation (hf ▸ E.underlying.presentation))
        (abs : StableMapAbsoluteObstructionTheory g D.b M.toBase hf D.hM D.hB h₀ D.pot E.underlying.presentation trans)
        (j : E.E ≅ abs.homotopyFiber.fiber)
        (dE : EquivariantActionGroupoidDescent S (GTor(r)).X hM act (DerivedCategory.Q.obj D.pot.resolution)
          hG (smallEtaleHasDerivedCategory _) E.linearization.hTriple (smallEtaleHasDerivedCategory _)),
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
        E.underlying.presentation.base = schemeStackSmoothAtlas S ∧
        HEq E.underlying.morphism (j.hom ≫ abs.morphism) ∧
        IsEquivariantDerivedHom hM act E.sourceDescent dE (j.hom ≫ abs.homotopyFiber.inclusion) := by
  intro M hM hG
  obtain ⟨A,hf,pF,trans,abs,marked,j,dE,_,src,hb,ha,hr,hi⟩ :=
    bigJFixed_marked_prestable Y hT n β E h
  subst pF
  obtain ⟨curve⟩ := A.exists_curveModel
  refine ⟨A,curve,hf,trans,abs,j,dE,src,hb,ha,?_,hi⟩
  rw [← Category.assoc j.hom] at hr
  exact (comp_eqToHom_heq E.underlying.morphism _).symm.trans
    (hr.heq.trans (comp_eqToHom_heq (j.hom ≫ abs.morphism) _))

end HodgeAtoms.Stack
