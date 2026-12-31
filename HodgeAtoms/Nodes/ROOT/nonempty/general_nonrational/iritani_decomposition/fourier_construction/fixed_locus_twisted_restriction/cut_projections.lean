module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.suffix_cells
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition.api

public noncomputable section
open CategoryTheory
open scoped Bicategory Pseudofunctor.StrongTrans
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry AlgebraicTopology
open HodgeAtoms.Stack Opposite TauCeti.AlgebraicGeometry.Spaces
open scoped TensorProduct
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Hom" => StackOver.Hom
set_option quotPrecheck false
local notation "Base(" G ")" => StackOver.ofSlice (G).val (G).property.1 (G).property.2
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Laur" => LaurentPolynomial ℂ
local notation "cmp" => @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _

/-- The inverse slice of the diagonal cut carries the two projection
squares, the geometric evaluation on the cut and an additive test for
every polynomial insertion on its coarse space. -/
theorem bigJFixed_cut_projections {Q : StackOver S} {W : Over S}
    (q : Hom Q (schemeOverStack W))
    (H : FppfSliceStack S) (hH : IsSeparatedDMFiniteType (Base(H)))
    (prH : dmFiniteTypeProperStacks.IsProperStack (Base(H)))
    (a : Hom (Base(H)) Q) (b : Hom Q (Base(H)))
    (sch : ∀ {Y : Scheme.{0}} (g : StackInGroupoids.Hom Q.X (schemeStack Y)),
      b.left.vcomp (a.left.vcomp g) = g)
    (cancel : ∀ {Z A B : StackOver S} (j : Hom Z Q) (v : Hom Q A) (p : Hom Z A) (g : Hom A B),
      Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory (j.left.vcomp v.left) p.left) →
      Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
        ((j.left.vcomp b.left).vcomp (a.left.vcomp (v.left.vcomp g.left))) (p.left.vcomp g.left))) :
    let evH : Hom (Base(H)) (schemeOverStack W) := cmp a q
    (∀ z, (q.left.app ⟨op S⟩).toFunctor.obj z =
      (evH.left.app ⟨op S⟩).toFunctor.obj ((b.left.app ⟨op S⟩).toFunctor.obj z)) ∧
    (∀ {A B : StackOver S} (f : Hom Q A) (ρ : Hom A B),
      Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
        (b.left.vcomp (a.left.vcomp (f.left.vcomp ρ.left))) (f.left.vcomp ρ.left))) ∧
    ∃ (M : Over (AlgSpace.ofScheme.obj S)) (π : Hom (Base(H)) (StackOver.ofAlgSpace M))
      (hc : coarseModuliSpaceDMStack (Base(H)) hH.1 hH.2.1 hH.2.2 M.left π.left)
      (δ : _) (_ : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) H H
        (trivialCoherentAction (yonedaGrp.obj Tgrp) H.val) (𝟙 _) δ),
    let Y := complexAlgebraicSpaceRealization.obj M
    ∀ (coeff : Localization (equivariantChowDenominators.{0} 1) →+* Laur)
      (P : Polynomial (OrdinaryCohomologyRing Y ℂ)),
    ∃ scalar : LocalizedEquivariantChow (trivialEquivariantDMStack H hH 1) →+ Laur,
      ∀ c, scalar c = bigJFixed_componentScalar Y
        (localizedTrivialActionBettiCycleClass 1 H hH prH π hc coeff c) P := by
  intro evH
  refine ⟨?_,(bigJFixed_suffix_cells a b cancel).1,?_⟩
  · intro z
    exact congrArg (fun g : StackInGroupoids.Hom Q.X (schemeStack W.left) =>
      (g.app ⟨op S⟩).toFunctor.obj z) (sch q.left).symm
  obtain ⟨M,π,_,_,hc⟩ := coarseModuliSpace_exists (Base(H)) hH.1 hH.2.1 hH.2.2
  obtain ⟨δ,hd⟩ := torsorQuotientCoconeDescent (𝟙 Tgrp) H H
    (trivialCoherentAction (yonedaGrp.obj Tgrp) H.val) (𝟙 _)
  refine ⟨M,π,hc,δ,hd,?_⟩
  intro Y coeff P
  obtain ⟨linear,hl⟩ := bigJFixed_component_linear Y P
  let cycle := localizedTrivialActionBettiCycleClass 1 H hH prH π hc coeff
  exact ⟨linear.toAddMonoidHom.comp cycle, fun c => hl (cycle c)⟩
end HodgeAtoms
