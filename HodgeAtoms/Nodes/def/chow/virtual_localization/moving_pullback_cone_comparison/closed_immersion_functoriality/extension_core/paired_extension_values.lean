module
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.paired_extension
public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces Bicategory
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
open HomologicalComplex

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "Mod(" X ")" => SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X))

attribute [local instance] smallEtaleHasDerivedCategory etaleSite_hasPullbacks
attribute [local irreducible] Sheaf.moduleDirectImage Sheaf.modulePullback

-- Module structures on chart sections and zero morphisms require unfolding point projections.
set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- On each nested affine chart, choose adapted bases, their paired sections
and the right vertical evaluations simultaneously for the same subbundle. -/
theorem coneSpecialization_pairedExtensionValues
    {k : Type} [Field k] {W M B : StackOver (Spec (CommRingCat.of k))} {b : ℤ}
    (hW : IsSeparatedDMFiniteType W) (hM : IsSeparatedDMFiniteType M)
    (hB : SmoothAlgebraicStackOfDimension B b)
    (w : StackOver.Hom W M) (p : StackOver.Hom M B) (q : StackOver.Hom W B)
    (e : (w.left ≫ p.left : W.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor) ≅
      q.left ≫ 𝟙 B.X.toSchPseudofunctor)
    {r₁ r₀ c : ℕ}
    (E : RelativePerfectObstructionTheory p.left hM.1 hB.1)
    (hE : BehrendFantechiConeWitness hM hB p E r₁ r₀)
    (E'' : RelativePerfectObstructionTheory q.left hW.1 hB.1)
    (hE'' : BehrendFantechiConeWitness hW hB q E'' (r₁ + c) r₀)
      (κ : HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0)
          (E.resolution.d (-1) 0) (by decide) ≅ E.resolution)
      (κ'' : HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0)
          (E''.resolution.d (-1) 0) (by decide) ≅ E''.resolution)
    (N : StackFiniteLocallyFreeModule W.X) (P : DifferentialStackModules W.X)
    («ε» : (SheafOfModules.restrictScalars (structureSheafComparison W.X).hom).obj
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_dual N)) ≅ P) :
  let F := Sheaf.modulePullback (structureSheafCommRing M.X.toSchPseudofunctor) (structureSheafCommRing W.X.toSchPseudofunctor) (inducedEtaleRingedToposMorphism w.left hM.1 hW.1)
  let Q := stackFiniteLocallyFree_pullback w.left hE.M₁
  let U := stackFiniteLocallyFree_pullback (𝟙 W.X.toSchPseudofunctor) N
  ∀ (f : F.obj (E.resolution.X (-1)) ⟶ (E''.resolution.X (-1)))
    (g : E''.resolution.X (-1) ⟶ P) (zero : f ≫ g = 0)
    (_ : (ShortComplex.mk f g zero).ShortExact),
  ∃ (j : U.carrier ⟶ hE''.M₁.carrier) (pr : hE''.M₁.carrier ⟶ Q.carrier) (h : j ≫ pr = 0),
    Nonempty (IsLimit (KernelFork.ofι j h)) ∧
    (∀ x : W.X.toSchPseudofunctor.CoGrothendieck, IsAffine x.base →
      Function.Surjective (pr.val.app (op x))) ∧
    ∀ {A : RelativeConeEmbeddingChart p.left} {A' : RelativeConeEmbeddingChart q.left}
      [IsAffine A.U] [IsAffine A'.U]
      (sq : EmbeddingChartMorphism (g := w.left) (i := 𝟙 B.X.toSchPseudofunctor) e A A')
      {n l : ℕ} (b₀ : Module.Basis (Fin n) Γ(A.U, ⊤) (hE.M₁.carrier.val.obj (op A.point)))
      (c : Module.Basis (Fin l) Γ(A'.U, ⊤) (U.carrier.val.obj (op A'.point))),
  let z := A'.point
  let R := structureSheafCommRing W.X.toSchPseudofunctor
  let Z₁ := (normalSheafChartEtaleObject A).object
  let Z₂ := (normalSheafChartEtaleObject A').object
  let u : (sectionPairPresheaf w.left Z₁ hM.1 hW.1).obj (op Z₂) :=
    ⟨AlgSpace.ofScheme.map sq.h, Bicategory.whiskerRightIso (B := SchPseudofunctor.{0})
      (eqToIso (schemeStackMap_def sq.h).symm) A.toSource ≪≫ sq.c₁.symm⟩
    let pt := Functor.elementsMk Z₂.V.obj (op A'.U) (𝟙 A'.U)
    let D := stackFiniteLocallyFree_dual N
    ∃ (b : Module.Basis (Fin n) Γ(z.base, ⊤) (Q.carrier.val.obj (op z)))
      (a : Module.Basis ((Fin n) ⊕ (Fin l)) Γ(z.base, ⊤) (hE''.M₁.carrier.val.obj (op z)))
      (y : Fin n → (E.resolution.X (-1)).val.obj (op Z₁))
    (ub : Fin n → ModuleCat.sectionsSubmodule (etaleSectionsFunctor hE.M₁.carrier Z₁))
    (y' : Fin n ⊕ Fin l → (E''.resolution.X (-1)).val.obj (op Z₂))
    (ub' : Fin n ⊕ Fin l → ModuleCat.sectionsSubmodule (etaleSectionsFunctor hE''.M₁.carrier Z₂))
      (θ : Fin l → Γ((N.pullback z).dual.obj, ⊤))
      (s : Fin l → ModuleCat.sectionsSubmodule (etaleSectionsFunctor D.carrier Z₂)),
      (∀ i, (eqToHom (stackFiniteLocallyFree_pullback_carrier_val w.left hE.M₁)).app (op z) (b i) =
        hE.M₁.carrier.val.map sq.pointMap.op (b₀ i)) ∧
      (∀ {v : W.X.toSchPseudofunctor.CoGrothendieck} (t : v ⟶ z),
        (∀ i, pr.val.app (op v) (hE''.M₁.carrier.val.map t.op (a (.inl i))) =
          Q.carrier.val.map t.op (b i)) ∧
        (∀ i, hE''.M₁.carrier.val.map t.op (a (.inr i)) = j.val.app (op v) (U.carrier.val.map t.op (c i)))) ∧
    (∀ r, (ub r).1 (Functor.elementsMk Z₁.V.obj (op A.U) (𝟙 A.U)) = b₀ r) ∧
    (∀ r h, evaluateSheafDualSection (structureSheafCommRing M.X.toSchPseudofunctor) (E.resolution.X (-1)) Z₁
      (y h) (hE.dualIso₁.hom.val.app (op Z₁) (stackFiniteLocallyFree_toEtaleSection hE.M₁ (op Z₁) (ub r))) =
        if r = h then 1 else 0) ∧
    (∀ r, (ub' r).1 (Functor.elementsMk Z₂.V.obj (op A'.U) (𝟙 A'.U)) = a r) ∧
    (∀ r h, evaluateSheafDualSection R (E''.resolution.X (-1)) Z₂
      (y' h) (hE''.dualIso₁.hom.val.app (op Z₂) (stackFiniteLocallyFree_toEtaleSection hE''.M₁ (op Z₂) (ub' r))) =
        if r = h then 1 else 0) ∧
    (∀ r, y' (.inl r) = f.val.app (op Z₂) (etaleSectionPullbackPub (X := M.X) (X' := W.X) w.left hM.1 hW.1 (E.resolution.X (-1)) Z₁ Z₂ u (y r))) ∧
      (∀ i, «ε».inv.val.app (op Z₂) (g.val.app (op Z₂) (y' (.inr i))) =
        stackFiniteLocallyFree_toEtaleSection D (op Z₂) (s i)) ∧
      (∀ i, ((D.pullbackIso z).hom.app (op (Over.mk (𝟙 z)))).hom ((s i).1 pt) =
        Scheme.Hom.pullbackSections (𝟙 z.base) (N.pullback z).dual.obj ⊤ (θ i)) ∧
      ∀ i h,
        let t := ((Scheme.Modules.pullbackId z.base).hom.app (N.pullback z).obj).app ⊤
            ((N.pullbackIso z).hom.app (op (Over.mk (𝟙 z))) (c h))
        (verticalEvaluation (N.pullback z) t).app ⊤ (θ i) =
                if i = h then (1 : Γ(z.base, ⊤)) else 0 := by
  intro F Q U f g zero ses
  refine (coneSpecialization_pairedExtension hW hM hB w p q e E hE E'' hE'' κ κ'' N
    P «ε» f g zero ses).elim fun j zz => zz.elim fun pr zz => zz.elim fun h zz =>
    zz.elim fun hkl zz => zz.elim fun hs zz => zz.elim fun right paired => ?_
  refine ⟨j, pr, h, hkl, hs, ?_⟩
  intro A A' _ _ sq n l b₀ c
  refine (paired (A := A) (A' := A') sq b₀ c).elim fun b₁ zz =>
    zz.elim fun a₁ zz => zz.elim fun _ zz => zz.elim fun hb₁ zz =>
    zz.elim fun hc₁ zz => zz.elim fun _ zz => zz.elim fun _ zz =>
    zz.elim fun hn₁ zz => zz.elim fun y zz => zz.elim fun ub zz =>
    zz.elim fun y' zz => zz.elim fun ub' zz => zz.elim fun hub zz =>
    zz.elim fun hpair zz => zz.elim fun hub' zz => zz.elim fun hpair' hleft => ?_
  refine (right A' (n := n) (l := l) c y' ub'
    (fun i => (hub' (.inr i)).trans (hc₁ i)) hpair').elim fun θ zz =>
    zz.elim fun sN zz => zz.elim fun hsN zz => zz.elim fun hθ heval => ?_
  refine ⟨b₁, a₁, y, ub, y', ub', θ, sN, ?_⟩
  refine ⟨hb₁, @hn₁, hub, hpair, hub', hpair', ?_⟩
  exact ⟨hleft, hsN, hθ, heval⟩

end HodgeAtoms.Stack
