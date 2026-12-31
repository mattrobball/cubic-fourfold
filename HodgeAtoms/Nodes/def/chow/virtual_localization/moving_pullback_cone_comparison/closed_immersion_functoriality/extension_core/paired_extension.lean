module
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.nested_pair
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.matched_bases
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.right_pair
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.dual_pairing
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.right_identity
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.obstruction_bundle_summand.etale_dual
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension.ranks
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

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- Dualizing a resolution extension gives a subbundle with matched bases
on all nested affine charts and the corresponding dual coordinates on both blocks. -/
theorem coneSpecialization_pairedExtension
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
  let L := stackFiniteLocallyFree_biprod Q U
  ∀ (f : F.obj (E.resolution.X (-1)) ⟶ (E''.resolution.X (-1)))
    (g : E''.resolution.X (-1) ⟶ P) (zero : f ≫ g = 0)
    (_ : (ShortComplex.mk f g zero).ShortExact),
  ∃ (j : U.carrier ⟶ hE''.M₁.carrier) (pr : hE''.M₁.carrier ⟶ Q.carrier) (h : j ≫ pr = 0),
    Nonempty (IsLimit (KernelFork.ofι j h)) ∧
    (∀ x : W.X.toSchPseudofunctor.CoGrothendieck, IsAffine x.base →
      Function.Surjective (pr.val.app (op x))) ∧
    (∀ A' : @RelativeConeEmbeddingChart W.X B.X q.left,
    let Z := (normalSheafChartEtaleObject A').object
    let z := A'.point
    let pt := Functor.elementsMk Z.V.obj (op A'.U) (𝟙 A'.U)
    let D := stackFiniteLocallyFree_dual N
    ∀ {n l : ℕ} (c : Module.Basis (Fin l) Γ(z.base, ⊤) (U.carrier.val.obj (op z)))
      (y : Fin n ⊕ Fin l → (E''.resolution.X (-1)).val.obj (op Z))
      (ub : Fin n ⊕ Fin l → ModuleCat.sectionsSubmodule (etaleSectionsFunctor hE''.M₁.carrier Z)),
      (∀ i, (ub (.inr i)).1 pt = j.val.app (op z) (c i)) →
      (∀ i h, evaluateSheafDualSection (structureSheafCommRing W.X.toSchPseudofunctor) (E''.resolution.X (-1)) Z
        (y h) (hE''.dualIso₁.hom.val.app (op Z) (stackFiniteLocallyFree_toEtaleSection hE''.M₁ (op Z) (ub i))) =
          if i = h then 1 else 0) →
    ∃ (θ : Fin l → Γ((N.pullback z).dual.obj, ⊤))
      (s : Fin l → ModuleCat.sectionsSubmodule (etaleSectionsFunctor D.carrier Z)),
      (∀ i, «ε».inv.val.app (op Z) (g.val.app (op Z) (y (.inr i))) =
        stackFiniteLocallyFree_toEtaleSection D (op Z) (s i)) ∧
      (∀ i, ((D.pullbackIso z).hom.app (op (Over.mk (𝟙 z)))).hom ((s i).1 pt) =
        Scheme.Hom.pullbackSections (𝟙 z.base) (N.pullback z).dual.obj ⊤ (θ i)) ∧
      ∀ i h,
        let t := ((Scheme.Modules.pullbackId z.base).hom.app (N.pullback z).obj).app ⊤
            ((N.pullbackIso z).hom.app (op (Over.mk (𝟙 z))) (c h))
        (verticalEvaluation (N.pullback z) t).app ⊤ (θ i) =
                if i = h then (1 : Γ(z.base, ⊤)) else 0) ∧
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
    ∃ (b : Module.Basis (Fin n) Γ(z.base, ⊤) (Q.carrier.val.obj (op z)))
      (a : Module.Basis ((Fin n) ⊕ (Fin l)) Γ(z.base, ⊤) (hE''.M₁.carrier.val.obj (op z)))
      (s : Module.Basis ((Fin n) ⊕ (Fin l)) Γ(z.base, ⊤) (L.carrier.val.obj (op z))),
      (∀ i, (eqToHom (stackFiniteLocallyFree_pullback_carrier_val w.left hE.M₁)).app (op z) (b i) =
        hE.M₁.carrier.val.map sq.pointMap.op (b₀ i)) ∧
      (∀ i, a (.inr i) = j.val.app (op z) (c i)) ∧
      (∀ i, (stackFiniteLocallyFree_biprod_fst Q U).val.app (op z) (s (.inl i)) = b i ∧
        (stackFiniteLocallyFree_biprod_snd Q U).val.app (op z) (s (.inl i)) = 0) ∧
      (∀ i, (stackFiniteLocallyFree_biprod_fst Q U).val.app (op z) (s (.inr i)) = 0 ∧
        (stackFiniteLocallyFree_biprod_snd Q U).val.app (op z) (s (.inr i)) = c i) ∧
      (∀ {v : W.X.toSchPseudofunctor.CoGrothendieck} (t : v ⟶ z),
        (∀ i, pr.val.app (op v) (hE''.M₁.carrier.val.map t.op (a (.inl i))) =
          Q.carrier.val.map t.op (b i)) ∧
        (∀ i, hE''.M₁.carrier.val.map t.op (a (.inr i)) = j.val.app (op v) (U.carrier.val.map t.op (c i)))) ∧
    ∃ (y : Fin n → (E.resolution.X (-1)).val.obj (op Z₁))
    (ub : Fin n → ModuleCat.sectionsSubmodule (etaleSectionsFunctor hE.M₁.carrier Z₁))
    (y' : Fin n ⊕ Fin l → (E''.resolution.X (-1)).val.obj (op Z₂))
    (ub' : Fin n ⊕ Fin l → ModuleCat.sectionsSubmodule (etaleSectionsFunctor hE''.M₁.carrier Z₂)),
    (∀ r, (ub r).1 (Functor.elementsMk Z₁.V.obj (op A.U) (𝟙 A.U)) = b₀ r) ∧
    (∀ r h, evaluateSheafDualSection (structureSheafCommRing M.X.toSchPseudofunctor) (E.resolution.X (-1)) Z₁
      (y h) (hE.dualIso₁.hom.val.app (op Z₁) (stackFiniteLocallyFree_toEtaleSection hE.M₁ (op Z₁) (ub r))) =
        if r = h then 1 else 0) ∧
    (∀ r, (ub' r).1 (Functor.elementsMk Z₂.V.obj (op A'.U) (𝟙 A'.U)) = a r) ∧
    (∀ r h, evaluateSheafDualSection R (E''.resolution.X (-1)) Z₂
      (y' h) (hE''.dualIso₁.hom.val.app (op Z₂) (stackFiniteLocallyFree_toEtaleSection hE''.M₁ (op Z₂) (ub' r))) =
        if r = h then 1 else 0) ∧
    (∀ r, y' (.inl r) = f.val.app (op Z₂) (etaleSectionPullbackPub (X := M.X) (X' := W.X) w.left hM.1 hW.1 (E.resolution.X (-1)) Z₁ Z₂ u (y r)))  := by
  intro F Q U L f g zero ses
  obtain ⟨eQ,hq⟩ := coneSpecialization_dualQuotient hW.1 hM.1 w.left hE.M₁ (E.resolution.X (-1))
    E.finiteLocallyFreeMinusOne hE.dualIso₁
  obtain ⟨dN,qN,hdN⟩ := coneSpecialization_etalePairing hW.1 N
  obtain ⟨eu,heu⟩ := coneSpecialization_rightIdentity N
  have := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso (structureSheafCommRing M.X.toSchPseudofunctor)
    (structureSheafCommRing W.X.toSchPseudofunctor) (inducedEtaleRingedToposMorphism w.left hM.1 hW.1)).choose
  have hx := isFiniteLocallyFree_modulePullback_term hM.1 hW.1 w E.resolution (-1)
    E.finiteLocallyFreeMinusOne
  obtain ⟨j,pr,h,eN,hk,hs,hj,hp,pair⟩ := coneSpecialization_dualPairing hW N U hE''.M₁ Q (F.obj (E.resolution.X (-1))) (E''.resolution.X (-1)) P hx
    E''.finiteLocallyFreeMinusOne «ε» f g zero ses hE''.dualIso₁ eQ eu dN
  refine ⟨j,pr,h,hk,hs,?_,?_⟩
  · intro A'
    exact coneSpecialization_rightPair (X := W.X) (B := B.X) (p := q.left)
      hW.1 A' N hE''.M₁ (E''.resolution.X (-1)) P g «ε» hE''.dualIso₁ j eu heu dN qN hdN pair
  intro A A' ha ha' sq n l b₀ c z R Z₁ Z₂ u
  have : IsAffine A.point.base := ha
  have : IsAffine A'.point.base := ha'
  obtain ⟨b,a,s,hb,ha₁,hc₁,hl,hr,hn⟩ := coneSpecialization_matchedBases
    w.left hE.M₁ U hE''.M₁ j pr h hk hs sq.pointMap b₀ c
  obtain ⟨y,ub,y',ub',hub,hpair,hub',hpair',hleft⟩ :=
    coneSpecialization_nestedPair hW hM hB w p q e E hE E'' hE'' κ κ'' (A := A) (A' := A')
      sq f eQ hq pr hp (U := U) j h b₀ a c ha₁ hc₁
  exact ⟨b,a,s,hb,hc₁,hl,hr,hn,y,ub,y',ub',hub,hpair,hub',hpair',hleft⟩
end HodgeAtoms.Stack
