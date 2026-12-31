module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.binary_bf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.coincidence_theory
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_hypotheses_of_ranks
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.relativeBehrendFantechiConePresentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.triangle_values
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.binary_coincidence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.open_diagonal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.matched_class
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces DerivedCategory
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

local notation "Mod[" X "]" => DifferentialStackModules X
local notation "SDM" T:max => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
set_option quotPrecheck false
local notation "deg(" X "," n ")" => singleFunctor (DifferentialStackModules X) n
local notation "single(" g "," hX "," hY "," n "," M ")" =>
  ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism g hX hY) n M
local notation "tri(" hX "," hY "," hZ "," a "," b "," α "," M ")" =>
  Iso.hom (dmModulePullbackCompIso hX hY hZ a b M).symm ≫ (dmModulePullbackTwoIso hX hZ α M).hom
/-- The square of a scheme over the base. -/
local notation "sq(" Y ")" => Over.mk (pullback.fst (Over.hom Y) (Over.hom Y) ≫ Over.hom Y)


attribute [local instance] Abelian.hasFiniteBiproducts hasBinaryBiproducts_of_finite_biproducts

local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "pt₀" => (⟨schemeStack S₀, 𝟙 (schemeStack S₀).toSchPseudofunctor⟩ : StackOver S₀)
set_option cleanup.letToHave false
/-- On an inhabited open ordering cover, match the two arm theories and
identify the resulting diagonal cycle with the pullback of the fixed class.
The degree equality follows from the same source triangle. -/
theorem bigJFixed_open_binary
    {P D : StackOver S₀} {t : ℤ} {t₁' t₀ : ℕ}
    (hP : IsSeparatedDMFiniteType P) (hD : SmoothAlgebraicStackOfDimension D t)
    (k : StackOver.Hom P D)
    (G : RelativePerfectObstructionTheory k.left hP.1 hD.1)
    (J : BehrendFantechiConeWitness hP hD k G t₁' t₀)
    {a : ℤ} (V : rationalChowGroup P.X a)
    (degree : a = t + (t₀ : ℤ) - t₁')
    (product : rationalChowReindex (X := P.X) degree.symm
      (behrendFantechiVirtualClass hP hD k G J) = V) :
    ∀ {Z : Over (Spec (CommRingCat.of ℂ))} {δ : ℕ}
      (hZ : IsSeparatedDMFiniteType (schemeOverStack Z))
      (hT : IsSeparatedDMFiniteType (schemeOverStack sq(Z)))
      (_smooth : SmoothAlgebraicStackOfDimension (schemeOverStack Z) δ)
      (hS : IsAlgebraicStack (schemeStack (Spec (CommRingCat.of ℂ))))
      (test : StackOver.Hom P (schemeOverStack sq(Z)))
      (diag : StackOver.Hom (schemeOverStack Z) (schemeOverStack sq(Z)))
      (_ : diag.left = schemeStackMap (pullback.lift (𝟙 Z.left) (𝟙 Z.left) rfl))
      (reg : IsStackRegularClosedImmersionOfCodimension δ diag.left),
    let Q₀ := StackOver.twoFibreProduct test diag
    let hQ₀ : IsSeparatedDMFiniteType Q₀ := twoFibreProduct_dmFiniteType hZ hT hP diag test
    ∀ {Q : StackOver S₀} (hQ : IsSeparatedDMFiniteType Q) (w : StackOver.Hom Q Q₀)
      (ho : representableOpenImmersion Q₀.X.toSchPseudofunctor Q.X.toSchPseudofunctor w.left),
    let g : StackInGroupoids.Hom Q.X P.X := w.left.vcomp (StackOver.twoFibreProductFst test diag).left
    let u : StackInGroupoids.Hom Q.X (schemeStack Z.left) := w.left.vcomp (StackOver.twoFibreProductSnd test diag).left
    let z : StackInGroupoids.Hom (schemeStack Z.left) (schemeStack (Spec (CommRingCat.of ℂ))) :=
      schemeStackMap Z.hom
    let t₁ : StackInGroupoids.Hom P.X (schemeStack Z.left) :=
      test.left.vcomp (schemeStackMap (pullback.fst Z.hom Z.hom))
    let t₂ : StackInGroupoids.Hom P.X (schemeStack Z.left) :=
      test.left.vcomp (schemeStackMap (pullback.snd Z.hom Z.hom))
    ∀ (q : StackOver.Hom Q D)
      (_ : q.left = g.vcomp k.left)
      {M : DerivedCategory (DifferentialStackModules Q.X)}
      (P₀ : RelativeDmCotangentPresentation q.left)
      (ψ₀ : M ⟶ P₀.cotangentObject hQ.1 hD.1)
      (_hiso : IsIso ((homologyFunctor _ 0).map ψ₀))
      (_hepi : Epi ((homologyFunctor _ (-1)).map ψ₀))
      (ε₁ : Cell(Q.X, schemeStack Z.left; g.vcomp t₁, u))
      (ε₂ : Cell(Q.X, schemeStack Z.left; g.vcomp t₂, u))
      (d₁ : Cell(P.X, schemeStack (Spec (CommRingCat.of ℂ)); t₁.vcomp z, k.left.vcomp D.toBase))
      (d₂ : Cell(P.X, schemeStack (Spec (CommRingCat.of ℂ)); t₂.vcomp z, k.left.vcomp D.toBase))
      (pres : RelativeDmCotangentPresentation z) (Ω : Mod[schemeStack Z.left])
      (_ : SheafOfModules.isFiniteLocallyFree
        (ringCatSheaf (structureSheafCommRing (schemeStack Z.left).toSchPseudofunctor)) Ω)
      (_hc : EtaleModuleHasRank ((SheafOfModules.restrictScalars.{1}
        (structureSheafComparison Q.X).inv).obj (dmModulePullbackObj (SDM Z.left) hQ.1 u Ω)) δ)
      (φ : (deg(schemeStack Z.left,0)).obj Ω ≅ pres.cotangentObject (SDM Z.left) hS)
      (tri : CoincidenceTriangle hQ.1 hS G M t₁ t₂ z D.toBase
        g u ε₁ ε₂ d₁ d₂ pres φ)
      (_ : ∀ dQ : Cell(Q.X, schemeStack (Spec (CommRingCat.of ℂ)); u.vcomp z, q.left.vcomp D.toBase),
        single(u,(SDM Z.left),hQ.1,0,Ω) ≫ (tri.ω₂ ≫ tri.j) ≫ ψ₀ =
          (dmStackDerivedPullback u (SDM Z.left) hQ.1).map φ.hom ≫
            (RelativeDmCotangentDescent (SDM Z.left) hQ.1 hS hD.1 z q.left u D.toBase dQ pres
              P₀).val)
      (_ξ : GeometricPoint Q.X) (hpt : SmoothAlgebraicStackOfDimension pt₀ 0)
      (p : StackOver.Hom Q pt₀) (hf : p.left = q.left.vcomp D.toBase)
      {m₁ m₀ : ℕ}
      (E₀ : RelativePerfectObstructionTheory (X := Q.X) (Y := schemeStack S₀) p.left hQ.1 hpt.1)
      (_HE : BehrendFantechiConeWitness hQ hpt p E₀ m₁ m₀)
      (T : StackCotangentTransitivityForComposite (X := Q.X) (B := D.X) (S := schemeStack S₀)
        q.left D.toBase hQ.1 hD.1 hpt.1 P₀ (hf ▸ E₀.presentation))
      {α₀ : DerivedCategory.Q.obj E₀.resolution ⟶ M}
      {δ₀ : T.pullback⟦(1 : ℤ)⟧ ⟶ (DerivedCategory.Q.obj E₀.resolution)⟦(1 : ℤ)⟧}
      (_src : Triangle.mk α₀ (ψ₀ ≫ T.transitivity) δ₀ ∈ distTriang _)
      {Z₀ : StackOver S₀} (hZ₀ : IsSeparatedDMFiniteType Z₀)
      (p₀ : StackOver.Hom Z₀ pt₀) (f₀ : StackOver.Hom Q Z₀)
      (N : Type) [Fintype N] {V₀ : Scheme.{0}} (v₀ : StackInGroupoids.Hom (schemeStack V₀) Z₀.X)
      (_hv : IsRepresentableWith (HoldsViaSome @Etale) v₀)
      (_hs : IsRepresentableWith (HoldsViaSome @Surjective) v₀)
      (rep : SpaceRep f₀.left v₀)
      (_split : Nonempty (Over.mk (yoneda.map (Sigma.desc fun _ : N => 𝟙 V₀)) ≅ Over.mk rep.toBase))
      (e₀ : (f₀.left ≫ p₀.left : Q.X.toSchPseudofunctor ⟶ (schemeStack S₀).toSchPseudofunctor) ≅
        p.left ≫ (𝟙 (schemeStack S₀) : StackInGroupoids.Hom (schemeStack S₀) (schemeStack S₀)))
      (F₀ : RelativePerfectObstructionTheory (X := Z₀.X) (Y := schemeStack S₀) p₀.left hZ₀.1 hpt.1)
      (HF : BehrendFantechiConeWitness hZ₀ hpt p₀ F₀ m₁ m₀)
      (_comp : F₀.IsBaseChangeCompatible E₀ f₀.left (𝟙 (schemeStack S₀)) e₀)
      (flat : IsFlatMorphismDMStacks f₀.left) (pure : IsPureRelativeDimensionDMStacks f₀.left 0),
      let dim := 0 + (m₀ : ℤ) - m₁
      ∃ hk : a - δ = dim,
        rationalChowReindex (X := Q.X) hk (openChowRestriction hQ hQ₀ w ho _
          (refinedGysin hZ hT hP diag test δ reg a V)) =
          rationalChowReindex (X := Q.X) (Int.add_zero dim)
            (rationalChowFlatPullback hQ hZ₀ f₀ flat 0 pure dim (behrendFantechiVirtualClass hZ₀ hpt p₀ F₀ HF)) := by
  intro Z δ hZ hT smooth hS test diag hdiag reg Q₀ hQ₀ Q hQ w ho g u' z t₁ t₂
    q hq M P₀ ψ₀ hiso hepi ε₁ ε₂ d₁ d₂ pres Ω hΩ hc φ tri node ξ hpt p hf m₁ m₀ E₀ HE T α₀ δ₀ src
    Z₀ hZ₀ p₀ f₀ N _ V₀ v₀ hv hs rep split e₀ F₀ HF comp flat pure dim

  obtain ⟨E',j₀,hp,hm,ranks⟩ := bigJFixed_coincidence_theory tri hΩ J.geometry.ranks hc
    P₀ ψ₀ hiso hepi
  obtain ⟨hE'⟩ := relativeBehrendFantechiConePresentation hQ hD q E'
    (RelativePerfectObstructionTheory.coneHypotheses_of_hasRanks hQ hD q E' ranks)
  obtain ⟨tri',hn'⟩ := bigJFixed_coincidence_node tri P₀ ψ₀ node E' j₀ hp hm
  obtain ⟨hd,cl⟩ := bigJFixed_matched_class hQ ξ hpt hD p q hf E₀ HE P₀ T ψ₀ src
    E' hE' j₀ hp hm hZ₀ p₀ f₀ N v₀ hv hs rep split e₀ F₀ HF comp flat pure
  have shift := congrArg (fun w : ℤ => w - δ) degree
  have eq : t + (t₀ : ℤ) - t₁' - δ = t + (t₀ : ℤ) - ((t₁'+δ : ℕ) : ℤ) := by omega
  have matched := bigJFixed_open_diagonal hP hZ hT hD smooth hS k test diag hdiag reg G J
    hQ w ho q hq E' hE' ε₁ ε₂ d₁ d₂ pres Ω hΩ φ tri' hn' eq
  refine ⟨(shift.trans eq).trans hd, ?_⟩
  rw [← product, refinedGysin_reindex hZ hT hP diag test δ reg degree.symm shift.symm,
    openChowRestriction_reindex, rationalChowReindex_trans_apply, ← cl, ← matched,
    rationalChowReindex_trans_apply]

end HodgeAtoms.Stack
