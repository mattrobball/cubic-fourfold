module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.assembly_evaluation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.projector_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.split_theory
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.open_retract
public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj
open HodgeAtoms.QRR

namespace HodgeAtoms.BigJAssembly
open HodgeAtoms.Stack

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "T'" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
open AlgebraicTopology.Singular Opposite TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms

local notation "Laur" => LaurentPolynomial ℂ
local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "G(" k "," r ")" => splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))
local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b
local notation "pt₀" => (⟨schemeStack S₀, 𝟙 (schemeStack S₀).toSchPseudofunctor⟩ : StackOver S₀)

/-- The descent data of a component with the actual fixed theory, together with the theory of every
finite cover of it which splits on an étale atlas: that theory is the weight zero summand of the pullback
of the equivariant complex along any map isomorphic to the composite through the component. -/
theorem ComponentEvaluation.joint
    {F : FppfSliceStack (Spec (CommRingCat.of ℂ))} {hF : IsSeparatedDMFiniteType (OnBase F)}
    {X : FppfSliceStack (Spec (CommRingCat.of ℂ))}
    {hX : IsDeligneMumford (OnBase X).X}
    {hS : IsAlgebraicStack (schemeStack (Spec (CommRingCat.of ℂ)))}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj (T')) X.val}
    {actStrict : StrictSliceGroupAction (T') X.val}
    {act : DmStackGroupAction (G := (T').X) (OnBase X).X (OnBase X).toBase}
    {hTX : IsDeligneMumford (groupSchemeActionProduct (T').X (OnBase X)).X}
    {hTTX : IsDeligneMumford (tripDom (G := (T').X) (OnBase X).toBase)}
    {α : (trivialCoherentAction (yonedaGrp.obj (T')) F.val).action ⟶ A.action}
    {D : RelativeDmCotangentPresentation (OnBase X).toBase}
    {K : DerivedCategory (DifferentialStackModules (OnBase X).X)} {φ : K ⟶ D.cotangentObject hX hS}
    (L : EquivariantActionGroupoidDescent (Spec (CommRingCat.of ℂ)) (T').X hX act K hTX
      (smallEtaleHasDerivedCategory _) hTTX (smallEtaleHasDerivedCategory _))
    {x : LocalizedEquivariantChow (trivialEquivariantDMStack F hF 1)}
    (hx : CoherentFixedComponentContribution 1 F hF X rfl hX hS A actStrict act hTX α D φ
      L.descentIso (trivialEquivariantDMStack F hF 1) x)
    (hproper : dmFiniteTypeProperStacks.IsProperStack (OnBase F))
    {M : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of ℂ)))}
    (π : StackOver.Hom (OnBase F) (StackOver.ofAlgSpace M))
    (hc : coarseModuliSpaceDMStack (OnBase F) hF.1 hF.2.1 hF.2.2 M.left π.left)
    (coeff : Localization (equivariantChowDenominators.{0} 1) →+* Laur)
    (p : Polynomial (OrdinaryCohomologyRing (complexAlgebraicSpaceRealization.obj M) ℂ))
    (cap : Module.End (Localization (equivariantChowDenominators.{0} 1))
      (LocalizedEquivariantChow (trivialEquivariantDMStack F hF 1)))
    {R : StackOver S₀} {c : ConnectedComponents (StackPoints R.X)}
    (inc : StackOver.Hom (OnBase F) R) (hi : IsStackConnectedComponentInclusion inc.left c)
    {f : Fixed R c} (h : ComponentEvaluation L hx hproper π hc coeff p cap inc hi f) :
    let i := (coherentActionUnderlyingMap (T') F (trivialCoherentAction (yonedaGrp.obj (T')) F.val) X A α).left
    let N := (dmStackDerivedPullback i hX hF.1).obj K
    ∃ (θ : Cell((groupSchemeActionProduct (T').X (OnBase X)).X, (OnBase X).X;
        (coherentActionMorphism A).left, act.smul))
      (_ : IsStrictCoherentActionComparison A actStrict act.smul θ)
      (desc : EquivariantActionGroupoidDescent (Spec (CommRingCat.of ℂ)) (G(ℂ,1)).X hF.1
        (trivialDmStackGroupAction (G(ℂ,1)) F) N
        (groupSchemeActionProduct_isDeligneMumford (G(ℂ,1)) (OnBase F) hF.1)
        (smallEtaleHasDerivedCategory _)
        (groupSchemeActionTriple_isDeligneMumford (G(ℂ,1)) (OnBase F) hF.1)
        (smallEtaleHasDerivedCategory _))
      (_ : IsChangeGroupDescent (G := G(ℂ,1)) (splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))).hom.hom.hom F X
        (coherentActionUnderlyingMap (T') F
          (trivialCoherentAction (yonedaGrp.obj (T')) F.val) X A α) act
        (coherentFixingCell (T') F X A α) θ hX hF.1 hTX
        (groupSchemeActionProduct_isDeligneMumford (G(ℂ,1)) (OnBase F) hF.1) K
        L.descentIso desc.descentIso),
    ∀ {B D₀ : StackOver S₀} {t : ℤ} (hB : IsSeparatedDMFiniteType B)
      (hD : SmoothAlgebraicStackOfDimension D₀ t) (w : StackOver.Hom B (OnBase F))
      (f₀ : StackOver.Hom B f.Z) (_ : HEq w f₀)
      (I : Type) [Fintype I] {V : Scheme.{0}} (v : StackInGroupoids.Hom (schemeStack V) f.Z.X)
      (_ : IsRepresentableWith (HoldsViaSome @Etale) v)
      (_ : IsRepresentableWith (HoldsViaSome @Surjective) v)
      (Sp : SpaceRep f₀.left v)
      (_ : Nonempty (Over.mk (yoneda.map (Sigma.desc fun _ : I => 𝟙 V)) ≅ Over.mk Sp.toBase))
      (q : StackOver.Hom B D₀) (a : SmoothAtlas D₀.X.toSchPseudofunctor),
    let P₀ := RelativeDmCotangentPresentation.ofSmoothAtlas (f := (q.left)) hB.1 hD.1 a
    ∃ (p₁ : StackOver.Hom B pt₀) (hf : p₁.left = q.left.vcomp D₀.toBase)
      (E : RelativePerfectObstructionTheory (X := B.X) (Y := schemeStack S₀) p₁.left hB.1 f.hA.1)
      (_ : BehrendFantechiConeWitness hB f.hA p₁ E f.r₁ f.r₀)
      (_ : StackCotangentTransitivityForComposite (X := B.X) (B := D₀.X) (S := schemeStack S₀)
        q.left D₀.toBase hB.1 hD.1 f.hA.1 P₀ (hf ▸ E.presentation))
      (e₀ : (f₀.left ≫ (StackOver.Hom.mk' f.Z.toBase (fun _ _ => rfl) : StackOver.Hom f.Z pt₀).left :
          B.X.toSchPseudofunctor ⟶ (schemeStack S₀).toSchPseudofunctor) ≅
        p₁.left ≫ (𝟙 (schemeStack S₀) : StackInGroupoids.Hom (schemeStack S₀) (schemeStack S₀))),
      f.H.IsBaseChangeCompatible E f₀.left (𝟙 (schemeStack S₀)) e₀ ∧
      E.presentation.base = schemeStackSmoothAtlas S₀ ∧
      ∀ (x' : B.X.toSchPseudofunctor ⟶ (OnBase X).X.toSchPseudofunctor) (c : (w.left ≫ i : B.X.toSchPseudofunctor ⟶ (OnBase X).X.toSchPseudofunctor) ≅ x')
        (t : (x' ≫ (OnBase X).toBase :
          B.X.toSchPseudofunctor ⟶ (schemeStack S₀).toSchPseudofunctor) ≅
          p₁.left ≫ 𝟙 (schemeStack S₀).toSchPseudofunctor),
        let H := dmStackDerivedPullback x' hX hB.1
        let cmp := (dmEtaleDerivedTriangleComparison i w.left x' c hF.1 hX hB.1).app K
        ∃ Rt : Retract (C := DerivedCategory (DifferentialStackModules B.X))
            (DerivedCategory.Q.obj E.resolution) (H.obj K),
          Rt.r ≫ Rt.i = cmp.inv ≫ (dmStackDerivedPullback w.left hF.1 hB.1).map
            (derivedWeightProjector 1 F hF.1 N desc 1) ≫ cmp.hom ∧
          E.morphism = Rt.i ≫ H.map φ ≫
            (RelativeDmCotangentDescent hX hB.1 f.hA.1 f.hA.1 (OnBase X).toBase p₁.left
              x' (𝟙 (schemeStack S₀).toSchPseudofunctor) t D E.presentation).val := by
  cases h with
  | mk θ hθ desc hdesc hA cell C W P h₀ h₁ r₁ r₀ H d hd q₁ corr v' hq hcorr hv' =>
  intro i N
  refine ⟨θ,hθ,desc,hdesc,?_⟩
  intro B D₀ t hB hD w f₀ hw I _ V v hv hs Sp hSp q a P₀
  obtain rfl := eq_of_heq hw
  obtain ⟨p',hf,E,HE,Tr,e₀,comp,hbase⟩ := bigJFixed_split_theory hB hD hA hF
    (StackOver.Hom.mk' (OnBase F).toBase (fun _ _ => rfl)) w _ H I v hv hs Sp hSp q a
  refine ⟨p',hf,E,HE,Tr,e₀,comp,hbase,fun x' c t => ?_⟩
  have tG : ((w.left ≫ i) ≫ (OnBase X).toBase :
      B.X.toSchPseudofunctor ⟶ (schemeStack S₀).toSchPseudofunctor) ≅
      p'.left ≫ 𝟙 (schemeStack S₀).toSchPseudofunctor :=
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) c _ ≪≫ t
  obtain ⟨Rt,hRt,hE⟩ := bigJFixed_open_retract (𝟙 (schemeStack S₀).toSchPseudofunctor) hB hA p' hF
    (StackOver.Hom.mk' (OnBase F).toBase (fun _ _ => rfl)) w e₀ hX i cell tG D φ W P C E h₀ h₁ comp
  obtain ⟨Rx,hRx,hi⟩ := bigJFixed_retract_along i w.left x' c hX hF.1 hB.1 K _ Rt hRt
  refine ⟨Rx,hRx,hE.trans ((congrArg (fun q => Rt.i ≫ q) (bigJFixed_descent_along hX hB.1 hA.1 c
    D E.presentation tG t φ)).trans ?_)⟩
  exact (Category.assoc _ _ _).symm.trans (congrArg (fun q => q ≫ _) hi.symm)

end HodgeAtoms.BigJAssembly
