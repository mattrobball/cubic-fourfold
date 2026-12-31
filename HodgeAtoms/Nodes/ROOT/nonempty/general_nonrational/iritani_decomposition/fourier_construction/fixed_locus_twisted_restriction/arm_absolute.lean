module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_evaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_presentation
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.changed_presentation
public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "T(" k "," r ")" => TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))
local notation "G(" k "," r ")" => splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))
local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b


local notation "T'" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

open TauCeti.AlgebraicGeometry.Spaces
local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "pt₀" => (⟨schemeStack S₀, 𝟙 (schemeStack S₀).toSchPseudofunctor⟩ : StackOver S₀)
local notation "out(" F ")" => (StackOver.Hom.mk' (OnBase F).toBase (fun _ _ => rfl) :
  StackOver.Hom (OnBase F) pt₀)

/-- The arm comparison supplies the restricted descent and a splitting
over any fixed presentation with the original virtual class. -/
theorem BigJAssembly.ArmComparison.absolute
    {F : FppfSliceStack (Spec (CommRingCat.of ℂ))} {hF : IsSeparatedDMFiniteType (OnBase F)}
    {X : FppfSliceStack (Spec (CommRingCat.of ℂ))}
    {hX : IsDeligneMumford (OnBase X).X}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj (T(ℂ,1))) X.val}
    {actStrict : StrictSliceGroupAction (T(ℂ,1)) X.val}
    {act : DmStackGroupAction (G := (T(ℂ,1)).X) (OnBase X).X (OnBase X).toBase}
    {hTX : IsDeligneMumford (groupSchemeActionProduct (T(ℂ,1)).X (OnBase X)).X}
    {α : (trivialCoherentAction (yonedaGrp.obj (T(ℂ,1))) F.val).action ⟶ A.action}
    {actS : DmStackGroupAction (G := (T').X) (pt₀).X (pt₀).toBase}
    (hb : actS.smul = groupSchemeActionProjectionPseudofunctor (T').X pt₀)
    {mu : EquivariantDmStackMorphism (OnBase X).X (pt₀).X (OnBase X).toBase (pt₀).toBase
      (OnBase X).toBase act actS}
    {flat : Flat (T').X.hom}
    (E : EquivariantPerfectObstructionTheory (X := OnBase X) (Y := pt₀) mu hX
      (schemeStack_isDeligneMumford S₀).isAlgebraicStack hTX
      (groupSchemeActionProduct_isDeligneMumford T' pt₀ (schemeStack_isDeligneMumford S₀)).isAlgebraicStack flat)
    {x : LocalizedEquivariantChow (trivialEquivariantDMStack F hF 1)}
    [ConnectedSpace (StackPoints (OnBase F).X)]
    (h : CoherentFixedComponentContribution 1 F hF X rfl hX (schemeStack_isDeligneMumford S₀).isAlgebraicStack A actStrict act hTX α
      E.underlying.presentation E.underlying.morphism
      E.sourceDescent.descentIso (trivialEquivariantDMStack F hF 1) x)
    (σ : T' ⟶ T')
    {m : ℕ} (M₀ : Fin (m+1) → StackFiniteLocallyFreeModule
        (stackActionQuotient T' F (trivialCoherentAction (yonedaGrp.obj T') F.val)).X)
    {ar : BigJAssembly.Arm F hF m} (p : BigJAssembly.ArmComparison E.sourceDescent h σ M₀ ar) :
    let K : DerivedCategory (DifferentialStackModules (OnBase X).X) := DerivedCategory.Q.obj E.underlying.resolution
    ∃ θ : Cell((groupSchemeActionProduct (T(ℂ,1)).X (OnBase X)).X, (OnBase X).X;
        (coherentActionMorphism A).left, act.smul),
      IsStrictCoherentActionComparison A actStrict act.smul θ ∧
      ∃ desc : EquivariantActionGroupoidDescent (Spec (CommRingCat.of ℂ)) (G(ℂ,1)).X hF.1
        (trivialDmStackGroupAction (G(ℂ,1)) F)
        ((dmStackDerivedPullback (coherentActionUnderlyingMap (T(ℂ,1)) F
          (trivialCoherentAction (yonedaGrp.obj (T(ℂ,1))) F.val) X A α).left hX hF.1).obj K)
        (groupSchemeActionProduct_isDeligneMumford (G(ℂ,1)) (OnBase F) hF.1)
        (smallEtaleHasDerivedCategory _)
        (groupSchemeActionTriple_isDeligneMumford (G(ℂ,1)) (OnBase F) hF.1)
        (smallEtaleHasDerivedCategory _),
      IsChangeGroupDescent (G := G(ℂ,1)) (splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))).hom.hom.hom F X
        (coherentActionUnderlyingMap (T(ℂ,1)) F
          (trivialCoherentAction (yonedaGrp.obj (T(ℂ,1))) F.val) X A α) act
        (coherentFixingCell (T(ℂ,1)) F X A α) θ hX hF.1 hTX
        (groupSchemeActionProduct_isDeligneMumford (G(ℂ,1)) (OnBase F) hF.1) K
        E.sourceDescent.descentIso desc.descentIso ∧
      let i := coherentActionUnderlyingMap T' F (trivialCoherentAction (yonedaGrp.obj T') F.val) X A α
      ∀ z : StackOver.Hom (OnBase F) pt₀,
      ∃ (cell : (i.left ≫ (out(X)).left : (OnBase F).X.toSchPseudofunctor ⟶ (pt₀).X.toSchPseudofunctor) ≅
          z.left ≫ (pt₀).toBase),
      ∀ D : RelativeDmCotangentPresentation z.left,
      ∃ (B : RelativePerfectObstructionTheory (X := (OnBase F).X) (Y := schemeStack S₀)
          z.left hF.1 ar.hA.1)
        (H : BehrendFantechiConeWitness hF ar.hA z B ar.r₁ ar.r₀)
        (R : Retract (DerivedCategory.Q.obj B.resolution : DerivedCategory (DifferentialStackModules (OnBase F).X)) ((dmStackDerivedPullback i.left hX hF.1).obj K)),
        B.presentation = D ∧
        behrendFantechiVirtualClass hF ar.hA z B H =
          behrendFantechiVirtualClass hF ar.hA out(F) ar.O ar.H ∧
        R.r ≫ R.i = derivedWeightProjector 1 F hF.1 _ desc 1 ∧
        let φ := (dmStackDerivedPullback i.left hX hF.1).map E.underlying.morphism ≫
          (RelativeDmCotangentDescent hX hF.1 ar.hA.1 ar.hA.1 (OnBase X).toBase z.left i.left
            (𝟙 _) cell E.underlying.presentation B.presentation).val
        B.morphism = R.i ≫ φ ∧ R.r ≫ R.i ≫ φ = φ := by
  intro K
  have u := p.witness
  refine u.elim fun θ u => ?_
  have hθ := u.1
  have u := u.2
  refine u.elim fun desc u => ?_
  have hdesc := u.1
  have u := u.2
  refine u.elim fun hA u => ?_
  refine u.elim fun cell u => ?_
  refine u.elim fun C u => ?_
  refine u.elim fun W u => ?_
  refine u.elim fun P u => ?_
  refine u.elim fun h₀ u => ?_
  refine u.elim fun h₁ u => ?_
  refine u.elim fun r₁ u => ?_
  refine u.elim fun r₀ u => ?_
  refine u.elim fun H u => ?_
  refine u.elim fun d u => ?_
  refine u.elim fun hd u => ?_
  refine u.elim fun corr u => ?_
  have u := u.2
  have u := u.2
  refine u.elim fun V u => ?_
  have u := u.2
  refine u.elim fun B u => ?_
  refine u.elim fun ρ u => ?_
  refine u.elim fun support u => ?_
  have u := u.2
  have u := u.2
  have u := u.2
  have hB := u.1
  have u := u.2
  refine u.elim fun s u => ?_
  have u := u.2
  have u := u.2
  refine u.elim fun R u => ?_
  refine u.elim fun a u => ?_
  refine u.elim fun b u => ?_
  refine u.elim fun κ u => ?_
  have u := u.2
  have u := u.2
  have u := u.2
  have u := u.2
  have u := u.2
  have u := u.2
  have u := u.2
  have u := u.2
  have u := u.2
  refine u.elim fun hlast u => ?_
  refine u.elim fun hone u => ?_
  subst ar
  refine ⟨θ,hθ,desc,hdesc,?_⟩
  intro i z
  have hz : z = out(F) := by
    apply Over.OverMorphism.ext
    exact (Category.comp_id z.left).symm.trans (Over.w z)
  subst z
  refine ⟨cell,?_⟩
  intro D
  exact bigJFixed_arm_presentation (M := OnBase X) (F := F) (T := T') (r := 1)
    (ρ := (splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))).hom.hom.hom)
    hX hF.1 mu hb E _ C desc (hdesc.isRestricted _ rfl) hF hA cell W P h₀ h₁ H D

end HodgeAtoms
