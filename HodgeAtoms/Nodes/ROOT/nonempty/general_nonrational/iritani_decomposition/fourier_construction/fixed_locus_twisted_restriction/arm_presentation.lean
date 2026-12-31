module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_absolute
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.component_absolute
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_cycles
public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj
namespace HodgeAtoms.Stack
open HodgeAtoms.EquivariantFixedComponentData
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
variable {k : Type} [Field k] {r : ℕ}
local infixr:80 " ⋆ᵥ " => Pseudofunctor.StrongTrans.vcomp
variable {T : Grp (Over (Spec (CommRingCat.of k)))} {M : StackOver (Spec (CommRingCat.of k))} {F : FppfSliceStack (Spec (CommRingCat.of k))}
variable (hM : IsDeligneMumford M.X) (hF : IsDeligneMumford ((StackOver.ofSlice F.val F.property.1 F.property.2)).X)
    {act : DmStackGroupAction (G := T.X) M.X M.toBase}
    {baseAct : DmStackGroupAction (G := T.X) (((⟨schemeStack (Spec (CommRingCat.of k)), 𝟙 (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor⟩ : StackOver (Spec (CommRingCat.of k))))).X (((⟨schemeStack (Spec (CommRingCat.of k)), 𝟙 (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor⟩ : StackOver (Spec (CommRingCat.of k))))).toBase}
    (m : EquivariantDmStackMorphism M.X (((⟨schemeStack (Spec (CommRingCat.of k)), 𝟙 (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor⟩ : StackOver (Spec (CommRingCat.of k))))).X M.toBase (((⟨schemeStack (Spec (CommRingCat.of k)), 𝟙 (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor⟩ : StackOver (Spec (CommRingCat.of k))))).toBase M.toBase act baseAct)
    (hbase : baseAct.smul = groupSchemeActionProjectionPseudofunctor T.X ((⟨schemeStack (Spec (CommRingCat.of k)), 𝟙 (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor⟩ : StackOver (Spec (CommRingCat.of k)))))
    {flat : Flat T.X.hom}
    (E : EquivariantPerfectObstructionTheory (X := M) (Y := ((⟨schemeStack (Spec (CommRingCat.of k)), 𝟙 (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor⟩ : StackOver (Spec (CommRingCat.of k))))) m hM ((schemeStack_isDeligneMumford (Spec (CommRingCat.of k)))).isAlgebraicStack
      (groupSchemeActionProduct_isDeligneMumford T M hM)
      (groupSchemeActionProduct_isDeligneMumford T ((⟨schemeStack (Spec (CommRingCat.of k)), 𝟙 (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor⟩ : StackOver (Spec (CommRingCat.of k)))) (schemeStack_isDeligneMumford (Spec (CommRingCat.of k)))).isAlgebraicStack flat)
    (i : StackOver.Hom (StackOver.ofSlice F.val F.property.1 F.property.2) M) (C : RelativeDmCotangentPresentation ((StackOver.ofSlice F.val F.property.1 F.property.2)).toBase)
    {ρ : ((splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r)))).X ⟶ T.X}
variable (desc : EquivariantActionGroupoidDescent (Spec (CommRingCat.of k)) ((splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r)))).X hF (trivialDmStackGroupAction (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))) F) ((dmStackDerivedPullback (X := M.X) (X' := ((StackOver.ofSlice F.val F.property.1 F.property.2)).X) i.left hM hF).obj (DerivedCategory.Q.obj E.underlying.resolution))
      (groupSchemeActionProduct_isDeligneMumford (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))) (StackOver.ofSlice F.val F.property.1 F.property.2) hF) (smallEtaleHasDerivedCategory _)
      (groupSchemeActionTriple_isDeligneMumford (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))) (StackOver.ofSlice F.val F.property.1 F.property.2) hF) (smallEtaleHasDerivedCategory _))
    (hres : IsRestrictedActionGroupoidIso (F := ((StackOver.ofSlice F.val F.property.1 F.property.2)).X) (X := M.X) (TF := (groupSchemeActionProduct ((splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r)))).X (StackOver.ofSlice F.val F.property.1 F.property.2)).X) (TX := (groupSchemeActionProduct T.X M).X) i.left (schemeStackMap ρ.left)
      (actFst (G := T.X) M.toBase) (actFst (G := ((splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r)))).X) ((StackOver.ofSlice F.val F.property.1 F.property.2)).toBase) (groupSchemeActionProjectionPseudofunctor T.X M) act.smul (groupSchemeActionProjectionPseudofunctor ((splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r)))).X (StackOver.ofSlice F.val F.property.1 F.property.2)) ((trivialDmStackGroupAction (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))) F)).smul
      hM hF (groupSchemeActionProduct_isDeligneMumford T M hM)
      (groupSchemeActionProduct_isDeligneMumford (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))) (StackOver.ofSlice F.val F.property.1 F.property.2) hF) (DerivedCategory.Q.obj E.underlying.resolution) E.sourceDescent.descentIso desc.descentIso)
local notation "S₀" => Spec (CommRingCat.of k)
local notation "WTor" => splitTorusOver S₀ (ULift.{0} (Fin r))
local notation "Base" => (⟨schemeStack S₀, 𝟙 (schemeStack S₀).toSchPseudofunctor⟩ : StackOver S₀)
local notation "Z" => StackOver.ofSlice F.val F.property.1 F.property.2
local notation "π" => groupSchemeActionProjectionPseudofunctor T.X M
local notation "π₀" => groupSchemeActionProjectionPseudofunctor (WTor).X Z
local notation "act₀" => trivialDmStackGroupAction WTor F
local notation "h₀" => schemeStack_isDeligneMumford S₀
local notation "K₀" => DerivedCategory.Q.obj E.underlying.resolution
local notation "J₀" => (dmStackDerivedPullback (X := M.X) (X' := (Z).X) i.left hM hF).obj K₀
include hbase hres
/-- For every presentation of the fixed arm over the point the absolute
weight-zero obstruction arrow realizes the same virtual class. -/
theorem bigJFixed_arm_presentation
    (hZ : IsSeparatedDMFiniteType Z)
    (hB : SmoothAlgebraicStackOfDimension Base 0)
    (cell : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (Z).X.toSchPseudofunctor) (G := (Base).X.toSchPseudofunctor))
      (i.left ⋆ᵥ M.toBase) ((Z).toBase ⋆ᵥ (Base).toBase))
    (W : SplitTorusWeightSummandsObjData r F hF J₀ desc)
    (P : GlobalTwoTermPresentation (Z).X hF (W.summand 1)) :
    let z : StackOver.Hom Z Base := StackOver.Hom.mk' (Z).toBase (fun _ _ => rfl)
    let φ₀ := fixedFullObstructionWeightZeroMorphism (hX := hM) (hS := hB.1) (hB := hB.1)
      i.left (Base).toBase cell E.underlying.presentation C E.underlying.morphism W
    ∀ (h₀' : IsIso ((DerivedCategory.homologyFunctor _ 0).map φ₀))
      (h₁ : Epi ((DerivedCategory.homologyFunctor _ (-1)).map φ₀))
      {r₁ r₀ : ℕ}
      (H : BehrendFantechiConeWitness hZ hB z
        (@relativeObstructionTheoryOfTwoTermMorphism _ _ _ hF hB.1 C _ P φ₀ h₀' h₁) r₁ r₀)
      (K : RelativeDmCotangentPresentation (Z).toBase),
    ∃ (A : RelativePerfectObstructionTheory (X := (Z).X) (Y := schemeStack S₀) z.left hF hB.1)
      (HA : BehrendFantechiConeWitness hZ hB z A r₁ r₀)
      (R : Retract (DerivedCategory.Q.obj A.resolution) J₀),
      A.presentation = K ∧
      behrendFantechiVirtualClass hZ hB z A HA = behrendFantechiVirtualClass hZ hB z _ H ∧
      R.r ≫ R.i = derivedWeightProjector r F hF J₀ desc 1 ∧
      let φ := (dmStackDerivedPullback i.left hM hF).map E.underlying.morphism ≫
        (RelativeDmCotangentDescent hM hF hB.1 hB.1 M.toBase z.left i.left (𝟙 _) cell
          E.underlying.presentation A.presentation).val
      A.morphism = R.i ≫ φ ∧ R.r ≫ R.i ≫ φ = φ := by
  intro z φ₀ hzero hone r₁ r₀ H K
  exact bigJFixed_component_absolute (Base).toBase hZ hB z K hM i.left cell E.underlying.presentation
    E.underlying.morphism (proj := derivedWeightProjector r F hF J₀ desc) W P C _ rfl
    (bigJFixed_fixed_absolute (ρ := ρ) hM hF m hbase E i C desc hres cell) hzero hone H
end HodgeAtoms.Stack
