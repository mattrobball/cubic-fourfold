module

public import HodgeAtoms.Nodes.Concepts.coherent_fixed_component_contribution.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_arrow.api

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_factor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moving_sequence
public import HodgeAtoms.Nodes.Concepts.is_moving_euler_correction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moving_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.weight_model
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moving_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.restricted_weights
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordinary_geometry
open TauCeti.SheafOfModules (ringCatSheaf)
public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "T(" k "," r ")" => TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))

local notation "Torus" => T(ℂ,1)
local notation "SpecC" => Spec (CommRingCat.of ℂ)
local notation "Pt" => (⟨schemeStack SpecC, 𝟙 (schemeStack SpecC).toSchPseudofunctor⟩ : StackOver SpecC)

/-- The ordinary differential calculation at a fixed inclusion. Both comparison
cells are allowed to vary, since in the application the target is representable. -/
def bigJFixedOrdinaryData
    (F : FppfSliceStack SpecC) (hF : IsSeparatedDMFiniteType (OnBase F))
    (X : StackOver SpecC) (hX : IsDeligneMumford X.X)
    (act : DmStackGroupAction (G := (Torus).X) X.X X.toBase)
    (hTX : IsDeligneMumford (groupSchemeActionProduct (Torus).X X).X)
    (inc : StackOver.Hom (OnBase F) X)
    (D : SmoothProjectiveComplexVariety) {Y : Over (Spec (CommRingCat.of ℂ))} (i : D.over ⟶ Y)
    {Wt : Finset ℤ} (V : Wt → FiniteLocallyFreeSheaf D.scheme)
    (χ : ULift.{0} (Fin 1) →₀ ℤ)
    (f : StackInGroupoids.Hom (OnBase F).X (schemeStack Y.left))
    : Prop :=
  let G := (Torus).X
  let T := splitTorusOver SpecC (ULift.{0} (Fin 1))
  let Z := OnBase F
  let W := groupSchemeActionProduct T.X Z
  let P : StackOver G.left := ⟨(groupSchemeActionProduct G X).X, actFst (G := G) X.toBase⟩
  let Ω := dmBaseDifferentials hX X.toBase
  let Ω' := dmBaseDifferentials hTX P.toBase
  let p : StackInGroupoids.Hom P.X X.X := groupSchemeActionProjectionPseudofunctor G X
  let q : StackInGroupoids.Hom W.X Z.X := groupSchemeActionProjectionPseudofunctor T.X Z
  let B := trivialDmStackGroupAction T F
  let hP := groupSchemeActionProduct_isDeligneMumford T Z hF.1
  let hT := groupSchemeActionTriple_isDeligneMumford T Z hF.1
  let h : StackInGroupoids.Hom W.X P.X :=
    groupSchemeActionProductChangeGroup (splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))).hom.hom.hom Z ≫
      (groupSchemeActionProductMap G inc).left
  let N := (dmModulePullback inc.left hX hF.1).obj Ω
  ∃ (d : (dmModulePullback p hX hTX).obj Ω ≅ Ω')
    (e : (dmModulePullback act.smul hX hTX).obj Ω ≅ Ω'),
    DmRelativeDifferentialOnSections (schemeStack_isDeligneMumford SpecC) hX
      (schemeStack_isDeligneMumford G.left) hTX X.toBase P.toBase p d.hom ∧
    DmRelativeDifferentialOnSections (schemeStack_isDeligneMumford SpecC) hX
      (schemeStack_isDeligneMumford G.left) hTX X.toBase P.toBase act.smul e.hom ∧
    ∀ (c : (q ≫ inc.left : W.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor) ≅ h ≫ p)
      (a : (B.smul ≫ inc.left : W.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor) ≅ h ≫ act.smul)
      (n : DmStackModuleLinearization SpecC T.X hF.1 B hP hT N)
      (qn : SheafOfModules.isQuasicoherent
        (ringCatSheaf (structureSheafCommRing Z.X.toSchPseudofunctor)) N),
      n.lin = fixedModuleDescentIso inc.left h p act.smul q B.smul c a
        hX hF.1 hTX hP Ω (d ≪≫ e.symm) →
      bigJFixedOrdinaryGeometry F hF D i V χ f
        (fun b => Limits.image (moduleWeightProjector 1 F hF.1 N qn n (Multiplicative.ofAdd b)))

seal DerivedCategory.Q in
/-- Compare the images at an arbitrary fixed inclusion and arbitrary pair of cells. -/
theorem bigJFixed_geometry_on
    (F : FppfSliceStack SpecC) (hF : IsSeparatedDMFiniteType (OnBase F))
    (X : StackOver SpecC) (hX : IsDeligneMumford X.X)
    (act : DmStackGroupAction (G := (Torus).X) X.X X.toBase)
    (hTX : IsDeligneMumford (groupSchemeActionProduct (Torus).X X).X)
    (inc : StackOver.Hom (OnBase F) X)
    (D : SmoothProjectiveComplexVariety) {Y : Over (Spec (CommRingCat.of ℂ))} (i : D.over ⟶ Y)
    {Wt : Finset ℤ} (V : Wt → FiniteLocallyFreeSheaf D.scheme)
    (χ : ULift.{0} (Fin 1) →₀ ℤ)
    (f : StackInGroupoids.Hom (OnBase F).X (schemeStack Y.left))
    (base : DmStackGroupAction (G := (Torus).X) (Pt).X (Pt).toBase)
    (m : EquivariantDmStackMorphism X.X (Pt).X X.toBase (Pt).toBase
      X.toBase act base)
    (hGS : IsAlgebraicStack (groupSchemeActionProduct (Torus).X Pt).X) (hflat : Flat (Torus).X.hom)
    (E : EquivariantPerfectObstructionTheory (X := X) (Y := Pt)
      m hX (schemeStack_isDeligneMumford SpecC).isAlgebraicStack hTX hGS hflat)
    (ho : bigJFixedOrdinaryData F hF X hX act hTX inc D i V χ f) :
  let G := (Torus).X
  let T := splitTorusOver SpecC (ULift.{0} (Fin 1))
  let Z := OnBase F
  let W := groupSchemeActionProduct T.X Z
  let P : StackOver G.left := ⟨(groupSchemeActionProduct G X).X, actFst (G := G) X.toBase⟩
  let Ω := dmBaseDifferentials hX X.toBase
  let Ω' := dmBaseDifferentials hTX P.toBase
  let p : StackInGroupoids.Hom P.X X.X := groupSchemeActionProjectionPseudofunctor G X
  let q : StackInGroupoids.Hom W.X Z.X := groupSchemeActionProjectionPseudofunctor T.X Z
  let B := trivialDmStackGroupAction T F
  let hP := groupSchemeActionProduct_isDeligneMumford T Z hF.1
  let hT := groupSchemeActionTriple_isDeligneMumford T Z hF.1
  let h : StackInGroupoids.Hom W.X P.X :=
    groupSchemeActionProductChangeGroup (splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))).hom.hom.hom Z ≫
      (groupSchemeActionProductMap G inc).left
  let K := DerivedCategory.Q.obj E.underlying.resolution
  let L := (dmStackDerivedPullback inc.left hX hF.1).obj K
    ∀ (c : (q ≫ inc.left : W.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor) ≅ h ≫ p)
      (a : (B.smul ≫ inc.left : W.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor) ≅ h ≫ act.smul)
      (desc : EquivariantActionGroupoidDescent SpecC T.X hF.1 B L hP (smallEtaleHasDerivedCategory _)
        hT (smallEtaleHasDerivedCategory _)),
      desc.descentIso = fixedObstructionDescentIso inc.left h p act.smul q B.smul c a
        hX hF.1 hTX hP K E.sourceDescent.descentIso →
      bigJFixedWeightGeometry F hF D i V χ f L desc := by
  intro G T Z W P Ω Ω' p q B hP hT h K L c a desc hdesc
  obtain ⟨d, e, hd, he, hω⟩ := ho
  obtain ⟨n, qn, hn, hw⟩ := bigJFixed_restricted_weights X act base m hX hTX hGS hflat E
    1 F hF.1 inc.left h c a d e hd he desc hdesc
  exact bigJFixed_weight_of_module F hF D i V χ f L desc
    (fun b => Limits.image (moduleWeightProjector 1 F hF.1 _ qn n (Multiplicative.ofAdd b)))
    (fun b => hw (Multiplicative.ofAdd b)) (hω c a n qn hn)

seal DerivedCategory.Q in
/-- Ordinary differential weights suffice for every restriction of the given
equivariant obstruction theory along the prescribed coherent action. -/
theorem bigJFixed_geometry_of_ordinary
    (F : FppfSliceStack (Spec (CommRingCat.of ℂ))) (hF : IsSeparatedDMFiniteType (OnBase F))
    (X : FppfSliceStack (Spec (CommRingCat.of ℂ)))
    (hX : IsDeligneMumford (OnBase X).X)
    (A_coh : CoherentGroupPresheafAction (yonedaGrp.obj (T(ℂ,1))) X.val)
    (actStrict : StrictSliceGroupAction (T(ℂ,1)) X.val)
    (act : DmStackGroupAction (G := (T(ℂ,1)).X) (OnBase X).X (OnBase X).toBase)
    (hTX : IsDeligneMumford (groupSchemeActionProduct (T(ℂ,1)).X (OnBase X)).X)
    (α : (trivialCoherentAction (yonedaGrp.obj (T(ℂ,1))) F.val).action ⟶ A_coh.action)
    (base : DmStackGroupAction (G := (Torus).X) (Pt).X (Pt).toBase)
    (m : EquivariantDmStackMorphism (OnBase X).X (Pt).X (OnBase X).toBase (Pt).toBase
      (OnBase X).toBase act base)
    (hGS : IsAlgebraicStack (groupSchemeActionProduct (Torus).X Pt).X) (hflat : Flat (Torus).X.hom)
    (E : EquivariantPerfectObstructionTheory (X := OnBase X) (Y := Pt)
      m hX (schemeStack_isDeligneMumford SpecC).isAlgebraicStack hTX hGS hflat)
    (D : SmoothProjectiveComplexVariety) {Y : Over (Spec (CommRingCat.of ℂ))} (i : D.over ⟶ Y)
    {Wt : Finset ℤ} (V : Wt → FiniteLocallyFreeSheaf D.scheme)
    (χ : ULift.{0} (Fin 1) →₀ ℤ)
    (f : StackInGroupoids.Hom (OnBase F).X (schemeStack Y.left))
    (ho : bigJFixedOrdinaryData F hF (OnBase X) hX act hTX
      (coherentActionUnderlyingMap Torus F (trivialCoherentAction (yonedaGrp.obj Torus) F.val)
        X A_coh α) D i V χ f) :
    bigJFixedMovingData 1 F hF X hX A_coh actStrict act hTX α
      (K := DerivedCategory.Q.obj E.underlying.resolution) E.sourceDescent.descentIso
      (bigJFixedWeightGeometry F hF D i V χ f) := by
  unfold bigJFixedMovingData
  intro pasteBefore pasteAfter S Z M T G B inc cmp vert c j h p pTZ q actF hP hT hc hj before uCell
    mCell fixCoh θ hθ after desc hdesc
  exact bigJFixed_geometry_on F hF M hX act hTX inc D i V χ f base m hGS hflat E ho
    before after desc hdesc

end HodgeAtoms
