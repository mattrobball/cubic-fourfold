module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ambient_aug
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.restrict_aug
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.restricted_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.transport_weights.api
public section
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms
universe u
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
local notation "Base" S:max => (⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩ : StackOver S)

seal DerivedCategory.Q in
/-- Along a fixed inclusion with two given action squares the degree-zero
projector images of the restricted obstruction theory agree with the ordinary ones
on restricted differentials, with descent prescribed by those same squares. -/
theorem bigJFixed_restricted_weights {S : Scheme.{u}} {G : Over S} [GrpObj G]
    (X : StackOver S)
    (act : DmStackGroupAction (S := S) (G := G) X.X X.toBase)
    (base : DmStackGroupAction (S := S) (G := G) (Base S).X (Base S).toBase)
    (m : EquivariantDmStackMorphism X.X (Base S).X X.toBase (Base S).toBase X.toBase act base)
    (hX : IsDeligneMumford X.X)
    (hGX : IsDeligneMumford (groupSchemeActionProduct G X).X)
    (hGS : IsAlgebraicStack (groupSchemeActionProduct G (Base S)).X) (hflat : Flat G.hom)
    (E : EquivariantPerfectObstructionTheory (X := X) (Y := Base S)
      m hX (schemeStack_isDeligneMumford S).isAlgebraicStack hGX hGS hflat)
    (r : ℕ)
    (F : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S))
    (hF : IsDeligneMumford (StackOver.ofSlice F.val F.property.1 F.property.2).X) :
    let Y : StackOver G.left := ⟨(groupSchemeActionProduct G X).X, actFst (G := G) X.toBase⟩
    let Ω := dmBaseDifferentials hX X.toBase
    let Ω' := dmBaseDifferentials hGX Y.toBase
    let p : StackInGroupoids.Hom Y.X X.X := groupSchemeActionProjectionPseudofunctor G X
    let T := splitTorusOver S (ULift.{u} (Fin r))
    let Z := StackOver.ofSlice F.val F.property.1 F.property.2
    let W := groupSchemeActionProduct T.X Z
    let hP := groupSchemeActionProduct_isDeligneMumford T Z hF
    let hT := groupSchemeActionTriple_isDeligneMumford T Z hF
    let B := trivialDmStackGroupAction T F
    let q : StackInGroupoids.Hom W.X Z.X := groupSchemeActionProjectionPseudofunctor T.X Z
    ∀ (i : StackInGroupoids.Hom Z.X X.X) (h : StackInGroupoids.Hom W.X Y.X)
      (c : (q ≫ i : W.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor) ≅ h ≫ p)
      (a : (B.smul ≫ i : W.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor) ≅ h ≫ act.smul)
      (d : (dmModulePullback p hX hGX).obj Ω ≅ Ω')
      (e : (dmModulePullback act.smul hX hGX).obj Ω ≅ Ω'),
      DmRelativeDifferentialOnSections (schemeStack_isDeligneMumford S) hX
        (schemeStack_isDeligneMumford G.left) hGX X.toBase Y.toBase p d.hom →
      DmRelativeDifferentialOnSections (schemeStack_isDeligneMumford S) hX
        (schemeStack_isDeligneMumford G.left) hGX X.toBase Y.toBase act.smul e.hom →
      let K := DerivedCategory.Q.obj E.underlying.resolution
      let L := (dmStackDerivedPullback i hX hF).obj K
      let N := (dmModulePullback i hX hF).obj Ω
      ∀ desc : EquivariantActionGroupoidDescent S T.X hF B L hP (smallEtaleHasDerivedCategory _)
          hT (smallEtaleHasDerivedCategory _),
        desc.descentIso = fixedObstructionDescentIso i h p act.smul q B.smul c a
          hX hF hGX hP K E.sourceDescent.descentIso →
        ∃ (n : DmStackModuleLinearization S T.X hF B hP hT N)
          (qn : SheafOfModules.isQuasicoherent
            (ringCatSheaf (structureSheafCommRing Z.X.toSchPseudofunctor)) N),
          n.lin = fixedModuleDescentIso i h p act.smul q B.smul c a
            hX hF hGX hP Ω (d ≪≫ e.symm) ∧
          ∀ χ : TauCeti.SplitTorus.characterGroup (Fin r),
            Nonempty (Limits.image ((DerivedCategory.homologyFunctor _ 0).map
              (derivedWeightProjector r F hF L desc χ)) ≅
              Limits.image (moduleWeightProjector r F hF N qn n χ)) := by
  intro Y Ω Ω' p T Z W hP hT B q i h c a d e hd he K L N desc hdesc
  let φ := E.underlying.morphism ≫ dmCotangentToDifferentials (X := X) hX E.underlying.presentation
  let ψ := (dmStackDerivedPullback i hX hF).map φ ≫ dmDegreeZeroPullback i hX hF Ω
  have hs := bigJFixed_ambient_augmentation X act base m hX hGX hGS hflat E d.hom e.hom hd he
  have ht := bigJFixed_restrict_augmentation i h p act.smul q B.smul c a hX hF hGX hP
    φ E.sourceDescent.descentIso d e hs
  refine bigJFixed_transport_weights r F hF desc _ ψ (bigJFixed_restricted_iso X hX hF i E.underlying) ?_
  exact ht.trans (congrArg (fun z => z ≫ (dmStackDerivedPullback B.smul hF hP).map ψ ≫
    dmDegreeZeroPullback B.smul hF hP N) (congrArg Iso.hom hdesc.symm))

end HodgeAtoms
