module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.good_pair_principal_projection
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.supported
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.marked_terms
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.cover
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.fork
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.rank_inputs.api
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.two_fibre_product_fst_is_representable_with
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.atlas.api
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans MonObj
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

open Bicategory
open CategoryTheory.Limits TauCeti.AlgebraicGeometry.Spaces
/-- Descend a supported equivariant complex over a good pair with prescribed marked terms. -/
theorem goodPairMarking_of_supported
    {k : Type} [Field k] {r : ℕ} {v dim : ℤ}
    {Q : StackOver (Spec (CommRingCat.of k))}
    (q : StackOver.Hom Q (quotientStackOver
      (Grp.X (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r)))) (Over.mk (𝟙 (Spec (CommRingCat.of k))))))
    (a : EdidinGrahamStablePair (K := k) r v dim)
    {S : Scheme.{0}} {G : Over S} [GrpObj G] {X : StackOver S}
    (p : StackInGroupoids.Hom (a.principalCover q).X X.X)
    (hP : IsDeligneMumford (a.principalCover q).X)
    (hZ : IsDeligneMumford (a.mixed q).X)
    (hX : IsDeligneMumford X.X)
    (act : DmStackGroupAction (G := G) X.X X.toBase)
    (hGX : IsDeligneMumford (groupSchemeActionProduct G X).X)
    (hT : IsDeligneMumford (tripDom (G := G) X.toBase))
    (K : DerivedCategory (DifferentialStackModules X.X))
    (desc : EquivariantActionGroupoidDescent S G hX act K hGX (smallEtaleHasDerivedCategory _)
      hT (smallEtaleHasDerivedCategory _))
    (B : EquivariantVectorBundlePresentation hX act hGX hT K desc)
    (hs : ∀ n : ℤ, n ≠ -1 → n ≠ 0 → Limits.IsZero (B.complex.X n))
    (hf : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) act.smul) :
    let Z := (a.mixed q).X
    let c := (a.principalProjection q).left
    ∀ (O : DmTorsorActionOverlap c p act)
    (N M : DifferentialStackModules Z)
    (hl : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor)) N)
    (hr : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor)) M)
    (n : (dmModulePullback c hZ hP).obj N ≅ (dmModulePullback p hX hP).obj (B.complex.X (-1)))
    (m : (dmModulePullback c hZ hP).obj M ≅ (dmModulePullback p hX hP).obj (B.complex.X 0))
    (hn : DmTorsorModuleMarking c p act O hX hP hZ hGX n.hom (B.lin (-1)).lin)
    (hz : DmTorsorModuleMarking c p act O hX hP hZ hGX m.hom (B.lin 0).lin),
    ∃ (d : N ⟶ M) (j : (dmStackDerivedPullback c hZ hP).obj
          (DerivedCategory.Q.obj (HomologicalComplex.double (c := ComplexShape.up ℤ)
            (i₀ := -1) (i₁ := 0) d (by decide))) ≅ (dmStackDerivedPullback p hX hP).obj K),
      DmEquivariantTorsorObjectMarking c p act O hX hP hZ hGX hT j desc := by
  intro Z c O N M hl hr n m hn hz
  obtain ⟨W,l,he,hu⟩ := goodPairLiftAtlas a q hZ
  let U := a.pair.torsorObject
  have h : IsRepresentableWith (HoldsViaSome @Surjective) (a.principalProjection q).left :=
    twoFiberProductFst_isRepresentableWith_gen (StackOver.twoFibreProductSnd q a.classifying).left
      (schemeStackMap U.π.left) (fun _ => inferInstance) (fun _ => inferInstance)
      (schemeStackMap_of_stableUnderBaseChange (@Surjective) U.π.left U.isTorsor.isSurjective)
  obtain ⟨e, hsq⟩ := equivariantPresentation_of_supported hX act hGX hT K desc B hs hf
  let A : GlobalTwoTermPresentation X.X hX K := RingedSiteGlobalTwoTermPresentation.mk (R := TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor)) (E := K) (B.complex.X (-1)) (B.complex.X 0) (B.complex.d (-1) 0)
    (B.locallyFree (-1)) (B.locallyFree 0) e
  let L : EquivariantTwoTermLinearization S G hX act K A hGX :=
    ⟨hT, by exact B.lin (-1), by exact B.lin 0, by have h := B.diff_equivariant (-1); rw [show (-1:ℤ) + 1 = 0 from rfl] at h; exact h⟩
  exact torsorMarking_of_marked_terms c p act O hX hP hZ hGX K A L desc hsq
    ⟨h.1, h.2.1, fun T t => ⟨(h.2.2 T t).choose, trivial⟩⟩ l he hu N M hl hr n m hn hz

end HodgeAtoms
