module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.complex
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.quotient_marking
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.grr_etale_frames
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_perfect_pullback_chart_model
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
set_option quotPrecheck false
local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b
local notation "et[" X ", " E "]" =>
  (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
    (stackFiniteLocallyFree_toEtale E)
/-- A two-term equivariant resolution whose terms carry quotient linearizations descends
to the mixed space with precisely the indicated quotient bundles as its terms. -/
theorem goodPairMarking_of_quotient
    {k : Type} [Field k] {r : ℕ} {v dim : ℤ}
    {Q : StackOver (Spec (CommRingCat.of k))}
    (q : StackOver.Hom Q (quotientStackOver
      (Grp.X (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r)))) (Over.mk (𝟙 (Spec (CommRingCat.of k))))))
    (pair : EdidinGrahamStablePair (K := k) r v dim)
    {S : Scheme.{0}} {G : Over S} [GrpObj G] {X : StackOver S}
    (p : StackInGroupoids.Hom (pair.principalCover q).X X.X)
    (hP : IsDeligneMumford (pair.principalCover q).X)
    (hZ : IsDeligneMumford (pair.mixed q).X)
    (hX : IsDeligneMumford X.X)
    (act : DmStackGroupAction (G := G) X.X X.toBase)
    (hGX : IsDeligneMumford (groupSchemeActionProduct G X).X)
    (hT : IsDeligneMumford (tripDom (G := G) X.toBase))
    (K : DerivedCategory (DifferentialStackModules X.X))
    (desc : EquivariantActionGroupoidDescent S G hX act K hGX (smallEtaleHasDerivedCategory _)
      hT (smallEtaleHasDerivedCategory _))
    (B : EquivariantVectorBundlePresentation hX act hGX hT K desc)
    (hs : ∀ n : ℤ, n ≠ -1 → n ≠ 0 → Limits.IsZero (B.complex.X n))
    (hf : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) act.smul)
    (O : DmTorsorActionOverlap (pair.principalProjection q).left p act)
    (t : StackInGroupoids.Hom X.X Q.X)
    (e : Cell((pair.principalCover q).X, Q.X; (pair.principalProjection q).left.vcomp (pair.toQuotient q).left, p.vcomp t))
    (w : Cell((groupSchemeActionProduct G X).X, Q.X;
      (groupSchemeActionProjectionPseudofunctor G X).vcomp t, act.smul.vcomp t))
    (N M : StackFiniteLocallyFreeModule Q.X)
    (ε : et[X.X, stackFiniteLocallyFree_pullback t N] ≅ B.complex.X (-1))
    (ε₀ : et[X.X, stackFiniteLocallyFree_pullback t M] ≅ B.complex.X 0)
    (hn : IsQuotientModuleLinearization (F := X.X) (P := (groupSchemeActionProduct G X).X) (Q := Q.X) t (groupSchemeActionProjectionPseudofunctor G X)
      act.smul hX hGX N (B.complex.X (-1)) ε w (B.lin (-1)).lin)
    (hm : IsQuotientModuleLinearization (F := X.X) (P := (groupSchemeActionProduct G X).X) (Q := Q.X) t (groupSchemeActionProjectionPseudofunctor G X)
      act.smul hX hGX M (B.complex.X 0) ε₀ w (B.lin 0).lin)
    (h :
    let Z := (pair.mixed q).X
    let c := (pair.principalProjection q).left
    let P := (pair.principalCover q).X
    let q₁ : StackInGroupoids.Hom Z Q.X := (pair.toQuotient q).left
    let R := twoFibreProductStack c c
    let a : StackInGroupoids.Hom R P := TauCeti.Stack.twoFiberProduct.fst.{1,0} c c
    let b : StackInGroupoids.Hom R P := TauCeti.Stack.twoFiberProduct.snd.{1,0} c c
    let m : StackInGroupoids.Hom R (groupSchemeActionProduct G X).X := O.transition
    let s : StackInGroupoids.Hom (groupSchemeActionProduct G X).X X.X := groupSchemeActionProjectionPseudofunctor G X
    let l : StackInGroupoids.Hom (groupSchemeActionProduct G X).X X.X := act.smul
    let x : Cell(R, X.X; a.vcomp p, m.vcomp s) := O.before
    let y : Cell(R, X.X; b.vcomp p, m.vcomp l) := O.afterAction
    let v : Cell(R, Z; a.vcomp c, b.vcomp c) := twoFibreProductComm.{0,1} c c
    (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) y t ≪≫
        Bicategory.associator (B := SchPseudofunctor.{0}) m l t ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) m w.symm ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{0}) m s t).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) x.symm t).hom =
      (Bicategory.associator (B := SchPseudofunctor.{0}) b p t ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) b e.symm ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{0}) b c q₁).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) v.symm q₁ ≪≫
        Bicategory.associator (B := SchPseudofunctor.{0}) a c q₁ ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) a e ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{0}) a p t).symm).hom) :
    ∃ (d : (et[(pair.mixed q).X, stackFiniteLocallyFree_pullback (pair.toQuotient q).left N] : DifferentialStackModules (pair.mixed q).X) ⟶
      (et[(pair.mixed q).X, stackFiniteLocallyFree_pullback (pair.toQuotient q).left M] : DifferentialStackModules (pair.mixed q).X))
      (j : (dmStackDerivedPullback (pair.principalProjection q).left hZ hP).obj
          (DerivedCategory.Q.obj (HomologicalComplex.double (c := ComplexShape.up ℤ)
            (i₀ := -1) (i₁ := 0) d (by decide))) ≅ (dmStackDerivedPullback p hX hP).obj K),
      DmEquivariantTorsorObjectMarking (pair.principalProjection q).left p act O hX hP hZ hGX hT j desc := by
  let P := (pair.principalCover q).X
  let Z := (pair.mixed q).X
  let c := (pair.principalProjection q).left
  let q₁ := (pair.toQuotient q).left
  let N₁ : DifferentialStackModules Z := et[Z, stackFiniteLocallyFree_pullback q₁ N]
  let M₁ : DifferentialStackModules Z := et[Z, stackFiniteLocallyFree_pullback q₁ M]
  refine Exists.elim (torsorModuleMarking_of_quotient (X := X) (P := P) (Z := Z) (Q := Q.X)
    c q₁ p t act O hX hP hZ hGX e w N (B.complex.X (-1)) ε (B.lin (-1)).lin hn h) ?_
  intro n hn₁
  refine Exists.elim (torsorModuleMarking_of_quotient (X := X) (P := P) (Z := Z) (Q := Q.X)
    c q₁ p t act O hX hP hZ hGX e w M (B.complex.X 0) ε₀ (B.lin 0).lin hm h) ?_
  intro o ho
  have free (V : StackFiniteLocallyFreeModule Z) :
      SheafOfModules.isFiniteLocallyFree (ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor))
        et[Z, V] := by
    have := etaleSite_hasPullbacks Z.toSchPseudofunctor
    obtain ⟨f, _, _⟩ := stackFiniteLocallyFree_toEtale_finiteLocalFrames hZ V
    exact restrictScalarsIso_isFiniteLocallyFree (structureSheafComparison Z)
      (stackFiniteLocallyFree_toEtale V) ⟨f.isLocallyFree, f.isFinitePresentation⟩
  exact goodPairMarking_of_supported q pair p hP hZ hX act hGX hT K desc B hs hf O N₁ M₁
    (free (stackFiniteLocallyFree_pullback q₁ N)) (free (stackFiniteLocallyFree_pullback q₁ M)) n o hn₁ ho

end HodgeAtoms
