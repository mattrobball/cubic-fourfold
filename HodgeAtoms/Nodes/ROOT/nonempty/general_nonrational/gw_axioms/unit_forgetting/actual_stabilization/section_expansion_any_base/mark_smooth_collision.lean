module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_sheaf
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Basic
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_geometric_fibre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.mark_collision_smooth
import TauCeti.AlgebraicGeometry.Curves.Node.Reduced
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Section
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.LocusBaseChange
import StacksFrontier.AlgebraicGeometry.Curves.ContractingRationalBridges.PicardDescent
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.AlgebraicGeometry.ResidueField

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.ProjectiveBundles

/-- Every point of a scheme is the image of a geometric point. -/
theorem exists_spec_isAlgClosed (S : Scheme.{u}) (s : S) :
    ∃ (K : Type u) (_ : Field K) (_ : IsAlgClosed K) (z : Spec (.of K) ⟶ S),
      z (IsLocalRing.closedPoint K) = s := by
  refine ⟨AlgebraicClosure (S.residueField s), inferInstance, inferInstance,
    Spec.map (CommRingCat.ofHom (algebraMap (S.residueField s)
      (AlgebraicClosure (S.residueField s)))) ≫ S.fromSpecResidueField s, ?_⟩
  exact (Scheme.Hom.comp_apply _ (S.fromSpecResidueField s) _).trans
    (S.fromSpecResidueField_apply s _)

/-- Where the section meets a marking, a lift on which one of the two summands of the presentation of
the expansion sheaf vanishes is a smooth point of the expansion. -/
theorem expansionSheaf_mark_smooth_of_collision {S : Scheme.{u}} {n : ℕ} (P : PointedPrestableFamily S n)
    {δ : S ⟶ P.total} (hδ : δ ≫ P.toBase = 𝟙 S) [δ.ker.sheaf.IsFinitePresentation]
    [(∏ j, (P.marking j).ker).sheaf.IsFinitePresentation]
    (hn : AtWorstNodalOfRelativeDimensionOne (projectiveBundle.projection P.total
      (expansionSheaf P.total δ.ker (∏ j, (P.marking j).ker)) ≫ P.toBase))
    [LocallyOfFinitePresentation (projectiveBundle.projection P.total
      (expansionSheaf P.total δ.ker (∏ j, (P.marking j).ker)) ≫ P.toBase)]
    [Flat (projectiveBundle.projection P.total
      (expansionSheaf P.total δ.ker (∏ j, (P.marking j).ker)) ≫ P.toBase)]
    [IsSeparated (projectiveBundle.projection P.total
      (expansionSheaf P.total δ.ker (∏ j, (P.marking j).ker)))]
    (t : S ⟶ projectiveBundle P.total (expansionSheaf P.total δ.ker (∏ j, (P.marking j).ker)))
    (h0 : (Scheme.Modules.pullback t).map ((Scheme.Modules.pullback
          (projectiveBundle.projection P.total (expansionSheaf P.total δ.ker (∏ j, (P.marking j).ker)))).map
        (biprod.inl ≫ cokernel.π (expansionSheafMap P.total δ.ker (∏ j, (P.marking j).ker)) ≫
          eqToHom (expansionSheaf_def P.total δ.ker (∏ j, (P.marking j).ker)).symm) ≫
        projectiveBundle.universalQuotient P.total
          (expansionSheaf P.total δ.ker (∏ j, (P.marking j).ker))) = 0 ∨
      (Scheme.Modules.pullback t).map ((Scheme.Modules.pullback
          (projectiveBundle.projection P.total (expansionSheaf P.total δ.ker (∏ j, (P.marking j).ker)))).map
        (biprod.inr ≫ cokernel.π (expansionSheafMap P.total δ.ker (∏ j, (P.marking j).ker)) ≫
          eqToHom (expansionSheaf_def P.total δ.ker (∏ j, (P.marking j).ker)).symm) ≫
        projectiveBundle.universalQuotient P.total
          (expansionSheaf P.total δ.ker (∏ j, (P.marking j).ker))) = 0)
    (s : S) (ht : projectiveBundle.projection P.total
      (expansionSheaf P.total δ.ker (∏ j, (P.marking j).ker)) (t s) = δ s)
    (i : Fin n) (hi : δ s = P.marking i s) :
    t s ∈ (projectiveBundle.projection P.total
      (expansionSheaf P.total δ.ker (∏ j, (P.marking j).ker)) ≫ P.toBase).smoothLocus := by
  have : PrestableFamily P.toBase := P.prestableFamily
  obtain ⟨K, _, _, z, rfl⟩ := exists_spec_isAlgClosed S s
  let k := IsLocalRing.closedPoint K
  let p := projectiveBundle.projection P.total
      (expansionSheaf P.total δ.ker (∏ j, (P.marking j).ker))
  let g := pullback.snd P.toBase z
  let u := pullback.fst P.toBase z
  have hu : IsPullback u g P.toBase z := IsPullback.of_hasPullback _ _
  let r := pullback.snd p u
  let v := pullback.fst p u
  have sq : IsPullback v r p u := IsPullback.of_hasPullback _ _
  have big : IsPullback v (r ≫ g) (p ≫ P.toBase) z := sq.paste_vert hu
  have : LocallyOfFinitePresentation (r ≫ g) :=
    MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) big ‹_›
  have hred : AtWorstNodalOfRelativeDimensionOne (r ≫ g) :=
    MorphismProperty.of_isPullback (P := AtWorstNodalOfRelativeDimensionOne) big hn
  have : IsReduced (pullback p u) := hred.isReduced
  have : IsSeparated r := MorphismProperty.of_isPullback (P := @IsSeparated) sq ‹_›
  have : PrestableFamily g := PrestableFamily.of_isPullback hu
  have hzi : z ≫ P.marking i = z ≫ δ := by
    have hr : Set.range (z ≫ δ) ⊆ Set.range (P.marking i) := by
      rintro _ ⟨x, rfl⟩
      refine ⟨z k, ?_⟩
      rw [Scheme.Hom.comp_apply, Subsingleton.elim x k]
      exact hi.symm
    have : IsClosedImmersion (P.marking i) :=
      (P.marking i).isClosedImmersion_of_comp_eq_id (P.marking_comp_toBase i)
    obtain ⟨w, hw⟩ := Stacks.Curves.exists_comp_eq_of_range_subset_of_isClosedImmersion
      (P.marking i) (z ≫ δ) hr
    have hwz : w = z := by
      have e := congrArg (fun f => f ≫ P.toBase) hw
      rwa [Category.assoc, Category.assoc, P.marking_comp_toBase, hδ,
        Category.comp_id, Category.comp_id] at e
    rw [← hw, hwz]
  let d : Spec (.of K) ⟶ pullback P.toBase z := pullback.lift (z ≫ δ) (𝟙 _)
    (by rw [Category.assoc, hδ, Category.comp_id, Category.id_comp])
  have hd : d ≫ u = z ≫ δ := pullback.lift_fst _ _ _
  have hg : d ≫ g = 𝟙 _ := pullback.lift_snd _ _ _
  have : IsClosedImmersion d := d.isClosedImmersion_of_comp_eq_id hg
  have h₁ : IsPullback d z u δ := section_isPullback_geometric hδ hu hd hg
  have h₂ : IsPullback d z u (P.marking i) :=
    section_isPullback_geometric (P.marking_comp_toBase i) hu (hd.trans hzi.symm) hg
  have hds : Set.range d ⊆ g.smoothLocus := by
    rintro _ ⟨x, rfl⟩
    apply P.toBase.preimage_smoothLocus_le_smoothLocus_pullback_snd z
    change u (d x) ∈ P.toBase.smoothLocus
    rw [← Scheme.Hom.comp_apply, hd, ← hzi, Scheme.Hom.comp_apply]
    exact P.range_marking_subset_smoothLocus i ⟨_, rfl⟩
  have hcart : d.ker.IsEffectiveCartier :=
    Scheme.Hom.isEffectiveCartier_ker_of_comp_eq_id d hg g.smoothLocus hds
  obtain ⟨-, hp, hiso, -⟩ := expansionSheaf_geometricFibre P hδ z hu hd hg sq
  obtain ⟨x, hx1, hx2⟩ := Scheme.Pullback.exists_preimage_pullback (f := p) (g := u) (t (z k)) (d k)
    (ht.trans (congrArg (fun a : Spec (.of K) ⟶ P.total => a k) hd).symm)
  have hx := expansionSheaf_markedSmooth P hδ z i g u hu.w d hcart hg h₁ h₂ r hp hiso v sq t
    (by simpa only [Category.assoc] using h0) x hx2 ⟨z k, hx1.symm⟩
  rw [Stacks.AlgebraicGeometry.Scheme.Hom.smoothLocus_eq_preimage_of_isPullback big (Or.inl ‹_›)] at hx
  change v x ∈ (p ≫ P.toBase).smoothLocus at hx
  rwa [show v x = t (z k) from hx1] at hx

end HodgeAtoms.Stack
