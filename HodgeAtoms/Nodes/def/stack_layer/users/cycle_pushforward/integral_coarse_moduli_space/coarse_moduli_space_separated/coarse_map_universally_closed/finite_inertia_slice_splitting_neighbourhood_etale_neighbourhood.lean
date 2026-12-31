module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.groupoid.AffineSchemeGroupoid
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_splitting_neighbourhood_to_groupoid_scheme
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_splitting_neighbourhood_stabilizer_finite
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_splitting_neighbourhood_residue_lift
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import StacksFrontier.AlgebraicGeometry.Groupoids.Basic
public import StacksFrontier.AlgebraicGeometry.Groupoids.Stabilizer.Basic
public import StacksFrontier.AlgebraicGeometry.Groupoids.Stabilizer.RestrictionGroupoid
public import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.SplittingAffineSubgroupoid
public import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.ContainingSet
import Mathlib.AlgebraicGeometry.ResidueField
import StacksFrontier.AlgebraicGeometry.Chow.ChowGroupsEnvelopes.SubschemeLift
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.FiniteOverSmooth.ResidueFieldMap

/-!
# The elementary etale neighbourhood from Stacks 0DTE

Step of `finite_inertia_slice_splitting_neighbourhood`: applying Stacks Lemma 0DTE
(Tag `exists_isAffine_isFinite_flat_splitting`) to the groupoid scheme over the terminal
scheme associated to the affine scheme groupoid gives an affine elementary etale
neighbourhood together with, for every restriction, a splitting subgroupoid scheme.
-/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry Limits

namespace HodgeAtoms.Stack

universe u

/-- In the situation of `finite_inertia_slice_splitting_neighbourhood`, there is an
affine elementary etale neighbourhood `U'` at the field point such that every
restriction of the associated groupoid scheme along the neighbourhood map contains a
splitting over the lifted point. -/
@[blueprint "finite_inertia_slice_splitting_neighbourhood_etale_neighbourhood"]
theorem finiteInertia_sliceSplittingNeighbourhood_etaleNeighbourhood
    (U : Scheme.{u}) (hU : IsAffine U)
    (R : Scheme.{u}) (s t : R ⟶ U)
    (hsflat : Flat s) (htflat : Flat t)
    (hslfp : LocallyOfFinitePresentation s) (htlfp : LocallyOfFinitePresentation t)
    (hssep : IsSeparated s) (htsep : IsSeparated t)
    (hslqf : LocallyQuasiFinite s) (htlqf : LocallyQuasiFinite t)
    (G : AffineSchemeGroupoid U R) (hGs : G.source = s) (hGt : G.target = t)
    (Sy : Scheme.{u}) (hSy : IsSpecOfField Sy) (uy : Sy ⟶ U)
    (hstabfin : ∀ pt : ↥Sy,
      Set.Finite {r : ↥(equalizer s t) | (equalizer.ι s t ≫ t).base r = uy.base pt}) :
    ∃ (U' : Scheme.{u}) (_ : IsAffine U') (g : U' ⟶ U) (_ : Etale g)
      (uy' : Sy ⟶ U') (_ : uy' ≫ g = uy) (pt0 : ↥Sy),
      ∃ (GS : Stacks.Groupoids.GroupoidScheme (CategoryTheory.Limits.terminal Scheme.{u}))
        (ho : GS.objects.left = U) (ha : GS.arrows.left = R)
        (hs : GS.source.left ≫ eqToHom ho = eqToHom ha ≫ G.source)
        (ht : GS.target.left ≫ eqToHom ho = eqToHom ha ≫ G.target)
        (hunit : eqToHom ho ≫ G.unit = GS.identity.left ≫ eqToHom ha)
        (hinv : GS.inverse.left ≫ eqToHom ha = eqToHom ha ≫ G.inverse)
        (hcomp : GS.comp.left ≫ eqToHom ha =
          (Stacks.AlgebraicGeometry.overPullbackLeftIso GS.source GS.target).hom ≫
            pullback.lift (pullback.snd GS.source.left GS.target.left ≫ eqToHom ha)
              (pullback.fst GS.source.left GS.target.left ≫ eqToHom ha)
              (by
                have hcond := congrArg (· ≫ eqToHom ho)
                  (pullback.condition (f := GS.source.left) (g := GS.target.left))
                simp only [Category.assoc] at hcond
                simp only [Category.assoc, ← hs, ← ht]
                exact hcond.symm) ≫ G.composition)
        (uGS : ↥GS.objects.left)
        (hubase : (eqToHom ho).base uGS = uy.base pt0),
        ∃ (Uo' : Over (CategoryTheory.Limits.terminal Scheme.{u}))
          (hUo' : Uo'.left = U')
          (gO : Uo' ⟶ GS.objects) (u'' : ↥Uo'.left),
          gO.left ≫ eqToHom ho = eqToHom hUo' ≫ g ∧
          gO.left.base u'' = uGS ∧
          (∀ pt : ↥Sy, uy'.base pt = (eqToHom hUo').base u'') ∧
          ∀ Rr : Stacks.AlgebraicGeometry.GroupoidScheme.Restriction GS gO,
            ∃ (H : Stacks.Groupoids.GroupoidScheme
                  (CategoryTheory.Limits.terminal Scheme.{u}))
              (φ : Stacks.Groupoids.GroupoidScheme.Hom H Rr.groupoid),
              (∃ hobj : H.objects = Rr.groupoid.objects, φ.mapObjects = eqToHom hobj) ∧
              IsOpenImmersion φ.mapArrows.left ∧
              (∀ x : ↥(Stacks.AlgebraicGeometry.stabilizer Rr.groupoid).left,
                (Stacks.AlgebraicGeometry.stabilizer Rr.groupoid).hom.base x =
                    (eqToHom Rr.objects_eq.symm).left.base u'' →
                ∃ p : ↥H.arrows.left,
                  φ.mapArrows.left.base p =
                    (Stacks.AlgebraicGeometry.stabilizerArrow Rr.groupoid).base x) ∧
              IsAffine H.objects.left ∧ IsAffine H.arrows.left ∧
              IsFinite H.source.left ∧ Flat H.source.left ∧
              LocallyOfFinitePresentation H.source.left ∧
              IsFinite H.target.left ∧ Flat H.target.left ∧
              LocallyOfFinitePresentation H.target.left := by
  obtain ⟨GS, ho, ha, hs, ht, hunit, hinv, hcomp⟩ :=
    finiteInertia_sliceSplittingNeighbourhood_toGroupoidScheme U R G
  obtain ⟨pt0⟩ := (isSpecOfField_subsingleton hSy).2
  have hss : GS.source.left = eqToHom ha ≫ s ≫ eqToHom ho.symm := by
    calc GS.source.left = (GS.source.left ≫ eqToHom ho) ≫ eqToHom ho.symm := by
          simp [Category.assoc]
      _ = eqToHom ha ≫ s ≫ eqToHom ho.symm := by rw [hs, hGs, Category.assoc]
  have htt : GS.target.left = eqToHom ha ≫ t ≫ eqToHom ho.symm := by
    calc GS.target.left = (GS.target.left ≫ eqToHom ho) ≫ eqToHom ho.symm := by
          simp [Category.assoc]
      _ = eqToHom ha ≫ t ≫ eqToHom ho.symm := by rw [ht, hGt, Category.assoc]
  have hs' : eqToHom ha ≫ s = GS.source.left ≫ eqToHom ho := by
    rw [← hGs]; exact hs.symm
  have ht' : eqToHom ha ≫ t = GS.target.left ≫ eqToHom ho := by
    rw [← hGt]; exact ht.symm
  have hcancel : ∀ {X Y : Scheme.{u}} (h : X = Y),
      eqToHom h.symm ≫ eqToHom h = 𝟙 Y := fun h => eqToHom_trans h.symm h
  have hcancel' : ∀ {X Y Z : Scheme.{u}} (h : X = Y) (f : Y ⟶ Z),
      eqToHom h.symm ≫ (eqToHom h ≫ f) = f := fun h f => by
    rw [← Category.assoc, hcancel h, Category.id_comp]
  let uGS : ↥GS.objects.left := (eqToHom ho.symm).base (uy.base pt0)
  have hubase : (eqToHom ho).base uGS = uy.base pt0 := by
    show (eqToHom ho).base ((eqToHom ho.symm).base (uy.base pt0)) = uy.base pt0
    rw [← Scheme.Hom.comp_apply]
    simp
  -- Transport finiteness of the equalizer fibre along the identification of the
  -- equalizers of (GS.source.left, GS.target.left) and (s, t).
  let eST : equalizer GS.source.left GS.target.left ≅ equalizer s t :=
    { hom := equalizer.lift ((equalizer.ι GS.source.left GS.target.left) ≫ eqToHom ha) (by
        rw [Category.assoc, Category.assoc, hs', ht', ← Category.assoc, ← Category.assoc,
          equalizer.condition])
      inv := equalizer.lift ((equalizer.ι s t) ≫ eqToHom ha.symm) (by
        rw [Category.assoc, Category.assoc, hss, htt]
        simp only [← Category.assoc, hcancel', Category.id_comp]
        rw [equalizer.condition])
      hom_inv_id := by
        apply equalizer.hom_ext
        simp [equalizer.lift_ι]
      inv_hom_id := by
        apply equalizer.hom_ext
        simp [equalizer.lift_ι] }
  have hfinGS : Set.Finite {r : ↥(equalizer GS.source.left GS.target.left) |
      (equalizer.ι GS.source.left GS.target.left ≫ GS.target.left).base r = uGS} := by
    have hinj : Set.InjOn (fun r => eST.hom.base r)
        {r : ↥(equalizer GS.source.left GS.target.left) |
          (equalizer.ι GS.source.left GS.target.left ≫ GS.target.left).base r = uGS} := by
      intro a _ b _ hab
      have h := congrArg (fun r => eST.inv.base r) hab
      simp only [← Scheme.Hom.comp_apply] at h
      rwa [Iso.hom_inv_id] at h
    have hmaps : (fun r => eST.hom.base r) ''
        {r : ↥(equalizer GS.source.left GS.target.left) |
          (equalizer.ι GS.source.left GS.target.left ≫ GS.target.left).base r = uGS} ⊆
        {r : ↥(equalizer s t) | (equalizer.ι s t ≫ t).base r = uy.base pt0} := by
      rintro _ ⟨r, hr, rfl⟩
      show (equalizer.ι s t ≫ t).base (eST.hom.base r) = uy.base pt0
      have h1 : (equalizer.ι s t).base (eST.hom.base r) =
          (eqToHom ha).base ((equalizer.ι GS.source.left GS.target.left).base r) := by
        rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, equalizer.lift_ι]
      have hr' : (equalizer.ι GS.source.left GS.target.left ≫
          GS.target.left).base r = uGS := hr
      rw [Scheme.Hom.comp_apply, h1,
        ← Scheme.Hom.comp_apply (f := eqToHom ha) (g := t)
          (x := (equalizer.ι GS.source.left GS.target.left).base r), ht',
        Scheme.Hom.comp_apply,
        ← Scheme.Hom.comp_apply (f := equalizer.ι GS.source.left GS.target.left)
          (g := GS.target.left) (x := r), hr']
      exact hubase
    exact Set.Finite.of_finite_image ((hstabfin pt0).subset hmaps) hinj
  haveI : IsAffine GS.objects.left := by rw [ho]; exact hU
  haveI : IsSeparated GS.source.left := by rw [hss]; haveI := hssep; infer_instance
  haveI : IsSeparated GS.target.left := by rw [htt]; haveI := htsep; infer_instance
  haveI : Flat GS.source.left := by rw [hss]; haveI := hsflat; infer_instance
  haveI : LocallyOfFinitePresentation GS.source.left := by
    rw [hss]; haveI := hslfp; infer_instance
  haveI : Flat GS.target.left := by rw [htt]; haveI := htflat; infer_instance
  haveI : LocallyOfFinitePresentation GS.target.left := by
    rw [htt]; haveI := htlfp; infer_instance
  haveI : LocallyQuasiFinite GS.source.left := by
    rw [hss]; haveI := hslqf; infer_instance
  obtain ⟨C, hC⟩ := Stacks.AlgebraicGeometry.BigFppfSite.exists_containing
    ({CategoryTheory.Limits.terminal Scheme.{u}, GS.objects.left, GS.arrows.left,
      (pullback GS.source GS.target).left,
      Spec (GS.objects.left.residueField uGS)} : Set Scheme.{u})
  obtain ⟨Uo', gO, u'', haffU, hetO, hbaseO, hresO, hsplitS⟩ :=
    GS.exists_isAffine_isFinite_flat_splitting uGS C (hC _ (by simp)) (hC _ (by simp))
      (hC _ (by simp)) (hC _ (by simp)) (hC _ (by simp))
      (finiteInertia_sliceSplittingNeighbourhood_stabilizerFinite GS uGS hfinGS)
  have hgEtale : Etale (gO.left ≫ eqToHom ho) := by
    haveI := hetO
    infer_instance
  have hbaseg : (gO.left ≫ eqToHom ho).base u'' = uy.base pt0 := by
    rw [Scheme.Hom.comp_apply, hbaseO]
    exact hubase
  have hresg : IsIso ((gO.left ≫ eqToHom ho).residueFieldMap u'') :=
    Stacks.AlgebraicGeometry.isIso_residueFieldMap_comp _ _ _ hresO
      (Stacks.Chow.residueFieldMap_eqToHom_isIso ho _)
  obtain ⟨uy', huy'g, hu''⟩ :=
    finiteInertia_sliceSplittingNeighbourhood_residueLift Sy U Uo'.left hSy uy
      (gO.left ≫ eqToHom ho) u'' pt0 hbaseg hresg
  refine ⟨Uo'.left, haffU, gO.left ≫ eqToHom ho, hgEtale, uy', huy'g, pt0, GS, ho, ha,
    hs, ht, hunit, hinv, hcomp, uGS, hubase, Uo', rfl, gO, u'', by simp, hbaseO,
    fun pt => by rw [hu'' pt]; simp, fun Rr => ?_⟩
  obtain ⟨-, -, -, -, H, φ, hφ⟩ := hsplitS Rr
  exact ⟨H, φ, hφ⟩

end HodgeAtoms.Stack
