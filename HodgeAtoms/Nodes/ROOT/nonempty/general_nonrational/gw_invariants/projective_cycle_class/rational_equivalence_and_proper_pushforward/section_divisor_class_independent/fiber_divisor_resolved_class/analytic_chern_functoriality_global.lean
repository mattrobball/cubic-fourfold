module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.integral_first_chern_class
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Open
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Geometry.Manifold.Diffeomorph
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.analytic_chern_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.analytic_pullback_composition_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.analytic_pullback_bundle_iso
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits

/-!
# Functoriality of the global analytic first Chern class
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
attribute [local instance 2000] ModuleCat.Algebra.instLinear
open TopologicalSpace.Opens
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- Classes specified by the integral first Chern classes of the analytified restrictions
of `f^*L` and `L` on finite clopen partitions are compatible with pullback along `f`.
The pieces have constant smooth relative dimension, and compatibility follows from the
mixed-dimension pullback law for algebraic line bundles and clopen restriction. -/
@[blueprint "analytic_chern_functoriality_global"]
theorem analyticChernFunctorialityGlobal
    (X Y : Over (Spec ↧ℂ)) (f : X ⟶ Y)
    [Smooth X.hom] [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    [Smooth Y.hom] [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
    [T2Space (ComplexPoint X)] [T2Space (ComplexPoint Y)]
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left)
    (n : ℕ) (U : Fin n → X.left.Opens) (d : Fin n → ℕ)
    (hUcl : ∀ i, IsClopen (U i).carrier)
    (hUpair : Pairwise fun i j => Disjoint (U i).carrier (U j).carrier)
    (hUcover : (⋃ i, (U i).carrier) = Set.univ)
    (hUdim : ∀ i, SmoothOfRelativeDimension (d i) ((U i).ι ≫ X.hom))
    (m : ℕ) (V : Fin m → Y.left.Opens) (de : Fin m → ℕ)
    (hVcl : ∀ i, IsClopen (V i).carrier)
    (hVpair : Pairwise fun i j => Disjoint (V i).carrier (V j).carrier)
    (hVcover : (⋃ i, (V i).carrier) = Set.univ)
    (hVdim : ∀ i, SmoothOfRelativeDimension (de i) ((V i).ι ≫ Y.hom))
    [∀ j, SmoothOfRelativeDimension (d j) (ComplexPoint.openScheme X (U j)).hom]
    [∀ j, T2Space (ComplexPoint (ComplexPoint.openScheme X (U j)))]
    [∀ j, SecondCountableTopology (ComplexPoint (ComplexPoint.openScheme X (U j)))]
    [∀ j, (generalAnalyticLineBundle (ComplexPoint.openScheme X (U j))
      ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
        (ComplexPoint.openInclusion X (U j)).left).obj
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
          f.left).obj L))).IsContMDiff 𝓘(ℂ, Fin (d j) → ℂ) ω]
    [∀ j, SmoothOfRelativeDimension (de j) (ComplexPoint.openScheme Y (V j)).hom]
    [∀ j, T2Space (ComplexPoint (ComplexPoint.openScheme Y (V j)))]
    [∀ j, SecondCountableTopology (ComplexPoint (ComplexPoint.openScheme Y (V j)))]
    [∀ j, (generalAnalyticLineBundle (ComplexPoint.openScheme Y (V j))
      ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
        (ComplexPoint.openInclusion Y (V j)).left).obj L)).IsContMDiff 𝓘(ℂ, Fin (de j) → ℂ) ω]
    (cX : AlgebraicTopology.Singular.Cohomology ℤ (TopCat.of (ComplexPoint X)) 2)
    (cY : AlgebraicTopology.Singular.Cohomology ℤ (TopCat.of (ComplexPoint Y)) 2)
    (hcXRestrict : ∀ j, AlgebraicTopology.Singular.cohomologyMap ℤ 2
      (TopCat.ofHom (Point.continuousMap (ComplexPoint.openInclusion X (U j)))) cX =
      integralFirstChernClass (d j)
        (ComplexPoint (ComplexPoint.openScheme X (U j)))
        ((generalAnalyticLineBundle (ComplexPoint.openScheme X (U j))
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
            (ComplexPoint.openInclusion X (U j)).left).obj
            ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
              f.left).obj L))).Fiber))
    (hcYRestrict : ∀ j, AlgebraicTopology.Singular.cohomologyMap ℤ 2
      (TopCat.ofHom (Point.continuousMap (ComplexPoint.openInclusion Y (V j)))) cY =
      integralFirstChernClass (de j)
        (ComplexPoint (ComplexPoint.openScheme Y (V j)))
        ((generalAnalyticLineBundle (ComplexPoint.openScheme Y (V j))
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
            (ComplexPoint.openInclusion Y (V j)).left).obj L)).Fiber)) :
    cX = AlgebraicTopology.Singular.cohomologyMap ℤ 2
      (TopCat.ofHom (Point.continuousMap f)) cY := by
  have hGlobal : cX = AlgebraicTopology.Singular.cohomologyMap ℤ 2
      (TopCat.ofHom (Point.continuousMap f)) cY := by
    classical
    have hBijX := singularCohomology_clopen_partition_bijective X n U hUcl hUpair hUcover
    apply hBijX.1
    funext i
    let Xi := ComplexPoint.openScheme X (U i)
    let fi : Xi ⟶ Y := ComplexPoint.openInclusion X (U i) ≫ f
    let fbase : C(Xi.left, Y.left) := ⟨fi.left, fi.left.continuous⟩
    let P : Fin m → Xi.left.Opens := fun j => Opens.comap fbase (V j)
    have hPcl : ∀ j, IsClopen (P j).carrier := by
      intro j
      exact (hVcl j).preimage fbase.continuous
    have hPpair : Pairwise fun j k => Disjoint (P j).carrier (P k).carrier := by
      intro j k hjk
      refine Set.disjoint_left.mpr ?_
      intro x hxj hxk
      have hxj' : fbase x ∈ (V j).carrier := by simpa [P] using hxj
      have hxk' : fbase x ∈ (V k).carrier := by simpa [P] using hxk
      exact (Set.disjoint_left.mp (hVpair hjk)) hxj' hxk'
    have hPcover : (⋃ j, (P j).carrier) = Set.univ := by
      ext x
      constructor
      · intro _
        simp
      · intro _
        have hxV : fbase x ∈ (⋃ j, (V j).carrier) := by
          rw [hVcover]
          simp
        rcases Set.mem_iUnion.mp hxV with ⟨j, hj⟩
        apply Set.mem_iUnion.mpr ⟨j, ?_⟩
        simpa [P] using hj
    have hBijP := singularCohomology_clopen_partition_bijective Xi m P hPcl hPpair hPcover
    apply hBijP.1
    funext j
    let W := ComplexPoint.openScheme Xi (P j)
    let incW := ComplexPoint.openInclusion Xi (P j)
    let Yj := ComplexPoint.openScheme Y (V j)
    let incV := ComplexPoint.openInclusion Y (V j)
    have hRange : Set.range (incW.left ≫ fi.left) ⊆ Set.range (V j).ι := by
      rw [Scheme.Opens.range_ι]
      rintro z ⟨x, rfl⟩
      change fi.left (incW.left x) ∈ (V j).carrier
      have hx : incW.left x ∈ (P j).carrier := by
        change (P j).ι x ∈ (P j).carrier
        exact x.2
      simpa [P, fbase] using hx
    haveI : IsOpenImmersion (V j).ι := by infer_instance
    let g0 : W.left ⟶ Yj.left :=
      AlgebraicGeometry.IsOpenImmersion.lift (V j).ι (incW.left ≫ fi.left) hRange
    let g : W ⟶ Yj := Over.homMk g0 (by
      change g0 ≫ ((V j).ι ≫ Y.hom) = (P j).ι ≫ Xi.hom
      calc
        g0 ≫ ((V j).ι ≫ Y.hom) = (g0 ≫ (V j).ι) ≫ Y.hom := by simp [Category.assoc]
        _ = (incW.left ≫ fi.left) ≫ Y.hom := by
          rw [AlgebraicGeometry.IsOpenImmersion.lift_fac]
        _ = (incW ≫ fi).left ≫ Y.hom := by rfl
        _ = (P j).ι ≫ Xi.hom := (incW ≫ fi).w)
    haveI : SmoothOfRelativeDimension (d i) W.hom := by
      rw [show W.hom = (P j).ι ≫ Xi.hom from rfl]
      rw [← Nat.zero_add (d i)]
      exact smoothOfRelativeDimension_comp (n := 0) (m := d i)
        (f := (P j).ι) (g := Xi.hom)
    haveI : T2Space (ComplexPoint W) :=
      (ComplexPoint.isOpenEmbedding_map_open Xi (P j)).t2Space
    haveI : SecondCountableTopology (ComplexPoint W) :=
      (ComplexPoint.isOpenEmbedding_map_open Xi (P j)).isEmbedding.secondCountableTopology
    let MU := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
      (ComplexPoint.openInclusion X (U i)).left).obj
      ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L)
    have hNat {A B : Over (Spec ↧ℂ)} (g' : A ⟶ B) (r s : ℕ)
        [SmoothOfRelativeDimension r A.hom] [SmoothOfRelativeDimension s B.hom]
        [T2Space (ComplexPoint A)] [T2Space (ComplexPoint B)]
        [SecondCountableTopology (ComplexPoint A)]
        [SecondCountableTopology (ComplexPoint B)]
        (N : TauCeti.AlgebraicGeometry.InvertibleSheaf B.left)
        [(generalAnalyticLineBundle B N).IsContMDiff 𝓘(ℂ, Fin s → ℂ) ω]
        [(generalAnalyticLineBundle A
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback g'.left).obj N)).IsContMDiff
            𝓘(ℂ, Fin r → ℂ) ω] :
        AlgebraicTopology.Singular.cohomologyMap ℤ 2
            (TopCat.ofHom (Point.continuousMap g'))
            (integralFirstChernClass s (ComplexPoint B)
              (generalAnalyticLineBundle B N).Fiber) =
          integralFirstChernClass r (ComplexPoint A)
            (generalAnalyticLineBundle A
              ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback g'.left).obj N)).Fiber := by
      letI : ContMDiffVectorBundle ω ℂ
          ((Point.continuousMap g' : ComplexPoint A → ComplexPoint B) *ᵖ
            (generalAnalyticLineBundle B N).Fiber) 𝓘(ℂ, Fin r → ℂ) :=
        (algebraicLineBundleCore_isHolomorphic B N).2 A g' r
      obtain ⟨e_fib, Φ, _hΦ, hΦsymm, _hΦproj, hΦhol⟩ :=
        analytic_pullback_bundle_iso A B g' N
      have h1 : integralFirstChernClass r (ComplexPoint A)
            (generalAnalyticLineBundle A
              ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback g'.left).obj N)).Fiber =
          integralFirstChernClass r (ComplexPoint A)
            ((Point.continuousMap g' : ComplexPoint A → ComplexPoint B) *ᵖ
              (generalAnalyticLineBundle B N).Fiber) := by
        refine integralFirstChernClass_of_bundleEquiv r (ComplexPoint A) _ _ e_fib ?_
        have hinv := (hΦhol r).2
        refine hinv.congr ?_
        intro q
        exact (hΦsymm q).symm
      let gHol : ContMDiffMap 𝓘(ℂ, Fin r → ℂ) 𝓘(ℂ, Fin s → ℂ)
          (ComplexPoint A) (ComplexPoint B) ω :=
        ⟨Point.map g', complexPoint_map_contMDiff A B g' r s⟩
      have h2 : integralFirstChernClass r (ComplexPoint A)
            ((Point.continuousMap g' : ComplexPoint A → ComplexPoint B) *ᵖ
              (generalAnalyticLineBundle B N).Fiber) =
          AlgebraicTopology.Singular.cohomologyMap ℤ 2
            (TopCat.ofHom (Point.continuousMap g'))
            (integralFirstChernClass s (ComplexPoint B)
              (generalAnalyticLineBundle B N).Fiber) :=
        integralFirstChernClass_pullback r s (ComplexPoint A) (ComplexPoint B) gHol
          (generalAnalyticLineBundle B N).Fiber
      exact (h1.trans h2).symm
    have hFactor : g ≫ incV = incW ≫ fi := by
      apply CategoryTheory.Over.OverMorphism.ext
      change g0 ≫ (V j).ι = incW.left ≫ fi.left
      exact AlgebraicGeometry.IsOpenImmersion.lift_fac
        (V j).ι (incW.left ≫ fi.left) hRange
    let MF := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback fi.left).obj L
    let MV := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback incV.left).obj L
    let MFXW := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback incW.left).obj MF
    let MFW := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (incW ≫ fi).left).obj L
    let MVW := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback g.left).obj MV
    let MVWcomp := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (g ≫ incV).left).obj L
    letI : (generalAnalyticLineBundle Xi MF).IsContMDiff 𝓘(ℂ, Fin (d i) → ℂ) ω :=
      (algebraicLineBundleCore_isHolomorphic Xi MF).1 (d i)
    letI : (generalAnalyticLineBundle W MFXW).IsContMDiff 𝓘(ℂ, Fin (d i) → ℂ) ω :=
      (algebraicLineBundleCore_isHolomorphic W MFXW).1 (d i)
    letI : (generalAnalyticLineBundle W MFW).IsContMDiff 𝓘(ℂ, Fin (d i) → ℂ) ω :=
      (algebraicLineBundleCore_isHolomorphic W MFW).1 (d i)
    letI : (generalAnalyticLineBundle W MVW).IsContMDiff 𝓘(ℂ, Fin (d i) → ℂ) ω :=
      (algebraicLineBundleCore_isHolomorphic W MVW).1 (d i)
    letI : (generalAnalyticLineBundle W MVWcomp).IsContMDiff 𝓘(ℂ, Fin (d i) → ℂ) ω :=
      (algebraicLineBundleCore_isHolomorphic W MVWcomp).1 (d i)
    have hNatX := hNat incW (d i) (d i) MF
    have hNatY := hNat g (d i) (de j) MV
    have hCompXi := analyticPullbackCompositionChern
      (A := Xi) (B := X) (C := Y)
      (ga := ComplexPoint.openInclusion X (U i)) (gb := f) (r := d i) (L := L)
    have hCompXW := analyticPullbackCompositionChern
      (A := W) (B := Xi) (C := Y) (ga := incW) (gb := fi) (r := d i) (L := L)
    have hCompYW := analyticPullbackCompositionChern
      (A := W) (B := Yj) (C := Y) (ga := g) (gb := incV) (r := d i) (L := L)
    have hPointComp {A B C : Over (Spec ↧ℂ)} (p : A ⟶ B) (q : B ⟶ C) :
        TopCat.ofHom (Point.continuousMap (p ≫ q)) =
          TopCat.ofHom (Point.continuousMap p) ≫
            TopCat.ofHom (Point.continuousMap q) := by
      ext x
      rfl
    have hCohComp {A B C : Over (Spec ↧ℂ)} (p : A ⟶ B) (q : B ⟶ C)
        (α : AlgebraicTopology.Singular.Cohomology ℤ (TopCat.of (ComplexPoint C)) 2) :
        AlgebraicTopology.Singular.cohomologyMap ℤ 2
            (TopCat.ofHom (Point.continuousMap p))
            (AlgebraicTopology.Singular.cohomologyMap ℤ 2
              (TopCat.ofHom (Point.continuousMap q)) α) =
          AlgebraicTopology.Singular.cohomologyMap ℤ 2
            (TopCat.ofHom (Point.continuousMap (p ≫ q))) α := by
      rw [← LinearMap.comp_apply, ← AlgebraicTopology.Singular.cohomologyMap_comp]
      rw [← hPointComp p q]
    calc
      AlgebraicTopology.Singular.cohomologyMap ℤ 2
          (TopCat.ofHom (Point.continuousMap incW))
          (AlgebraicTopology.Singular.cohomologyMap ℤ 2
            (TopCat.ofHom (Point.continuousMap (ComplexPoint.openInclusion X (U i)))) cX)
        = AlgebraicTopology.Singular.cohomologyMap ℤ 2
            (TopCat.ofHom (Point.continuousMap incW))
            (integralFirstChernClass (d i) (ComplexPoint Xi)
              (generalAnalyticLineBundle Xi MU).Fiber) := by rw [hcXRestrict i]
      _ = AlgebraicTopology.Singular.cohomologyMap ℤ 2
            (TopCat.ofHom (Point.continuousMap incW))
            (integralFirstChernClass (d i) (ComplexPoint Xi)
              (generalAnalyticLineBundle Xi MF).Fiber) := by rw [← hCompXi]
      _ = integralFirstChernClass (d i) (ComplexPoint W)
            (generalAnalyticLineBundle W MFXW).Fiber := hNatX
      _ = integralFirstChernClass (d i) (ComplexPoint W)
            (generalAnalyticLineBundle W MFW).Fiber := hCompXW.symm
      _ = integralFirstChernClass (d i) (ComplexPoint W)
            (generalAnalyticLineBundle W MVWcomp).Fiber := by
          have hMorph : incW.left ≫ fi.left = g.left ≫ incV.left :=
            congrArg Over.Hom.left hFactor.symm
          have hMFW : MFW = MVWcomp := by
            dsimp [MFW, MVWcomp]
            exact congrArg (fun k : W.left ⟶ Y.left =>
              (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback k).obj L) hMorph
          let c1 : {N : TauCeti.AlgebraicGeometry.InvertibleSheaf W.left //
              (generalAnalyticLineBundle W N).IsContMDiff 𝓘(ℂ, Fin (d i) → ℂ) ω} →
              AlgebraicTopology.Singular.Cohomology ℤ (TopCat.of (ComplexPoint W)) 2 :=
            fun N => by
              letI : (generalAnalyticLineBundle W N.val).IsContMDiff
                  𝓘(ℂ, Fin (d i) → ℂ) ω := N.property
              exact integralFirstChernClass (d i) (ComplexPoint W)
                (generalAnalyticLineBundle W N.val).Fiber
          have hSMF : (generalAnalyticLineBundle W MFW).IsContMDiff
              𝓘(ℂ, Fin (d i) → ℂ) ω := inferInstance
          have hSMV : (generalAnalyticLineBundle W MVWcomp).IsContMDiff
              𝓘(ℂ, Fin (d i) → ℂ) ω := inferInstance
          have hPair :
              (⟨MFW, hSMF⟩ : {N : TauCeti.AlgebraicGeometry.InvertibleSheaf W.left //
                (generalAnalyticLineBundle W N).IsContMDiff 𝓘(ℂ, Fin (d i) → ℂ) ω}) =
                ⟨MVWcomp, hSMV⟩ := Subtype.ext hMFW
          simpa [c1] using congrArg c1 hPair
      _ = integralFirstChernClass (d i) (ComplexPoint W)
            (generalAnalyticLineBundle W MVW).Fiber := hCompYW
      _ = AlgebraicTopology.Singular.cohomologyMap ℤ 2
            (TopCat.ofHom (Point.continuousMap g))
            (integralFirstChernClass (de j) (ComplexPoint Yj)
              (generalAnalyticLineBundle Yj MV).Fiber) := hNatY.symm
      _ = AlgebraicTopology.Singular.cohomologyMap ℤ 2
            (TopCat.ofHom (Point.continuousMap g))
            (AlgebraicTopology.Singular.cohomologyMap ℤ 2
              (TopCat.ofHom (Point.continuousMap incV)) cY) := by
          rw [← hcYRestrict j]
      _ = AlgebraicTopology.Singular.cohomologyMap ℤ 2
            (TopCat.ofHom (Point.continuousMap incW))
            (AlgebraicTopology.Singular.cohomologyMap ℤ 2
              (TopCat.ofHom (Point.continuousMap fi)) cY) := by
          calc
            _ = AlgebraicTopology.Singular.cohomologyMap ℤ 2
                  (TopCat.ofHom (Point.continuousMap (g ≫ incV))) cY :=
                    hCohComp g incV cY
            _ = AlgebraicTopology.Singular.cohomologyMap ℤ 2
                  (TopCat.ofHom (Point.continuousMap (incW ≫ fi))) cY := by
                    rw [hFactor]
            _ = AlgebraicTopology.Singular.cohomologyMap ℤ 2
                  (TopCat.ofHom (Point.continuousMap incW))
                  (AlgebraicTopology.Singular.cohomologyMap ℤ 2
                    (TopCat.ofHom (Point.continuousMap fi)) cY) :=
                    (hCohComp incW fi cY).symm
      _ = AlgebraicTopology.Singular.cohomologyMap ℤ 2
            (TopCat.ofHom (Point.continuousMap incW))
            (AlgebraicTopology.Singular.cohomologyMap ℤ 2
              (TopCat.ofHom (Point.continuousMap (ComplexPoint.openInclusion X (U i))))
              (AlgebraicTopology.Singular.cohomologyMap ℤ 2
                (TopCat.ofHom (Point.continuousMap f)) cY)) := by
          apply congrArg (AlgebraicTopology.Singular.cohomologyMap ℤ 2
            (TopCat.ofHom (Point.continuousMap incW)))
          simpa [fi] using
            (hCohComp (ComplexPoint.openInclusion X (U i)) f cY).symm
  exact hGlobal

end HodgeAtoms
