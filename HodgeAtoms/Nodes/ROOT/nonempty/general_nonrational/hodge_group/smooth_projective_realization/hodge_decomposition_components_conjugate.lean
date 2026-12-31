module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional
public import Other.AlgebraicGeometry.ComplexPoint.Basic
public import TauCeti.Geometry.Manifold.IsManifold.RestrictScalars
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hodge_component.complex_conjugation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.lifted_component

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.hodge_decomposition_components_conjugate.clopen_restriction
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hodge_decomposition.conjugation_symmetry.de_rham_class_conj.integration_conjugation
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.api

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped Manifold ContDiff

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization

set_option cleanup.letToHave false in
/-- The conjugation symmetry of the componentwise Hodge pieces on cohomology. -/
@[blueprint "ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.hodge_decomposition_components_conjugate"]
theorem hodge_decomposition_components_conjugate
    (X : Over (Spec (CommRingCat.of ℂ))) [Smooth X.hom] [IsProjective X.hom]
    (hfinite : ∀ m : ℕ, FiniteDimensional ℚ
      ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj
        (ModuleCat.of ℚ (ULift.{0} ℚ))).obj (TopCat.of (ComplexPoint X))).homology m))
    (n : ℕ) :
    let H := TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
      (ModuleCat.of ℂ (ULift.{0} ℂ)) n
    let P (pq : ↥(Finset.antidiagonal n)) :
        Submodule ℂ (H.obj (Opposite.op (complexAnalytification.obj X)) : Type) :=
      ⨅ (Y : Over (Spec (CommRingCat.of ℂ))) (i : Y ⟶ X)
        (_ : IsOpenImmersion i.left) (_ : IsClosedImmersion i.left)
        (hI : AlgebraicGeometry.IsIntegral Y.left) (hS : Smooth Y.hom) (hP : IsProjective Y.hom),
        letI := hI
        letI := hS
        letI := hP
        let E := Fin (TopologicalSpace.dim Y.left) → ℂ
        letI : IsManifold 𝓘(ℝ, E) ∞ (ComplexPoint Y) :=
          IsManifold.restrictScalars ℝ
            (inferInstance : IsManifold 𝓘(ℂ, E) ∞ (ComplexPoint Y))
        ((Finset.mem_antidiagonal.mp pq.property) ▸
          HodgeAtoms.hodgeComponentULift (E := E) (ComplexPoint Y) pq.val.1 pq.val.2).comap
            (H.map (complexAnalytification.map i).op).hom
    let c := (HodgeAtoms.complexConjugation (ComplexPoint X) hfinite n).1
    ∀ pq : ↥(Finset.antidiagonal n),
      (P pq).map c =
        P ⟨(pq.val.2, pq.val.1), Finset.mem_antidiagonal.mpr
          ((Nat.add_comm _ _).trans (Finset.mem_antidiagonal.mp pq.property))⟩ := by
  intro H P c pq
  let swap (a : ↥(Finset.antidiagonal n)) : ↥(Finset.antidiagonal n) :=
    ⟨(a.val.2, a.val.1), Finset.mem_antidiagonal.mpr
      ((Nat.add_comm _ _).trans (Finset.mem_antidiagonal.mp a.property))⟩
  have hswap (a : ↥(Finset.antidiagonal n)) : swap (swap a) = a :=
    Subtype.ext rfl
  have hinv (x) : c (c x) = x :=
    (HodgeAtoms.complexConjugation (ComplexPoint X) hfinite n).2.2.2.1 x
  let V := H.obj (Opposite.op (complexAnalytification.obj X))
  have hforward (a : ↥(Finset.antidiagonal n)) {x : V} (hx : x ∈ P a) :
      c x ∈ P (swap a) := by
    refine (Submodule.mem_iInf (R := ℂ) (M := V) _).mpr fun Y => ?_
    refine (Submodule.mem_iInf (R := ℂ) (M := V) _).mpr fun i => ?_
    refine (Submodule.mem_iInf (R := ℂ) (M := V) _).mpr fun hOpen => ?_
    refine (Submodule.mem_iInf (R := ℂ) (M := V) _).mpr fun hClosed => ?_
    refine (Submodule.mem_iInf (R := ℂ) (M := V) _).mpr fun hI => ?_
    refine (Submodule.mem_iInf (R := ℂ) (M := V) _).mpr fun hS => ?_
    refine (Submodule.mem_iInf (R := ℂ) (M := V) _).mpr fun hProj => ?_
    letI := hOpen
    letI := hClosed
    letI := hI
    letI := hS
    letI := hProj
    let E := Fin (TopologicalSpace.dim Y.left) → ℂ
    letI : IsManifold 𝓘(ℝ, E) ∞ (ComplexPoint Y) :=
      IsManifold.restrictScalars ℝ
        (inferInstance : IsManifold 𝓘(ℂ, E) ∞ (ComplexPoint Y))
    let res := (H.map (complexAnalytification.map i).op).hom
    let J := TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E (ComplexPoint Y)
    let compare (k : ℕ) := HodgeAtoms.complexDeRhamComparison 𝓘(ℝ, E) (ComplexPoint Y) k
    let lift (k : ℕ) := ((HomologicalComplex.homologyFunctor _ _ k).mapIso
      (HodgeAtoms.singularCochainULiftIso ℂ (complexAnalytification.obj Y)).1.symm).hom.hom
    have hp (k p q : ℕ) (h : p + q = k) :
        ((h ▸ (HodgeAtoms.deRhamClass (E := E) (ComplexPoint Y)).2 p q).map (lift k)) =
          ((TauCeti.complexDeRhamCohomology.hodgePiece J k p q).map (compare k)).map (lift k) := by
      subst k
      rw [HodgeAtoms.deRhamClass_snd_eq_map_hodgePiece]
    have hUL (k p q : ℕ) (h : p + q = k) :
        (h ▸ HodgeAtoms.hodgeComponentULift (E := E) (ComplexPoint Y) p q) =
          ((h ▸ (HodgeAtoms.deRhamClass (E := E) (ComplexPoint Y)).2 p q).map (lift k)) := by
      subst k
      rfl
    have hY := ((Submodule.mem_iInf (R := ℂ) (M := V) _).mp hx) Y
    have hi := ((Submodule.mem_iInf (R := ℂ) (M := V) _).mp hY) i
    have ho := ((Submodule.mem_iInf (R := ℂ) (M := V) _).mp hi) hOpen
    have hc := ((Submodule.mem_iInf (R := ℂ) (M := V) _).mp ho) hClosed
    have hIntegral := ((Submodule.mem_iInf (R := ℂ) (M := V) _).mp hc) hI
    have hSmooth := ((Submodule.mem_iInf (R := ℂ) (M := V) _).mp hIntegral) hS
    have hxY := ((Submodule.mem_iInf (R := ℂ) (M := V) _).mp hSmooth) hProj
    have hxY' : res x ∈ ((Finset.mem_antidiagonal.mp a.property ▸
        (HodgeAtoms.deRhamClass (E := E) (ComplexPoint Y)).2 a.val.1 a.val.2).map (lift n)) := by
      erw [← hUL n a.val.1 a.val.2 (Finset.mem_antidiagonal.mp a.property)]
      exact hxY
    have hxY'' := (hp n a.val.1 a.val.2 (Finset.mem_antidiagonal.mp a.property)) ▸ hxY'
    obtain ⟨hfiniteY, hres⟩ := componentRestriction_complexConjugation X hfinite Y i n
    obtain ⟨y, ⟨z, hz, rfl⟩, hzy⟩ := hxY''
    have hz' : (TauCeti.complexDeRhamCohomology.conj
        (I := 𝓘(ℝ, E)) (M := ComplexPoint Y) n).toEquiv z ∈
          TauCeti.complexDeRhamCohomology.hodgePiece J n a.val.2 a.val.1 := by
      rw [← TauCeti.complexDeRhamCohomology.map_conj_hodgePiece]
      exact ⟨z, hz, rfl⟩
    let cY := (HodgeAtoms.complexConjugation (ComplexPoint Y) hfiniteY n).1
    have hIntegration : cY (lift n (compare n z)) = lift n (compare n
        ((TauCeti.complexDeRhamCohomology.conj
          (I := 𝓘(ℝ, E)) (M := ComplexPoint Y) n).toEquiv z)) :=
      HodgeAtoms.integrationComparisonULift_conj (E := E) (ComplexPoint Y) hfiniteY n z
    have hr := (hres x).trans ((congrArg (fun w => cY w) hzy.symm).trans hIntegration)
    have hgoalHM : res (c x) ∈ ((TauCeti.complexDeRhamCohomology.hodgePiece J n a.val.2 a.val.1).map
        (compare n)).map (lift n) :=
      ⟨_, ⟨_, hz', rfl⟩, hr.symm⟩
    have hgoal := (hUL n a.val.2 a.val.1 (Finset.mem_antidiagonal.mp (swap a).property)).symm ▸
      ((hp n a.val.2 a.val.1 (Finset.mem_antidiagonal.mp (swap a).property)).symm ▸ hgoalHM)
    exact hgoal
  change (P pq).map c = P (swap pq)
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact hforward pq hx
  · intro x hx
    refine ⟨c x, ?_, hinv x⟩
    exact hswap pq ▸ hforward (swap pq) hx

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization
