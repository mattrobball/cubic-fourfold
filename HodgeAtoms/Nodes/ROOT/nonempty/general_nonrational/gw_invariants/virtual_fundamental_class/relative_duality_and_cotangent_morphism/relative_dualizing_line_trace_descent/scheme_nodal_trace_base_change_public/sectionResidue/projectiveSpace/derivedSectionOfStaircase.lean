module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.projective_space_top_cech_class
public import HodgeAtoms.Nodes.«def».SchemeDerivedStructureSheafUnit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.frames
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.degreeZero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_space_normalized_trace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.projective_space_differential_twist
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.unitOfIdentity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_derived_pushforward_composition_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.projective_space_top_cech_class.api

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.projectiveSpace.strictCechStaircase

public import Mathlib.CategoryTheory.Sites.SheafCohomology.ExactSequences
public import TauCeti.Algebra.Homology.HomologicalComplex.Basic

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.derived_section_evaluates_at_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.projectiveSpace.strictCechStaircase_ext
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.projectiveSpace.strictCechStaircase_cycles

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SymmetricAlgebra (homogeneousSubmodule ι_mem_homogeneousSubmodule projToSpec)
open _root_.AlgebraicGeometry.Scheme.Modules (pullback pullbackComp derivedStructureSheaf
  derivedPushforwardCompIso derivedPullbackStructureSheafIso)
open scoped MonoidalCategory

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

set_option quotPrecheck false in
local notation "R[" f "]" => Stacks.Duality.derivedPushforward f
local notation "D[" X ", " n "]" => DerivedCategory.singleFunctor (Scheme.Modules X) n
set_option quotPrecheck false in
local notation "ω[" f "]" => schemeNodalDualizingLine (𝟙 _) f f (Category.comp_id f)
set_option quotPrecheck false in
/-- The quotient map of `A` by the ideal of the sequence `r`. -/
local notation "quot[" A ", " r "]" => Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
  (Ideal.span (Set.range (dotProductEquiv A (Fin _) r)))))
set_option quotPrecheck false in
/-- The closed subscheme of `Spec A` cut out by the sequence `r`. -/
local notation "V[" A ", " r "]" => Spec (CommRingCat.of
  (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin _) r))))

attribute [local instance] _root_.HodgeAtoms.nodalTracePullbackHasLeftDerivedFunctor
local notation "L[" f "]" => Functor.totalLeftDerived
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q) DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))


open CategoryTheory.Limits TauCeti.CategoryTheory
open AlgebraicGeometry.Scheme.Modules (pushforward pullbackObjUnitIso pullbackPushforwardAdjunction)
local notation "K[" X ", " n "]" => CochainComplex.singleFunctor (Scheme.Modules X) n
local notation "O[" X "]" => SheafOfModules.unit (Scheme.ringCatSheaf X)
local notation "pc[" x "]" =>
  (@Ideal.primeCompl _ _ (HomogeneousIdeal.toIdeal (ProjectiveSpectrum.asHomogeneousIdeal x))
    (ProjectiveSpectrum.isPrime x))




/-- For a finite ordered affine cover with affine intersections and a quasi-coherent coefficient, if the adjunct of a derived section is represented in a resolution by a map admitting the signed staircase to an ordered cocycle, the section evaluates at the Leray image of that cocycle. -/
theorem derivedSectionOfStaircase {P S : Scheme.{u}} (p : P ⟶ S) (T : P.Modules) [T.IsQuasicoherent] (n : ℕ)
    (ξ : derivedStructureSheaf S ⟶ R[p].obj ((D[P, -(n : ℤ)]).obj T))
    {ι : Type u} [LinearOrder ι] [Finite ι] (U : ι → P.Opens)
    (hAffine : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U))
    (hcover : ⨆ i, U i = ⊤)
    (z : AddCommGrpCat.of (ULift.{u} ℤ) ⟶
      ((strictMonoCechComplexFunctor U).obj ((SheafOfModules.toSheaf P.ringCatSheaf).obj T).obj).X n)
    (hz : z ≫ ((strictMonoCechComplexFunctor U).obj
      ((SheafOfModules.toSheaf P.ringCatSheaf).obj T).obj).d n (n + 1) = 0)
    (I : CochainComplex P.Modules ℤ) (e : (K[P, -(n : ℤ)]).obj T ⟶ I)
    (he : QuasiIso e) (γ : (K[P, 0]).obj O[P] ⟶ I)
    (hγ : DerivedCategory.Q.map γ = (derivedPullbackStructureSheafIso p).inv ≫
        ((Scheme.Modules.derivedAdjunction p).homEquiv _ _).symm ξ ≫ DerivedCategory.Q.map e)
    (hw : strictCechStaircase U e γ z) :
    let A := ((SheafOfModules.toSheaf P.ringCatSheaf).obj T).obj
    let C := (strictMonoCechComplexFunctor U).obj A
    derivedSectionEvaluatesAtClass p T n
      ((AlgebraicGeometry.Scheme.Modules.homologyCechComplexIsoCohomology U hAffine hcover T n).hom
        (HomologicalComplex.homologyMap (strictMonoCechComplexHomotopyEquiv U A).inv n
          ((C.liftCycles' z (n + 1) (by simp) hz ≫ C.homologyπ n) (ULift.up (1 : ℤ))))) ξ := by
  intro A C
  let c :=
      ((AlgebraicGeometry.Scheme.Modules.homologyCechComplexIsoCohomology U hAffine hcover T n).hom
        (HomologicalComplex.homologyMap (strictMonoCechComplexHomotopyEquiv U A).inv n
          ((C.liftCycles' z (n + 1) (by simp) hz ≫ C.homologyπ n) (ULift.up (1 : ℤ)))))
  let F := SheafOfModules.toSheaf P.ringCatSheaf
  obtain ⟨J, a, i, b, g, hs, hi, hg, hn, h0, he'⟩ :=
    strictCechStaircase_cycles T n U hAffine hcover z hz I e he γ hw
  have h := strictCechStaircase_ext n (F.obj T) c J i b g hs hi hg hn
  rw [h0, he'] at h
  apply derivedSectionEvaluatesAtClass.of_evaluation
  intro W OP G unitSection constantUnit topClass ξP
  have hqe : IsIso (DerivedCategory.Q.map e) := by infer_instance
  let l := ((DerivedCategory.singleFunctors (Sheaf (Opens.grothendieckTopology P) AddCommGrpCat.{u})).shiftIso
    (n : ℤ) (-(n : ℤ)) 0 (add_neg_cancel _)).app (F.obj T)
  let m := (F.mapDerivedCategorySingleFunctor (-(n : ℤ))).app T
  let z' := F.mapDerivedCategory.mapIso (@asIso _ _ _ _ _ hqe) ≪≫ a
  have chase {A B C D E G H : DerivedCategory (Sheaf (Opens.grothendieckTopology P) AddCommGrpCat.{u})}
      (u : A ⟶ B) (v : B ⟶ C) (x : C ⟶ D) (m : D ≅ E) (l : G ≅ E)
      (z : D ≅ H) (t : A ⟶ G)
      (h : u ≫ v ≫ x ≫ z.hom = t ≫ l.hom ≫ m.inv ≫ z.hom) :
      u ≫ v ≫ x ≫ m.hom ≫ l.inv = t := by
    have q := (cancel_mono z.hom).mp (show (u ≫ v ≫ x) ≫ z.hom =
      (t ≫ l.hom ≫ m.inv) ≫ z.hom by simpa only [Category.assoc] using h)
    simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id] using
      congrArg (fun y => y ≫ m.hom ≫ l.inv) q
  have hx : F.mapDerivedCategory.map (DerivedCategory.Q.map γ) ≫ a.hom =
      F.mapDerivedCategory.map ξP ≫ z'.hom := by
    have hγ' : DerivedCategory.Q.map γ = ξP ≫ DerivedCategory.Q.map e := by
      dsimp only [ξP]
      rw [Category.assoc]
      exact hγ
    erw [hγ', Functor.map_comp, Category.assoc (F.mapDerivedCategory.map ξP)]
    rfl
  erw [hx] at h
  exact chase _ _ (F.mapDerivedCategory.map ξP) m l z' topClass h

end HodgeAtoms
