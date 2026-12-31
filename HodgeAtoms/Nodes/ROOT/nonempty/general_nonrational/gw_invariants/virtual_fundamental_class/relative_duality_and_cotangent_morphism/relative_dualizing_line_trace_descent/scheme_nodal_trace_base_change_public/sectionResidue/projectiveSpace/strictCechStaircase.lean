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

/-- For a complex I resolving T in degree minus n, a map from the unit in degree zero and an ordered degree n cochain z of T, there are cochains w in bidegrees (p,−p−1) ending with zero at p = n. The restrictions of the unit image, followed successively by the horizontal coboundaries of the preceding w, equal the vertical differentials of w plus the image of z with sign (−1) to the binomial n choose two at p = n. -/
def strictCechStaircase {P : Scheme.{u}} {ι : Type u} [Preorder ι] (U : ι → P.Opens)
    {T : P.Modules} {n : ℕ} {I : CochainComplex P.Modules ℤ}
    (e : (K[P, -(n : ℤ)]).obj T ⟶ I) (γ : (K[P, 0]).obj O[P] ⟶ I)
    (z : AddCommGrpCat.of (ULift.{u} ℤ) ⟶
      ((strictMonoCechComplexFunctor U).obj ((SheafOfModules.toSheaf P.ringCatSheaf).obj T).obj).X n) :
    Prop := by
  let F := SheafOfModules.toSheaf P.ringCatSheaf
  let C := strictMonoCechComplexFunctor (A := AddCommGrpCat.{u}) U
  let B := fun i => C.obj (F.obj (I.X i)).obj
  let z' := (C.map (F.map
    ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (-(n : ℤ)) T).inv ≫
      e.f (-(n : ℤ)))).hom).f n (z (ULift.up 1))
  let u := (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 O[P]).inv ≫ γ.f 0
  let one : (F.obj O[P]).obj.obj (op ⊤) := by
    change (P.presheaf.obj (op ⊤) : Type u)
    exact 1
  let s := (F.map u).hom.app (op ⊤) one
  let r : (B 0).X 0 := (strictMonoCechComplexLift U (F.obj (I.X 0)).obj
    (W := (F.obj (I.X 0)).obj.obj (op ⊤)) (fun _ =>
      (F.obj (I.X 0)).obj.map (homOfLE le_top).op)) s
  exact ∃ w : ∀ p : ℕ, (B (-(p : ℤ) - 1)).X p, w n = 0 ∧
    ∀ p : ℕ, p ≤ n →
      (show (B (-(p : ℤ))).X p from if hp : p = 0 then by subst p; simpa using r
       else (B (-(p : ℤ))).d (p - 1) p
        (by have h : -((p - 1 : ℕ) : ℤ) - 1 = -(p : ℤ) := by omega
            exact (eqToHom (congrArg (fun i => (B i).X (p - 1)) h)) (w (p - 1)))) =
      (C.map (F.map (I.d (-(p : ℤ) - 1) (-(p : ℤ)))).hom).f p (w p) +
        (if hp : p = n then by subst p; exact ((-1 : ℤ) ^ (n * (n - 1) / 2)) • z'
         else 0)

end HodgeAtoms
