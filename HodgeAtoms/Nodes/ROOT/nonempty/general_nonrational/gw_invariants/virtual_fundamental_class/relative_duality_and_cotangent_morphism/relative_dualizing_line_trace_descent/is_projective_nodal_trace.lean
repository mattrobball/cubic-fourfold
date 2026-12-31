module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_derived_pushforward_composition_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_ordered_conormal_determinant
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.projective_space_differential_twist
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_space_normalized_trace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line_public.schemeNodalDualizingDescent

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules (derivedAdjunction derivedPullbackComp
  derivedStructureSheaf pullback pullbackComp pullbackCongr pullbackId pullbackObjUnitIso
  pullbackExteriorPowerComparison)
open TauCeti.SymmetricAlgebra (homogeneousSubmodule projToSpec)
open scoped MonoidalCategory

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

set_option quotPrecheck false in
local notation "R[" f "]" =>
  Stacks.Duality.derivedPushforward f

local notation "D[" X ", " j "]" => DerivedCategory.singleFunctor (Scheme.Modules X) j

/-- The composite trace for a chosen projective embedding. The immersion map is
tested on affine quotients using the actual normalized conormal orientations. -/
@[blueprint "is_projective_nodal_trace"]
noncomputable def IsProjectiveNodalTrace
    {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] (c : ℕ)
    (b : Module.Basis (ULift.{u} (Fin (c + 1 + 1))) R M)
    {C : Scheme.{u}} (f : C ⟶ Spec (CommRingCat.of R)) [PrestableFamily f]
    (i : C ⟶ Proj (homogeneousSubmodule R M)) [IsClosedImmersion i]
    (hi : i ≫ projToSpec R M = f)
    (τ : R[f].obj ((D[C, -1]).obj
      (schemeNodalDualizingLine (𝟙 _) f f (Category.comp_id f))) ⟶ derivedStructureSheaf _) :
    Prop := by
  let n := c + 1
  let S := Spec (CommRingCat.of R)
  let P := Proj (homogeneousSubmodule R M)
  let p := projToSpec R M
  let L := schemeNodalDualizingLine (𝟙 S) f f (Category.comp_id f)
  let T := Proj.twistingSheaf (homogeneousSubmodule R M) (-(n + 1 : ℤ))
  let α : (TopCat.Sheaf.pullback CommRingCat p.base).obj S.sheaf ⟶ P.sheaf :=
    ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat p.base).homEquiv
      S.sheaf P.sheaf).symm ⟨p.c⟩
  let Ω : P.Modules := (PresheafOfModules.sheafification (𝟙 P.ringCatSheaf.obj)).obj
    (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' α.hom)
  let eΩ : (SheafOfModules.exteriorPower P.sheaf n).obj Ω ≅ T :=
    (ExistsUnique.exists (projectiveSpaceDifferentialTwist n b)).choose
  let ω := (D[C, -1]).obj L
  let W := (D[P, -(n : ℤ)]).obj T
  let d : (D[P, -(n : ℤ)]).obj T ≅ (D[P, -1 - c]).obj T :=
    eqToIso (congrArg (fun j : ℤ => (D[P, j]).obj T) (by dsimp [n]; push_cast; omega))
  let ρ := Scheme.Modules.derivedPushforwardCompIso f i p hi
  let ideal {A : Type u} [CommRing A] (r : Fin c → A) :=
    Ideal.span (Set.range (dotProductEquiv A (Fin c) r))
  let quotient {A : Type u} [CommRing A] (r : Fin c → A) :=
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (ideal r)))
  refine Exists fun (τP : R[p].obj W ⟶ derivedStructureSheaf S) =>
    And (IsProjectiveSpaceNormalizedTrace n b τP) ?_
  refine Exists fun (hr : IsRegularClosedImmersion i) =>
    Exists fun (hs : SmoothOfRelativeDimension n p) =>
    Exists fun (rank : ∀ x : C, ∃ U : C.Opens, x ∈ U ∧
      Nonempty (SheafOfModules.free (R := C.ringCatSheaf.over U) (ULift.{u} (Fin c)) ≅
        i.conormal.obj.over U)) => ?_
  let chart : LCICurveChart f :=
    { W := C, e := 𝟙 C, etale := inferInstance, P := P, p := p, d := n
      positive := Nat.succ_pos c, smooth := hs, i := i, regular := hr
      comm := hi.trans (Category.id_comp f).symm, conormalRank := rank }
  let D := (SheafOfModules.exteriorPower C.sheaf n).obj ((pullback i).obj Ω)
  let E := (SheafOfModules.exteriorPower C.sheaf c).obj i.conormal.obj
  refine Exists fun (hΩ : Ω.IsQuasicoherent) => Exists fun (hD : D.IsQuasicoherent) => ?_
  letI : Ω.IsQuasicoherent := hΩ
  letI : D.IsQuasicoherent := hD
  let χ := (pullbackExteriorPowerComparison i n).app Ω
  let hχ : IsIso χ := inferInstance
  let αC := ((pullbackId C).app L).symm ≪≫
    schemeNodalDualizingLine_chartIso (𝟙 S) f f (Category.comp_id f) chart
  refine Exists fun (κ : R[i].obj ω ⟶ W) => And ?_ (And ?_ ?_)
  · exact τ = ρ.hom.app ω ≫ R[p].map κ ≫ τP
  · exact ∀ x : C,
      ∃ (A : CommRingCat.{u}) (r : Fin c → A) (a : Spec A ⟶ P)
        (_ : IsOpenImmersion a) (k : Spec (CommRingCat.of (A ⧸ ideal r)) ⟶ C)
        (sq : IsPullback k (quotient r) i a)
        (eI : (pullback a).obj i.ker.sheaf ≅ tilde (ModuleCat.of A (ideal r)))
        (eE : (pullback k).obj E ≅ 𝟙_ _) (_ : (pullback a).obj T ≅ tilde (ModuleCat.of A A)),
        RingTheory.Sequence.IsWeaklyRegular A (List.ofFn r) ∧
        IsOrderedConormalDeterminant i r a k sq eI eE ∧ ∃ y, k y = x
  · refine (∀ (A : CommRingCat.{u}) (r : Fin c → A) (a : Spec A ⟶ P) [IsOpenImmersion a]
      (k : Spec (CommRingCat.of (A ⧸ ideal r)) ⟶ C) [Flat k]
      (sq : IsPullback k (quotient r) i a)
      (eI : (pullback a).obj i.ker.sheaf ≅ tilde (ModuleCat.of A (ideal r)))
      (eE : (pullback k).obj E ≅ 𝟙_ _) (t : (pullback a).obj T ≅ tilde (ModuleCat.of A A))
      (_ : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn r))
      (_ : IsOrderedConormalDeterminant i r a k sq eI eE), ?_)
    let B := A ⧸ ideal r
    let Y := Spec (CommRingCat.of B)
    let q := quotient r
    let eD : (pullback k).obj D ≅ 𝟙_ Y.Modules :=
      (pullback k).mapIso ((@asIso _ _ _ _ χ hχ).symm ≪≫ (pullback i).mapIso eΩ) ≪≫
        (pullbackComp k i).app T ≪≫ (pullbackCongr sq.w).app T ≪≫
        ((pullbackComp q a).app T).symm ≪≫
        (pullback q).mapIso (t ≪≫ tildeSelf) ≪≫ pullbackObjUnitIso q
    let eLine := affineLocalDeterminantIdentification p i n hs (Nat.succ_pos c) hr rank
      k (𝟙_ Y.Modules) (𝟙_ Y.Modules) eD eE
    let ℓ := (pullback k).mapIso αC ≪≫ eLine ≪≫
      MonoidalCategory.tensorIso (Iso.refl _) (MonoidalClosed.unitNatIso.app _).symm ≪≫
      MonoidalCategory.rightUnitor _ ≪≫ tildeSelf.symm ≪≫
      (tilde.functor (CommRingCat.of B)).mapIso
        (ULift.moduleEquiv.toModuleIso :
          ModuleCat.of B (ULift.{u} B) ≅ ModuleCat.of B B).symm
    exact IsSchemeAffineKoszulTrace i L T (κ ≫ d.hom) r a k sq ℓ t

end HodgeAtoms
