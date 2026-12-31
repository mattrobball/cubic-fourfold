module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_dualizing_line_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_derived_flat_base_change_comparison
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change
public import HodgeAtoms.Nodes.«def».SchemeModuleDerivedPullbackComposition_public.derivedPullbackComp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.homologyDerivedPullbackFlat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.etaleCoverHelpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.moduleHomEtaleGluing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.derivedHomExtOfEtaleCover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.derivedPullbackTopDegree
import StacksFrontier.Algebra.Homology.DerivedCategory.InjectiveRepresents

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SymmetricAlgebra (homogeneousSubmodule projToSpec)
open _root_.AlgebraicGeometry.Scheme.Modules (derivedPushforwardBaseChange derivedPullbackComp
  derivedStructureSheaf derivedPullbackStructureSheafIso pullback)

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] _root_.HodgeAtoms.nodalTracePullbackHasLeftDerivedFunctor

local notation "L[" f "]" => Functor.totalLeftDerived
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q) DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
local notation "α[" f "]" => Functor.totalLeftDerivedCounit
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q) DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
set_option quotPrecheck false
local notation "R[" f "]" => Stacks.Duality.derivedPushforward f
local notation "OneTerm[" C "]" => CochainComplex.singleFunctor (Scheme.Modules C) (-1)
local notation "DualizingLine[" f "]" => schemeNodalDualizingLine (𝟙 _) f f (Category.comp_id f)
/-- `E[C, f]`: the direct image of the nodal line placed in degree `-1`. -/
local notation "E[" C ", " f "]" =>
  (R[f]).obj ((DerivedCategory.singleFunctor (Scheme.Modules C) (-1)).obj DualizingLine[f])
local notation "can[" g "]" => Iso.hom (derivedPullbackStructureSheafIso g)

/-- The maps on degree zero cohomology attached to a compatible family of maps are compatible with
restriction. -/
theorem sheafMap_chase {A B : Type*} [Category* A] [Category* B] (r : B ⥤ A)
    {b₀ b₁ b₂ b₃ b₄ : B} (β₀ : b₀ ≅ b₁) (ψ : b₀ ⟶ b₂) (β₂ : b₂ ⟶ b₃) (n : b₃ ⟶ b₄)
    {a₀ a₁ a₂ a₃ a₄ a₅ a₆ : A} (βr : a₀ ≅ r.obj b₀) (βr' : a₂ ⟶ r.obj b₂) (cM : r.obj b₁ ⟶ a₃)
    (cH : r.obj b₃ ⟶ a₅) (cN : r.obj b₄ ⟶ a₆) (e : a₀ ⟶ a₁) (βE : a₁ ≅ a₃) (p : a₀ ⟶ a₂) (o : a₂ ⟶ a₄)
    (ψ' : a₁ ⟶ a₄) (βO : a₄ ⟶ a₅) (n' : a₅ ⟶ a₆)
    (h1 : e ≫ βE.hom = βr.hom ≫ r.map β₀.hom ≫ cM) (h2 : o ≫ βO = βr' ≫ r.map β₂ ≫ cH)
    (h3 : p ≫ βr' = βr.hom ≫ r.map ψ) (h4 : p ≫ o = e ≫ ψ') (h5 : r.map n ≫ cN = cH ≫ n') :
    r.map (β₀.inv ≫ ψ ≫ β₂ ≫ n) ≫ cN = cM ≫ βE.inv ≫ ψ' ≫ βO ≫ n' := by
  rw [← cancel_epi (βr.hom ≫ r.map β₀.hom)]
  have e1 : (βr.hom ≫ r.map β₀.hom) ≫ r.map (β₀.inv ≫ ψ ≫ β₂ ≫ n) ≫ cN =
      βr.hom ≫ r.map ψ ≫ r.map β₂ ≫ r.map n ≫ cN := by
    simp only [Category.assoc, ← Functor.map_comp_assoc, Iso.hom_inv_id_assoc]
  have e2 : (βr.hom ≫ r.map β₀.hom) ≫ cM ≫ βE.inv ≫ ψ' ≫ βO ≫ n' = e ≫ ψ' ≫ βO ≫ n' := by
    simp only [Category.assoc]
    rw [← reassoc_of% h1, Iso.hom_inv_id_assoc]
  rw [e1, e2, h5, ← reassoc_of% h4, reassoc_of% h2, reassoc_of% h3]

/-- A map is recovered on degree zero cohomology from the map of sheaves attached to it. -/
theorem sheafMap_eq_chase {A B : Type*} [Category* A] [Category* B] (r : B ⥤ A) {b₀ b₁ b₂ : B}
    {a₀ a₁ : A} (βE : a₀ ≅ r.obj b₀) (βO : a₁ ≅ r.obj b₁) (n : b₁ ≅ b₂) (t : b₀ ⟶ b₁) (m : b₀ ⟶ b₂)
    (hm : t ≫ n.hom = m) (p p' : a₀ ⟶ a₁) (hp : p ≫ βO.hom = βE.hom ≫ r.map t)
    (h : r.map m = βE.inv ≫ p' ≫ βO.hom ≫ r.map n.hom) : p = p' := by
  subst hm
  rw [← cancel_mono (βO.hom ≫ r.map n.hom), reassoc_of% hp, ← Functor.map_comp, h,
    Iso.hom_inv_id_assoc]

/-- Two maps agree after restriction if they agree after restriction along the composite. -/
theorem restrict_eq_chase {A : Type*} [Category* A] {a₀ a₁ a₂ a₃ : A} (cE : a₀ ⟶ a₁) (cO : a₂ ≅ a₃)
    (p p' : a₀ ⟶ a₂) (t t' : a₁ ⟶ a₃) (h : p ≫ cO.hom = cE ≫ t) (h' : p' ≫ cO.hom = cE ≫ t')
    (e : t = t') : p = p' := by
  rw [← cancel_mono cO.hom, h, h', e]

/-- Compatible maps to the structure sheaf, given on the derived pullbacks to a sieve of affine
schemes that contains an étale cover, come from a map on the base. -/
theorem exists_derivedHom_of_etale_charts {S : Scheme.{u}} (E : DerivedCategory S.Modules)
    [E.IsLE 0] (hE : ((DerivedCategory.homologyFunctor S.Modules 0).obj E).IsQuasicoherent)
    (P : ∀ {R : CommRingCat.{u}}, (Spec R ⟶ S) → Prop)
    (hP : ∀ {R R' : CommRingCat.{u}} (r : Spec R' ⟶ Spec R) (q : Spec R ⟶ S), P q → P (r ≫ q))
    (hcover : ∀ s : S, ∃ (R : CommRingCat.{u}) (q : Spec R ⟶ S) (v : Spec R),
      Etale q ∧ q v = s ∧ P q)
    (ψ : ∀ {R : CommRingCat.{u}} (q : Spec R ⟶ S), P q →
      (L[q].obj E ⟶ L[q].obj (derivedStructureSheaf S)))
    (hψ : ∀ {R R' : CommRingCat.{u}} (r : Spec R' ⟶ Spec R) (q : Spec R ⟶ S) (h : P q),
      L[r].map (ψ q h) ≫ (derivedPullbackComp r q).hom.app (derivedStructureSheaf S) =
        (derivedPullbackComp r q).hom.app E ≫ ψ (r ≫ q) (hP r q h)) :
    ∃ τ : E ⟶ derivedStructureSheaf S, ∀ {R : CommRingCat.{u}} (q : Spec R ⟶ S) (h : P q),
      L[q].map τ = ψ q h := by
  classical
  obtain ⟨β, hβ⟩ := exists_homology_derivedPullback_flat.{u} 0
  choose R₀ q₀ v het hv hP₀ using hcover
  let n₀ := (DerivedCategory.singleFunctorCompHomologyFunctorIso S.Modules 0).app
    (SheafOfModules.unit S.ringCatSheaf)
  have hO : ∀ {T : Scheme.{u}} (q : T ⟶ S),
      (L[q].obj (derivedStructureSheaf S)).IsGE 0 ∧ (L[q].obj (derivedStructureSheaf S)).IsLE 0 := by
    intro T q
    have h := singleFunctor_isGE_isLE (SheafOfModules.unit T.ringCatSheaf)
    have := h.1
    have := h.2
    exact ⟨DerivedCategory.TStructure.t.isGE_of_iso (derivedPullbackStructureSheafIso q).symm 0,
      DerivedCategory.TStructure.t.isLE_of_iso (derivedPullbackStructureSheafIso q).symm 0⟩
  let σ : ∀ {R : CommRingCat.{u}} (q : Spec R ⟶ S) [Flat q], P q →
      ((pullback q).obj ((DerivedCategory.homologyFunctor S.Modules 0).obj E) ⟶
        (pullback q).obj (SheafOfModules.unit S.ringCatSheaf)) := fun {R} q _ h =>
    (β q).inv.app E ≫ (DerivedCategory.homologyFunctor (Spec R).Modules 0).map (ψ q h) ≫
      (β q).hom.app (derivedStructureSheaf S) ≫ (pullback q).map n₀.hom
  obtain ⟨m, hm⟩ := exists_hom_of_etale_charts ((DerivedCategory.homologyFunctor S.Modules 0).obj E)
    (SheafOfModules.unit S.ringCatSheaf) hE
    (show SheafOfModules.IsQuasicoherent (SheafOfModules.unit S.ringCatSheaf) from inferInstance)
    P hP q₀ het (fun y => ⟨y, v y, hv y⟩) hP₀ σ (by
      intro R R' r q _ _ h
      exact sheafMap_chase (pullback r) ((β q).app E)
        ((DerivedCategory.homologyFunctor (Spec R).Modules 0).map (ψ q h))
        ((β q).hom.app (derivedStructureSheaf S)) ((pullback q).map n₀.hom)
        ((β r).app (L[q].obj E)) ((β r).hom.app (L[q].obj (derivedStructureSheaf S))) _
        ((Scheme.Modules.pullbackComp r q).hom.app _) _
        ((DerivedCategory.homologyFunctor (Spec R').Modules 0).map ((derivedPullbackComp r q).hom.app E))
        ((β (r ≫ q)).app E)
        ((DerivedCategory.homologyFunctor (Spec R').Modules 0).map (L[r].map (ψ q h)))
        ((DerivedCategory.homologyFunctor (Spec R').Modules 0).map
          ((derivedPullbackComp r q).hom.app (derivedStructureSheaf S)))
        ((DerivedCategory.homologyFunctor (Spec R').Modules 0).map (ψ (r ≫ q) (hP r q h)))
        ((β (r ≫ q)).hom.app (derivedStructureSheaf S)) _
        (hβ r q E) (hβ r q (derivedStructureSheaf S)) ((β r).hom.naturality (ψ q h))
        (by rw [← Functor.map_comp, ← Functor.map_comp, hψ r q h])
        ((Scheme.Modules.pullbackComp r q).hom.naturality n₀.hom))
  obtain ⟨τ, hτ⟩ := (Stacks.DerivedCategory.bijective_homologyToSingle_of_isLE E
    (SheafOfModules.unit S.ringCatSheaf) 0).2 m
  have hτ' : (DerivedCategory.homologyFunctor S.Modules 0).map τ ≫ n₀.hom = m := hτ
  have h₀ : ∀ s, L[q₀ s].map τ = ψ (q₀ s) (hP₀ s) := by
    intro s
    have hfl : Flat (q₀ s) := (Etale.iff_flat_and_formallyUnramified.mp (het s)).1
    have := (derivedPullback_isLE_and_isQuasicoherent (q₀ s) E inferInstance hE).1
    have := (hO (q₀ s)).1
    have := (hO (q₀ s)).2
    apply derivedHom_ext_homologyZero
    exact sheafMap_eq_chase (pullback (q₀ s)) ((β (q₀ s)).app E)
      ((β (q₀ s)).app (derivedStructureSheaf S)) n₀ _ m hτ' _ _ ((β (q₀ s)).hom.naturality τ) (hm s)
  have hdown : ∀ {R R' : CommRingCat.{u}} (r : Spec R' ⟶ Spec R) (q : Spec R ⟶ S) (h : P q)
      (y : Spec R' ⟶ S) (hy : r ≫ q = y) (hPy : P y), L[q].map τ = ψ q h → L[y].map τ = ψ y hPy := by
    intro R R' r q h y hy hPy e
    subst hy
    rw [← cancel_epi ((derivedPullbackComp r q).hom.app E), ← hψ r q h, ← e]
    exact ((derivedPullbackComp r q).hom.naturality τ).symm
  have hup : ∀ {R R' : CommRingCat.{u}} (r : Spec R' ⟶ Spec R) (q : Spec R ⟶ S) (h : P q)
      (y : Spec R' ⟶ S) (hy : r ≫ q = y) (hPy : P y), L[y].map τ = ψ y hPy →
        L[r].map (L[q].map τ) = L[r].map (ψ q h) := by
    intro R R' r q h y hy hPy e
    subst hy
    exact restrict_eq_chase ((derivedPullbackComp r q).hom.app E)
      ((derivedPullbackComp r q).app (derivedStructureSheaf S)) _ _ _ _
      ((derivedPullbackComp r q).hom.naturality τ) (hψ r q h) e
  refine ⟨τ, fun {R} q h => ?_⟩
  have hL := derivedPullback_isLE_and_isQuasicoherent q E inferInstance hE
  have := hL.1
  rw [← cancel_mono (derivedPullbackStructureSheafIso q).hom]
  refine derivedHom_ext_of_etale_cover (L[q].obj E) hL.2 _ _ fun y => ?_
  let W := Limits.pullback q (q₀ (q y))
  obtain ⟨w, hw, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := q) (g := q₀ (q y)) y (v (q y))
    (hv (q y)).symm
  have hfst : Etale (Limits.pullback.fst q (q₀ (q y))) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback q (q₀ (q y))).flip (het (q y))
  obtain ⟨T, a, ha, z, hz⟩ : ∃ (T : CommRingCat.{u}) (a : Spec T ⟶ W) (_ : IsOpenImmersion a)
      (z : Spec T), a z = w := by
    obtain ⟨z, hz⟩ := W.affineCover.covers w
    have h : IsOpenImmersion (W.affineCover.f (W.affineCover.idx w)) := inferInstance
    exact ⟨_, W.affineCover.f (W.affineCover.idx w), h, z, hz⟩
  have hy₁ : (a ≫ Limits.pullback.snd q (q₀ (q y))) ≫ q₀ (q y) =
      (a ≫ Limits.pullback.fst q (q₀ (q y))) ≫ q := by
    rw [Category.assoc, Category.assoc, Limits.pullback.condition]
  have hPy := hP (a ≫ Limits.pullback.fst q (q₀ (q y))) q h
  refine ⟨T, a ≫ Limits.pullback.fst q (q₀ (q y)), z, inferInstance, ?_, ?_⟩
  · rw [Scheme.Hom.comp_apply, hz]; exact hw
  · rw [Functor.map_comp, Functor.map_comp]
    exact congrArg (fun t => t ≫ L[a ≫ Limits.pullback.fst q (q₀ (q y))].map
      (derivedPullbackStructureSheafIso q).hom)
      (hup (a ≫ Limits.pullback.fst q (q₀ (q y))) q h _ rfl hPy
        (hdown (a ≫ Limits.pullback.snd q (q₀ (q y))) (q₀ (q y)) (hP₀ (q y)) _ hy₁ hPy (h₀ (q y))))


end HodgeAtoms
