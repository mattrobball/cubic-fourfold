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

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.projectiveSpace.koszulChartHomotopy

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.projectiveSpace.strictCechStaircase.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.projectiveSpace.koszulChartHomotopy.api
import TauCeti.Data.Fin.Basic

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

/-- For an ordered cover of n plus one opens with only the jth meeting the source of a morphism, suppose the n chart equations are units on the corresponding pairwise overlaps and the frame on the full intersection is the product of the equations times the given cochain with sign (−1)^j. Then a Koszul chart homotopy for the unit composite yields the signed ordered staircase. -/
theorem koszulCechCochains {P S : Scheme.{u}} {n : ℕ} (σ : S ⟶ P)
    (U : ULift.{u} (Fin (n + 1)) → P.Opens) (j : ULift.{u} (Fin (n + 1)))
    (V : P.Opens) (y : Fin n → Γ(P, V)) {T : P.Modules} (t : Γ(T, V))
    {I : CochainComplex P.Modules ℤ} (e : (K[P, -(n : ℤ)]).obj T ⟶ I)
    (φ : (K[P, 0]).obj ((pushforward σ).obj O[S]) ⟶ I) :
    let B := ((SheafOfModules.toSheaf P.ringCatSheaf).obj T).obj
    let γ := (K[P, 0]).map ((pullbackPushforwardAdjunction σ).homEquiv _ _ (pullbackObjUnitIso σ).hom) ≫ φ
    ∀ (z : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ ((strictMonoCechComplexFunctor U).obj B).X n)
    (hV : V = U j)
    (hdis : ∀ l, l ≠ j → σ ⁻¹ᵁ U l = ⊥)
    (hy : ∀ (i : Fin n) (W : P.Opens) (h : W ≤ V), W ≤ U (ULift.up (j.down.succAbove i)) →
      IsUnit (P.presheaf.map (homOfLE h).op (y i)))
    (ht : ∀ a : {a : Fin (n + 1) → ULift.{u} (Fin (n + 1)) // StrictMono a},
      let W := ∏ᶜ fun l ↦ U (a.val l)
      ∀ h : W ≤ V, T.presheaf.map (homOfLE h).op t =
        ((-1 : ℤ) ^ j.down.val) • ((∏ i, P.presheaf.map (homOfLE h).op (y i)) •
          (show Γ(T, W) from (strictMonoCechComplexπ U B a) (z (ULift.up 1))))),
    koszulChartHomotopy V y t e γ → strictCechStaircase U e γ z := by
  classical
  intro B γ z hV hdis hy ht hhom
  rw [koszulChartHomotopy_iff] at hhom
  rw [strictCechStaircase_iff]
  obtain ⟨H, hHn, hH0, hHsucc⟩ := hhom
  let F := SheafOfModules.toSheaf P.ringCatSheaf
  let C := strictMonoCechComplexFunctor (A := AddCommGrpCat.{u}) U
  let Bi (i : ℤ) := C.obj (F.obj (I.X i)).obj
  let u : O[P] ⟶ I.X 0 :=
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 O[P]).inv ≫ γ.f 0
  let v : T ⟶ I.X (-(n : ℤ)) :=
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (-(n : ℤ)) T).inv ≫ e.f (-(n : ℤ))
  -- Componentwise extensionality for ordered Čech cochains
  have hXext (d : ℤ) (p : ℕ) (x₁ x₂ : ToType ((Bi d).X p))
      (h : ∀ a : {a : Fin (p + 1) → ULift.{u} (Fin (n + 1)) // StrictMono a},
        strictMonoCechComplexπ U (F.obj (I.X d)).obj a x₁ =
          strictMonoCechComplexπ U (F.obj (I.X d)).obj a x₂) : x₁ = x₂ := by
    let g (x : ToType ((Bi d).X p)) : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ (Bi d).X p :=
      AddCommGrpCat.ofHom (AddMonoidHom.mk' (fun k : ULift.{u} ℤ => k.down • x)
        (fun a b => add_zsmul x a.down b.down))
    have hg : g x₁ = g x₂ := by
      refine strictMonoCechComplexFunctor_obj_X_hom_ext U (F.obj (I.X d)).obj fun a => ?_
      refine ConcreteCategory.hom_ext _ _ fun k => ?_
      change strictMonoCechComplexπ U (F.obj (I.X d)).obj a (k.down • x₁) =
        strictMonoCechComplexπ U (F.obj (I.X d)).obj a (k.down • x₂)
      rw [map_zsmul, map_zsmul, h a]
    have h1 := ConcreteCategory.congr_hom hg (ULift.up (1 : ℤ))
    change (1 : ℤ) • x₁ = (1 : ℤ) • x₂ at h1
    rwa [one_zsmul, one_zsmul] at h1
  -- General eqToHom transport laws (avoiding unfolding complex terms)
  have heqToHom_π {i₁ i₂ : ℤ} (h : i₁ = i₂) (p : ℕ)
      (a : {a : Fin (p + 1) → ULift.{u} (Fin (n + 1)) // StrictMono a})
      (x : ToType ((Bi i₁).X p)) :
      strictMonoCechComplexπ U (F.obj (I.X i₂)).obj a
        ((eqToHom (congrArg (fun i => (Bi i).X p) h)) x) =
      (eqToHom (congrArg I.X h)).app (∏ᶜ fun m => U (a.1 m))
        (strictMonoCechComplexπ U (F.obj (I.X i₁)).obj a x) := by
    subst h
    rfl
  have hz_π (a : {a : Fin (n + 1) → ULift.{u} (Fin (n + 1)) // StrictMono a}) :
      strictMonoCechComplexπ U ((SheafOfModules.toSheaf P.ringCatSheaf).obj (I.X (-(n : ℤ)))).obj a
        ((((strictMonoCechComplexFunctor U).map ((SheafOfModules.toSheaf P.ringCatSheaf).map
          ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (-(n : ℤ)) T).inv ≫
            e.f (-(n : ℤ)))).hom).f n) (z (ULift.up 1))) =
      ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (-(n : ℤ)) T).inv ≫
        e.f (-(n : ℤ))).app (∏ᶜ fun m => U (a.1 m)) (strictMonoCechComplexπ U B a (z (ULift.up 1))) :=
    ConcreteCategory.congr_hom
      (strictMonoCechComplexFunctor_map_f_π U (F.map v).hom n a) (z (ULift.up 1))
  -- Combinatorics for removing `j.down` from `Fin (n + 1)`
  let removeIdx (x : Fin (n + 1)) (hx : x ≠ j.down) : Fin n :=
    if h : x.val < j.down.val then ⟨x.val, by omega⟩
    else ⟨x.val - 1, by
      have : x.val ≠ j.down.val := fun e => hx (Fin.ext e)
      omega⟩
  have hsuccAbove_removeIdx (x : Fin (n + 1)) (hx : x ≠ j.down) :
      j.down.succAbove (removeIdx x hx) = x := by
    apply Fin.ext
    have hne : x.val ≠ j.down.val := fun e => hx (Fin.ext e)
    by_cases h : x.val < j.down.val
    · have hr : removeIdx x hx = ⟨x.val, by omega⟩ := dite_eq_left h
      rw [hr, Fin.val_succAbove, ite_eq_left h]
    · have hr : removeIdx x hx = ⟨x.val - 1, by omega⟩ := dite_eq_right h
      rw [hr, Fin.val_succAbove]
      have hge : ¬ ((⟨x.val - 1, by omega⟩ : Fin n).val < j.down.val) := by
        dsimp only; omega
      rw [ite_eq_right hge]
      dsimp only
      omega
  have hremoveIdx_succAbove (r : Fin n) (hx : j.down.succAbove r ≠ j.down) :
      removeIdx (j.down.succAbove r) hx = r :=
    Fin.succAbove_right_injective (hsuccAbove_removeIdx _ hx)
  let sTuple (p : ℕ) (a : {a : Fin (p + 1) → ULift.{u} (Fin (n + 1)) // StrictMono a})
      (l : Fin (p + 1)) (hl : a.1 l = j) : Fin p → Fin n :=
    fun k => removeIdx (a.1 (l.succAbove k)).down (fun e =>
      Fin.succAbove_ne l k (a.2.injective (ULift.down_injective (e.trans (congrArg ULift.down hl).symm))))
  have hsTuple_spec (p : ℕ) (a : {a : Fin (p + 1) → ULift.{u} (Fin (n + 1)) // StrictMono a})
      (l : Fin (p + 1)) (hl : a.1 l = j) (k : Fin p) :
      j.down.succAbove (sTuple p a l hl k) = (a.1 (l.succAbove k)).down :=
    hsuccAbove_removeIdx (a.1 (l.succAbove k)).down (fun e =>
      Fin.succAbove_ne l k (a.2.injective (ULift.down_injective (e.trans (congrArg ULift.down hl).symm))))
  have hsTuple_strictMono (p : ℕ) (a : {a : Fin (p + 1) → ULift.{u} (Fin (n + 1)) // StrictMono a})
      (l : Fin (p + 1)) (hl : a.1 l = j) : StrictMono (sTuple p a l hl) := by
    intro k₁ k₂ hk
    have hlt : (a.1 (l.succAbove k₁)).down < (a.1 (l.succAbove k₂)).down :=
      a.2 (Fin.strictMono_succAbove l hk)
    rw [← hsTuple_spec p a l hl k₁, ← hsTuple_spec p a l hl k₂] at hlt
    exact (Fin.strictMono_succAbove j.down).lt_iff_lt.mp hlt
  -- Open inclusions and unit factors for a tuple containing `j`
  let Wopen {p : ℕ} (a : {a : Fin (p + 1) → ULift.{u} (Fin (n + 1)) // StrictMono a}) : P.Opens :=
    ∏ᶜ fun m => U (a.1 m)
  have hWaV {p : ℕ} (a : {a : Fin (p + 1) → ULift.{u} (Fin (n + 1)) // StrictMono a})
      (l : Fin (p + 1)) (hl : a.1 l = j) : Wopen a ≤ V := by
    rw [hV, ← hl]
    exact (Limits.Pi.π (fun m => U (a.1 m)) l).le
  have hWa_succ {p : ℕ} (a : {a : Fin (p + 1) → ULift.{u} (Fin (n + 1)) // StrictMono a})
      (l : Fin (p + 1)) (hl : a.1 l = j) (k : Fin p) :
      Wopen a ≤ U (ULift.up (j.down.succAbove (sTuple p a l hl k))) := by
    have heq : ULift.up (j.down.succAbove (sTuple p a l hl k)) = a.1 (l.succAbove k) :=
      ULift.down_injective (hsTuple_spec p a l hl k)
    rw [heq]
    exact (Limits.Pi.π (fun m => U (a.1 m)) (l.succAbove k)).le
  let uFactor {p : ℕ} (a : {a : Fin (p + 1) → ULift.{u} (Fin (n + 1)) // StrictMono a})
      (l : Fin (p + 1)) (hl : a.1 l = j) (k : Fin p) : (Γ(P, Wopen a))ˣ :=
    (hy (sTuple p a l hl k) (Wopen a) (hWaV a l hl) (hWa_succ a l hl k)).unit
  let uProd {p : ℕ} (a : {a : Fin (p + 1) → ULift.{u} (Fin (n + 1)) // StrictMono a})
      (l : Fin (p + 1)) (hl : a.1 l = j) : (Γ(P, Wopen a))ˣ :=
    ∏ k : Fin p, uFactor a l hl k
  have huProd_val {p : ℕ} (a : {a : Fin (p + 1) → ULift.{u} (Fin (n + 1)) // StrictMono a})
      (l : Fin (p + 1)) (hl : a.1 l = j) :
      ((uProd a l hl : (Γ(P, Wopen a))ˣ) : Γ(P, Wopen a)) =
        ∏ k : Fin p, P.presheaf.map (homOfLE (hWaV a l hl)).op (y (sTuple p a l hl k)) := by
    change (Units.coeHom (Γ(P, Wopen a))) (∏ k : Fin p, uFactor a l hl k) = _
    rw [map_prod]
    simp only [Units.coeHom_apply, uFactor, IsUnit.unit_spec]
  -- Define the ordered Čech cochain components
  let wCompAt (p : ℕ) (a : {a : Fin (p + 1) → ULift.{u} (Fin (n + 1)) // StrictMono a})
      (l : Fin (p + 1)) (hl : a.1 l = j) : Γ(I.X (-(p : ℤ) - 1), Wopen a) :=
    ((-1 : ℤ) ^ (l : ℕ)) •
      ((((uProd a l hl)⁻¹ : (Γ(P, Wopen a))ˣ) : Γ(P, Wopen a)) •
        (I.X (-(p : ℤ) - 1)).presheaf.map (homOfLE (hWaV a l hl)).op (H p (sTuple p a l hl)))
  let wComp (p : ℕ) (a : {a : Fin (p + 1) → ULift.{u} (Fin (n + 1)) // StrictMono a}) :
      Γ(I.X (-(p : ℤ) - 1), Wopen a) :=
    if h : ∃ l, a.1 l = j then wCompAt p a h.choose h.choose_spec else 0
  have hwComp_of_mem (p : ℕ) (a : {a : Fin (p + 1) → ULift.{u} (Fin (n + 1)) // StrictMono a})
      (l : Fin (p + 1)) (hl : a.1 l = j) : wComp p a = wCompAt p a l hl := by
    have h : ∃ l', a.1 l' = j := ⟨l, hl⟩
    rw [show wComp p a = wCompAt p a h.choose h.choose_spec from dite_eq_left h]
    have huniq : h.choose = l := a.2.injective (h.choose_spec.trans hl.symm)
    subst huniq
    rfl
  have hwComp_of_not_mem (p : ℕ) (a : {a : Fin (p + 1) → ULift.{u} (Fin (n + 1)) // StrictMono a})
      (h : ∀ l, a.1 l ≠ j) : wComp p a = 0 :=
    dite_eq_right (fun ⟨l, hl⟩ => h l hl)
  let wLift (p : ℕ) : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ (Bi (-(p : ℤ) - 1)).X p :=
    strictMonoCechComplexLift U (F.obj (I.X (-(p : ℤ) - 1))).obj
      (W := AddCommGrpCat.of (ULift.{u} ℤ))
      (fun a => AddCommGrpCat.ofHom (AddMonoidHom.mk'
        (fun k : ULift.{u} ℤ => k.down • wComp p a)
        (fun x y => add_zsmul (wComp p a) x.down y.down)))
  let w (p : ℕ) : ToType ((Bi (-(p : ℤ) - 1)).X p) := wLift p (ULift.up 1)
  have hw_π (p : ℕ) (a : {a : Fin (p + 1) → ULift.{u} (Fin (n + 1)) // StrictMono a}) :
      strictMonoCechComplexπ U (F.obj (I.X (-(p : ℤ) - 1))).obj a (w p) = wComp p a := by
    have h := ConcreteCategory.congr_hom
      (strictMonoCechComplexLift_π U (F.obj (I.X (-(p : ℤ) - 1))).obj _ a :
        wLift p ≫ strictMonoCechComplexπ U (F.obj (I.X (-(p : ℤ) - 1))).obj a = _)
      (ULift.up (1 : ℤ))
    rw [ConcreteCategory.comp_apply] at h
    exact h.trans (one_zsmul (wComp p a))
  -- Sign identity for deletion before/after `l`
  have hsign (q : ℕ) (l : Fin (q + 2)) (i : Fin (q + 1)) :
      (-1 : ℤ) ^ ((l.succAbove i : Fin (q + 2)) : ℕ) *
        (-1 : ℤ) ^ ((i.predAbove l : Fin (q + 1)) : ℕ) =
      -((-1 : ℤ) ^ (l : ℕ) * (-1 : ℤ) ^ (i : ℕ)) := by
    rw [Fin.val_succAbove, Fin.val_predAbove]
    split_ifs with h
    · have h1 : (i : ℕ) + ((l : ℕ) - 1) + 1 = (l : ℕ) + (i : ℕ) := by omega
      rw [← pow_add, ← pow_add, ← h1, pow_succ]
      ring
    · have h1 : ((i : ℕ) + 1) + (l : ℕ) = ((l : ℕ) + (i : ℕ)) + 1 := by omega
      rw [← pow_add, ← pow_add, h1, pow_succ]
      ring
  -- Factor `u` through `pushforward σ` for vanishing on opens disjoint from `σ`
  have hu_factor :
      u = ((pullbackPushforwardAdjunction σ).homEquiv _ _ (pullbackObjUnitIso σ).hom) ≫
        ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
          ((pushforward σ).obj O[S])).inv ≫ φ.f 0) := by
    dsimp only [u, γ]
    rw [HomologicalComplex.comp_f, HomologicalComplex.single_map_f_self_assoc]
    exact (Iso.inv_hom_id_assoc
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ P.Modules)) _).trans
      (Category.assoc _ _ _)
  have hu_nat {W₁ W₂ : P.Opens} (hle : W₁ ≤ W₂) :
      (I.X 0).presheaf.map (homOfLE hle).op
        (Scheme.Modules.Hom.app (X := P) u W₂ (1 : P.presheaf.obj (op W₂))) =
      Scheme.Modules.Hom.app (X := P) u W₁ (1 : P.presheaf.obj (op W₁)) := by
    refine (Scheme.Modules.Hom.naturality_apply (X := P) (M := (O[P] : P.Modules))
      (N := I.X 0) u (homOfLE hle) (1 : P.presheaf.obj (op W₂))).symm.trans ?_
    congr 1
    exact map_one (P.presheaf.map (homOfLE hle).op).hom
  -- Top-degree tuple is the identity up to `ULift`
  have htop_tuple (a : {a : Fin (n + 1) → ULift.{u} (Fin (n + 1)) // StrictMono a})
      (m : Fin (n + 1)) : a.1 m = ULift.up m := by
    have h : (fun k => (a.1 k).down) = id := StrictMono.eq_id (fun _ _ h => a.2 h)
    exact ULift.down_injective (congrFun h m)
  refine ⟨w, ?_, ?_, ?_⟩
  -- 1. `w n = 0`
  · refine hXext (-(n : ℤ) - 1) n (w n) 0 fun a => ?_
    rw [hw_π n a, map_zero]
    by_cases hex : ∃ l, a.1 l = j
    · obtain ⟨l, hl⟩ := hex
      rw [hwComp_of_mem n a l hl]
      dsimp only [wCompAt]
      rw [hHn, map_zero, smul_zero, smul_zero]
      rfl
    · exact hwComp_of_not_mem n a (fun l hl => hex ⟨l, hl⟩)
  -- 2. Degree `p = 0`
  · refine hXext 0 0 _ _ fun a => ?_
    have hL : strictMonoCechComplexπ U (F.obj (I.X 0)).obj a
        ((strictMonoCechComplexLift U (F.obj (I.X 0)).obj
          (W := (F.obj (I.X 0)).obj.obj (op ⊤))
          (fun _ => (F.obj (I.X 0)).obj.map (homOfLE le_top).op))
          ((F.map u).hom.app (op ⊤) (1 : P.presheaf.obj (op ⊤)))) =
        Scheme.Modules.Hom.app (X := P) u (Wopen a) (1 : P.presheaf.obj (op (Wopen a))) := by
      have h1 := ConcreteCategory.congr_hom
        (strictMonoCechComplexLift_π U (F.obj (I.X 0)).obj
          (W := (F.obj (I.X 0)).obj.obj (op ⊤))
          (fun _ => (F.obj (I.X 0)).obj.map (homOfLE le_top).op) a)
        ((F.map u).hom.app (op ⊤) (1 : P.presheaf.obj (op ⊤)))
      rw [ConcreteCategory.comp_apply] at h1
      exact h1.trans (hu_nat le_top)
    have hR1 : strictMonoCechComplexπ U (F.obj (I.X 0)).obj a
        ((C.map (F.map (I.d (-((0 : ℕ) : ℤ) - 1) 0)).hom).f 0 (w 0)) =
        (I.d (-((0 : ℕ) : ℤ) - 1) 0).app (Wopen a) (wComp 0 a) := by
      have h1 := ConcreteCategory.congr_hom
        (strictMonoCechComplexFunctor_map_f_π U
          (F.map (I.d (-((0 : ℕ) : ℤ) - 1) 0)).hom 0 a) (w 0)
      rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hw_π 0 a] at h1
      exact h1
    rw [hL, map_add, hR1]
    by_cases ha0 : a.1 0 = j
    · -- Case A: `a.1 0 = j`
      rw [hwComp_of_mem 0 a 0 ha0]
      have hW : Wopen a ≤ V := hWaV a 0 ha0
      rw [← hu_nat hW, hH0 (sTuple 0 a 0 ha0), map_add, ← Scheme.Modules.Hom.naturality_apply]
      have hw0 : wCompAt 0 a 0 ha0 =
          (I.X (-((0 : ℕ) : ℤ) - 1)).presheaf.map (homOfLE hW).op (H 0 (sTuple 0 a 0 ha0)) := by
        simp only [wCompAt, Fin.val_zero, pow_zero, uProd, Finset.univ_eq_empty,
          Finset.prod_empty, inv_one, Units.val_one, one_smul]
      rw [hw0]
      congr 1
      split_ifs with hn
      · subst hn
        simp only [eqToHom_refl, Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]
        have hz0 : strictMonoCechComplexπ U (F.obj (I.X 0)).obj a
            ((((strictMonoCechComplexFunctor U).map ((SheafOfModules.toSheaf P.ringCatSheaf).map
              ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (-((0 : ℕ) : ℤ)) T).inv ≫
                e.f (-((0 : ℕ) : ℤ)))).hom).f 0) (z (ULift.up 1))) =
            ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (-((0 : ℕ) : ℤ)) T).inv ≫
              e.f (-((0 : ℕ) : ℤ))).app (Wopen a) (strictMonoCechComplexπ U B a (z (ULift.up 1))) :=
          hz_π a
        rw [hz0, ← Scheme.Modules.Hom.naturality_apply, ht a hW]
        have hj0 : j.down.val = 0 := Nat.lt_one_iff.mp j.down.isLt
        simp only [hj0, pow_zero, Finset.univ_eq_empty, Finset.prod_empty, one_smul]
        congr 1
        exact one_smul Γ(P, Wopen a) _
      · rw [map_zero, map_zero]
        rfl
    · -- Case B: `a.1 0 ≠ j`
      have hnot : ∀ l : Fin 1, a.1 l ≠ j := fun l => by
        rw [Fin.eq_zero l]
        exact ha0
      have hn : n ≠ 0 := by
        rintro rfl
        exact ha0 (ULift.down_injective ((Fin.eq_zero _).trans (Fin.eq_zero _).symm))
      rw [hwComp_of_not_mem 0 a hnot, map_zero, dite_eq_right hn, map_zero]
      change _ = (0 : Γ(I.X 0, Wopen a)) + 0
      rw [add_zero]
      have hbot : σ ⁻¹ᵁ Wopen a = ⊥ := by
        refine le_bot_iff.mp ?_
        have hle : Wopen a ≤ U (a.1 0) := (Limits.Pi.π (fun m => U (a.1 m)) 0).le
        exact (show σ ⁻¹ᵁ Wopen a ≤ σ ⁻¹ᵁ U (a.1 0) from fun x hx => hle hx).trans
          (le_of_eq (hdis (a.1 0) ha0))
      rw [hu_factor]
      have hsub : Subsingleton (Γ((pushforward σ).obj O[S], Wopen a)) := by
        change Subsingleton (S.presheaf.obj (op (σ ⁻¹ᵁ Wopen a)))
        rw [hbot]
        infer_instance
      let x0 : Γ((pushforward σ).obj (O[S] : S.Modules), Wopen a) :=
        (Scheme.Modules.Hom.app (X := P) (M := (O[P] : P.Modules))
          (N := (pushforward σ).obj (O[S] : S.Modules))
          ((pullbackPushforwardAdjunction σ).homEquiv _ _ (pullbackObjUnitIso σ).hom)
          (Wopen a)) (1 : P.presheaf.obj (op (Wopen a)))
      have hx0 : x0 = 0 := Subsingleton.elim x0 0
      change ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
        ((pushforward σ).obj (O[S] : S.Modules))).inv ≫ φ.f 0).app (Wopen a) x0 = 0
      rw [hx0, map_zero]
  -- 3. Positive degree `p = q + 1 ≤ n`
  · intro q hqn
    refine hXext (-((q + 1 : ℕ) : ℤ)) (q + 1) _ _ fun a => ?_
    have hdeg : -(q : ℤ) - 1 = -((q + 1 : ℕ) : ℤ) := by omega
    let τ : I.X (-(q : ℤ) - 1) ⟶ I.X (-((q + 1 : ℕ) : ℤ)) :=
      eqToHom (congrArg I.X hdeg)
    -- Compute LHS at `a` using `strictMonoCechComplexFunctor_obj_d_comp_π`
    have hL : strictMonoCechComplexπ U (F.obj (I.X (-((q + 1 : ℕ) : ℤ)))).obj a
        ((Bi (-((q + 1 : ℕ) : ℤ))).d q (q + 1)
          ((eqToHom (congrArg (fun i => (Bi i).X q) hdeg)) (w q))) =
        ∑ m : Fin (q + 2), (-1 : ℤ) ^ (m : ℕ) •
          (I.X (-((q + 1 : ℕ) : ℤ))).presheaf.map
            (Pi.lift fun x => Pi.π (fun k => U (a.1 k)) (m.succAbove x)).op
            (τ.app (Wopen ⟨a.1 ∘ m.succAbove, a.2.comp (Fin.strictMono_succAbove m)⟩)
              (wComp q ⟨a.1 ∘ m.succAbove, a.2.comp (Fin.strictMono_succAbove m)⟩)) := by
      have h1 := ConcreteCategory.congr_hom
        (strictMonoCechComplexFunctor_obj_d_comp_π U
          (F.obj (I.X (-((q + 1 : ℕ) : ℤ)))).obj q a)
        ((eqToHom (congrArg (fun i => (Bi i).X q) hdeg)) (w q))
      rw [ConcreteCategory.comp_apply] at h1
      refine h1.trans ?_
      have hsumap : ∀ (X Y : AddCommGrpCat.{u}) (f : Fin (q + 2) → (X ⟶ Y)) (x : ToType X),
          (∑ m, f m) x = ∑ m, f m x := fun X Y f x =>
        map_sum (AddMonoidHom.mk' (fun g : X ⟶ Y => g x) fun _ _ => rfl) f Finset.univ
      refine (hsumap _ _ _ _).trans (Finset.sum_congr rfl fun m _ => ?_)
      let am : {a : Fin (q + 1) → ULift.{u} (Fin (n + 1)) // StrictMono a} :=
        ⟨a.1 ∘ m.succAbove, a.2.comp (Fin.strictMono_succAbove m)⟩
      change (-1 : ℤ) ^ (m : ℕ) •
        (I.X (-((q + 1 : ℕ) : ℤ))).presheaf.map
          (Pi.lift fun x => Pi.π (fun k => U (a.1 k)) (m.succAbove x)).op
          (strictMonoCechComplexπ U (F.obj (I.X (-((q + 1 : ℕ) : ℤ)))).obj am
            ((eqToHom (congrArg (fun i => (Bi i).X q) hdeg)) (w q))) = _
      rw [heqToHom_π hdeg q am (w q), hw_π q am]
    -- Compute RHS first term at `a`
    have hR1 : strictMonoCechComplexπ U (F.obj (I.X (-((q + 1 : ℕ) : ℤ)))).obj a
        ((C.map (F.map (I.d (-((q + 1 : ℕ) : ℤ) - 1) (-((q + 1 : ℕ) : ℤ)))).hom).f (q + 1)
          (w (q + 1))) =
        (I.d (-((q + 1 : ℕ) : ℤ) - 1) (-((q + 1 : ℕ) : ℤ))).app (Wopen a) (wComp (q + 1) a) := by
      have h1 := ConcreteCategory.congr_hom
        (strictMonoCechComplexFunctor_map_f_π U
          (F.map (I.d (-((q + 1 : ℕ) : ℤ) - 1) (-((q + 1 : ℕ) : ℤ)))).hom (q + 1) a)
        (w (q + 1))
      rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hw_π (q + 1) a] at h1
      exact h1
    rw [hL, map_add, hR1]
    by_cases hex : ∃ l : Fin (q + 2), a.1 l = j
    · -- Case A: `a.1 l = j`
      obtain ⟨l, hl⟩ := hex
      let s := sTuple (q + 1) a l hl
      have hs : StrictMono s := hsTuple_strictMono (q + 1) a l hl
      have hW : Wopen a ≤ V := hWaV a l hl
      let Uall : (Γ(P, Wopen a))ˣ := uProd a l hl
      -- Split the sum over `m : Fin (q + 2)` at `m = l`
      rw [Fin.sum_univ_succAbove _ l]
      have hml_zero :
          wComp q ⟨a.1 ∘ l.succAbove, a.2.comp (Fin.strictMono_succAbove l)⟩ = 0 := by
        refine hwComp_of_not_mem q _ fun r hr => ?_
        exact Fin.succAbove_ne l r (a.2.injective (hr.trans hl.symm))
      rw [hml_zero, map_zero, map_zero, smul_zero, zero_add]
      -- Simplify each term `m = l.succAbove i`
      have hterm (i : Fin (q + 1)) :
          (-1 : ℤ) ^ ((l.succAbove i : Fin (q + 2)) : ℕ) •
            (I.X (-((q + 1 : ℕ) : ℤ))).presheaf.map
              (Pi.lift fun x => Pi.π (fun k => U (a.1 k)) ((l.succAbove i).succAbove x)).op
              (τ.app (Wopen ⟨a.1 ∘ (l.succAbove i).succAbove,
                  a.2.comp (Fin.strictMono_succAbove (l.succAbove i))⟩)
                (wComp q ⟨a.1 ∘ (l.succAbove i).succAbove,
                  a.2.comp (Fin.strictMono_succAbove (l.succAbove i))⟩)) =
          ((-1 : ℤ) ^ (l : ℕ)) •
            (((Uall⁻¹ : (Γ(P, Wopen a))ˣ) : Γ(P, Wopen a)) •
              (I.X (-((q + 1 : ℕ) : ℤ))).presheaf.map (homOfLE hW).op
                (-(((-1 : ℤ) ^ (i : ℕ)) •
                  (y (s i) • (τ.app V (H q (fun k => s (i.succAbove k)))))))) := by
        let m : Fin (q + 2) := l.succAbove i
        let am : {a : Fin (q + 1) → ULift.{u} (Fin (n + 1)) // StrictMono a} :=
          ⟨a.1 ∘ m.succAbove, a.2.comp (Fin.strictMono_succAbove m)⟩
        let l' : Fin (q + 1) := i.predAbove l
        have hl' : am.1 l' = j := by
          change a.1 ((l.succAbove i).succAbove (i.predAbove l)) = j
          rw [Fin.succAbove_succAbove_predAbove]
          exact hl
        have hs' : sTuple q am l' hl' = fun k => s (i.succAbove k) := by
          funext k
          apply Fin.succAbove_right_injective (p := j.down)
          rw [hsTuple_spec q am l' hl' k, hsTuple_spec (q + 1) a l hl (i.succAbove k)]
          change (a.1 ((l.succAbove i).succAbove ((i.predAbove l).succAbove k))).down = _
          rw [Fin.succAbove_succAbove_succAbove_predAbove]
        have hWm_le : Wopen a ≤ Wopen am :=
          (Pi.lift fun x => Pi.π (fun k => U (a.1 k)) (m.succAbove x)).le
        rw [hwComp_of_mem q am l' hl']
        change (-1 : ℤ) ^ (m : ℕ) •
          (I.X (-((q + 1 : ℕ) : ℤ))).presheaf.map
            (Pi.lift fun x => Pi.π (fun k => U (a.1 k)) (m.succAbove x)).op
            (τ.app (Wopen am) (wCompAt q am l' hl')) = _
        have hlift_op :
            (Pi.lift fun x => Pi.π (fun k => U (a.1 k)) (m.succAbove x)).op =
              (homOfLE hWm_le).op :=
          Subsingleton.elim _ _
        rw [hlift_op]
        dsimp only [wCompAt]
        rw [map_zsmul, map_zsmul, Scheme.Modules.Hom.app_smul, Scheme.Modules.map_smul,
          ← Scheme.Modules.Hom.naturality_apply, ← Functor.map_comp_apply]
        have hcomp_op :
            ((homOfLE (hWaV am l' hl')).op ≫ (homOfLE hWm_le).op :
              op V ⟶ op (Wopen a)) = (homOfLE hW).op :=
          Subsingleton.elim _ _
        rw [hcomp_op, hs']
        -- Identify the restricted inverse unit product with `Uall⁻¹ * y_W(s i)`
        have hu_res :
            P.presheaf.map (homOfLE hWm_le).op
              ((((uProd am l' hl')⁻¹ : (Γ(P, Wopen am))ˣ) : Γ(P, Wopen am))) =
            ((Uall⁻¹ : (Γ(P, Wopen a))ˣ) : Γ(P, Wopen a)) *
              P.presheaf.map (homOfLE hW).op (y (s i)) := by
          let resR : Γ(P, Wopen am) →+* Γ(P, Wopen a) := (P.presheaf.map (homOfLE hWm_le).op).hom
          let UsubW : (Γ(P, Wopen a))ˣ := Units.map resR.toMonoidHom (uProd am l' hl')
          have hUsubW_eq : UsubW = ∏ k : Fin q, uFactor a l hl (i.succAbove k) := by
            apply Units.ext
            change (Units.coeHom (Γ(P, Wopen a))) UsubW =
              (Units.coeHom (Γ(P, Wopen a))) (∏ k : Fin q, uFactor a l hl (i.succAbove k))
            rw [map_prod]
            simp only [UsubW, Units.coeHom_apply, Units.coe_map, huProd_val,
              uFactor, IsUnit.unit_spec, map_prod]
            refine Finset.prod_congr rfl fun k _ => ?_
            have h1 : resR (P.presheaf.map (homOfLE (hWaV am l' hl')).op
                (y (sTuple q am l' hl' k))) =
                P.presheaf.map (homOfLE hW).op (y (sTuple q am l' hl' k)) := by
              change (P.presheaf.map (homOfLE (hWaV am l' hl')).op ≫
                P.presheaf.map (homOfLE hWm_le).op) _ = _
              rw [← Functor.map_comp, hcomp_op]
            change resR _ = _
            rw [h1, hs']
          have hUall_split : Uall = uFactor a l hl i * UsubW := by
            rw [hUsubW_eq]
            exact Fin.prod_univ_succAbove (fun k : Fin (q + 1) => uFactor a l hl k) i
          have hUsubW_inv : UsubW⁻¹ = Uall⁻¹ * uFactor a l hl i := by
            rw [hUall_split, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
          have hcoe : resR (((uProd am l' hl')⁻¹ : (Γ(P, Wopen am))ˣ) : Γ(P, Wopen am)) =
              ((UsubW⁻¹ : (Γ(P, Wopen a))ˣ) : Γ(P, Wopen a)) := by
            change resR.toMonoidHom ((uProd am l' hl')⁻¹ : (Γ(P, Wopen am))ˣ) = _
            rw [← Units.coe_map, map_inv]
          change resR _ = _
          rw [hcoe, hUsubW_inv, Units.val_mul]
          simp only [uFactor, IsUnit.unit_spec]
          rfl
        rw [hu_res, map_neg, map_zsmul, Scheme.Modules.map_smul, smul_neg, smul_neg]
        rw [smul_smul ((-1 : ℤ) ^ (m : ℕ)), hsign q l i, neg_zsmul, mul_zsmul, mul_smul]
        rw [smul_comm ((-1 : ℤ) ^ (i : ℕ))
          (((Uall⁻¹ : (Γ(P, Wopen a))ˣ) : Γ(P, Wopen a)))]
        rw [Scheme.Modules.Hom.naturality_apply]
      -- Assemble the sum and apply `hHsucc q s hs`
      rw [Finset.sum_congr rfl fun i _ => hterm i]
      rw [← Finset.smul_sum, ← Finset.smul_sum, ← map_sum, Finset.sum_neg_distrib,
        hHsucc q s hs, map_add, smul_add, smul_add]
      rw [hwComp_of_mem (q + 1) a l hl]
      congr 1
      · -- Vertical differential term
        dsimp only [wCompAt]
        rw [map_zsmul, Scheme.Modules.Hom.app_smul, ← Scheme.Modules.Hom.naturality_apply]
      · -- Top-degree term (`q + 1 = n`)
        split_ifs with hq
        · subst hq
          have ha_id : ∀ r : Fin (q + 2), a.1 r = ULift.up r := htop_tuple a
          have hl_eq : l = j.down := by
            have := hl.symm.trans (ha_id l)
            exact (ULift.up_injective this).symm
          have hs_eq : s = id := by
            funext k
            apply Fin.succAbove_right_injective (p := j.down)
            rw [hsTuple_spec (q + 1) a l hl k, ha_id (l.succAbove k), hl_eq]
            rfl
          rw [map_zsmul]
          simp only [eqToHom_refl, Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]
          rw [map_zsmul, hz_π a, ← Scheme.Modules.Hom.naturality_apply, ht a hW]
          rw [map_zsmul, Scheme.Modules.Hom.app_smul]
          have hUprod_eq : ((Uall : (Γ(P, Wopen a))ˣ) : Γ(P, Wopen a)) =
              ∏ i : Fin (q + 1), P.presheaf.map (homOfLE hW).op (y i) := by
            rw [huProd_val a l hl]
            simp only [s] at hs_eq
            rw [hs_eq]
            rfl
          rw [← hUprod_eq, ← hl_eq]
          rw [smul_comm (((Uall⁻¹ : (Γ(P, Wopen a))ˣ) : Γ(P, Wopen a)))
            ((-1 : ℤ) ^ ((q + 1) * (q + 1 - 1) / 2))]
          rw [smul_comm (((Uall⁻¹ : (Γ(P, Wopen a))ˣ) : Γ(P, Wopen a)))
            ((-1 : ℤ) ^ (l : ℕ))]
          rw [smul_smul (((Uall⁻¹ : (Γ(P, Wopen a))ˣ) : Γ(P, Wopen a))),
            ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
          rw [smul_comm ((-1 : ℤ) ^ ((q + 1) * (q + 1 - 1) / 2)) ((-1 : ℤ) ^ (l : ℕ))]
          rw [smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_zsmul]
          rfl
        · rw [map_zero, smul_zero, smul_zero, map_zero]
          rfl
    · -- Case B: `j` omitted from `a`
      have hnot : ∀ r : Fin (q + 2), a.1 r ≠ j := fun r hr => hex ⟨r, hr⟩
      have hqn_ne : q + 1 ≠ n := by
        rintro rfl
        exact hnot j.down (htop_tuple a j.down)
      rw [hwComp_of_not_mem (q + 1) a hnot, map_zero, dite_eq_right hqn_ne, map_zero]
      change _ = (0 : Γ(I.X (-((q + 1 : ℕ) : ℤ)), Wopen a)) + 0
      rw [add_zero]
      refine Finset.sum_eq_zero fun m _ => ?_
      rw [hwComp_of_not_mem q _ (fun r hr => hnot (m.succAbove r) hr),
        map_zero, map_zero, smul_zero]

end HodgeAtoms
