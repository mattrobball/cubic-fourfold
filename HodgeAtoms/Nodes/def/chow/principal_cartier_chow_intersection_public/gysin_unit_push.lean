module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stacks_chow_homotopy_bridge
public import HodgeAtoms.Nodes.«def».chow.proper_pushforward_public.map
public import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.CapChernDivisorUnit
public import StacksFrontier.AlgebraicGeometry.Chow.Gysin42.ProperPushforwardInvertible
public import StacksFrontier.AlgebraicGeometry.Chow.GysinConstruction.ZeroScheme
public import Mathlib.AlgebraicGeometry.AffineSpace
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.gysin_module_iso_transport
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.gysin_scheme_push
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.ideal_transport
import HodgeAtoms.Nodes.«def».chow.proper_pushforward

/-! # Gysin classes of functions and proper push-forward -/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Chow.StacksHomotopyBridge

namespace HodgeAtoms.Stack

universe u

/-- The zero scheme on `X` of a function. -/
local notation "Z[" X ", " g "]" =>
  Stacks.Divisors.zeroScheme X (Stacks.AlgebraicGeometry.Scheme.unitModule X) g

/-- The zero scheme of a pulled-back function is the zero scheme of the pulled-back section. -/
private theorem zeroScheme_appTop_eq {X' X : Scheme.{u}} (f : X' ⟶ X) (g : Γ(X, ⊤)) :
    Z[X', f.appTop g] =
      Stacks.Chow.pullbackZeroScheme f (Stacks.AlgebraicGeometry.Scheme.unitModule X) g :=
  (Stacks.AlgebraicGeometry.zeroScheme_eq_of_iso
    (Stacks.AlgebraicGeometry.Scheme.Modules.pullbackUnitIso f)
    (Stacks.AlgebraicGeometry.SectionsEqualizer.pullbackUnitIso_unit f g)).symm

/-- The Stacks class of the push-forward along a composite `j ≫ q` of proper maps over a field. -/
private theorem tauCeti_chowEquiv_map_comp {K : Type u} [Field K]
    {A' J A : Over (Spec (.of K))} [IsLocallyNoetherian A'.left] [IsLocallyNoetherian J.left]
    [IsLocallyNoetherian A.left] [hA' : LocallyOfFiniteType A'.hom] [hJ : LocallyOfFiniteType J.hom]
    [hA : LocallyOfFiniteType A.hom] (j : A' ⟶ J) (q : J ⟶ A) [IsProper j.left] [IsProper q.left]
    (a : ℤ) :
    letI : A'.left.Over (Spec (.of K)) := ⟨A'.hom⟩
    letI : J.left.Over (Spec (.of K)) := ⟨J.hom⟩
    letI : A.left.Over (Spec (.of K)) := ⟨A.hom⟩
    letI : LocallyOfFiniteType (A'.left ↘ Spec (.of K)) := hA'
    letI : LocallyOfFiniteType (J.left ↘ Spec (.of K)) := hJ
    letI : LocallyOfFiniteType (A.left ↘ Spec (.of K)) := hA
    letI : j.left.IsOver (Spec (.of K)) := ⟨Over.w j⟩
    letI : q.left.IsOver (Spec (.of K)) := ⟨Over.w q⟩
    letI : (j ≫ q).left.IsOver (Spec (.of K)) := ⟨Over.w (j ≫ q)⟩
    letI : IsProper (j ≫ q).left := inferInstanceAs (IsProper (j.left ≫ q.left))
    ∀ (c : Chow.ChowGroup A'.left a)
      (y : Stacks.Chow.chowGroup (Stacks.Chow.fieldChowSituation K) J.hom a),
      Chow.ChowGroup.map K j.left c = (tauCeti_chowEquiv J.hom a).symm y →
      tauCeti_chowEquiv A.hom a (Chow.ChowGroup.map K (j ≫ q).left c) =
        Stacks.Chow.properChowPushforward (Stacks.Chow.fieldChowSituation K) J.hom A.hom q.left
          (Over.w q) a
          (Stacks.Chow.properPushforwardFactorsThroughRationalEquivalence_of_isProper
            (Stacks.Chow.fieldChowSituation K) J.hom A.hom q.left (Over.w q) a) y := by
  let : A'.left.Over (Spec (.of K)) := ⟨A'.hom⟩
  let : J.left.Over (Spec (.of K)) := ⟨J.hom⟩
  let : A.left.Over (Spec (.of K)) := ⟨A.hom⟩
  let : LocallyOfFiniteType (A'.left ↘ Spec (.of K)) := hA'
  let : LocallyOfFiniteType (J.left ↘ Spec (.of K)) := hJ
  let : LocallyOfFiniteType (A.left ↘ Spec (.of K)) := hA
  let : j.left.IsOver (Spec (.of K)) := ⟨Over.w j⟩
  let : q.left.IsOver (Spec (.of K)) := ⟨Over.w q⟩
  let : (j ≫ q).left.IsOver (Spec (.of K)) := ⟨Over.w (j ≫ q)⟩
  let : IsProper (j ≫ q).left := inferInstanceAs (IsProper (j.left ≫ q.left))
  intro c y h
  have hcomp : Chow.ChowGroup.map K (j ≫ q).left c =
      Chow.ChowGroup.map K q.left (Chow.ChowGroup.map K j.left c) :=
    DFunLike.congr_fun (Chow.ChowGroup.map_comp K j.left q.left (n := a)) c
  refine (congrArg _ hcomp).trans ?_
  rw [h]
  refine (tauCeti_chowEquiv_map_proper q a _).trans ?_
  rw [AddEquiv.apply_symm_apply]

/-- Chow classes on the closed subschemes of two equal ideal sheaves which correspond under the
equality correspond under proper push-forward along the identification, taken as a map of schemes
over the field. -/
private theorem map_left_eq_of_ideal_eq {K : Type u} [Field K] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType p] {I J : X.IdealSheafData}
    (h : I = J) (a b : ℤ)
    (g' : Stacks.Chow.chowGroup (Stacks.Chow.fieldChowSituation K) p b →+
      Stacks.Chow.chowGroup (Stacks.Chow.fieldChowSituation K) (I.subschemeι ≫ p) a)
    (g : Stacks.Chow.chowGroup (Stacks.Chow.fieldChowSituation K) p b →+
      Stacks.Chow.chowGroup (Stacks.Chow.fieldChowSituation K) (J.subschemeι ≫ p) a)
    (hg : HEq g' g) (x : Stacks.Chow.chowGroup (Stacks.Chow.fieldChowSituation K) p b) :
    let A : Over (Spec (.of K)) := Over.mk (I.subschemeι ≫ p)
    let B : Over (Spec (.of K)) := Over.mk (J.subschemeι ≫ p)
    letI : A.left.Over (Spec (CommRingCat.of K)) := ⟨A.hom⟩
    letI : B.left.Over (Spec (CommRingCat.of K)) := ⟨B.hom⟩
    ∀ (j : A ⟶ B) (_ : j.left = eqToHom (congrArg Scheme.IdealSheafData.subscheme h))
      [LocallyOfFiniteType A.hom] [LocallyOfFiniteType B.hom]
      [LocallyOfFiniteType (A.left ↘ Spec (CommRingCat.of K))]
      [LocallyOfFiniteType (B.left ↘ Spec (CommRingCat.of K))]
      [IsLocallyNoetherian A.left] [IsLocallyNoetherian B.left]
      [j.left.IsOver (Spec (CommRingCat.of K))] [IsProper j.left] (c : Chow.ChowGroup A.left a),
      tauCeti_chowEquiv A.hom a c = g' x →
        Chow.ChowGroup.map K j.left c = (tauCeti_chowEquiv B.hom a).symm (g x) := by
  subst h
  obtain rfl := eq_of_heq hg
  intro A B j hj _ _ _ _ _ _ _ _ c hc
  obtain rfl : j = 𝟙 A := Over.OverMorphism.ext hj
  let : A.left.Over (Spec (CommRingCat.of K)) := ⟨A.hom⟩
  exact (DFunLike.congr_fun (Chow.ChowGroup.map_id K) c).trans
    ((tauCeti_chowEquiv A.hom a).eq_symm_apply.mpr hc)

/-- Equal ideal sheaves on a scheme over a field have isomorphic closed subschemes over the field. -/
private theorem exists_overMk_eqToHom {S X : Scheme.{u}} (p : X ⟶ S) {I J : X.IdealSheafData}
    (h : I = J) :
    ∃ j : Over.mk (I.subschemeι ≫ p) ⟶ Over.mk (J.subschemeι ≫ p),
      j.left = eqToHom (congrArg Scheme.IdealSheafData.subscheme h) ∧ IsProper j.left ∧
        j.left ≫ J.subschemeι = I.subschemeι := by
  subst h
  exact ⟨𝟙 _, rfl, inferInstanceAs (IsProper (𝟙 I.subscheme)), Category.id_comp I.subschemeι⟩

/-- The Gysin maps of a function and of the pulled-back section with the same zero scheme agree. -/
private theorem heq_gysin_function {K : Type u} [Field K] {X X' : Scheme.{u}} (f : X' ⟶ X)
    (p : X' ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType p] (g : Γ(X, ⊤)) (g' : Γ(X', ⊤))
    (hz : Z[X', g'] = Stacks.Chow.pullbackZeroScheme f
      (Stacks.AlgebraicGeometry.Scheme.unitModule X) g) (a : ℤ) :
    HEq (Stacks.Chow.gysinChowOfInvertible (Stacks.Chow.fieldChowSituation K) p a
        (Stacks.AlgebraicGeometry.Scheme.unitModule X') g')
      (Stacks.Chow.gysinChowOfInvertible (Stacks.Chow.fieldChowSituation K) p a
        ((AlgebraicGeometry.Scheme.Modules.pullback f).obj
          (Stacks.AlgebraicGeometry.Scheme.unitModule X))
        (Stacks.AlgebraicGeometry.pullbackGlobalSections f
          (Stacks.AlgebraicGeometry.Scheme.unitModule X) g)) :=
  Stacks.Chow.heq_gysinChowOfInvertible_of_moduleIso (Stacks.Chow.fieldChowSituation K) p a
    (M := Stacks.AlgebraicGeometry.Scheme.unitModule X')
    (N := (AlgebraicGeometry.Scheme.Modules.pullback f).obj
      (Stacks.AlgebraicGeometry.Scheme.unitModule X)) g'
    (Stacks.AlgebraicGeometry.pullbackGlobalSections f
      (Stacks.AlgebraicGeometry.Scheme.unitModule X) g)
    (Stacks.AlgebraicGeometry.Scheme.Modules.pullbackUnitIso f).symm hz

/-- The Gysin class of a push-forward is the push-forward of the Gysin class of the pulled-back
section, for the map of zero schemes over the field. -/
private theorem gysin_map_eq_push {K : Type u} [Field K]
    {X X' : Over (Spec (.of K))} [IsLocallyNoetherian X.left] [IsLocallyNoetherian X'.left]
    [hXft : LocallyOfFiniteType X.hom] [hX'ft : LocallyOfFiniteType X'.hom]
    (f : X' ⟶ X) [IsProper f.left] (g : Γ(X.left, ⊤)) (a : ℤ) :
    letI : X.left.Over (Spec (.of K)) := ⟨X.hom⟩
    letI : X'.left.Over (Spec (.of K)) := ⟨X'.hom⟩
    letI : f.left.IsOver (Spec (.of K)) := ⟨Over.w f⟩
    letI : LocallyOfFiniteType (X.left ↘ Spec (.of K)) := hXft
    letI : LocallyOfFiniteType (X'.left ↘ Spec (.of K)) := hX'ft
    let M := Stacks.AlgebraicGeometry.Scheme.unitModule X.left
    ∀ (b : Chow.ChowGroup X'.left (a + 1))
      (hq : IsProper (Stacks.Chow.zeroSchemePullbackHom f.left M g))
      (hw : Stacks.Chow.zeroSchemePullbackHom f.left M g ≫ Z[X.left, g].subschemeι ≫ X.hom =
        (Stacks.Chow.pullbackZeroScheme f.left M g).subschemeι ≫ X'.hom)
      [LocallyOfFiniteType (Z[X.left, g].subschemeι ≫ X.hom)]
      [LocallyOfFiniteType ((Stacks.Chow.pullbackZeroScheme f.left M g).subschemeι ≫ X'.hom)],
      Stacks.Chow.gysinChowOfInvertible (Stacks.Chow.fieldChowSituation K) X.hom a M g
          (tauCeti_chowEquiv X.hom (a + 1) (Chow.ChowGroup.map K f.left b)) =
        Stacks.Chow.properChowPushforward (Stacks.Chow.fieldChowSituation K)
          ((Stacks.Chow.pullbackZeroScheme f.left M g).subschemeι ≫ X'.hom)
          (Z[X.left, g].subschemeι ≫ X.hom) (Stacks.Chow.zeroSchemePullbackHom f.left M g) hw a
          (Stacks.Chow.properPushforwardFactorsThroughRationalEquivalence_of_isProper
            (Stacks.Chow.fieldChowSituation K) _ _ _ hw a)
          (Stacks.Chow.gysinChowOfInvertible (Stacks.Chow.fieldChowSituation K) X'.hom a
            ((AlgebraicGeometry.Scheme.Modules.pullback f.left).obj M)
            (Stacks.AlgebraicGeometry.pullbackGlobalSections f.left M g)
            (tauCeti_chowEquiv X'.hom (a + 1) b)) := by
  intro M b hq hw _ _
  rw [tauCeti_chowEquiv_map_proper]
  exact Stacks.Chow.gysinChowOfInvertible_properChowPushforward
    (Stacks.Chow.fieldChowSituation K) X.hom X'.hom f.left (Over.w f) a M g
    (Stacks.Chow.properPushforwardFactorsThroughRationalEquivalence_of_isProper
      (Stacks.Chow.fieldChowSituation K) X'.hom X.hom f.left (Over.w f) (a + 1))
    (tauCeti_chowEquiv X'.hom (a + 1) b)

/-- For a proper map `f : X' → X` of schemes over a field and a function `g` on `X`, the zero scheme
of `g' = f^*g` maps properly to the zero scheme of `g`, and push-forward along this map takes the
Gysin class of a class `b` for `g'` to the Gysin class of `f_* b` for `g`. -/
private theorem exists_zeroScheme_map_gysin_of_eq {K : Type u} [Field K]
    {X X' : Over (Spec (.of K))} [IsLocallyNoetherian X.left] [IsLocallyNoetherian X'.left]
    [hXft : LocallyOfFiniteType X.hom] [hX'ft : LocallyOfFiniteType X'.hom]
    (f : X' ⟶ X) [IsProper f.left]
    (g : Γ(X.left, ⊤)) (g' : Γ(X'.left, ⊤))
    (hz : Z[X'.left, g'] = Stacks.Chow.pullbackZeroScheme f.left
      (Stacks.AlgebraicGeometry.Scheme.unitModule X.left) g) (a : ℤ) :
    let XI : Over (Spec (.of K)) := Over.mk (Z[X.left, g].subschemeι ≫ X.hom)
    let XI' : Over (Spec (.of K)) := Over.mk (Z[X'.left, g'].subschemeι ≫ X'.hom)
    letI : LocallyOfFiniteType XI.hom :=
      inferInstanceAs (LocallyOfFiniteType (Z[X.left, g].subschemeι ≫ X.hom))
    letI : LocallyOfFiniteType XI'.hom :=
      inferInstanceAs (LocallyOfFiniteType (Z[X'.left, g'].subschemeι ≫ X'.hom))
    letI : IsLocallyNoetherian XI.left := LocallyOfFiniteType.isLocallyNoetherian XI.hom
    letI : IsLocallyNoetherian XI'.left := LocallyOfFiniteType.isLocallyNoetherian XI'.hom
    letI : X.left.Over (Spec (.of K)) := ⟨X.hom⟩
    letI : X'.left.Over (Spec (.of K)) := ⟨X'.hom⟩
    letI : XI.left.Over (Spec (.of K)) := ⟨XI.hom⟩
    letI : XI'.left.Over (Spec (.of K)) := ⟨XI'.hom⟩
    letI : f.left.IsOver (Spec (.of K)) := ⟨Over.w f⟩
    letI : LocallyOfFiniteType (X.left ↘ Spec (.of K)) := hXft
    letI : LocallyOfFiniteType (X'.left ↘ Spec (.of K)) := hX'ft
    letI : LocallyOfFiniteType (XI.left ↘ Spec (.of K)) := ‹LocallyOfFiniteType XI.hom›
    letI : LocallyOfFiniteType (XI'.left ↘ Spec (.of K)) := ‹LocallyOfFiniteType XI'.hom›
    ∃ (w : XI' ⟶ XI) (_ : IsProper w.left),
      w.left ≫ Z[X.left, g].subschemeι = Z[X'.left, g'].subschemeι ≫ f.left ∧
      ∀ (b : Chow.ChowGroup X'.left (a + 1)) (c : Chow.ChowGroup XI'.left a),
        letI : w.left.IsOver (Spec (.of K)) := ⟨Over.w w⟩
        tauCeti_chowEquiv XI'.hom a c =
            Stacks.Chow.gysinChowOfInvertible (Stacks.Chow.fieldChowSituation K) X'.hom a
              (Stacks.AlgebraicGeometry.Scheme.unitModule X'.left) g'
              (tauCeti_chowEquiv X'.hom (a + 1) b) →
          tauCeti_chowEquiv XI.hom a (Chow.ChowGroup.map K w.left c) =
            Stacks.Chow.gysinChowOfInvertible (Stacks.Chow.fieldChowSituation K) X.hom a
              (Stacks.AlgebraicGeometry.Scheme.unitModule X.left) g
              (tauCeti_chowEquiv X.hom (a + 1) (Chow.ChowGroup.map K f.left b)) := by
  intro XI XI'
  let : LocallyOfFiniteType XI.hom :=
    inferInstanceAs (LocallyOfFiniteType (Z[X.left, g].subschemeι ≫ X.hom))
  let : LocallyOfFiniteType XI'.hom :=
    inferInstanceAs (LocallyOfFiniteType (Z[X'.left, g'].subschemeι ≫ X'.hom))
  let : IsLocallyNoetherian XI.left := LocallyOfFiniteType.isLocallyNoetherian XI.hom
  let : IsLocallyNoetherian XI'.left := LocallyOfFiniteType.isLocallyNoetherian XI'.hom
  let : X.left.Over (Spec (.of K)) := ⟨X.hom⟩
  let : X'.left.Over (Spec (.of K)) := ⟨X'.hom⟩
  let : XI.left.Over (Spec (.of K)) := ⟨XI.hom⟩
  let : XI'.left.Over (Spec (.of K)) := ⟨XI'.hom⟩
  let : f.left.IsOver (Spec (.of K)) := ⟨Over.w f⟩
  let : LocallyOfFiniteType (X.left ↘ Spec (.of K)) := hXft
  let : LocallyOfFiniteType (X'.left ↘ Spec (.of K)) := hX'ft
  let : LocallyOfFiniteType (XI.left ↘ Spec (.of K)) := ‹LocallyOfFiniteType XI.hom›
  let : LocallyOfFiniteType (XI'.left ↘ Spec (.of K)) := ‹LocallyOfFiniteType XI'.hom›
  let M := Stacks.AlgebraicGeometry.Scheme.unitModule X.left
  let J := Stacks.Chow.pullbackZeroScheme f.left M g
  let XJ : Over (Spec (.of K)) := Over.mk (J.subschemeι ≫ X'.hom)
  have hJft : LocallyOfFiniteType XJ.hom :=
    inferInstanceAs (LocallyOfFiniteType (J.subschemeι ≫ X'.hom))
  have hJn : IsLocallyNoetherian XJ.left := LocallyOfFiniteType.isLocallyNoetherian XJ.hom
  let : XJ.left.Over (Spec (.of K)) := ⟨XJ.hom⟩
  let : LocallyOfFiniteType (XJ.left ↘ Spec (.of K)) := hJft
  obtain ⟨j, hjl, hj, hjι⟩ : ∃ j : XI' ⟶ XJ,
      j.left = eqToHom (congrArg Scheme.IdealSheafData.subscheme hz) ∧ IsProper j.left ∧
        j.left ≫ J.subschemeι = Z[X'.left, g'].subschemeι := exists_overMk_eqToHom X'.hom hz
  let q : XJ ⟶ XI := Over.homMk (Stacks.Chow.zeroSchemePullbackHom f.left M g)
    (Stacks.Chow.zeroSchemePullbackHom_comp f.left M g
      (Stacks.Chow.fieldChowSituation K) X.hom X'.hom (Over.w f))
  have hq : IsProper q.left := Stacks.Chow.isProper_zeroSchemePullbackHom f.left M g
  let : j.left.IsOver (Spec (.of K)) := ⟨Over.w j⟩
  let : q.left.IsOver (Spec (.of K)) := ⟨Over.w q⟩
  refine ⟨j ≫ q, inferInstanceAs (IsProper (j.left ≫ q.left)), ?_, ?_⟩
  · change (j.left ≫ q.left) ≫ Z[X.left, g].subschemeι = _
    rw [Category.assoc]
    refine (congrArg (j.left ≫ ·)
      (Stacks.Chow.zeroSchemePullbackHom_subschemeι f.left M g)).trans ?_
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ f.left) ?_)
    exact hjι
  · intro b c hc
    have hjc : Chow.ChowGroup.map K j.left c = (tauCeti_chowEquiv XJ.hom a).symm
        (Stacks.Chow.gysinChowOfInvertible (Stacks.Chow.fieldChowSituation K) X'.hom a
          ((AlgebraicGeometry.Scheme.Modules.pullback f.left).obj M)
          (Stacks.AlgebraicGeometry.pullbackGlobalSections f.left M g)
          (tauCeti_chowEquiv X'.hom (a + 1) b)) := by
      exact map_left_eq_of_ideal_eq X'.hom hz a (a + 1)
        (Stacks.Chow.gysinChowOfInvertible (Stacks.Chow.fieldChowSituation K) X'.hom a
          (Stacks.AlgebraicGeometry.Scheme.unitModule X'.left) g')
        (Stacks.Chow.gysinChowOfInvertible (Stacks.Chow.fieldChowSituation K) X'.hom a
          ((AlgebraicGeometry.Scheme.Modules.pullback f.left).obj M)
          (Stacks.AlgebraicGeometry.pullbackGlobalSections f.left M g))
        (heq_gysin_function f.left X'.hom g g' hz a)
        (tauCeti_chowEquiv X'.hom (a + 1) b) j hjl c hc
    have hfin : Stacks.Chow.gysinChowOfInvertible (Stacks.Chow.fieldChowSituation K) X.hom a M g
          (tauCeti_chowEquiv X.hom (a + 1) (Chow.ChowGroup.map K f.left b)) =
        Stacks.Chow.properChowPushforward (Stacks.Chow.fieldChowSituation K) XJ.hom XI.hom q.left
          (Over.w q) a
          (Stacks.Chow.properPushforwardFactorsThroughRationalEquivalence_of_isProper
            (Stacks.Chow.fieldChowSituation K) XJ.hom XI.hom q.left (Over.w q) a)
          (Stacks.Chow.gysinChowOfInvertible (Stacks.Chow.fieldChowSituation K) X'.hom a
            ((AlgebraicGeometry.Scheme.Modules.pullback f.left).obj M)
            (Stacks.AlgebraicGeometry.pullbackGlobalSections f.left M g)
            (tauCeti_chowEquiv X'.hom (a + 1) b)) := by
      exact gysin_map_eq_push f g a b hq (Over.w q)
    exact (tauCeti_chowEquiv_map_comp j q a c _ hjc).trans hfin.symm

/-- For a proper map `f : X' → X` of schemes over a field and a function `τ` on `X`, the zero scheme
of `f^*τ` maps properly to the zero scheme of `τ`, and push-forward along this map takes the Gysin
class of a class `b` for `f^*τ` to the Gysin class of `f_* b` for `τ`. -/
theorem exists_zeroScheme_map_gysin {K : Type u} [Field K]
    {X X' : Over (Spec (.of K))} [IsLocallyNoetherian X.left] [IsLocallyNoetherian X'.left]
    [hXft : LocallyOfFiniteType X.hom] [hX'ft : LocallyOfFiniteType X'.hom]
    (f : X' ⟶ X) [IsProper f.left]
    (τ : X.left ⟶ 𝔸(PUnit.{u + 1}; Spec (.of K))) (a : ℤ) :
    let g : Γ(X.left, ⊤) := τ.appTop (AffineSpace.coord (Spec (.of K)) PUnit.unit)
    let g' : Γ(X'.left, ⊤) := (f.left ≫ τ).appTop (AffineSpace.coord (Spec (.of K)) PUnit.unit)
    let XI : Over (Spec (.of K)) := Over.mk (Z[X.left, g].subschemeι ≫ X.hom)
    let XI' : Over (Spec (.of K)) := Over.mk (Z[X'.left, g'].subschemeι ≫ X'.hom)
    letI : LocallyOfFiniteType XI.hom :=
      inferInstanceAs (LocallyOfFiniteType (Z[X.left, g].subschemeι ≫ X.hom))
    letI : LocallyOfFiniteType XI'.hom :=
      inferInstanceAs (LocallyOfFiniteType (Z[X'.left, g'].subschemeι ≫ X'.hom))
    letI : IsLocallyNoetherian XI.left := LocallyOfFiniteType.isLocallyNoetherian XI.hom
    letI : IsLocallyNoetherian XI'.left := LocallyOfFiniteType.isLocallyNoetherian XI'.hom
    letI : X.left.Over (Spec (.of K)) := ⟨X.hom⟩
    letI : X'.left.Over (Spec (.of K)) := ⟨X'.hom⟩
    letI : XI.left.Over (Spec (.of K)) := ⟨XI.hom⟩
    letI : XI'.left.Over (Spec (.of K)) := ⟨XI'.hom⟩
    letI : f.left.IsOver (Spec (.of K)) := ⟨Over.w f⟩
    letI : LocallyOfFiniteType (X.left ↘ Spec (.of K)) := hXft
    letI : LocallyOfFiniteType (X'.left ↘ Spec (.of K)) := hX'ft
    letI : LocallyOfFiniteType (XI.left ↘ Spec (.of K)) := ‹LocallyOfFiniteType XI.hom›
    letI : LocallyOfFiniteType (XI'.left ↘ Spec (.of K)) := ‹LocallyOfFiniteType XI'.hom›
    ∃ (w : XI' ⟶ XI) (_ : IsProper w.left),
      w.left ≫ Z[X.left, g].subschemeι = Z[X'.left, g'].subschemeι ≫ f.left ∧
      ∀ (b : Chow.ChowGroup X'.left (a + 1)) (c : Chow.ChowGroup XI'.left a),
        letI : w.left.IsOver (Spec (.of K)) := ⟨Over.w w⟩
        tauCeti_chowEquiv XI'.hom a c =
            Stacks.Chow.gysinChowOfInvertible (Stacks.Chow.fieldChowSituation K) X'.hom a
              (Stacks.AlgebraicGeometry.Scheme.unitModule X'.left) g'
              (tauCeti_chowEquiv X'.hom (a + 1) b) →
          tauCeti_chowEquiv XI.hom a (Chow.ChowGroup.map K w.left c) =
            Stacks.Chow.gysinChowOfInvertible (Stacks.Chow.fieldChowSituation K) X.hom a
              (Stacks.AlgebraicGeometry.Scheme.unitModule X.left) g
              (tauCeti_chowEquiv X.hom (a + 1) (Chow.ChowGroup.map K f.left b)) :=
  exists_zeroScheme_map_gysin_of_eq f _ _
    (zeroScheme_appTop_eq f.left (τ.appTop (AffineSpace.coord (Spec (.of K)) PUnit.unit))) a

end HodgeAtoms.Stack
