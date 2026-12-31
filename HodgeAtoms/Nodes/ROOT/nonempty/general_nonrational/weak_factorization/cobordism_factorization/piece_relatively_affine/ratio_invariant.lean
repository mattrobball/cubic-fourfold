module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.dt_open
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.weight_monomial_span
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.fixed_point_single_weight.torus_section_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.fixed_point_single_weight.translation_section_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.chart_eigen
import TauCeti.LinearAlgebra.Basis.DiagonalTorus.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.induced_projective_bundle_action
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj TensorProduct

namespace HodgeAtoms

local notation "S[" R "]" => Spec (CommRingCat.of R)
local notation "G[" R "]" => Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))
local notation "H[" R "]" => MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1))
local notation "χ" b => Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) b)

/-- The linear map on sections of `E` over an affine open `U` scaling the weight-`b` summand
by `t ^ b`, for a unit `t` of the base ring: it exists, spans, and has the stated character
on each summand. (The construction is the one used for fixed points in
`fixed_point_single_weight.lean`, extracted as a standalone lemma.) -/
theorem exists_torusWeightMap {R : Type} [CommRing R] {X : Scheme} (p : X ⟶ S[R])
    [ModObj (G[R]) (Over.mk p)] (E : X.Modules) [E.IsQuasicoherent]
    (L : CoherentLinearizationGeneral (G := G[R]) p E)
    (haq : (Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p)) =
      (Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))
    (D : CharacterWeightDecomposition p E L haq) (U : X.affineOpens)
    [Module R Γ(E, U)] [Algebra R Γ(X, U)] [IsScalarTower R Γ(X, U) Γ(E, U)]
    (halg : ((@Scheme.baseRingToStructurePresheaf R _ X ⟨p⟩).app
        (op (U : X.Opens))).hom = algebraMap R Γ(X, U)) (t : Rˣ) :
    ∃ T : Γ(E, U) →ₗ[Γ(X, U)] Γ(E, U),
      Submodule.span Γ(X, U) (Set.range ⇑T) = ⊤ ∧
      ∀ (b : ℤ) (y : Γ((D.summand b).toSheafOfModules, U)),
        T (Scheme.Modules.Hom.app (D.summand b).ι U y) =
          ((@Scheme.baseRingToStructurePresheaf R _ X ⟨p⟩).app (op (U : X.Opens))).hom
              ((t ^ b : Rˣ) : R) •
            Scheme.Modules.Hom.app (D.summand b).ι U y := by
  classical
  letI : X.Over (S[R]) := ⟨p⟩
  letI : Module Γ(X, U) (E.val.obj (op (U : X.Opens))) :=
    (E.val.obj (op (U : X.Opens))).isModule
  letI : Module R (E.val.obj (op (U : X.Opens))) :=
    Module.compHom _ ((X.baseRingToStructurePresheaf R).app (op (U : X.Opens))).hom
  obtain ⟨ρ, κ, hκ, hL, hrange, hproj⟩ := D.on_affines
  let Ua : {V : X.Opens // IsAffineOpen V} := ⟨(U : X.Opens), U.2⟩
  letI : TauCeti.Comodule R (H[R]) (E.val.obj (op (U : X.Opens))) := ρ Ua
  let P (b : ℤ) : Γ(E, U) →ₗ[Γ(X, U)] Γ(E, U) := by
    let ιapp := ConcreteCategory.hom (Scheme.Modules.Hom.app (D.summand b).ι (U : X.Opens))
    let πapp := ConcreteCategory.hom (Scheme.Modules.Hom.app (D.projection b) (U : X.Opens))
    letI : Module Γ(X, U) Γ((D.summand b).toSheafOfModules, U) :=
      (((D.summand b).toSheafOfModules).val.obj (op (U : X.Opens))).isModule
    exact
      { toFun := fun s => ιapp (πapp s)
        map_add' := fun x y => by
          change ιapp (πapp (x + y)) = ιapp (πapp x) + ιapp (πapp y)
          rw [map_add πapp, map_add ιapp]
        map_smul' := fun r s => by
          change ιapp (πapp (r • s)) = r • ιapp (πapp s)
          have hπ : πapp (r • s) = r • πapp s := by
            simpa [πapp] using Scheme.Modules.Hom.app_smul (D.projection b) r s
          have hι : ιapp (r • πapp s) = r • ιapp (πapp s) := by
            simpa [ιapp] using Scheme.Modules.Hom.app_smul (D.summand b).ι r (πapp s)
          rw [hπ, hι] }
  let gPoint (t : Rˣ) : WithConv (H[R] →ₐ[R] R) :=
    ClosedPointAction.firstStage (R := R) (ClosedPointAction.pointsEquiv (R := R) |>.symm t)
  let T_R (t : Rˣ) : E.val.obj (op (U : X.Opens)) →ₗ[R] E.val.obj (op (U : X.Opens)) :=
    let φ := TauCeti.Comodule.pointsAction (E.val.obj (op (U : X.Opens))) (gPoint t)
    let lid := TensorProduct.lid R (E.val.obj (op (U : X.Opens)))
    lid.toLinearMap ∘ₗ φ.toLinearMap ∘ₗ lid.symm.toLinearMap
  have hT_R_weight (t : Rˣ) (b : ℤ) (v : E.val.obj (op (U : X.Opens)))
      (hv : v ∈ TauCeti.DiagonalizableGroup.weightSpace (E.val.obj (op (U : X.Opens)))
        (CoalgHom.id R (H[R])) (χ b)) :
      T_R t v = ((t ^ b : Rˣ) : R) • v :=
    chartEigen_pointsAction_smul_of_mem_weightSpace (V := E.val.obj (op (U : X.Opens))) t hv
  have hP_eq_weightProj (b : ℤ) (s : Γ(E, U)) :
      P b s =
        TauCeti.Comodule.weightProj R (TauCeti.SplitTorus.characterGroup (Fin 1))
          (E.val.obj (op (U : X.Opens))) (χ b) s :=
    hproj b Ua s
  have hP_mem_weight (b : ℤ) (s : Γ(E, U)) :
      (P b s : E.val.obj (op (U : X.Opens))) ∈
        TauCeti.DiagonalizableGroup.weightSpace (E.val.obj (op (U : X.Opens)))
          (CoalgHom.id R (H[R])) (χ b) := by
    have hmem : P b s ∈ Set.range (Scheme.Modules.Hom.app (D.summand b).ι (U : X.Opens)) :=
      ⟨Scheme.Modules.Hom.app (D.projection b) (U : X.Opens) s, rfl⟩
    rwa [hrange b Ua] at hmem
  let T (t : Rˣ) : Γ(E, U) →ₗ[Γ(X, U)] Γ(E, U) :=
    { toFun := fun s => T_R t s
      map_add' := fun x y => map_add (T_R t) x y
      map_smul' := fun c s => by
        change T_R t (c • s) = c • T_R t s
        classical
        obtain ⟨supp, _, hsum⟩ :=
          comodule_eq_sum_weightProj_rankOne (R := R) (E.val.obj (op (U : X.Opens))) s
        have hs : s = ∑ b ∈ supp, P b s := by
          refine Eq.trans hsum ?_
          refine Finset.sum_congr rfl fun b _ => (hP_eq_weightProj b s).symm
        have hL :
            T_R t (c • s) = ∑ b ∈ supp, T_R t (c • P b s) := by
          nth_rw 1 [hs]
          rw [Finset.smul_sum]
          exact map_sum (T_R t) (fun b => c • P b s) supp
        have hR :
            c • T_R t s = ∑ b ∈ supp, c • T_R t (P b s) := by
          refine (congrArg (fun z => c • T_R t z) hs).trans ?_
          refine (congrArg (fun z => c • z)
            (map_sum (T_R t) (fun b => P b s) supp)).trans ?_
          exact Finset.smul_sum
        rw [hL, hR]
        refine Finset.sum_congr rfl fun b _ => ?_
        have hw := hP_mem_weight b s
        letI : Module Γ(X, U) Γ((D.summand b).toSheafOfModules, U) :=
          (((D.summand b).toSheafOfModules).val.obj (op (U : X.Opens))).isModule
        have hcw :
            (c • P b s : E.val.obj (op Ua.1)) ∈
              TauCeti.DiagonalizableGroup.weightSpace (E.val.obj (op Ua.1))
                (CoalgHom.id R (H[R])) (χ b) := by
          have hmem :
              P b s ∈ Set.range (Scheme.Modules.Hom.app (D.summand b).ι (U : X.Opens)) := by
            rw [hrange b Ua]; exact hw
          obtain ⟨s', hs'⟩ := hmem
          have hsmul :
              c • P b s =
                Scheme.Modules.Hom.app (D.summand b).ι Ua.1 (c • s') := by
            rw [← hs']
            exact (Scheme.Modules.Hom.app_smul (D.summand b).ι c s').symm
          rw [hsmul]
          have hmem' :
              Scheme.Modules.Hom.app (D.summand b).ι Ua.1 (c • s') ∈
                Set.range (Scheme.Modules.Hom.app (D.summand b).ι Ua.1) :=
            ⟨c • s', rfl⟩
          have hmemW := hrange b Ua ▸ hmem'
          exact hmemW
        have h1 := hT_R_weight t b (c • P b s) hcw
        have h2 := hT_R_weight t b (P b s) hw
        rw [h1, h2]
        change
          (((X.baseRingToStructurePresheaf R).app (op (U : X.Opens))).hom
              ((t ^ b : Rˣ) : R)) • (c • P b s) =
            c • ((((X.baseRingToStructurePresheaf R).app (op (U : X.Opens))).hom
              ((t ^ b : Rˣ) : R)) • P b s)
        exact smul_comm _ c (P b s) }
  refine ⟨T t, ?_, ?_⟩
  · have hinv (x : Γ(E, U)) : T t (T t⁻¹ x) = x := by
      change T_R t (T_R t⁻¹ x) = x
      let lid := TensorProduct.lid R (E.val.obj (op (U : X.Opens)))
      let φ (u : Rˣ) :=
        TauCeti.Comodule.pointsAction (E.val.obj (op (U : X.Opens))) (gPoint u)
      have hmul : gPoint t * gPoint t⁻¹ = 1 := by
        dsimp [gPoint]
        rw [← map_mul (ClosedPointAction.firstStage (R := R)),
          ← map_mul (ClosedPointAction.pointsEquiv (R := R)).symm,
          mul_inv_cancel, map_one, map_one]
      have h1 : φ t * φ t⁻¹ = 1 := by
        dsimp [φ]
        rw [← map_mul (TauCeti.Comodule.pointsAction (E.val.obj (op (U : X.Opens)))),
          hmul, map_one]
      have hcomp : (φ t).toLinearMap ∘ₗ (φ t⁻¹).toLinearMap = LinearMap.id :=
        congrArg LinearEquiv.toLinearMap h1
      have hx :
          T_R t (T_R t⁻¹ x) =
            lid ((φ t) ((φ t⁻¹) (lid.symm x))) := by
        change lid ((φ t) (lid.symm (lid ((φ t⁻¹) (lid.symm x))))) = _
        rw [LinearEquiv.symm_apply_apply]
      rw [hx]
      change lid (((φ t).toLinearMap ∘ₗ (φ t⁻¹).toLinearMap) (lid.symm x)) = x
      rw [hcomp, LinearMap.id_apply]
      exact lid.apply_symm_apply x
    apply eq_top_iff.2
    intro x _
    exact Submodule.subset_span ⟨T t⁻¹ x, hinv x⟩
  · intro b y
    let v : E.val.obj (op (U : X.Opens)) :=
      Scheme.Modules.Hom.app (D.summand b).ι (U : X.Opens) y
    have hvSet :
        v ∈ (TauCeti.DiagonalizableGroup.weightSpace (E.val.obj (op (U : X.Opens)))
          (CoalgHom.id R (H[R])) (χ b) : Set _) := by
      have hmem : v ∈ Set.range (Scheme.Modules.Hom.app (D.summand b).ι (U : X.Opens)) :=
        ⟨y, rfl⟩
      rwa [hrange b Ua] at hmem
    have hTR := hT_R_weight t b v hvSet
    have h1 :
        T t (Scheme.Modules.Hom.app (D.summand b).ι (U : X.Opens) y) = T_R t v :=
      rfl
    rw [h1, hTR]
    have hcomp := chartEigen_compHom_smul_eq_sections_smul
      (X := X) (R := R) (E := E) (U := (U : X.Opens)) halg ((t ^ b : Rˣ) : R) v
    convert hcomp using 1
    have h1 : ∀ (r : R) (x : Γ(E, U)), r • x = algebraMap R Γ(X, U) r • x :=
      fun r x => (IsScalarTower.algebraMap_smul (A := Γ(X, U)) r x).symm
    rw [h1, ← halg]
    exact Iff.rfl

/-- The graded map induced by the torus weight map `T_u` sends a weight monomial of weight
`k` to `u ^ k` times it. -/
theorem hironakaGradedMap_torusWeightMap_apply {R : Type} [CommRing R] {X : Scheme}
    (p : X ⟶ S[R]) [ModObj (G[R]) (Over.mk p)] (E : X.Modules) [E.IsQuasicoherent]
    (L : CoherentLinearizationGeneral (G := G[R]) p E)
    (haq : (Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p)) =
      (Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))
    (Wd : CharacterWeightDecomposition p E L haq) (U : X.affineOpens) (u : Rˣ)
    (T_u : Γ(E, U) →ₗ[Γ(X, U)] Γ(E, U))
    (hT : ∀ (b : ℤ) (y : Γ((Wd.summand b).toSheafOfModules, U)),
      T_u (Scheme.Modules.Hom.app (Wd.summand b).ι U y) =
        ((@Scheme.baseRingToStructurePresheaf R _ X ⟨p⟩).app (op (U : X.Opens))).hom
            ((u ^ b : Rˣ) : R) •
          Scheme.Modules.Hom.app (Wd.summand b).ι U y)
    {d : ℕ} {k : ℤ} {x : SymmetricAlgebra Γ(X, U) Γ(E, U)}
    (hx : x ∈ weightMonomialSpan p E L haq Wd ⟨U.1, U.2⟩ d k) :
    SymmetricAlgebra.hironakaGradedMap (RingHom.id Γ(X, U)) T_u x =
      ((@Scheme.baseRingToStructurePresheaf R _ X ⟨p⟩).app (op (U : X.Opens))).hom
          ((u ^ k : Rˣ) : R) • x := by
  have hmono : ∀ l : List (Σ b : ℤ, Γ((Wd.summand b).toSheafOfModules, (U : X.Opens))),
      SymmetricAlgebra.hironakaGradedMap (RingHom.id Γ(X, U)) T_u
          ((l.map fun a ↦ SymmetricAlgebra.ι Γ(X, (U : X.Opens)) Γ(E, (U : X.Opens))
            (Scheme.Modules.Hom.app (Wd.summand a.1).ι (U : X.Opens) a.2)).prod) =
        ((@Scheme.baseRingToStructurePresheaf R _ X ⟨p⟩).app (op (U : X.Opens))).hom
            ((u ^ ((l.map Sigma.fst).sum) : Rˣ) : R) •
          ((l.map fun a ↦ SymmetricAlgebra.ι Γ(X, (U : X.Opens)) Γ(E, (U : X.Opens))
            (Scheme.Modules.Hom.app (Wd.summand a.1).ι (U : X.Opens) a.2)).prod) := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      rw [map_mul, ih, SymmetricAlgebra.gradedMap_ι, hT a.1 a.2, map_smul,
        smul_mul_smul_comm]
      congr 1
      rw [← map_mul, ← Units.val_mul, ← zpow_add]
  rw [weightMonomialSpan_eq_span p E L haq Wd ⟨U.1, U.2⟩ d k] at hx
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨l, hl1, hl2, hl3⟩ := hz
    rw [← hl3, hmono l, hl2]
  | zero => simp
  | add x y _ _ ih1 ih2 => rw [map_add, ih1, ih2, smul_add]
  | smul r x _ ih =>
    have hmap : ∀ (c : Γ(X, U)) (y : SymmetricAlgebra Γ(X, U) Γ(E, U)),
        SymmetricAlgebra.hironakaGradedMap (RingHom.id Γ(X, U)) T_u (c • y) =
          c • SymmetricAlgebra.hironakaGradedMap (RingHom.id Γ(X, U)) T_u y := by
      intro c y
      rw [Algebra.smul_def, Algebra.smul_def, map_mul]
      congr 1
      simp [SymmetricAlgebra.gradedMap_algebraMap]
    rw [hmap, ih, smul_comm]

set_option backward.isDefEq.respectTransparency false in
/-- Translation by a unit `u` of the base ring preserves the chart basic open `D_T(s)` for a
weight monomial `s`, and fixes the ratio function `t ^ d / s ^ e` when the weights satisfy
`k * e = l * d` (so the two monomials scale by the same power of `u`). -/
theorem chartBasicOpen_translation_le_and_ratio_invariant {R : Type} [CommRing R] {X : Scheme}
    (p : X ⟶ S[R]) [ModObj (G[R]) (Over.mk p)] (E : X.Modules) [E.IsQuasicoherent]
    (L : CoherentLinearizationGeneral (G := G[R]) p E)
    (haq : (Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p)) =
      (Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))
    (Wd : CharacterWeightDecomposition p E L haq) (T : X.affineOpens)
    [Module R Γ(E, T)] [Algebra R Γ(X, T)] [IsScalarTower R Γ(X, T) Γ(E, T)]
    (halg : ((@Scheme.baseRingToStructurePresheaf R _ X ⟨p⟩).app
        (op (T : X.Opens))).hom = algebraMap R Γ(X, T))
    (act : ModObj (G[R]) (Over.mk (E.projectiveBundleπ ≫ p)))
    (hpb : (Over.forget (S[R])).map (snd (G[R]) (Over.mk (E.projectiveBundleπ ≫ p))) ≫
        E.projectiveBundleπ =
      (Over.forget (S[R])).map ((G[R]) ◁
        (Over.homMk E.projectiveBundleπ rfl : Over.mk (E.projectiveBundleπ ≫ p) ⟶ Over.mk p)) ≫
        (Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))
    (hact : letI := act
      (Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk (E.projectiveBundleπ ≫ p))) =
        Limits.pullback.lift ((Over.forget (S[R])).map
            (snd (G[R]) (Over.mk (E.projectiveBundleπ ≫ p))))
          ((Over.forget (S[R])).map ((G[R]) ◁
            (Over.homMk E.projectiveBundleπ rfl :
              Over.mk (E.projectiveBundleπ ≫ p) ⟶ Over.mk p))) hpb ≫
          inducedProjectiveBundleAction p E L)
    {d e : ℕ} (hd : 0 < d) (he : 0 < e)
    {s t : SymmetricAlgebra Γ(X, T) Γ(E, T)}
    (hs𝒜 : s ∈ SymmetricAlgebra.grading Γ(X, T) Γ(E, T) d)
    (ht𝒜 : t ∈ SymmetricAlgebra.grading Γ(X, T) Γ(E, T) e)
    {k l : ℤ}
    (hsW : s ∈ weightMonomialSpan p E L haq Wd ⟨T.1, T.2⟩ d k)
    (htW : t ∈ weightMonomialSpan p E L haq Wd ⟨T.1, T.2⟩ e l)
    (hkl : k * (e : ℤ) = l * (d : ℤ)) (u : Rˣ) :
    letI := act
    ∃ hle : chartBasicOpen E T s ≤
        (ClosedPointAction.translation (E.projectiveBundleπ ≫ p) u).hom.left ⁻¹ᵁ
          chartBasicOpen E T s,
      (ClosedPointAction.translation (E.projectiveBundleπ ≫ p) u).hom.left.appLE
          (chartBasicOpen E T s) (chartBasicOpen E T s) hle
          (chartRatioSection E T hd s t hs𝒜 ht𝒜) =
        chartRatioSection E T hd s t hs𝒜 ht𝒜 := by
  letI := act
  haveI : IsOpenImmersion ((projectiveBundleGluingData E).cover.f T) :=
    (projectiveBundleGluingData E).cover.map_prop T
  obtain ⟨T_u, hspan, hT⟩ := exists_torusWeightMap p E L haq Wd T halg u
  have htd : t ^ d ∈ SymmetricAlgebra.grading Γ(X, T) Γ(E, T) (e • d) := by
    rw [smul_eq_mul, mul_comm, ← smul_eq_mul]
    exact SetLike.pow_mem_graded d ht𝒜
  have hsTu := hironakaGradedMap_torusWeightMap_apply p E L haq Wd T u T_u hT hsW
  have htTu := hironakaGradedMap_torusWeightMap_apply p E L haq Wd T u T_u hT htW
  have hsTu_a : SymmetricAlgebra.hironakaGradedMap (RingHom.id Γ(X, T)) T_u s =
      algebraMap Γ(X, T) (SymmetricAlgebra Γ(X, T) Γ(E, T))
        (((@Scheme.baseRingToStructurePresheaf R _ X ⟨p⟩).app (op (T : X.Opens))).hom
          ((u ^ k : Rˣ) : R)) * s := by
    rw [hsTu]
    exact Algebra.smul_def _ _
  have hau : IsUnit (algebraMap Γ(X, T) (SymmetricAlgebra Γ(X, T) Γ(E, T))
      (((@Scheme.baseRingToStructurePresheaf R _ X ⟨p⟩).app (op (T : X.Opens))).hom
        ((u ^ k : Rˣ) : R))) := by
    apply IsUnit.map (algebraMap Γ(X, T) (SymmetricAlgebra Γ(X, T) Γ(E, T)))
    apply IsUnit.map (((@Scheme.baseRingToStructurePresheaf R _ X ⟨p⟩).app (op (T : X.Opens))).hom)
    exact Units.isUnit _
  have hprime : ∀ q : affineProjectiveBundle Γ(X, T) Γ(E, T),
      s ∈ q.asHomogeneousIdeal.toIdeal ↔
        algebraMap Γ(X, T) (SymmetricAlgebra Γ(X, T) Γ(E, T))
          (((@Scheme.baseRingToStructurePresheaf R _ X ⟨p⟩).app (op (T : X.Opens))).hom
            ((u ^ k : Rˣ) : R)) * s ∈ q.asHomogeneousIdeal.toIdeal := by
    intro q
    constructor
    · intro h
      exact Ideal.mul_mem_left _ _ h
    · intro h
      obtain ⟨U0, hU0⟩ := hau
      have hseq : s = (U0.inv : SymmetricAlgebra Γ(X, T) Γ(E, T)) *
          (algebraMap Γ(X, T) (SymmetricAlgebra Γ(X, T) Γ(E, T))
            (((@Scheme.baseRingToStructurePresheaf R _ X ⟨p⟩).app (op (T : X.Opens))).hom
              ((u ^ k : Rˣ) : R)) * s) := by
        rw [← hU0, ← mul_assoc]
        simp
      rw [hseq]
      exact Ideal.mul_mem_left _ _ h
  have hb : 𝟙 E.projectiveBundle ≫ E.projectiveBundleπ =
      (E.projectiveBundleπ ≫
        (lift (toUnit (Over.mk p) ≫ ClosedPointAction.pointsEquiv.symm u) (𝟙 (Over.mk p))).left) ≫
        (Over.forget (S[R])).map (snd (G[R]) (Over.mk p)) := by
    have hsec : (lift (toUnit (Over.mk p) ≫ ClosedPointAction.pointsEquiv.symm u)
          (𝟙 (Over.mk p))).left ≫
        (Over.forget (S[R])).map (snd (G[R]) (Over.mk p)) = 𝟙 X :=
      congrArg CommaMorphism.left (lift_snd (toUnit (Over.mk p) ≫ ClosedPointAction.pointsEquiv.symm u) (𝟙 (Over.mk p)))
    exact (Category.id_comp _).trans ((Category.comp_id _).symm.trans
      ((congrArg (E.projectiveBundleπ ≫ ·) hsec.symm).trans (Category.assoc _ _ _).symm))
  have hchart := projectiveBundle_cover_comp_sectionLift_torusAction p E L haq Wd T u T_u hspan hT hb
  have htr := translation_left_eq_sectionLift_comp_action p E.projectiveBundleπ
    (inducedProjectiveBundleAction p E L) hpb hact (ClosedPointAction.pointsEquiv.symm u) hb
  have htr' : (ClosedPointAction.translation (E.projectiveBundleπ ≫ p) u).hom.left =
      pullback.lift (𝟙 E.projectiveBundle)
        (E.projectiveBundleπ ≫
          (lift (toUnit (Over.mk p) ≫ ClosedPointAction.pointsEquiv.symm u) (𝟙 (Over.mk p))).left) hb ≫
        inducedProjectiveBundleAction p E L := by
    rw [ClosedPointAction.translation_eq]
    exact htr
  have htrans_pt : ∀ q : affineProjectiveBundle Γ(X, T) Γ(E, T),
      (ClosedPointAction.translation (E.projectiveBundleπ ≫ p) u).hom.left
          ((projectiveBundleGluingData E).cover.f T q) =
        (projectiveBundleGluingData E).cover.f T
          (affineProjectiveBundle.mapHom (CommRingCat.ofHom (RingHom.id Γ(X, T))) T_u hspan q) := by
    intro q
    have h1 := congrFun (congrArg (fun f => f.base) hchart) q
    rw [htr']
    exact h1
  have hmem_aff : ∀ (qbb : affineProjectiveBundle Γ(X, T) Γ(E, T))
      (a : SymmetricAlgebra Γ(X, T) Γ(E, T)),
      a ∈ ((affineProjectiveBundle.mapHom (CommRingCat.ofHom (RingHom.id Γ(X, T))) T_u hspan)
          qbb).asHomogeneousIdeal.toIdeal ↔
        (SymmetricAlgebra.hironakaGradedMap (RingHom.id Γ(X, T)) T_u) a ∈
          qbb.asHomogeneousIdeal.toIdeal := by
    intro qbb a
    have hcar := AlgebraicGeometry.Proj.sheafedSpaceMap_hom_base_hom_apply_asHomogeneousIdeal_carrier
      (SymmetricAlgebra.hironakaGradedMap (RingHom.id Γ(X, T)) T_u)
      (SymmetricAlgebra.irrelevant_le_map_gradedMap _ T_u hspan) qbb
    constructor
    · intro ha
      have ha' : a ∈ ((TopCat.Hom.hom (AlgebraicGeometry.Proj.sheafedSpaceMap
          (SymmetricAlgebra.hironakaGradedMap (RingHom.id Γ(X, T)) T_u)
            (SymmetricAlgebra.irrelevant_le_map_gradedMap _ T_u hspan)).hom.base)
          qbb).asHomogeneousIdeal := ha
      have ha'' : a ∈ ⇑(SymmetricAlgebra.hironakaGradedMap (RingHom.id Γ(X, T)) T_u) ⁻¹'
          ↑qbb.asHomogeneousIdeal := hcar ▸ ha'
      exact ha''
    · intro ha
      have ha' : a ∈ ⇑(SymmetricAlgebra.hironakaGradedMap (RingHom.id Γ(X, T)) T_u) ⁻¹'
          ↑qbb.asHomogeneousIdeal := ha
      have ha'' := hcar.symm ▸ ha'
      exact ha''
  have hnot_map : ∀ q : affineProjectiveBundle Γ(X, T) Γ(E, T),
      s ∉ q.asHomogeneousIdeal.toIdeal →
        s ∉ ((affineProjectiveBundle.mapHom (CommRingCat.ofHom (RingHom.id Γ(X, T))) T_u hspan)
          q).asHomogeneousIdeal.toIdeal := by
    intro q hq hmem
    apply hq
    rw [hmem_aff, hsTu_a] at hmem
    exact (hprime q).mpr hmem
  have hle : chartBasicOpen E T s ≤
      (ClosedPointAction.translation (E.projectiveBundleπ ≫ p) u).hom.left ⁻¹ᵁ
        chartBasicOpen E T s := by
    intro pt hpt
    obtain ⟨q, hq, hsnot⟩ := (mem_chartBasicOpen_iff E T s pt).mp hpt
    rw [← hq]
    show (ClosedPointAction.translation (E.projectiveBundleπ ≫ p) u).hom.left
        ((projectiveBundleGluingData E).cover.f T q) ∈ chartBasicOpen E T s
    rw [htrans_pt]
    exact (mem_chartBasicOpen_iff E T s _).mpr ⟨_, rfl, hnot_map q hsnot⟩
  refine ⟨hle, ?_⟩
  have hBoeq : Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T))
        (SymmetricAlgebra.hironakaGradedMap (RingHom.id Γ(X, T)) T_u s) =
      Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s := by
    ext q
    simp only [SetLike.mem_coe, Proj.mem_basicOpen]
    rw [hsTu_a]
    exact (not_congr (hprime q)).symm
  have hinj : Function.Injective (ConcreteCategory.hom
      (((projectiveBundleGluingData E).cover.f T).appLE (chartBasicOpen E T s)
        (Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s)
        (by intro q hq; exact (mem_chartBasicOpen_iff E T s _).mpr ⟨q, rfl, (Proj.mem_basicOpen _ s q).mp hq⟩))) := by
    have hcomp : ∀ σ0 : Γ(E.projectiveBundle, chartBasicOpen E T s),
        ((projectiveBundleGluingData E).cover.f T).appLE (chartBasicOpen E T s)
            (Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s)
            (by intro q hq; exact (mem_chartBasicOpen_iff E T s _).mpr ⟨q, rfl, (Proj.mem_basicOpen _ s q).mp hq⟩) σ0 =
          (Scheme.Hom.appIso ((projectiveBundleGluingData E).cover.f T)
            (Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s)).hom
            (((projectiveBundleGluingData E).glued.presheaf.map
              (eqToHom (chartBasicOpen_eq_image E T s).symm).op) σ0) := by
      intro σ0
      rw [Scheme.Hom.appIso_hom']
      have hmor := Scheme.Hom.map_appLE ((projectiveBundleGluingData E).cover.f T)
        (by intro q hq; exact (mem_chartBasicOpen_iff E T s _).mpr ⟨q, rfl, (Proj.mem_basicOpen _ s q).mp hq⟩)
        (eqToHom (chartBasicOpen_eq_image E T s)).op
      have h := DFunLike.congr_fun (congrArg ConcreteCategory.hom hmor)
        (((projectiveBundleGluingData E).glued.presheaf.map
          (eqToHom (chartBasicOpen_eq_image E T s).symm).op) σ0)
      simp only [ConcreteCategory.comp_apply] at h
      have hid : ((projectiveBundleGluingData E).glued.presheaf.map
              (eqToHom (chartBasicOpen_eq_image E T s)).op)
            (((projectiveBundleGluingData E).glued.presheaf.map
              (eqToHom (chartBasicOpen_eq_image E T s).symm).op) σ0) = σ0 := by
        simp [← Functor.map_comp]
      rw [hid] at h
      exact h
    intro a b hab
    rw [hcomp a, hcomp b] at hab
    have h1 : Function.Injective
        ⇑(((projectiveBundleGluingData E).glued.presheaf.map
          (eqToHom (chartBasicOpen_eq_image E T s).symm).op)) := by
      intro a b hab
      have h := congrArg
        ((asIso (((projectiveBundleGluingData E).glued.presheaf.map
          (eqToHom (chartBasicOpen_eq_image E T s).symm).op))).inv.hom) hab
      simpa using h
    have h2 : Function.Injective
        ⇑((Scheme.Hom.appIso ((projectiveBundleGluingData E).cover.f T)
          (Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s)).hom) := by
      intro a b hab
      have h := congrArg
        ((Scheme.Hom.appIso ((projectiveBundleGluingData E).cover.f T)
          (Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s)).inv.hom) hab
      simpa using h
    exact h1 (h2 hab)
  apply hinj
  simp only [map_one]
  have hmorph : ((projectiveBundleGluingData E).cover.f T) ≫
        (ClosedPointAction.translation (E.projectiveBundleπ ≫ p) u).hom.left =
      affineProjectiveBundle.mapHom (CommRingCat.ofHom (RingHom.id Γ(X, T))) T_u hspan ≫
        ((projectiveBundleGluingData E).cover.f T) := by
    rw [htr', ← CategoryTheory.Category.assoc]
    exact hchart
  have hcomp1 : ((projectiveBundleGluingData E).cover.f T).appLE (chartBasicOpen E T s)
        (Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s)
        (by intro q hq; exact (mem_chartBasicOpen_iff E T s _).mpr ⟨q, rfl, (Proj.mem_basicOpen _ s q).mp hq⟩)
        ((ClosedPointAction.translation (E.projectiveBundleπ ≫ p) u).hom.left.appLE
          (chartBasicOpen E T s) (chartBasicOpen E T s) hle
          (chartRatioSection E T hd s t hs𝒜 ht𝒜)) =
      (((projectiveBundleGluingData E).cover.f T) ≫
        (ClosedPointAction.translation (E.projectiveBundleπ ≫ p) u).hom.left).appLE
          (chartBasicOpen E T s)
          (Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s)
          (by
            intro q hq
            show (ClosedPointAction.translation (E.projectiveBundleπ ≫ p) u).hom.left
                ((projectiveBundleGluingData E).cover.f T q) ∈ chartBasicOpen E T s
            rw [htrans_pt]
            exact (mem_chartBasicOpen_iff E T s _).mpr ⟨_, rfl, hnot_map q ((Proj.mem_basicOpen _ s q).mp hq)⟩)
          (chartRatioSection E T hd s t hs𝒜 ht𝒜) :=
    DFunLike.congr_fun (congrArg ConcreteCategory.hom
      (Scheme.Hom.appLE_comp_appLE ((projectiveBundleGluingData E).cover.f T)
        (ClosedPointAction.translation (E.projectiveBundleπ ≫ p) u).hom.left
        (chartBasicOpen E T s) (chartBasicOpen E T s)
        (Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s) hle
        (by intro q hq; exact (mem_chartBasicOpen_iff E T s _).mpr ⟨q, rfl, (Proj.mem_basicOpen _ s q).mp hq⟩))) _
  have hcomp2 : (((projectiveBundleGluingData E).cover.f T) ≫
        (ClosedPointAction.translation (E.projectiveBundleπ ≫ p) u).hom.left).appLE
          (chartBasicOpen E T s)
          (Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s)
          (by
            intro q hq
            show (ClosedPointAction.translation (E.projectiveBundleπ ≫ p) u).hom.left
                ((projectiveBundleGluingData E).cover.f T q) ∈ chartBasicOpen E T s
            rw [htrans_pt]
            exact (mem_chartBasicOpen_iff E T s _).mpr ⟨_, rfl, hnot_map q ((Proj.mem_basicOpen _ s q).mp hq)⟩)
          (chartRatioSection E T hd s t hs𝒜 ht𝒜) =
      (affineProjectiveBundle.mapHom (CommRingCat.ofHom (RingHom.id Γ(X, T))) T_u hspan).appLE
          (Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s)
          (Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s)
          (by
            show Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s ≤
              (affineProjectiveBundle.mapHom (CommRingCat.ofHom (RingHom.id Γ(X, T))) T_u hspan) ⁻¹ᵁ
                Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s
            show Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s ≤
              (Proj.map (SymmetricAlgebra.hironakaGradedMap (RingHom.id Γ(X, T)) T_u)
                (SymmetricAlgebra.irrelevant_le_map_gradedMap _ T_u hspan)) ⁻¹ᵁ
                Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s
            rw [Proj.map_preimage_basicOpen]
            exact le_of_eq hBoeq.symm)
          (((projectiveBundleGluingData E).cover.f T).appLE (chartBasicOpen E T s)
            (Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s)
            (by intro q hq; exact (mem_chartBasicOpen_iff E T s _).mpr ⟨q, rfl, (Proj.mem_basicOpen _ s q).mp hq⟩)
            (chartRatioSection E T hd s t hs𝒜 ht𝒜)) := by
    have h1 : ((((projectiveBundleGluingData E).cover.f T) ≫
          (ClosedPointAction.translation (E.projectiveBundleπ ≫ p) u).hom.left).appLE
            (chartBasicOpen E T s)
            (Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s)
            (by
              intro q hq
              show (ClosedPointAction.translation (E.projectiveBundleπ ≫ p) u).hom.left
                  ((projectiveBundleGluingData E).cover.f T q) ∈ chartBasicOpen E T s
              rw [htrans_pt]
              exact (mem_chartBasicOpen_iff E T s _).mpr ⟨_, rfl, hnot_map q ((Proj.mem_basicOpen _ s q).mp hq)⟩)) =
        ((affineProjectiveBundle.mapHom (CommRingCat.ofHom (RingHom.id Γ(X, T))) T_u hspan ≫
          ((projectiveBundleGluingData E).cover.f T)).appLE
            (chartBasicOpen E T s)
            (Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s)
            (by
              intro q hq
              exact (mem_chartBasicOpen_iff E T s _).mpr ⟨affineProjectiveBundle.mapHom (CommRingCat.ofHom (RingHom.id Γ(X, T))) T_u hspan q,
                  rfl, hnot_map q ((Proj.mem_basicOpen _ s q).mp hq)⟩)) := by
      congr 1
      try exact hmorph
      try exact proof_irrel_heq _ _
    rw [h1]
    exact (DFunLike.congr_fun (congrArg ConcreteCategory.hom
      (Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _)) _).symm
  have hce : (algebraMap Γ(X, T) (SymmetricAlgebra Γ(X, T) Γ(E, T))
        (((@Scheme.baseRingToStructurePresheaf R _ X ⟨p⟩).app (op (T : X.Opens))).hom
          ((u ^ l : Rˣ) : R))) ^ d =
      (algebraMap Γ(X, T) (SymmetricAlgebra Γ(X, T) Γ(E, T))
        (((@Scheme.baseRingToStructurePresheaf R _ X ⟨p⟩).app (op (T : X.Opens))).hom
          ((u ^ k : Rˣ) : R))) ^ e := by
    have hval : ((u ^ l : Rˣ) : R) ^ d = ((u ^ k : Rˣ) : R) ^ e := by
      simp only [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, hkl]
    calc (algebraMap Γ(X, T) (SymmetricAlgebra Γ(X, T) Γ(E, T))
          (((@Scheme.baseRingToStructurePresheaf R _ X ⟨p⟩).app (op (T : X.Opens))).hom
            ((u ^ l : Rˣ) : R))) ^ d
        = algebraMap Γ(X, T) (SymmetricAlgebra Γ(X, T) Γ(E, T))
            (((@Scheme.baseRingToStructurePresheaf R _ X ⟨p⟩).app (op (T : X.Opens))).hom
              (((u ^ l : Rˣ) : R) ^ d)) := by rw [← map_pow, ← map_pow]
      _ = algebraMap Γ(X, T) (SymmetricAlgebra Γ(X, T) Γ(E, T))
            (((@Scheme.baseRingToStructurePresheaf R _ X ⟨p⟩).app (op (T : X.Opens))).hom
              (((u ^ k : Rˣ) : R) ^ e)) := by rw [hval]
      _ = (algebraMap Γ(X, T) (SymmetricAlgebra Γ(X, T) Γ(E, T))
            (((@Scheme.baseRingToStructurePresheaf R _ X ⟨p⟩).app (op (T : X.Opens))).hom
              ((u ^ k : Rˣ) : R))) ^ e := by rw [← map_pow, ← map_pow]
  have htTu_pow : SymmetricAlgebra.hironakaGradedMap (RingHom.id Γ(X, T)) T_u (t ^ d) =
      (algebraMap Γ(X, T) (SymmetricAlgebra Γ(X, T) Γ(E, T))
        (((@Scheme.baseRingToStructurePresheaf R _ X ⟨p⟩).app (op (T : X.Opens))).hom
          ((u ^ k : Rˣ) : R))) ^ e * t ^ d := by
    calc SymmetricAlgebra.hironakaGradedMap (RingHom.id Γ(X, T)) T_u (t ^ d)
        = (((( @Scheme.baseRingToStructurePresheaf R _ X ⟨p⟩).app (op (T : X.Opens))).hom
            ((u ^ l : Rˣ) : R)) • t) ^ d := by rw [map_pow, htTu]
      _ = (algebraMap Γ(X, T) (SymmetricAlgebra Γ(X, T) Γ(E, T))
            (((@Scheme.baseRingToStructurePresheaf R _ X ⟨p⟩).app (op (T : X.Opens))).hom
              ((u ^ l : Rˣ) : R))) ^ d * t ^ d := by
          rw [smul_pow, Algebra.smul_def, map_pow]
      _ = (algebraMap Γ(X, T) (SymmetricAlgebra Γ(X, T) Γ(E, T))
            (((@Scheme.baseRingToStructurePresheaf R _ X ⟨p⟩).app (op (T : X.Opens))).hom
              ((u ^ k : Rˣ) : R))) ^ e * t ^ d := by rw [hce]
  have h1 : (affineProjectiveBundle.mapHom (CommRingCat.ofHom (RingHom.id Γ(X, T))) T_u hspan).appLE
        (Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s)
        (Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T))
          (SymmetricAlgebra.hironakaGradedMap (RingHom.id Γ(X, T)) T_u s))
        (by
          show Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T))
              (SymmetricAlgebra.hironakaGradedMap (RingHom.id Γ(X, T)) T_u s) ≤
            (affineProjectiveBundle.mapHom (CommRingCat.ofHom (RingHom.id Γ(X, T))) T_u hspan) ⁻¹ᵁ
              Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s
          show Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T))
              (SymmetricAlgebra.hironakaGradedMap (RingHom.id Γ(X, T)) T_u s) ≤
            (Proj.map (SymmetricAlgebra.hironakaGradedMap (RingHom.id Γ(X, T)) T_u)
              (SymmetricAlgebra.irrelevant_le_map_gradedMap _ T_u hspan)) ⁻¹ᵁ
              Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s
          rw [Proj.map_preimage_basicOpen])
        (Proj.awayToSection (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s
          (HomogeneousLocalization.Away.mk (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) hs𝒜 e
            (t ^ d) htd)) =
      Proj.awayToSection (SymmetricAlgebra.grading Γ(X, T) Γ(E, T))
        (SymmetricAlgebra.hironakaGradedMap (RingHom.id Γ(X, T)) T_u s)
        (HomogeneousLocalization.Away.mk (SymmetricAlgebra.grading Γ(X, T) Γ(E, T))
          (GradedRingHom.map_mem _ hs𝒜) e
          (SymmetricAlgebra.hironakaGradedMap (RingHom.id Γ(X, T)) T_u (t ^ d))
          (GradedRingHom.map_mem _ htd)) := by
    have h := DFunLike.congr_fun (congrArg ConcreteCategory.hom
      (Proj.awayToSection_comp_appLE (SymmetricAlgebra.hironakaGradedMap (RingHom.id Γ(X, T)) T_u)
        (SymmetricAlgebra.irrelevant_le_map_gradedMap _ T_u hspan) hs𝒜))
      (HomogeneousLocalization.Away.mk (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) hs𝒜 e
        (t ^ d) htd)
    simp only [ConcreteCategory.comp_apply, CommRingCat.hom_ofHom] at h
    rw [HomogeneousLocalization.Away.map_mk] at h
    exact h
  have h2 : (affineProjectiveBundle Γ(X, T) Γ(E, T)).presheaf.map (eqToHom hBoeq).op
        (Proj.awayToSection (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s
          (HomogeneousLocalization.Away.mk (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) hs𝒜 e
            (t ^ d) htd)) =
      Proj.awayToSection (SymmetricAlgebra.grading Γ(X, T) Γ(E, T))
        (SymmetricAlgebra.hironakaGradedMap (RingHom.id Γ(X, T)) T_u s)
        (HomogeneousLocalization.Away.mk (SymmetricAlgebra.grading Γ(X, T) Γ(E, T))
          (GradedRingHom.map_mem _ hs𝒜) e
          (SymmetricAlgebra.hironakaGradedMap (RingHom.id Γ(X, T)) T_u (t ^ d))
          (GradedRingHom.map_mem _ htd)) := by
    have h := DFunLike.congr_fun (congrArg ConcreteCategory.hom
      (Proj.awayMap_awayToSection (SymmetricAlgebra.grading Γ(X, T) Γ(E, T))
        (show algebraMap Γ(X, T) (SymmetricAlgebra Γ(X, T) Γ(E, T))
            (((@Scheme.baseRingToStructurePresheaf R _ X ⟨p⟩).app (op (T : X.Opens))).hom
              ((u ^ k : Rˣ) : R)) ∈
            SymmetricAlgebra.grading Γ(X, T) Γ(E, T) 0 from
          SetLike.algebraMap_mem_graded _ _)
        (show SymmetricAlgebra.hironakaGradedMap (RingHom.id Γ(X, T)) T_u s =
            s * algebraMap Γ(X, T) (SymmetricAlgebra Γ(X, T) Γ(E, T))
              (((@Scheme.baseRingToStructurePresheaf R _ X ⟨p⟩).app (op (T : X.Opens))).hom
                ((u ^ k : Rˣ) : R)) from by rw [hsTu_a, mul_comm])))
      (HomogeneousLocalization.Away.mk (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) hs𝒜 e
        (t ^ d) htd)
    simp only [ConcreteCategory.comp_apply, CommRingCat.hom_ofHom] at h
    rw [HomogeneousLocalization.awayMap_mk] at h
    have hnum : t ^ d * (algebraMap Γ(X, T) (SymmetricAlgebra Γ(X, T) Γ(E, T))
          (((@Scheme.baseRingToStructurePresheaf R _ X ⟨p⟩).app (op (T : X.Opens))).hom
            ((u ^ k : Rˣ) : R))) ^ e =
        SymmetricAlgebra.hironakaGradedMap (RingHom.id Γ(X, T)) T_u (t ^ d) := by
      rw [htTu_pow, mul_comm]
    calc (affineProjectiveBundle Γ(X, T) Γ(E, T)).presheaf.map (eqToHom hBoeq).op
          (Proj.awayToSection (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s
            (HomogeneousLocalization.Away.mk (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) hs𝒜 e
              (t ^ d) htd))
        = (affineProjectiveBundle Γ(X, T) Γ(E, T)).presheaf.map
            (homOfLE (Proj.basicOpen_mono (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s
              (SymmetricAlgebra.hironakaGradedMap (RingHom.id Γ(X, T)) T_u s)
              ⟨algebraMap Γ(X, T) (SymmetricAlgebra Γ(X, T) Γ(E, T))
                  (((@Scheme.baseRingToStructurePresheaf R _ X ⟨p⟩).app (op (T : X.Opens))).hom
                    ((u ^ k : Rˣ) : R)),
                by rw [hsTu_a, mul_comm]⟩)).op
            (Proj.awayToSection (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s
              (HomogeneousLocalization.Away.mk (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) hs𝒜 e
                (t ^ d) htd)) := by
          congr 1
      _ = Proj.awayToSection (SymmetricAlgebra.grading Γ(X, T) Γ(E, T))
            (SymmetricAlgebra.hironakaGradedMap (RingHom.id Γ(X, T)) T_u s)
            (HomogeneousLocalization.Away.mk (SymmetricAlgebra.grading Γ(X, T) Γ(E, T))
              (GradedRingHom.map_mem _ hs𝒜) e
              (t ^ d * (algebraMap Γ(X, T) (SymmetricAlgebra Γ(X, T) Γ(E, T))
                  (((@Scheme.baseRingToStructurePresheaf R _ X ⟨p⟩).app (op (T : X.Opens))).hom
                    ((u ^ k : Rˣ) : R))) ^ e)
                (by simpa using SetLike.mul_mem_graded htd (SetLike.pow_mem_graded e (SetLike.algebraMap_mem_graded _ _)))) := h.symm
      _ = Proj.awayToSection (SymmetricAlgebra.grading Γ(X, T) Γ(E, T))
            (SymmetricAlgebra.hironakaGradedMap (RingHom.id Γ(X, T)) T_u s)
            (HomogeneousLocalization.Away.mk (SymmetricAlgebra.grading Γ(X, T) Γ(E, T))
              (GradedRingHom.map_mem _ hs𝒜) e
              (SymmetricAlgebra.hironakaGradedMap (RingHom.id Γ(X, T)) T_u (t ^ d))
              (GradedRingHom.map_mem _ htd)) := by
          congr 2
          try exact hnum
  have h3 : (affineProjectiveBundle.mapHom (CommRingCat.ofHom (RingHom.id Γ(X, T))) T_u hspan).appLE
        (Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s)
        (Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s)
        (by
          show Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s ≤
            (affineProjectiveBundle.mapHom (CommRingCat.ofHom (RingHom.id Γ(X, T))) T_u hspan) ⁻¹ᵁ
              Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s
          show Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s ≤
            (Proj.map (SymmetricAlgebra.hironakaGradedMap (RingHom.id Γ(X, T)) T_u)
              (SymmetricAlgebra.irrelevant_le_map_gradedMap _ T_u hspan)) ⁻¹ᵁ
              Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s
          rw [Proj.map_preimage_basicOpen]
          exact le_of_eq hBoeq.symm)
        (Proj.awayToSection (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s
          (HomogeneousLocalization.Away.mk (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) hs𝒜 e
            (t ^ d) htd)) =
      (affineProjectiveBundle Γ(X, T) Γ(E, T)).presheaf.map (eqToHom hBoeq.symm).op
        ((affineProjectiveBundle.mapHom (CommRingCat.ofHom (RingHom.id Γ(X, T))) T_u hspan).appLE
          (Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s)
          (Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T))
            (SymmetricAlgebra.hironakaGradedMap (RingHom.id Γ(X, T)) T_u s))
          (by
            show Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T))
                (SymmetricAlgebra.hironakaGradedMap (RingHom.id Γ(X, T)) T_u s) ≤
              (affineProjectiveBundle.mapHom (CommRingCat.ofHom (RingHom.id Γ(X, T))) T_u hspan) ⁻¹ᵁ
                Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s
            show Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T))
                (SymmetricAlgebra.hironakaGradedMap (RingHom.id Γ(X, T)) T_u s) ≤
              (Proj.map (SymmetricAlgebra.hironakaGradedMap (RingHom.id Γ(X, T)) T_u)
                (SymmetricAlgebra.irrelevant_le_map_gradedMap _ T_u hspan)) ⁻¹ᵁ
                Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s
            rw [Proj.map_preimage_basicOpen])
          (Proj.awayToSection (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s
            (HomogeneousLocalization.Away.mk (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) hs𝒜 e
              (t ^ d) htd))) := by
    have hmor : (homOfLE (by
          show Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s ≤
            (affineProjectiveBundle.mapHom (CommRingCat.ofHom (RingHom.id Γ(X, T))) T_u hspan) ⁻¹ᵁ
              Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s
          show Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s ≤
            (Proj.map (SymmetricAlgebra.hironakaGradedMap (RingHom.id Γ(X, T)) T_u)
              (SymmetricAlgebra.irrelevant_le_map_gradedMap _ T_u hspan)) ⁻¹ᵁ
              Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s
          rw [Proj.map_preimage_basicOpen]
          exact le_of_eq hBoeq.symm)).op =
        (homOfLE (by
          show Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T))
              (SymmetricAlgebra.hironakaGradedMap (RingHom.id Γ(X, T)) T_u s) ≤
            (affineProjectiveBundle.mapHom (CommRingCat.ofHom (RingHom.id Γ(X, T))) T_u hspan) ⁻¹ᵁ
              Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s
          show Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T))
              (SymmetricAlgebra.hironakaGradedMap (RingHom.id Γ(X, T)) T_u s) ≤
            (Proj.map (SymmetricAlgebra.hironakaGradedMap (RingHom.id Γ(X, T)) T_u)
              (SymmetricAlgebra.irrelevant_le_map_gradedMap _ T_u hspan)) ⁻¹ᵁ
              Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s
          rw [Proj.map_preimage_basicOpen])).op ≫ (eqToHom hBoeq.symm).op :=
      Subsingleton.elim _ _
    show (affineProjectiveBundle Γ(X, T) Γ(E, T)).presheaf.map
          (homOfLE (by
            show Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s ≤
              (affineProjectiveBundle.mapHom (CommRingCat.ofHom (RingHom.id Γ(X, T))) T_u hspan) ⁻¹ᵁ
                Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s
            show Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s ≤
              (Proj.map (SymmetricAlgebra.hironakaGradedMap (RingHom.id Γ(X, T)) T_u)
                (SymmetricAlgebra.irrelevant_le_map_gradedMap _ T_u hspan)) ⁻¹ᵁ
                Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s
            rw [Proj.map_preimage_basicOpen]
            exact le_of_eq hBoeq.symm)).op
          ((affineProjectiveBundle.mapHom (CommRingCat.ofHom (RingHom.id Γ(X, T))) T_u hspan).app
            (Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s)
            (Proj.awayToSection (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s
              (HomogeneousLocalization.Away.mk (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) hs𝒜 e
                (t ^ d) htd))) =
        (affineProjectiveBundle Γ(X, T) Γ(E, T)).presheaf.map (eqToHom hBoeq.symm).op
          ((affineProjectiveBundle Γ(X, T) Γ(E, T)).presheaf.map
            (homOfLE (by
              show Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T))
                  (SymmetricAlgebra.hironakaGradedMap (RingHom.id Γ(X, T)) T_u s) ≤
                (affineProjectiveBundle.mapHom (CommRingCat.ofHom (RingHom.id Γ(X, T))) T_u hspan) ⁻¹ᵁ
                  Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s
              show Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T))
                  (SymmetricAlgebra.hironakaGradedMap (RingHom.id Γ(X, T)) T_u s) ≤
                (Proj.map (SymmetricAlgebra.hironakaGradedMap (RingHom.id Γ(X, T)) T_u)
                  (SymmetricAlgebra.irrelevant_le_map_gradedMap _ T_u hspan)) ⁻¹ᵁ
                  Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s
              rw [Proj.map_preimage_basicOpen])).op
            ((affineProjectiveBundle.mapHom (CommRingCat.ofHom (RingHom.id Γ(X, T))) T_u hspan).app
              (Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s)
              (Proj.awayToSection (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s
                (HomogeneousLocalization.Away.mk (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) hs𝒜 e
                  (t ^ d) htd))))
    rw [hmor, Functor.map_comp]
    rfl
  calc (ConcreteCategory.hom
        (((projectiveBundleGluingData E).cover.f T).appLE (chartBasicOpen E T s)
          (Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s)
          (by intro q hq; exact (mem_chartBasicOpen_iff E T s _).mpr ⟨q, rfl, (Proj.mem_basicOpen _ s q).mp hq⟩)))
        ((ClosedPointAction.translation (E.projectiveBundleπ ≫ p) u).hom.left.appLE
          (chartBasicOpen E T s) (chartBasicOpen E T s) hle
          (chartRatioSection E T hd s t hs𝒜 ht𝒜))
      = (((projectiveBundleGluingData E).cover.f T) ≫
          (ClosedPointAction.translation (E.projectiveBundleπ ≫ p) u).hom.left).appLE
            (chartBasicOpen E T s)
            (Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s)
            (by
              intro q hq
              show (ClosedPointAction.translation (E.projectiveBundleπ ≫ p) u).hom.left
                  ((projectiveBundleGluingData E).cover.f T q) ∈ chartBasicOpen E T s
              rw [htrans_pt]
              exact (mem_chartBasicOpen_iff E T s _).mpr ⟨_, rfl, hnot_map q ((Proj.mem_basicOpen _ s q).mp hq)⟩)
            (chartRatioSection E T hd s t hs𝒜 ht𝒜) := hcomp1
    _ = (affineProjectiveBundle.mapHom (CommRingCat.ofHom (RingHom.id Γ(X, T))) T_u hspan).appLE
          (Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s)
          (Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s)
          (by
            show Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s ≤
              (affineProjectiveBundle.mapHom (CommRingCat.ofHom (RingHom.id Γ(X, T))) T_u hspan) ⁻¹ᵁ
                Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s
            show Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s ≤
              (Proj.map (SymmetricAlgebra.hironakaGradedMap (RingHom.id Γ(X, T)) T_u)
                (SymmetricAlgebra.irrelevant_le_map_gradedMap _ T_u hspan)) ⁻¹ᵁ
                Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s
            rw [Proj.map_preimage_basicOpen]
            exact le_of_eq hBoeq.symm)
          (((projectiveBundleGluingData E).cover.f T).appLE (chartBasicOpen E T s)
            (Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s)
            (by intro q hq; exact (mem_chartBasicOpen_iff E T s _).mpr ⟨q, rfl, (Proj.mem_basicOpen _ s q).mp hq⟩)
            (chartRatioSection E T hd s t hs𝒜 ht𝒜)) := hcomp2
    _ = (affineProjectiveBundle.mapHom (CommRingCat.ofHom (RingHom.id Γ(X, T))) T_u hspan).appLE
          (Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s)
          (Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s)
          (by
            show Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s ≤
              (affineProjectiveBundle.mapHom (CommRingCat.ofHom (RingHom.id Γ(X, T))) T_u hspan) ⁻¹ᵁ
                Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s
            show Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s ≤
              (Proj.map (SymmetricAlgebra.hironakaGradedMap (RingHom.id Γ(X, T)) T_u)
                (SymmetricAlgebra.irrelevant_le_map_gradedMap _ T_u hspan)) ⁻¹ᵁ
                Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s
            rw [Proj.map_preimage_basicOpen]
            exact le_of_eq hBoeq.symm)
          (Proj.awayToSection (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s
            (HomogeneousLocalization.Away.mk (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) hs𝒜 e
              (t ^ d) htd)) :=
        congrArg _ (appLE_chartRatioSection E T hd s t hs𝒜 ht𝒜)
    _ = Proj.awayToSection (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s
          (HomogeneousLocalization.Away.mk (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) hs𝒜 e
            (t ^ d) htd) := by
        rw [h3, h1, ← h2]
        simp [← Functor.map_comp]
    _ = (ConcreteCategory.hom
          (((projectiveBundleGluingData E).cover.f T).appLE (chartBasicOpen E T s)
            (Proj.basicOpen (SymmetricAlgebra.grading Γ(X, T) Γ(E, T)) s)
            (by intro q hq; exact (mem_chartBasicOpen_iff E T s _).mpr ⟨q, rfl, (Proj.mem_basicOpen _ s q).mp hq⟩)))
          (chartRatioSection E T hd s t hs𝒜 ht𝒜) :=
        (appLE_chartRatioSection E T hd s t hs𝒜 ht𝒜).symm

end HodgeAtoms
