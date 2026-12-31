module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.exponential_sequence
import Mathlib.Topology.Sheaves.LocallySurjective
import Mathlib.Topology.Sheaves.Sheafify
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

public section

open CategoryTheory TopologicalSpace Opposite Bundle
open TopologicalSpace.Opens
open scoped ContDiff Manifold

namespace HodgeAtoms

variable (d : ℕ) (Y : Type) [TopologicalSpace Y] [ChartedSpace (Fin d → ℂ) Y]
  [manifold : IsManifold 𝓘(ℂ, Fin d → ℂ) ω Y]

local notation "𝒪" => TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) Y


set_option backward.isDefEq.respectTransparency false in
/-- The adjunct of `Z_Y → O_Y` sends an integer to the corresponding constant holomorphic
function on `Y`. -/
lemma exponentialSequence_integer_to_constant (n : ULift.{0} ℤ) :
    ((constantSheafAdj (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat
        Limits.terminalIsTerminal).homEquiv
      (AddCommGrpCat.of (ULift.{0} ℤ)) (exponentialSequence d Y).X₂
      (exponentialSequence d Y).f).hom n =
    algebraMap ℂ ((𝒪).obj.obj (op (⊤_ (Opens (TopCat.of Y))))) (n.down : ℂ) := by
  unfold exponentialSequence
  rw [Equiv.apply_symm_apply]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- A constant integer section of `Z_Y`, viewed through `toSheafify`, is sent by `Z_Y → O_Y` to the
constant holomorphic function with that value. -/
lemma exponentialSequence_f_on_constant (U : Opens Y) (n : ULift.{0} ℤ) :
    ((exponentialSequence d Y).f.hom.app (op U))
        ((toSheafify (Opens.grothendieckTopology (TopCat.of Y))
          ((Functor.const (Opens (TopCat.of Y))ᵒᵖ).obj
            (AddCommGrpCat.of (ULift.{0} ℤ)))).app (op U) n) =
      (algebraMap ℂ ((𝒪).obj.obj (op U)) (n.down : ℂ)) := by
  let J := Opens.grothendieckTopology (TopCat.of Y)
  let A := AddCommGrpCat.of (ULift.{0} ℤ)
  let Zpre := (Functor.const (Opens (TopCat.of Y))ᵒᵖ).obj A
  let S := exponentialSequence d Y
  let adj := constantSheafAdj J AddCommGrpCat Limits.terminalIsTerminal
  let φ := (adj.homEquiv A S.X₂) S.f
  have hφ : φ.hom n =
      algebraMap ℂ ((𝒪).obj.obj (op (⊤_ (Opens (TopCat.of Y))))) (n.down : ℂ) :=
    exponentialSequence_integer_to_constant d Y n
  have hunit : adj.unit.app A = (toSheafify J Zpre).app (op (⊤_ (Opens (TopCat.of Y)))) := by
    simp only [adj, constantSheafAdj, Adjunction.comp_unit_app, constantPresheafAdj,
      sheafificationAdjunction_unit_app]
    rfl
  have hEq : φ = adj.unit.app A ≫
      ((sheafSections J AddCommGrpCat).obj (op (⊤_ (Opens (TopCat.of Y))))).map S.f := by
    simpa [φ] using Adjunction.homEquiv_apply adj A S.X₂ S.f
  have htop : (S.f.hom.app (op (⊤_ (Opens (TopCat.of Y)))))
      ((toSheafify J Zpre).app (op (⊤_ (Opens (TopCat.of Y)))) n) = φ.hom n := by
    rw [hEq, hunit, ConcreteCategory.comp_apply]
    rfl
  have hres : (S.X₂.obj.map (Limits.terminal.from U).op).hom (φ.hom n) =
      (algebraMap ℂ ((𝒪).obj.obj (op U)) (n.down : ℂ)) := by
    rw [hφ]
    apply TauCeti.holomorphicStructureSheaf.ext
    intro x
    change (𝒪).obj.map (Limits.terminal.from U).op
        (algebraMap ℂ ((𝒪).obj.obj (op (⊤_ (Opens (TopCat.of Y))))) (n.down : ℂ)) x =
      algebraMap ℂ ((𝒪).obj.obj (op U)) (n.down : ℂ) x
    rw [TauCeti.holomorphicStructureSheaf.map_apply,
      TauCeti.holomorphicStructureSheaf.algebraMap_apply,
      TauCeti.holomorphicStructureSheaf.algebraMap_apply]
  have hid : (ConcreteCategory.hom (Zpre.map (Limits.terminal.from U).op)) n = n := rfl
  have hη := (toSheafify J Zpre).naturality (Limits.terminal.from U).op
  have hshift : (ConcreteCategory.hom ((toSheafify J Zpre).app (op U))) n =
      (ConcreteCategory.hom (S.X₁.obj.map (Limits.terminal.from U).op))
        ((ConcreteCategory.hom ((toSheafify J Zpre).app
          (op (⊤_ (Opens (TopCat.of Y)))))) n) := by
    have hη' := congrArg
      (fun m : A ⟶ S.X₁.obj.obj (op U) => (ConcreteCategory.hom m) n) hη
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hη'
    exact hid ▸ hη'
  have hnat := S.f.hom.naturality (Limits.terminal.from U).op
  have hpush := congrArg
    (fun m : S.X₁.obj.obj (op (⊤_ (Opens (TopCat.of Y)))) ⟶ S.X₂.obj.obj (op U) =>
      m.hom (((toSheafify J Zpre).app (op (⊤_ (Opens (TopCat.of Y))))).hom n)) hnat
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hpush
  rw [← hshift] at hpush
  rw [htop, hres] at hpush
  exact hpush

omit d [ChartedSpace (Fin d → ℂ) Y] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω Y] in
universe u
/-- Germs of the same integer in the constant presheaf agree, since every restriction map is the
identity. -/
lemma exponentialSequence_constPresheaf_germ_eq (Y : Type u) [TopologicalSpace Y] (x : Y) {U V : Opens Y}
    (hx : x ∈ U) (hv : x ∈ V) (n : ULift.{u} ℤ) :
    TopCat.Presheaf.germ
        ((Functor.const (Opens (TopCat.of Y))ᵒᵖ).obj (AddCommGrpCat.of (ULift.{u} ℤ)))
        U x hx n =
      TopCat.Presheaf.germ
        ((Functor.const (Opens (TopCat.of Y))ᵒᵖ).obj (AddCommGrpCat.of (ULift.{u} ℤ)))
        V x hv n := by
  set_option backward.isDefEq.respectTransparency false in
  · let A := AddCommGrpCat.of (ULift.{u} ℤ)
    let Zpre := (Functor.const (Opens (TopCat.of Y))ᵒᵖ).obj A
    let W : Opens Y := U ⊓ V
    have hxW : x ∈ W := ⟨hx, hv⟩
    have hU := TopCat.Presheaf.germ_res_apply Zpre (homOfLE (inf_le_left : W ≤ U)) x hxW n
    have hV := TopCat.Presheaf.germ_res_apply Zpre (homOfLE (inf_le_right : W ≤ V)) x hxW n
    have hidU : ConcreteCategory.hom (Zpre.map (homOfLE (inf_le_left : W ≤ U)).op) n = n := rfl
    have hidV : ConcreteCategory.hom (Zpre.map (homOfLE (inf_le_right : W ≤ V)).op) n = n := rfl
    exact (hidU ▸ hU).symm.trans (hidV ▸ hV)

set_option backward.isDefEq.respectTransparency false in
/-- At a stalk of the middle term `O_Y`, constant integer sections agree only for equal integers. -/
lemma exponentialSequence_constGerm_injective {x : Y} {U V : Opens Y}
    (hx : x ∈ U) (hv : x ∈ V) {n m : ULift.{0} ℤ}
    (h : TopCat.Presheaf.germ (exponentialSequence d Y).X₂.obj U x hx
        (algebraMap ℂ ((𝒪).obj.obj (op U)) (n.down : ℂ)) =
      TopCat.Presheaf.germ (exponentialSequence d Y).X₂.obj V x hv
        (algebraMap ℂ ((𝒪).obj.obj (op V)) (m.down : ℂ))) :
    n = m := by
  obtain ⟨W, hxW, iU, iV, heq⟩ :=
    TopCat.Presheaf.germ_eq (exponentialSequence d Y).X₂.obj x hx hv _ _ h
  have hpt := congrArg (fun f : (𝒪).obj.obj (op W) => f ⟨x, hxW⟩) heq
  change (𝒪).obj.map iU.op (algebraMap ℂ ((𝒪).obj.obj (op U)) (n.down : ℂ)) ⟨x, hxW⟩ =
    (𝒪).obj.map iV.op (algebraMap ℂ ((𝒪).obj.obj (op V)) (m.down : ℂ)) ⟨x, hxW⟩ at hpt
  simp only [TauCeti.holomorphicStructureSheaf.map_apply,
    TauCeti.holomorphicStructureSheaf.algebraMap_apply] at hpt
  exact ULift.ext (Int.cast_injective hpt)

set_option backward.isDefEq.respectTransparency false in
/-- For a complex manifold `Y` of complex dimension `d` and a point `x : Y`, the stalk map
at `x` induced by the inclusion `Z_Y → O_Y` in the exponential sheaf sequence is injective. -/
lemma exponentialSequence_stalkMap_f_injective (x : Y) :
    Function.Injective ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map
      (exponentialSequence d Y).f.hom) := by
  let J := Opens.grothendieckTopology (TopCat.of Y)
  let A := AddCommGrpCat.of (ULift.{0} ℤ)
  let Zpre := (Functor.const (Opens (TopCat.of Y))ᵒᵖ).obj A
  let S := exponentialSequence d Y
  let η := (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map (toSheafify J Zpre)
  let φ := (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map S.f.hom
  have hηIso : IsIso η :=
    TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x AddCommGrpCat.{0} Zpre
  suffices hinj : Function.Injective ((φ : _ → _) ∘ (η : _ → _)) by
    have hbij : Function.Bijective (η : _ → _) := by
      let _ : IsIso η := hηIso
      exact ConcreteCategory.bijective_of_isIso η
    exact (Function.Injective.of_comp_iff' (φ : _ → _) hbij).mp hinj
  intro a b hab
  obtain ⟨U, hxU, n, rfl⟩ := TopCat.Presheaf.exists_germ_eq Zpre a
  obtain ⟨V, hxV, m, rfl⟩ := TopCat.Presheaf.exists_germ_eq Zpre b
  have hn := TopCat.Presheaf.stalkFunctor_map_germ_apply U x hxU (toSheafify J Zpre) n
  have hm := TopCat.Presheaf.stalkFunctor_map_germ_apply V x hxV (toSheafify J Zpre) m
  have hn' := TopCat.Presheaf.stalkFunctor_map_germ_apply U x hxU S.f.hom
    ((toSheafify J Zpre).app (op U) n)
  have hm' := TopCat.Presheaf.stalkFunctor_map_germ_apply V x hxV S.f.hom
    ((toSheafify J Zpre).app (op V) m)
  rw [exponentialSequence_f_on_constant d Y U n] at hn'
  rw [exponentialSequence_f_on_constant d Y V m] at hm'
  have hOn : φ (η (TopCat.Presheaf.germ Zpre U x hxU n)) =
      TopCat.Presheaf.germ S.X₂.obj U x hxU
        (algebraMap ℂ ((𝒪).obj.obj (op U)) (n.down : ℂ)) := by
    rw [hn]
    exact hn'
  have hOm : φ (η (TopCat.Presheaf.germ Zpre V x hxV m)) =
      TopCat.Presheaf.germ S.X₂.obj V x hxV
        (algebraMap ℂ ((𝒪).obj.obj (op V)) (m.down : ℂ)) := by
    rw [hm]
    exact hm'
  have hnm : n = m :=
    exponentialSequence_constGerm_injective d Y hxU hxV (hOn.symm.trans (hab.trans hOm))
  rw [hnm]
  exact exponentialSequence_constPresheaf_germ_eq Y x hxU hxV m

set_option backward.isDefEq.respectTransparency false in
/-- A holomorphic function is sent to zero in `O_Y^*` exactly when `exp (2πi f)` is identically one. -/
lemma exponentialSequence_g_apply_eq_zero_iff {U : Opens Y}
    (f : (𝒪).obj.obj (op U)) :
    (exponentialSequence d Y).g.hom.app (op U) f = 0 ↔
      ∀ x : U, Complex.exp (2 * Real.pi * Complex.I * f x) = 1 := by
  constructor
  · intro h x
    unfold exponentialSequence at h
    dsimp only at h
    rw [ConcreteCategory.hom_ofHom] at h
    change Additive.ofMul _ = 0 at h
    rw [ofMul_eq_zero] at h
    have hv := congrArg Units.val h
    rw [Units.val_one] at hv
    have hvx := congrArg (fun g => g x) hv
    simpa only [TauCeti.holomorphicStructureSheaf.ofContMDiff_apply,
      TauCeti.holomorphicStructureSheaf.one_apply] using hvx
  · intro h
    unfold exponentialSequence
    dsimp only
    rw [ConcreteCategory.hom_ofHom]
    refine congrArg Additive.ofMul ?_
    apply Units.ext
    rw [Units.val_one]
    apply TauCeti.holomorphicStructureSheaf.ext
    intro x
    simpa only [TauCeti.holomorphicStructureSheaf.ofContMDiff_apply,
      TauCeti.holomorphicStructureSheaf.one_apply] using h x

set_option backward.isDefEq.respectTransparency false in
/-- Where `exp (2πi f) = 1`, the holomorphic function is locally a constant integer. -/
lemma exponentialSequence_expOne_local_constant {U : Opens Y}
    (f : (𝒪).obj.obj (op U))
    (hf : ∀ x : U, Complex.exp (2 * Real.pi * Complex.I * f x) = 1)
    (x : Y) (hx : x ∈ U) :
    ∃ (V : Opens Y) (hVU : V ≤ U) (_ : x ∈ V) (n : ℤ),
      ((exponentialSequence d Y).X₂.obj.map (homOfLE hVU).op f :
        (𝒪).obj.obj (op V)) =
        algebraMap ℂ ((𝒪).obj.obj (op V)) (n : ℂ) := by
  have hint : ∀ y : U, ∃ n : ℤ, f y = n := by
    intro y
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp (hf y)
    refine ⟨n, ?_⟩
    rw [mul_comm (n : ℂ) (2 * Real.pi * Complex.I)] at hn
    exact mul_left_cancel₀ Complex.two_pi_I_ne_zero hn
  classical
  let N : U → ℤ := fun y => Classical.choose (hint y)
  have hN : ∀ y, f y = N y := fun y => Classical.choose_spec (hint y)
  have hloc : IsLocallyConstant N := by
    rw [IsLocallyConstant.iff_isOpen_fiber]
    intro n
    have hset : N ⁻¹' {n} = (fun y : U => f y) ⁻¹' Metric.ball (n : ℂ) (1 / 2) := by
      ext y
      constructor
      · intro hy
        have hy' : f y = (n : ℂ) := by
          rw [hN y]
          simpa [Set.mem_preimage, Set.mem_singleton_iff] using hy
        simp [Metric.mem_ball, dist_self, hy']
      · intro hy
        have hdist : dist (f y) (n : ℂ) < 1 / 2 := by
          simpa [Metric.mem_ball] using hy
        have hclose : ‖(N y : ℂ) - (n : ℂ)‖ < 1 / 2 := by
          simpa [hN y, dist_eq_norm] using hdist
        have hsub : ‖((N y - n : ℤ) : ℂ)‖ < 1 / 2 := by
          simpa only [Int.cast_sub] using hclose
        have habs : |((N y - n : ℤ) : ℝ)| < 1 / 2 := by
          simpa only [Complex.norm_intCast] using hsub
        have hzero : N y - n = 0 := by
          apply Int.abs_lt_one_iff.mp
          exact_mod_cast (lt_trans habs (by norm_num : (1 / 2 : ℝ) < 1))
        have : N y = n := sub_eq_zero.mp hzero
        simp [Set.mem_preimage, Set.mem_singleton_iff, this]
    rw [hset]
    exact (TauCeti.holomorphicStructureSheaf.contMDiff f).continuous.isOpen_preimage _
      Metric.isOpen_ball
  obtain ⟨S, hS, hxS, hconst⟩ := hloc.exists_open (⟨x, hx⟩ : U)
  have hSopenY : IsOpen (Subtype.val '' S) := U.2.isOpenMap_subtype_val S hS
  let V : Opens Y := ⟨Subtype.val '' S, hSopenY⟩
  have hVU : V ≤ U := by
    rintro y ⟨z, hz, rfl⟩
    exact z.2
  have hxV : x ∈ V := ⟨⟨x, hx⟩, hxS, rfl⟩
  refine ⟨V, hVU, hxV, N ⟨x, hx⟩, ?_⟩
  apply TauCeti.holomorphicStructureSheaf.ext
  intro y
  change (𝒪).obj.map (homOfLE hVU).op f y =
    algebraMap ℂ ((𝒪).obj.obj (op V)) (N ⟨x, hx⟩ : ℂ) y
  rw [TauCeti.holomorphicStructureSheaf.map_apply,
    TauCeti.holomorphicStructureSheaf.algebraMap_apply]
  rcases y.2 with ⟨z, hz, hzval⟩
  have hzinc : (Set.inclusion hVU y : U) = z := by
    apply Subtype.ext
    simpa [Set.inclusion] using hzval.symm
  have hNy : N (Set.inclusion hVU y) = N ⟨x, hx⟩ := by
    simpa [hzinc] using hconst z hz
  calc
    f (Set.inclusion hVU y) = (N (Set.inclusion hVU y) : ℂ) := hN _
    _ = (N ⟨x, hx⟩ : ℂ) := by rw [hNy]

set_option backward.isDefEq.respectTransparency false in
/-- On stalks, a holomorphic germ killed by `f ↦ exp (2πi f)` is the germ of a constant integer. -/
@[blueprint "HodgeAtoms.exponentialSequence_stalk_exact"]
lemma exponentialSequence_stalk_exact (x : Y)
    (s : ToType ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).obj
      (exponentialSequence d Y).X₂.obj))
    (hs : ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map
      (exponentialSequence d Y).g.hom) s = 0) :
    ∃ t, ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map
      (exponentialSequence d Y).f.hom) t = s := by
  let S := exponentialSequence d Y
  obtain ⟨U, hxU, σ, rfl⟩ := TopCat.Presheaf.exists_germ_eq S.X₂.obj s
  have hs' := hs
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply] at hs'
  have hzero : TopCat.Presheaf.germ S.X₃.obj U x hxU (0 : _) = 0 := map_zero _
  rw [← hzero] at hs'
  obtain ⟨W, hxW, iU, i0, heq⟩ :=
    TopCat.Presheaf.germ_eq S.X₃.obj x hxU hxU _ _ hs'
  have heq0 : S.X₃.obj.map iU.op (S.g.hom.app (op U) σ) = 0 := by
    rw [heq]
    exact map_zero _
  have hnat := S.g.hom.naturality iU.op
  have hpush := congrArg
    (fun m : S.X₂.obj.obj (op U) ⟶ S.X₃.obj.obj (op W) =>
      (ConcreteCategory.hom m) σ) hnat
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hpush
  rw [heq0] at hpush
  let σW : (𝒪).obj.obj (op W) := (S.X₂.obj.map iU.op) σ
  have hexp : ∀ y : W, Complex.exp (2 * Real.pi * Complex.I * σW y) = 1 :=
    (exponentialSequence_g_apply_eq_zero_iff d Y σW).mp hpush
  obtain ⟨V, hVW, hxV, n, hconst⟩ :=
    exponentialSequence_expOne_local_constant d Y σW hexp x hxW
  let J := Opens.grothendieckTopology (TopCat.of Y)
  let Zpre := (Functor.const (Opens (TopCat.of Y))ᵒᵖ).obj (AddCommGrpCat.of (ULift.{0} ℤ))
  let nUp : ULift.{0} ℤ := ⟨n⟩
  let iVU : V ⟶ U := homOfLE hVW ≫ iU
  have hrest : ((S.X₂.obj.map iVU.op) σ : (𝒪).obj.obj (op V)) =
      algebraMap ℂ ((𝒪).obj.obj (op V)) (n : ℂ) := by
    have hcomp : S.X₂.obj.map iVU.op =
        S.X₂.obj.map iU.op ≫ S.X₂.obj.map (homOfLE hVW).op := by
      simp only [iVU, op_comp, S.X₂.obj.map_comp]
    rw [hcomp, ConcreteCategory.comp_apply]
    exact hconst
  have hgerm : TopCat.Presheaf.germ S.X₂.obj V x hxV
        (algebraMap ℂ ((𝒪).obj.obj (op V)) (n : ℂ)) =
      TopCat.Presheaf.germ S.X₂.obj U x hxU σ := by
    rw [← hrest]
    exact TopCat.Presheaf.germ_res_apply S.X₂.obj iVU x hxV σ
  refine ⟨TopCat.Presheaf.germ S.X₁.obj V x hxV
      ((toSheafify J Zpre).app (op V) nUp), ?_⟩
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply]
  rw [exponentialSequence_f_on_constant d Y V nUp]
  exact hgerm

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω Y] in
set_option backward.isDefEq.respectTransparency false in
/-- A nowhere-zero holomorphic function admits a holomorphic logarithm near each point:
`exp (2πi f) = g` on a neighborhood of `x`. -/
lemma exponentialSequence_holomorphic_local_log {U : Opens Y}
    (g : (𝒪).obj.obj (op U))
    (hg : ∀ y : U, g y ≠ 0) (x : Y) (hx : x ∈ U) :
    ∃ (V : Opens Y) (hVU : V ≤ U) (_ : x ∈ V)
      (f : (𝒪).obj.obj (op V)),
      ∀ y : V, Complex.exp (2 * Real.pi * Complex.I * f y) =
        g (Opens.inclusion hVU y) := by
  let xU : U := ⟨x, hx⟩
  set a : ℂ := g xU
  have ha_ne : a ≠ 0 := hg xU
  have hdiv : ContDiff ℂ ω (fun z : ℂ => z / a) := contDiff_id.div_const a
  have hh : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) ω (fun y : U => g y / a) :=
    ContDiff.comp_contMDiff hdiv (TauCeti.holomorphicStructureSheaf.contMDiff g)
  have hx1 : g xU / a = 1 := div_self ha_ne
  have hnhds : (fun y : U => g y / a) ⁻¹' Complex.slitPlane ∈ nhds xU :=
    hh.continuous.continuousAt.preimage_mem_nhds
      (by rw [hx1]; exact Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane)
  obtain ⟨S, hSsub, hS, hxS⟩ := mem_nhds_iff.mp hnhds
  have hSopenY : IsOpen (Subtype.val '' S) := U.2.isOpenMap_subtype_val S hS
  let V : Opens Y := ⟨Subtype.val '' S, hSopenY⟩
  have hVU : V ≤ U := by
    rintro y ⟨z, hz, rfl⟩
    exact z.2
  have hxV : x ∈ V := ⟨xU, hxS, rfl⟩
  let c : ℂ := 2 * Real.pi * Complex.I
  have hc_ne : c ≠ 0 := Complex.two_pi_I_ne_zero
  let raw : V → ℂ := g ∘ Opens.inclusion hVU
  let divA : ℂ → ℂ := fun z => z / a
  let inner : V → ℂ := divA ∘ raw
  let outer : ℂ → ℂ := fun z => (Complex.log z + Complex.log a) / c
  let φ : V → ℂ := outer ∘ inner
  have hraw : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) ω raw :=
    ContMDiff.comp (TauCeti.holomorphicStructureSheaf.contMDiff g) (contMDiff_inclusion hVU)
  have hinner : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) ω inner :=
    ContDiff.comp_contMDiff hdiv hraw
  have hmemV : ∀ y : V, g (Opens.inclusion hVU y) / a ∈ Complex.slitPlane := by
    intro y
    rcases y.2 with ⟨z, hz, hzval⟩
    have hzinc : Opens.inclusion hVU y = z := by
      apply Subtype.ext
      simpa [Opens.inclusion, Set.inclusion] using hzval.symm
    simpa [hzinc] using hSsub hz
  have hφ : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) ω φ := by
    intro y
    have houter : ContDiffAt ℂ ω outer (inner y) :=
      ((Complex.contDiffAt_log (by simpa [inner, raw, divA] using hmemV y)).add
        contDiffAt_const).div_const c
    exact houter.comp_contMDiffAt (hinner y)
  let f : (𝒪).obj.obj (op V) := TauCeti.holomorphicStructureSheaf.ofContMDiff φ hφ
  refine ⟨V, hVU, hxV, f, ?_⟩
  intro y
  have hquot_ne : g (Opens.inclusion hVU y) / a ≠ 0 :=
    div_ne_zero (hg (Opens.inclusion hVU y)) ha_ne
  have hcancel :=
    mul_div_cancel₀ (Complex.log (g (Opens.inclusion hVU y) / a) + Complex.log a) hc_ne
  have hcoe : f y = φ y := TauCeti.holomorphicStructureSheaf.ofContMDiff_apply φ hφ y
  calc
    Complex.exp (2 * Real.pi * Complex.I * f y)
        = Complex.exp (c * ((Complex.log (g (Opens.inclusion hVU y) / a) + Complex.log a) / c)) := by
          rw [hcoe]
          rfl
    _ = Complex.exp (Complex.log (g (Opens.inclusion hVU y) / a) + Complex.log a) := by
          rw [hcancel]
    _ = g (Opens.inclusion hVU y) / a * a := by
          rw [Complex.exp_add, Complex.exp_log hquot_ne, Complex.exp_log ha_ne]
    _ = g (Opens.inclusion hVU y) := div_mul_cancel₀ _ ha_ne

set_option backward.isDefEq.respectTransparency false in
/-- On stalks, every holomorphic unit is the exponential of a holomorphic germ. -/
lemma exponentialSequence_stalkMap_g_surjective (x : Y) :
    Function.Surjective
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map
        (exponentialSequence d Y).g.hom) := by
  intro u
  let S := exponentialSequence d Y
  obtain ⟨U, hxU, σ, rfl⟩ := TopCat.Presheaf.exists_germ_eq S.X₃.obj u
  let σU : Additive (((𝒪).obj.obj (op U))ˣ) := σ
  let gsec : (𝒪).obj.obj (op U) := (Additive.toMul σU).val
  have hg : ∀ y : U, gsec y ≠ 0 := by
    intro y h0
    have hmul := congrArg (fun r : (𝒪).obj.obj (op U) => r y) (Units.val_inv (Additive.toMul σU))
    rw [TauCeti.holomorphicStructureSheaf.mul_apply,
      TauCeti.holomorphicStructureSheaf.one_apply] at hmul
    change gsec y * _ = 1 at hmul
    rw [h0, zero_mul] at hmul
    exact zero_ne_one hmul
  obtain ⟨V, hVU, hxV, f, hf⟩ :=
    exponentialSequence_holomorphic_local_log d Y gsec hg x hxU
  refine ⟨TopCat.Presheaf.germ S.X₂.obj V x hxV f, ?_⟩
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply]
  have happ : S.g.hom.app (op V) f = S.X₃.obj.map (homOfLE hVU).op σ := by
    change Additive.ofMul _ =
      Additive.ofMul (Units.map ((𝒪).obj.map (homOfLE hVU).op).hom.toMonoidHom
        (Additive.toMul σU))
    apply congrArg Additive.ofMul
    apply Units.ext
    apply TauCeti.holomorphicStructureSheaf.ext
    intro y
    change TauCeti.holomorphicStructureSheaf.ofContMDiff
      (fun z : V => Complex.exp (2 * Real.pi * Complex.I * f z)) _ y =
        (𝒪).obj.map (homOfLE hVU).op gsec y
    rw [TauCeti.holomorphicStructureSheaf.ofContMDiff_apply,
      TauCeti.holomorphicStructureSheaf.map_apply]
    exact hf y
  rw [happ]
  exact TopCat.Presheaf.germ_res_apply S.X₃.obj (homOfLE hVU) x hxV σ


end HodgeAtoms
