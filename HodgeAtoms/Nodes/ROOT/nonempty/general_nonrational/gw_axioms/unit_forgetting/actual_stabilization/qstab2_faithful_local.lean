module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_pole_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_faithful_hfix
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_faithful_base_weak_pole
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_step1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_pole_from_marking
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_mark_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_relations
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_off_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_pole_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_part1_compat_uniqueness
import Mathlib.AlgebraicGeometry.AffineScheme
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.Section
import StacksFrontier.Deformation.Examples.Geometric.SchemeMorphismSourceLift

public section

open CategoryTheory AlgebraicGeometry Limits Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

universe u

set_option quotPrecheck false in
local notation "res[" X ", " h "]" =>
  CommRingCat.Hom.hom ((X).presheaf.map (Quiver.Hom.op (homOfLE h)))

local notation "pb[" f ", " V ", " T ", " e "]" =>
  CommRingCat.Hom.hom (Scheme.Hom.appLE f V T e)

set_option quotPrecheck false in
local notation "tp[" O "]" =>
  CommRingCat.Hom.hom (Scheme.Hom.appLE (Scheme.Opens.ι O) O ⊤
    (le_of_eq (Scheme.Opens.ι_preimage_self O).symm))

/-- Over an open of the target where a compatible automorphism of the source is the identity on
the fibres of a forgotten-first-mark contraction, it agrees with the identity. -/
theorem exists_open_eq_of_autom
    {V S : Scheme.{u}} {q : V ⟶ S} {n : ℕ}
    {F : PrestableMap q (n + 1)} {G : PrestableMap q n}
    {r : F.curve.total ⟶ G.curve.total} {hr : r ≫ G.curve.toBase = F.curve.toBase}
    (hfib : IsForgottenMarkFiberContraction F G 0 r hr)
    (hF : Stack.GenusZero F.curve.toBase) (hG : Stack.GenusZero G.curve.toBase)
    (e : F.curve.total ≅ F.curve.total)
    (her : e.hom ≫ r = r) (hem : ∀ i, F.curve.marking i ≫ e.hom = F.curve.marking i)
    (Um : F.curve.total.Opens)
    (hUm : ∀ x, x ∈ Um ↔ x ∉ Set.range (F.curve.marking 0))
    (y : G.curve.total) :
    ∃ W : G.curve.total.Opens, y ∈ W ∧
      (r ⁻¹ᵁ W).ι ≫ e.hom = (r ⁻¹ᵁ W).ι := by
  let p : S ⟶ F.curve.total := F.curve.marking 0
  have appLE_rew : ∀ {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g)
      (V : Y.Opens) (T : X.Opens) (e : T ≤ f ⁻¹ᵁ V),
      f.appLE V T e = g.appLE V T (by rw [← h]; exact e) := by
    intro X Y f g h V T e
    cases h
    rfl
  have hx0cl : IsClosedImmersion p := by
    haveI : IsProper F.curve.toBase := F.curve.prestableFamily.toIsProper
    have hcomp : IsClosedImmersion (p ≫ F.curve.toBase) := by
      dsimp [p]
      rw [F.curve.marking_comp_toBase 0]
      infer_instance
    exact IsClosedImmersion.of_comp p F.curve.toBase
  have hx0rcl : IsClosedImmersion (p ≫ r) := by
    haveI : IsProper G.curve.toBase := G.curve.prestableFamily.toIsProper
    have hcomp : IsClosedImmersion ((p ≫ r) ≫ G.curve.toBase) := by
      rw [Category.assoc, hr]
      dsimp [p]
      rw [F.curve.marking_comp_toBase 0]
      infer_instance
    exact IsClosedImmersion.of_comp (p ≫ r) G.curve.toBase
  haveI : IsClosedImmersion p := hx0cl
  haveI : IsClosedImmersion (p ≫ r) := hx0rcl
  haveI : IsAffineHom (Um.ι ≫ r) :=
    isAffineHom_compl_marking_of_contraction hfib hF Um hUm
  have pb_comp : ∀ {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
      (W : Z.Opens) (T : Y.Opens) (S' : X.Opens)
      (e1 : T ≤ g ⁻¹ᵁ W) (e2 : S' ≤ f ⁻¹ᵁ T) (a : Γ(Z, W)),
      pb[f, T, S', e2] (pb[g, W, T, e1] a) =
        pb[f ≫ g, W, S',
          e2.trans ((Opens.map f.base).map (homOfLE e1)).le] a := by
    intro X Y Z f g W T S' e1 e2 a
    have h := congrArg (fun φ => CommRingCat.Hom.hom φ a)
      (Scheme.Hom.appLE_comp_appLE f g W T S' e1 e2)
    simpa [CommRingCat.comp_apply] using h
  by_cases hyδ : y ∈ Set.range (F.curve.marking 0 ≫ r)
  · -- y lies on the image of the first marking
    obtain ⟨s0, hs0⟩ := hyδ
    obtain ⟨B, hB, hsB, ⟨D⟩⟩ :=
      exists_weakPoleData_toBase F.curve 0 hF Um hUm (G.curve.toBase y)
    have hfix := pullback_h_eq_of_weakPoleData hfib hF hG e her hem Um hUm B hB D
    obtain ⟨A, hA, hyA, ⟨EA⟩⟩ :=
      exists_poleData_of_isForgottenMarkFiberContraction hfib hF Um hUm y
    let Osmall : G.curve.total.Opens := A ⊓ G.curve.toBase ⁻¹ᵁ B
    have hyO : y ∈ Osmall := ⟨hyA, hsB⟩
    obtain ⟨φ, hφle, hyφ⟩ := hA.exists_basicOpen_le (V := Osmall) ⟨y, hyO⟩ hyA
    let V' : G.curve.total.Opens := G.curve.total.basicOpen φ
    have hV' : IsAffineOpen V' := hA.basicOpen φ
    have hV'A : V' ≤ A := hφle.trans inf_le_left
    have hV'B : V' ≤ G.curve.toBase ⁻¹ᵁ B := hφle.trans inf_le_right
    have hyV' : y ∈ V' := hyφ
    obtain ⟨E, _hEh⟩ := EA.exists_restrict_basicOpen φ
    have hrV'B : r ⁻¹ᵁ V' ≤ F.curve.toBase ⁻¹ᵁ B := by
      intro x hx
      have h1 : G.curve.toBase (r x) ∈ B := hV'B hx
      have hbase : G.curve.toBase (r x) = F.curve.toBase x :=
        congrArg (fun ψ : F.curve.total ⟶ S => ψ x) hr
      change F.curve.toBase x ∈ B
      rw [← hbase]
      exact h1
    let XV : F.curve.total.Opens := r ⁻¹ᵁ V' ⊓ Um
    have hXVU : XV ≤ F.curve.toBase ⁻¹ᵁ B ⊓ Um := inf_le_inf_right Um hrV'B
    let m : Γ(F.curve.total, XV) := res[F.curve.total, hXVU] D.h
    have hloc : ∀ s : S, p s ∈ E.W → ∃ (N : F.curve.total.Opens) (hNE : N ≤ E.W),
        p s ∈ N ∧ ∃ c : Γ(F.curve.total, N),
          (res[F.curve.total, (inf_le_inf_right Um (hNE.trans E.le) : N ⊓ Um ≤ XV)] m *
            res[F.curve.total, (inf_le_left.trans hNE : N ⊓ Um ≤ E.W)] E.u =
          res[F.curve.total, (inf_le_left : N ⊓ Um ≤ N)] c) ∧ IsUnit c := by
      intro s hsE
      have hsB' : s ∈ B := by
        have h1 : r (p s) ∈ V' := E.le hsE
        have h2 : G.curve.toBase (r (p s)) ∈ B := hV'B h1
        have hbase : G.curve.toBase (r (p s)) = F.curve.toBase (p s) :=
          congrArg (fun ψ : F.curve.total ⟶ S => ψ (p s)) hr
        rw [hbase] at h2
        have hpπ : F.curve.toBase (p s) = s :=
          congrArg (fun ψ : S ⟶ S => ψ s) (F.curve.marking_comp_toBase 0)
        rwa [hpπ] at h2
      have hpsNotUm : p s ∉ Um := fun h => (hUm (p s)).mp h ⟨s, rfl⟩
      have hpsDW : p s ∈ D.W := by
        have hpsB : p s ∈ F.curve.toBase ⁻¹ᵁ B := by
          change F.curve.toBase (p s) ∈ B
          have hpπ : F.curve.toBase (p s) = s :=
            congrArg (fun ψ : S ⟶ S => ψ s) (F.curve.marking_comp_toBase 0)
          rw [hpπ]
          exact hsB'
        rcases Opens.mem_sup.mp (D.cover hpsB) with h | h
        · exact absurd h hpsNotUm
        · exact h
      have hpsInter : p s ∈ (E.W ⊓ D.W : F.curve.total.Opens) := ⟨hsE, hpsDW⟩
      obtain ⟨N, hNaff, hpN, hNsub⟩ :=
        exists_isAffineOpen_mem_and_subset (x := p s) (U := E.W ⊓ D.W) hpsInter
      have hNE : N ≤ E.W := fun z hz => (hNsub hz).1
      have hND : N ≤ D.W := fun z hz => (hNsub hz).2
      let Na : F.curve.total.affineOpens := ⟨N, hNaff⟩
      have hkerE : p.ker.ideal Na =
          Ideal.span {res[F.curve.total, hNE] E.u} := by
        rw [← p.ker.map_ideal (U := Na) (V := ⟨E.W, E.isAffine⟩) hNE,
          E.ker, Ideal.map_span, Set.image_singleton]
        rfl
      have hkerD : p.ker.ideal Na =
          Ideal.span {res[F.curve.total, hND] D.u} := by
        rw [← p.ker.map_ideal (U := Na) (V := ⟨D.W, D.isAffine⟩) hND,
          D.ker, Ideal.map_span, Set.image_singleton]
        rfl
      have hmem : res[F.curve.total, hNE] E.u ∈
          Ideal.span {res[F.curve.total, hND] D.u} := by
        rw [← hkerD]
        rw [hkerE]
        exact Ideal.subset_span (by simp)
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hmem
      -- restrict the relation `E.u = c * D.u` to the neighbourhood of the marking
      have hNbasic : N ⊓ Um ≤ F.curve.total.basicOpen D.u := by
        rw [D.basic_u]
        exact le_inf (inf_le_left.trans hND) inf_le_right
      have hXV := inf_le_inf_right Um (hNE.trans E.le)
      have hEu : N ⊓ Um ≤ E.W := (inf_le_left : N ⊓ Um ≤ N).trans hNE
      have hC := (inf_le_left : N ⊓ Um ≤ N)
      have hleft : res[F.curve.total, hXV] m =
          res[F.curve.total, hNbasic] (res[F.curve.total, D.basic_le] D.h) := by
        dsimp [m]
        rw [functionRestrict_restrict hXV hXVU D.h,
          functionRestrict_restrict hNbasic D.basic_le D.h]
      have hD2eq : res[F.curve.total, (inf_le_left.trans hND : N ⊓ Um ≤ D.W)] D.u =
          res[F.curve.total, hNbasic]
            (res[F.curve.total, F.curve.total.basicOpen_le D.u] D.u) := by
        rw [functionRestrict_restrict]
      have hright : res[F.curve.total, hEu] E.u =
          res[F.curve.total, hC] c *
            res[F.curve.total, hNbasic]
              (res[F.curve.total, F.curve.total.basicOpen_le D.u] D.u) := by
        have hfirst : res[F.curve.total, hEu] E.u =
            res[F.curve.total, hC] (res[F.curve.total, hNE] E.u) := by
          rw [functionRestrict_restrict]
        have hlast : res[F.curve.total, hC] (res[F.curve.total, hND] D.u) =
            res[F.curve.total, (inf_le_left.trans hND : N ⊓ Um ≤ D.W)] D.u := by
          rw [functionRestrict_restrict]
        calc
          res[F.curve.total, hEu] E.u
              = res[F.curve.total, hC] (res[F.curve.total, hNE] E.u) := hfirst
          _ = res[F.curve.total, hC] (c * res[F.curve.total, hND] D.u) := by rw [hc]
          _ = res[F.curve.total, hC] c *
                res[F.curve.total, hC] (res[F.curve.total, hND] D.u) := by rw [map_mul]
          _ = res[F.curve.total, hC] c *
                res[F.curve.total, (inf_le_left.trans hND : N ⊓ Um ≤ D.W)] D.u := by
                  rw [hlast]
          _ = res[F.curve.total, hC] c *
                res[F.curve.total, hNbasic]
                  (res[F.curve.total, F.curve.total.basicOpen_le D.u] D.u) := by
                  rw [hD2eq]
      have hmulres : res[F.curve.total, hNbasic] (res[F.curve.total, D.basic_le] D.h) *
          res[F.curve.total, hNbasic]
            (res[F.curve.total, F.curve.total.basicOpen_le D.u] D.u) = 1 := by
        have hmul := congrArg (res[F.curve.total, hNbasic]) D.mul
        rwa [map_mul, map_one] at hmul
      have hrelC : res[F.curve.total, hXV] m * res[F.curve.total, hEu] E.u =
          res[F.curve.total, hC] c := by
        rw [hleft, hright]
        calc
          res[F.curve.total, hNbasic] (res[F.curve.total, D.basic_le] D.h) *
              (res[F.curve.total, hC] c *
                res[F.curve.total, hNbasic]
                  (res[F.curve.total, F.curve.total.basicOpen_le D.u] D.u))
              = res[F.curve.total, hC] c *
                  (res[F.curve.total, hNbasic] (res[F.curve.total, D.basic_le] D.h) *
                    res[F.curve.total, hNbasic]
                      (res[F.curve.total, F.curve.total.basicOpen_le D.u] D.u)) := by ring
          _ = res[F.curve.total, hC] c := by rw [hmulres, mul_one]
      have hmem' : res[F.curve.total, hND] D.u ∈
          Ideal.span {res[F.curve.total, hNE] E.u} := by
        rw [← hkerE]
        rw [hkerD]
        exact Ideal.subset_span (by simp)
      obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp hmem'
      have hcd : c * d = 1 := by
        apply sub_eq_zero.mp
        apply E.regular N hNE
        have e1 : res[F.curve.total, hNE] E.u =
            c * (d * res[F.curve.total, hNE] E.u) := by
          calc
            res[F.curve.total, hNE] E.u =
                c * res[F.curve.total, hND] D.u := hc.symm
            _ = c * (d * res[F.curve.total, hNE] E.u) := by rw [hd.symm]
        have e2 : (c * d - 1) * res[F.curve.total, hNE] E.u = 0 := by
          linear_combination -e1
        exact e2
      have hunit : IsUnit c :=
        ⟨⟨c, d, hcd, by rw [mul_comm]; exact hcd⟩, rfl⟩
      refine ⟨N, hNE, hpN, c, hrelC, hunit⟩
    obtain ⟨z, hz⟩ := E.exists_mul_u_of_locally hUm m (fun s hs => by
      obtain ⟨N, hNE, hpN, c, hrelC, -⟩ := hloc s hs
      exact ⟨N, hNE, hpN, c, hrelC⟩)
    have hrWr : ∀ O : G.curve.total.Opens, IsIso (r.app O) :=
      Stacks.AlgebraicGeometry.Scheme.isIso_app_of_isIso_unitToPushforwardUnit r
        (isIso_unitToPushforwardUnit_of_isForgottenMarkFiberContraction hfib hF hG)
    obtain ⟨a, b, hrel0⟩ := E.exists_eq_linear hV' hUm hrWr m z hz
    let w : Γ(F.curve.total, E.W) :=
      pb[r, V', E.W, E.le] a + pb[r, V', E.W, E.le] b * E.u
    have hzw_spec : res[F.curve.total, F.curve.total.basicOpen_le E.u] z =
        res[F.curve.total, F.curve.total.basicOpen_le E.u] w := by
      have hpb : ∀ d : Γ(G.curve.total, V'),
          res[F.curve.total, E.basic_le] (pb[r, V', XV, inf_le_left] d) =
            pb[r, V', F.curve.total.basicOpen E.u,
              E.basic_le.trans inf_le_left] d := fun d =>
        functionRestrict_appLE r inf_le_left E.basic_le d
      have hrelres := congrArg (res[F.curve.total, E.basic_le]) hrel0
      rw [map_add, map_mul, hpb a, hpb b] at hrelres
      have hz1 : res[F.curve.total, F.curve.total.basicOpen_le E.u] z =
          pb[r, V', F.curve.total.basicOpen E.u, E.basic_le.trans inf_le_left] a +
            pb[r, V', F.curve.total.basicOpen E.u, E.basic_le.trans inf_le_left] b *
              res[F.curve.total, F.curve.total.basicOpen_le E.u] E.u := by
        rw [← hz, hrelres]
        linear_combination
          (pb[r, V', F.curve.total.basicOpen E.u, E.basic_le.trans inf_le_left] a) * E.mul
      have hpbW : ∀ d : Γ(G.curve.total, V'),
          res[F.curve.total, F.curve.total.basicOpen_le E.u]
              (pb[r, V', E.W, E.le] d) =
            pb[r, V', F.curve.total.basicOpen E.u,
              (F.curve.total.basicOpen_le E.u).trans E.le] d := fun d =>
        functionRestrict_appLE r E.le (F.curve.total.basicOpen_le E.u) d
      have hwres : res[F.curve.total, F.curve.total.basicOpen_le E.u] w =
          pb[r, V', F.curve.total.basicOpen E.u,
              (F.curve.total.basicOpen_le E.u).trans E.le] a +
            pb[r, V', F.curve.total.basicOpen E.u,
              (F.curve.total.basicOpen_le E.u).trans E.le] b *
              res[F.curve.total, F.curve.total.basicOpen_le E.u] E.u := by
        dsimp [w]
        rw [map_add, map_mul, hpbW a, hpbW b]
      exact hz1.trans hwres.symm
    have hz_w : z = w := by
      apply E.eq_of_restrict_eq le_rfl z w
      have hB : res[F.curve.total, E.basic_u.le]
            (res[F.curve.total, (inf_le_left : E.W ⊓ Um ≤ E.W)] z) =
          res[F.curve.total, E.basic_u.le]
            (res[F.curve.total, (inf_le_left : E.W ⊓ Um ≤ E.W)] w) := by
        rw [functionRestrict_restrict, functionRestrict_restrict]
        exact hzw_spec
      have hEq := congrArg (res[F.curve.total, E.basic_u.ge]) hB
      simp only [functionRestrict_restrict] at hEq
      exact hEq
    let δ : S ⟶ G.curve.total := p ≫ r
    have hpEW : p ⁻¹ᵁ E.W = δ ⁻¹ᵁ V' := by
      ext s
      constructor
      · intro hs
        change r (p s) ∈ V'
        exact E.le hs
      · intro hs
        change p s ∈ E.W
        have hpsr : r (p s) ∈ V' := hs
        rcases Opens.mem_sup.mp (E.cover hpsr) with h | h
        · exact absurd h (fun hU => (hUm (p s)).mp hU ⟨s, rfl⟩)
        · exact h
    have hEu_ker : E.u ∈ p.ker.ideal ⟨E.W, E.isAffine⟩ := by
      rw [E.ker]
      exact Ideal.subset_span (by simp)
    have hpEu0 : pb[p, E.W, p ⁻¹ᵁ E.W, le_rfl] E.u = 0 := by
      have hmem := hEu_ker
      rw [Scheme.Hom.ker_apply, RingHom.mem_ker] at hmem
      rw [show pb[p, E.W, p ⁻¹ᵁ E.W, le_rfl] E.u = p.app E.W E.u from by
        rw [Scheme.Hom.appLE_eq_app]]
      exact hmem
    have hpull_w : pb[p, E.W, p ⁻¹ᵁ E.W, le_rfl] w =
        pb[δ, V', p ⁻¹ᵁ E.W, le_of_eq hpEW] a := by
      dsimp [w]
      rw [map_add, map_mul, hpEu0, mul_zero, add_zero]
      exact pb_comp p r V' E.W (p ⁻¹ᵁ E.W) E.le le_rfl a
    have hpz : pb[p, E.W, p ⁻¹ᵁ E.W, le_rfl] z =
        pb[δ, V', p ⁻¹ᵁ E.W, le_of_eq hpEW] a := by
      rw [hz_w]
      exact hpull_w
    have hrp_s0 : r (p s0) = y := hs0
    have hpE_s0 : p s0 ∈ E.W := by
      have h1 : r (p s0) ∈ V' := by rw [hrp_s0]; exact hyV'
      rcases Opens.mem_sup.mp (E.cover h1) with h | h
      · exact absurd h (fun hU => (hUm (p s0)).mp hU ⟨s0, rfl⟩)
      · exact h
    obtain ⟨N0, hN0E, hpN0, c0, hrel_loc0, hunit0⟩ := hloc s0 hpE_s0
    have hzc0 : res[F.curve.total, hN0E] z = c0 := by
      apply E.eq_of_restrict_eq hN0E (res[F.curve.total, hN0E] z) c0
      have hsub : N0 ⊓ Um ≤ F.curve.total.basicOpen E.u := by
        rw [E.basic_u]
        exact le_inf (inf_le_left.trans hN0E) inf_le_right
      have hzres := congrArg (res[F.curve.total, hsub]) hz
      rw [map_mul, functionRestrict_restrict, functionRestrict_restrict,
        functionRestrict_restrict, functionRestrict_restrict] at hzres
      have hXV0 : N0 ⊓ Um ≤ XV := inf_le_inf_right Um (hN0E.trans E.le)
      have hrel_loc0' : res[F.curve.total, hXV0] m *
          res[F.curve.total, (inf_le_left.trans hN0E : N0 ⊓ Um ≤ E.W)] E.u =
          res[F.curve.total, (inf_le_left : N0 ⊓ Um ≤ N0)] c0 := hrel_loc0
      dsimp [m] at hrel_loc0'
      rw [functionRestrict_restrict hXV0 hXVU D.h] at hrel_loc0'
      rw [functionRestrict_restrict (inf_le_left : N0 ⊓ Um ≤ N0) hN0E z,
        ← hzres, ← hrel_loc0']
    have hz_unit : IsUnit (res[F.curve.total, hN0E] z) := by
      rw [hzc0]
      exact hunit0
    have hp_in_basic : p s0 ∈ F.curve.total.basicOpen z := by
      have hbopen : F.curve.total.basicOpen (res[F.curve.total, hN0E] z) = N0 := by
        rw [hzc0]
        exact Scheme.basicOpen_of_isUnit F.curve.total hunit0
      have hbres : F.curve.total.basicOpen (res[F.curve.total, hN0E] z) =
          N0 ⊓ F.curve.total.basicOpen z := by
        simpa using Scheme.basicOpen_res (X := F.curve.total) (f := z)
          (i := (homOfLE hN0E).op)
      have hNle : N0 ≤ F.curve.total.basicOpen z := by
        intro w hw
        have hw' : w ∈ N0 ⊓ F.curve.total.basicOpen z := by
          rw [← hbres, hbopen]
          exact hw
        exact hw'.2
      exact hNle hpN0
    have hδ_s0 : δ s0 = y := by
      dsimp [δ, p]
      exact hs0
    have hδ_s0V : δ s0 ∈ V' := by
      rw [hδ_s0]
      exact hyV'
    have hs0_basic_p : s0 ∈ S.basicOpen (p.app E.W z) := by
      rw [← Scheme.preimage_basicOpen p z]
      exact hp_in_basic
    have hpz_app : p.app E.W z =
        pb[δ, V', p ⁻¹ᵁ E.W, le_of_eq hpEW] a := by
      have hp_app : p.app E.W z = pb[p, E.W, p ⁻¹ᵁ E.W, le_rfl] z := by
        rw [Scheme.Hom.appLE_eq_app]
      rw [hp_app]
      exact hpz
    have hd : δ ⁻¹ᵁ V' ≤ p ⁻¹ᵁ E.W := le_of_eq hpEW.symm
    have hres_pz : res[S, hd] (p.app E.W z) = δ.app V' a := by
      rw [hpz_app, functionRestrict_appLE δ (le_of_eq hpEW) hd a]
      rw [Scheme.Hom.appLE_eq_app]
    have hs0_basic_res : s0 ∈ S.basicOpen (res[S, hd] (p.app E.W z)) := by
      have hb := Scheme.basicOpen_res (X := S) (f := p.app E.W z)
        (i := (homOfLE hd).op)
      change s0 ∈ S.basicOpen (S.presheaf.map (homOfLE hd).op (p.app E.W z))
      rw [hb]
      exact ⟨hδ_s0V, hs0_basic_p⟩
    have hs0_basic_delta : s0 ∈ S.basicOpen (δ.app V' a) := by
      rw [← hres_pz]
      exact hs0_basic_res
    have hy_basic : y ∈ G.curve.total.basicOpen a := by
      have hpre : s0 ∈ δ ⁻¹ᵁ (G.curve.total.basicOpen a) := by
        rw [Scheme.preimage_basicOpen δ a]
        exact hs0_basic_delta
      rw [← hδ_s0]
      exact hpre
    have heUm : e.hom ⁻¹ᵁ Um = Um := by
      ext z
      change e.hom z ∈ Um ↔ z ∈ Um
      rw [hUm, hUm]
      constructor
      · intro hz hzr
        obtain ⟨s, rfl⟩ := hzr
        apply hz
        refine ⟨s, ?_⟩
        have hfix0 := congrArg (fun φ : S ⟶ F.curve.total => φ s) (hem 0)
        simpa [Scheme.Hom.comp_apply] using hfix0.symm
      · intro hz hzr
        obtain ⟨s, hs⟩ := hzr
        apply hz
        refine ⟨s, ?_⟩
        have hfix0 : e.hom (F.curve.marking 0 s) = F.curve.marking 0 s := by
          simpa [Scheme.Hom.comp_apply] using
            congrArg (fun φ : S ⟶ F.curve.total => φ s) (hem 0)
        have hinj : Function.Injective e.hom := (Scheme.homeoOfIso e).injective
        apply hinj
        rw [hfix0, hs]
    have heπ : e.hom ≫ F.curve.toBase = F.curve.toBase := by
      rw [← hr, ← Category.assoc, her]
    have heUbase : e.hom ⁻¹ᵁ (F.curve.toBase ⁻¹ᵁ B ⊓ Um) =
        F.curve.toBase ⁻¹ᵁ B ⊓ Um := by
      rw [Scheme.Hom.preimage_inf, ← Scheme.Hom.comp_preimage, heπ, heUm]
    have hUbase : F.curve.toBase ⁻¹ᵁ B ⊓ Um ≤
        e.hom ⁻¹ᵁ (F.curve.toBase ⁻¹ᵁ B ⊓ Um) := le_of_eq heUbase.symm
    let V'' : G.curve.total.Opens := G.curve.total.basicOpen a
    have hV'' : IsAffineOpen V'' := hV'.basicOpen a
    obtain ⟨E', hE'h⟩ := E.exists_restrict_basicOpen a
    have hV''V' : V'' ≤ V' := G.curve.total.basicOpen_le a
    let XV'' : F.curve.total.Opens := r ⁻¹ᵁ V'' ⊓ Um
    have hXV''V : XV'' ≤ XV := inf_le_inf_right Um (r.preimage_mono hV''V')
    have hrV''B : r ⁻¹ᵁ V'' ≤ F.curve.toBase ⁻¹ᵁ B :=
      (r.preimage_mono hV''V').trans hrV'B
    have hXV''U : XV'' ≤ F.curve.toBase ⁻¹ᵁ B ⊓ Um := inf_le_inf_right Um hrV''B
    have heV''pre : e.hom ⁻¹ᵁ (r ⁻¹ᵁ V'') = r ⁻¹ᵁ V'' := by
      rw [← Scheme.Hom.comp_preimage, her]
    have heXV'' : e.hom ⁻¹ᵁ XV'' = XV'' := by
      dsimp [XV'']
      rw [Scheme.Hom.preimage_inf, heV''pre, heUm]
    have hfixD : pb[e.hom, XV'', XV'', le_of_eq heXV''.symm]
        (res[F.curve.total, hXV''U] D.h) =
        res[F.curve.total, hXV''U] D.h := by
      have h1 := congrArg (res[F.curve.total, hXV''U]) (hfix hUbase)
      rw [functionRestrict_appLE e.hom hUbase hXV''U D.h] at h1
      have h2 : pb[e.hom, F.curve.toBase ⁻¹ᵁ B ⊓ Um, XV'',
            hXV''U.trans hUbase] D.h =
          pb[e.hom, XV'', XV'', le_of_eq heXV''.symm]
            (res[F.curve.total, hXV''U] D.h) := by
        exact (appLE_functionRestrict e.hom (le_of_eq heXV''.symm) hXV''U D.h).symm
      rw [h2] at h1
      exact h1
    let Acoef : Γ(F.curve.total, XV'') :=
      pb[r, V'', XV'', inf_le_left] (res[G.curve.total, hV''V'] a)
    let Bcoef : Γ(F.curve.total, XV'') :=
      pb[r, V'', XV'', inf_le_left] (res[G.curve.total, hV''V'] b)
    have hrel_res := congrArg (res[F.curve.total, hXV''V]) hrel0
    rw [map_add, map_mul] at hrel_res
    have harest : res[F.curve.total, hXV''V] (pb[r, V', XV, inf_le_left] a) =
        Acoef := by
      rw [functionRestrict_appLE r inf_le_left hXV''V a]
      exact (appLE_functionRestrict r (inf_le_left : XV'' ≤ r ⁻¹ᵁ V'')
        hV''V' a).symm
    have hbrest : res[F.curve.total, hXV''V] (pb[r, V', XV, inf_le_left] b) =
        Bcoef := by
      rw [functionRestrict_appLE r inf_le_left hXV''V b]
      exact (appLE_functionRestrict r (inf_le_left : XV'' ≤ r ⁻¹ᵁ V'')
        hV''V' b).symm
    have hmres'' : res[F.curve.total, hXV''V] m =
        res[F.curve.total, hXV''U] D.h := by
      dsimp [m]
      rw [functionRestrict_restrict]
    have hE'h' : E'.h = res[F.curve.total, hXV''V] E.h := hE'h
    have hmrel'' : res[F.curve.total, hXV''U] D.h =
        Acoef * E'.h + Bcoef := by
      have hgoal : res[F.curve.total, hXV''V] m =
          Acoef * res[F.curve.total, hXV''V] E.h + Bcoef := by
        rw [← harest, ← hbrest]
        exact hrel_res
      rw [← hmres'', hE'h']
      exact hgoal
    have he_pb2 : ∀ c : Γ(G.curve.total, V''),
        pb[e.hom, XV'', XV'', le_of_eq heXV''.symm]
            (pb[r, V'', XV'', inf_le_left] c) =
          pb[r, V'', XV'', inf_le_left] c := by
      intro c
      have h1 := pb_comp e.hom r V'' XV'' XV'' inf_le_left
        (le_of_eq heXV''.symm) c
      rw [h1, appLE_rew her V'' XV'']
    have hcon := congrArg (pb[e.hom, XV'', XV'', le_of_eq heXV''.symm]) hmrel''
    rw [map_add, map_mul, hfixD, he_pb2 (res[G.curve.total, hV''V'] a),
      he_pb2 (res[G.curve.total, hV''V'] b)] at hcon
    have ha_unit : IsUnit (res[G.curve.total, hV''V'] a) := by
      have h := Scheme.isUnit_res_of_le_basicOpen (X := G.curve.total) (U := V')
        a (V := V'') (le_rfl : V'' ≤ G.curve.total.basicOpen a)
      simpa [V''] using h
    have hAunit : IsUnit Acoef :=
      ha_unit.map (pb[r, V'', XV'', inf_le_left])
    have hEqA : Acoef * pb[e.hom, XV'', XV'', le_of_eq heXV''.symm] E'.h =
        Acoef * E'.h := by
      have h2 : Acoef * pb[e.hom, XV'', XV'', le_of_eq heXV''.symm] E'.h + Bcoef =
          Acoef * E'.h + Bcoef := by
        rw [← hcon]
        exact hmrel''
      exact add_right_cancel h2
    have hfixE' : pb[e.hom, XV'', XV'', le_of_eq heXV''.symm] E'.h = E'.h := by
      have hzero1 : Acoef *
          (pb[e.hom, XV'', XV'', le_of_eq heXV''.symm] E'.h - E'.h) = 0 := by
        rw [mul_sub, hEqA, sub_self]
      have hzero2 : (pb[e.hom, XV'', XV'', le_of_eq heXV''.symm] E'.h - E'.h) *
          Acoef = 0 := by
        rw [mul_comm]
        exact hzero1
      apply sub_eq_zero.mp
      exact hAunit.mul_left_eq_zero.mp hzero2
    let g₁ : (r ⁻¹ᵁ V'').toScheme ⟶ F.curve.total := (r ⁻¹ᵁ V'').ι ≫ e.hom
    let g₂ : (r ⁻¹ᵁ V'').toScheme ⟶ F.curve.total := (r ⁻¹ᵁ V'').ι
    have hq_eq : F.curve.total.homOfLE
        (inf_le_left : r ⁻¹ᵁ V'' ⊓ Um ≤ r ⁻¹ᵁ V'') ≫ g₁ =
        XV''.ι ≫ e.hom := by
      dsimp [g₁]
      rw [← Category.assoc, F.curve.total.homOfLE_ι]
    have hh1 : ∃ h : ⊤ ≤ (F.curve.total.homOfLE
        (inf_le_left : r ⁻¹ᵁ V'' ⊓ Um ≤ r ⁻¹ᵁ V'') ≫ g₁) ⁻¹ᵁ (r ⁻¹ᵁ V'' ⊓ Um),
        pb[F.curve.total.homOfLE
          (inf_le_left : r ⁻¹ᵁ V'' ⊓ Um ≤ r ⁻¹ᵁ V'') ≫ g₁,
          r ⁻¹ᵁ V'' ⊓ Um, ⊤, h] E'.h = tp[r ⁻¹ᵁ V'' ⊓ Um] E'.h := by
      have htop : ⊤ ≤ (F.curve.total.homOfLE
          (inf_le_left : r ⁻¹ᵁ V'' ⊓ Um ≤ r ⁻¹ᵁ V'') ≫ g₁) ⁻¹ᵁ
            (r ⁻¹ᵁ V'' ⊓ Um) := by
        rw [hq_eq]
        intro x _
        change e.hom (XV''.ι x) ∈ XV''
        have hx : XV''.ι x ∈ e.hom ⁻¹ᵁ XV'' := by
          rw [heXV'']
          exact x.2
        exact hx
      refine ⟨htop, ?_⟩
      rw [appLE_rew hq_eq XV'' ⊤]
      have hcomp := pb_comp XV''.ι e.hom XV'' XV'' ⊤
        (le_of_eq heXV''.symm)
        (le_of_eq (Scheme.Opens.ι_preimage_self XV'').symm) E'.h
      rw [hfixE'] at hcomp
      exact hcomp.symm
    have hh2 : ∃ h : ⊤ ≤ (F.curve.total.homOfLE
        (inf_le_left : r ⁻¹ᵁ V'' ⊓ Um ≤ r ⁻¹ᵁ V'') ≫ g₂) ⁻¹ᵁ (r ⁻¹ᵁ V'' ⊓ Um),
        pb[F.curve.total.homOfLE
          (inf_le_left : r ⁻¹ᵁ V'' ⊓ Um ≤ r ⁻¹ᵁ V'') ≫ g₂,
          r ⁻¹ᵁ V'' ⊓ Um, ⊤, h] E'.h = tp[r ⁻¹ᵁ V'' ⊓ Um] E'.h := by
      have hq2 : F.curve.total.homOfLE
          (inf_le_left : r ⁻¹ᵁ V'' ⊓ Um ≤ r ⁻¹ᵁ V'') ≫ g₂ = XV''.ι := by
        dsimp [g₂]
        exact F.curve.total.homOfLE_ι _
      have htop : ⊤ ≤ (F.curve.total.homOfLE
          (inf_le_left : r ⁻¹ᵁ V'' ⊓ Um ≤ r ⁻¹ᵁ V'') ≫ g₂) ⁻¹ᵁ
            (r ⁻¹ᵁ V'' ⊓ Um) := by
        rw [hq2]
        exact le_of_eq (Scheme.Opens.ι_preimage_self XV'').symm
      refine ⟨htop, ?_⟩
      rw [appLE_rew hq2 XV'' ⊤]
    have hg₁ : g₁ ≫ r = (r ⁻¹ᵁ V'').ι ≫ r := by
      dsimp [g₁]
      rw [Category.assoc, her]
    have hg₂ : g₂ ≫ r = (r ⁻¹ᵁ V'').ι ≫ r := rfl
    have hm₁ : ∀ ⦃Z : Scheme.{u}⦄ (z : Z ⟶ S)
        (aa : Z ⟶ (r ⁻¹ᵁ V'').toScheme),
        aa ≫ (r ⁻¹ᵁ V'').ι = z ≫ p → aa ≫ g₁ = z ≫ p := by
      intro Z z aa h
      dsimp [g₁]
      calc
        aa ≫ ((r ⁻¹ᵁ V'').ι ≫ e.hom) =
            (aa ≫ (r ⁻¹ᵁ V'').ι) ≫ e.hom := by rw [Category.assoc]
        _ = (z ≫ p) ≫ e.hom := by rw [h]
        _ = z ≫ (p ≫ e.hom) := by rw [Category.assoc]
        _ = z ≫ p := by
          rw [show p ≫ e.hom = p from by dsimp [p]; rw [hem 0]]
    have hm₂ : ∀ ⦃Z : Scheme.{u}⦄ (z : Z ⟶ S)
        (aa : Z ⟶ (r ⁻¹ᵁ V'').toScheme),
        aa ≫ (r ⁻¹ᵁ V'').ι = z ≫ p → aa ≫ g₂ = z ≫ p := by
      intro Z z aa h
      exact h
    have hg_eq : g₁ = g₂ :=
      E'.hom_unique_of_same_relations E' hV'' hUm hUm hrWr rfl g₁ g₂
        hg₁ hg₂ hm₁ hm₂ hh1 hh2
    refine ⟨V'', hy_basic, ?_⟩
    simpa [g₁, g₂] using hg_eq
  · -- y is outside the image of the first marking
    have hy : y ∉ Set.range (F.curve.marking 0 ≫ r) := hyδ
    obtain ⟨W, hyW, hIso⟩ :=
      exists_isIso_morphismRestrict_of_isForgottenMarkFiberContraction hfib hF hG y hy
    refine ⟨W, hyW, ?_⟩
    let U0 : F.curve.total.Opens := r ⁻¹ᵁ W
    have heU0 : e.hom ⁻¹ᵁ U0 = U0 := by
      dsimp [U0]
      rw [← Scheme.Hom.comp_preimage, her]
    let eW : U0.toScheme ≅ U0.toScheme :=
      (F.curve.total.isoOfEq heU0.symm) ≪≫ asIso (e.hom ∣_ U0)
    have hrest : eW.hom ≫ U0.ι = U0.ι ≫ e.hom := by
      calc
        eW.hom ≫ U0.ι = ((F.curve.total.isoOfEq heU0.symm).hom ≫
            (asIso (e.hom ∣_ U0)).hom) ≫ U0.ι := rfl
        _ = (F.curve.total.isoOfEq heU0.symm).hom ≫
            ((asIso (e.hom ∣_ U0)).hom ≫ U0.ι) := by rw [Category.assoc]
        _ = (F.curve.total.isoOfEq heU0.symm).hom ≫
            ((e.hom ⁻¹ᵁ U0).ι ≫ e.hom) := by
              rw [show (asIso (e.hom ∣_ U0)).hom = (e.hom ∣_ U0) from rfl,
                morphismRestrict_ι]
        _ = ((F.curve.total.isoOfEq heU0.symm).hom ≫
            (e.hom ⁻¹ᵁ U0).ι) ≫ e.hom := by rw [Category.assoc]
        _ = U0.ι ≫ e.hom := by rw [Scheme.isoOfEq_hom_ι]
    have hbase : eW.hom ≫ (r ∣_ W) = (r ∣_ W) := by
      apply (cancel_mono W.ι).mp
      calc
        (eW.hom ≫ (r ∣_ W)) ≫ W.ι = eW.hom ≫ ((r ∣_ W) ≫ W.ι) := by
          rw [Category.assoc]
        _ = eW.hom ≫ (U0.ι ≫ r) := by rw [morphismRestrict_ι]
        _ = (eW.hom ≫ U0.ι) ≫ r := by rw [Category.assoc]
        _ = (U0.ι ≫ e.hom) ≫ r := by rw [hrest]
        _ = U0.ι ≫ (e.hom ≫ r) := by rw [Category.assoc]
        _ = U0.ι ≫ r := by rw [her]
        _ = (r ∣_ W) ≫ W.ι := by rw [morphismRestrict_ι]
    have hWid : eW.hom = 𝟙 _ := by
      haveI : IsIso (r ∣_ W) := hIso
      exact (cancel_mono (r ∣_ W)).mp (by simpa using hbase)
    calc
      (r ⁻¹ᵁ W).ι ≫ e.hom = eW.hom ≫ U0.ι := hrest.symm
      _ = U0.ι := by rw [hWid]; rw [Category.id_comp]

end HodgeAtoms

