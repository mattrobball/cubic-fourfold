module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_pole_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_mark_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_pole_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_pole_from_marking
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_factN_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_faithful_algebra
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_faithful_fibre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_faithful_base_iso
import TauCeti.AlgebraicGeometry.Morphisms.Syntomic.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Flat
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

/-- **The pulled-back pole function is fixed over a weak pole chart over the base.**
For a compatible automorphism of the source of a forgotten-first-mark contraction, the pullback
of a weak pole function over an affine base open is again the same function. -/
theorem pullback_h_eq_of_weakPoleData
    {V S : Scheme.{u}} {q : V ⟶ S} {n : ℕ}
    {F : PrestableMap q (n + 1)} {G : PrestableMap q n}
    {r : F.curve.total ⟶ G.curve.total} {hr : r ≫ G.curve.toBase = F.curve.toBase}
    (hfib : IsForgottenMarkFiberContraction F G 0 r hr)
    (hF : Stack.GenusZero F.curve.toBase) (hG : Stack.GenusZero G.curve.toBase)
    (e : F.curve.total ≅ F.curve.total)
    (her : e.hom ≫ r = r) (hem : ∀ i, F.curve.marking i ≫ e.hom = F.curve.marking i)
    (Um : F.curve.total.Opens)
    (hUm : ∀ x, x ∈ Um ↔ x ∉ Set.range (F.curve.marking 0))
    (B : S.Opens) (hB : IsAffineOpen B)
    (D : WeakPoleData F.curve.toBase (F.curve.marking 0) Um B) :
    ∀ (hU : F.curve.toBase ⁻¹ᵁ B ⊓ Um ≤
      e.hom ⁻¹ᵁ (F.curve.toBase ⁻¹ᵁ B ⊓ Um)),
      pb[e.hom, F.curve.toBase ⁻¹ᵁ B ⊓ Um, F.curve.toBase ⁻¹ᵁ B ⊓ Um, hU] D.h = D.h := by
  intro hU
  let π : F.curve.total ⟶ S := F.curve.toBase
  let U : F.curve.total.Opens := π ⁻¹ᵁ B ⊓ Um
  change pb[e.hom, U, U, hU] D.h = D.h
  have heπ : e.hom ≫ π = π := by
    dsimp [π]
    rw [← hr, ← Category.assoc, her]
  have heUm : e.hom ⁻¹ᵁ Um = Um := by
    ext z
    change e.hom z ∈ Um ↔ z ∈ Um
    rw [hUm, hUm]
    constructor
    · intro hz hzr
      obtain ⟨s, rfl⟩ := hzr
      apply hz
      refine ⟨s, ?_⟩
      have h := congrArg (fun φ : S ⟶ F.curve.total => φ s) (hem 0)
      simpa [Scheme.Hom.comp_apply] using h.symm
    · intro hz hzr
      obtain ⟨s, hs⟩ := hzr
      apply hz
      refine ⟨s, ?_⟩
      have hfix : e.hom (F.curve.marking 0 s) = F.curve.marking 0 s := by
        simpa [Scheme.Hom.comp_apply] using
          congrArg (fun φ : S ⟶ F.curve.total => φ s) (hem 0)
      have hinj : Function.Injective e.hom := (Scheme.homeoOfIso e).injective
      apply hinj
      rw [hfix, hs]
  have heW : e.hom ⁻¹ᵁ (π ⁻¹ᵁ B) = π ⁻¹ᵁ B := by
    rw [← Scheme.Hom.comp_preimage, heπ]
  have heU : e.hom ⁻¹ᵁ U = U := by
    dsimp [U]
    rw [Scheme.Hom.preimage_inf, heW, heUm]
  have hUU : U ≤ e.hom ⁻¹ᵁ U := le_of_eq heU.symm
  let eRes : (e.hom ⁻¹ᵁ (π ⁻¹ᵁ B)).toScheme ≅ (π ⁻¹ᵁ B).toScheme :=
    asIso (e.hom ∣_ (π ⁻¹ᵁ B))
  let σ : (π ⁻¹ᵁ B).toScheme ≅ (π ⁻¹ᵁ B).toScheme :=
    (F.curve.total.isoOfEq heW.symm) ≪≫ eRes
  have hσrestrict : σ.hom ≫ (π ⁻¹ᵁ B).ι = (π ⁻¹ᵁ B).ι ≫ e.hom := by
    calc
      σ.hom ≫ (π ⁻¹ᵁ B).ι = ((F.curve.total.isoOfEq heW.symm).hom ≫
          eRes.hom) ≫ (π ⁻¹ᵁ B).ι := rfl
      _ = (F.curve.total.isoOfEq heW.symm).hom ≫
          (eRes.hom ≫ (π ⁻¹ᵁ B).ι) := by rw [Category.assoc]
      _ = (F.curve.total.isoOfEq heW.symm).hom ≫
          ((e.hom ⁻¹ᵁ (π ⁻¹ᵁ B)).ι ≫ e.hom) := by
            rw [show eRes.hom = (e.hom ∣_ (π ⁻¹ᵁ B)) from rfl, morphismRestrict_ι]
      _ = ((F.curve.total.isoOfEq heW.symm).hom ≫
          (e.hom ⁻¹ᵁ (π ⁻¹ᵁ B)).ι) ≫ e.hom := by rw [Category.assoc]
      _ = (π ⁻¹ᵁ B).ι ≫ e.hom := by rw [Scheme.isoOfEq_hom_ι]
  have hσ : σ.hom ≫ (π ∣_ B) = (π ∣_ B) := by
    apply (cancel_mono B.ι).mp
    calc
      (σ.hom ≫ (π ∣_ B)) ≫ B.ι = σ.hom ≫ ((π ∣_ B) ≫ B.ι) := by rw [Category.assoc]
      _ = σ.hom ≫ ((π ⁻¹ᵁ B).ι ≫ π) := by rw [morphismRestrict_ι]
      _ = (σ.hom ≫ (π ⁻¹ᵁ B).ι) ≫ π := by rw [Category.assoc]
      _ = ((π ⁻¹ᵁ B).ι ≫ e.hom) ≫ π := by rw [hσrestrict]
      _ = (π ⁻¹ᵁ B).ι ≫ (e.hom ≫ π) := by rw [Category.assoc]
      _ = (π ⁻¹ᵁ B).ι ≫ π := by rw [heπ]
      _ = (π ∣_ B) ≫ B.ι := by rw [morphismRestrict_ι]
  have hσp : ∀ ⦃Z : Scheme.{u}⦄ (z : Z ⟶ S) (a : Z ⟶ (π ⁻¹ᵁ B).toScheme),
      a ≫ (π ⁻¹ᵁ B).ι = z ≫ F.curve.marking 0 →
      a ≫ σ.hom ≫ (π ⁻¹ᵁ B).ι = z ≫ F.curve.marking 0 := by
    intro Z z a ha
    calc
      a ≫ σ.hom ≫ (π ⁻¹ᵁ B).ι = a ≫ (σ.hom ≫ (π ⁻¹ᵁ B).ι) := rfl
      _ = a ≫ ((π ⁻¹ᵁ B).ι ≫ e.hom) := by rw [hσrestrict]
      _ = (a ≫ (π ⁻¹ᵁ B).ι) ≫ e.hom := by rw [Category.assoc]
      _ = (z ≫ F.curve.marking 0) ≫ e.hom := by rw [ha]
      _ = z ≫ (F.curve.marking 0 ≫ e.hom) := by rw [Category.assoc]
      _ = z ≫ F.curve.marking 0 := by rw [hem 0]
  have hx0cl : IsClosedImmersion (F.curve.marking 0) := by
    haveI : IsProper F.curve.toBase := F.curve.prestableFamily.toIsProper
    have hcomp : IsClosedImmersion (F.curve.marking 0 ≫ F.curve.toBase) := by
      rw [F.curve.marking_comp_toBase 0]
      infer_instance
    exact IsClosedImmersion.of_comp (F.curve.marking 0) F.curve.toBase
  have hx0rcl : IsClosedImmersion (F.curve.marking 0 ≫ π) := by
    dsimp [π]
    rw [F.curve.marking_comp_toBase 0]
    infer_instance
  haveI : IsClosedImmersion (F.curve.marking 0) := hx0cl
  haveI : IsClosedImmersion (F.curve.marking 0 ≫ π) := hx0rcl
  haveI : PrestableFamily F.curve.toBase := F.curve.prestableFamily
  have hπiso : ∀ O : S.Opens, IsIso (π.app O) := fun O =>
    isIso_app_of_genusZero π hF O
  haveI : IsProper G.curve.toBase := G.curve.prestableFamily.toIsProper
  have hrW : ∀ O : G.curve.total.Opens, IsIso (r.app O) :=
    Stacks.AlgebraicGeometry.Scheme.isIso_app_of_isIso_unitToPushforwardUnit r
      (isIso_unitToPushforwardUnit_of_isForgottenMarkFiberContraction hfib hF hG)
  obtain ⟨hUpull, α, β, hpull⟩ :=
    D.exists_pullback_eq_linear hB hUm hπiso σ hσ hσp
  have hq : F.curve.total.homOfLE (inf_le_left : π ⁻¹ᵁ B ⊓ Um ≤ π ⁻¹ᵁ B) ≫
      σ.hom ≫ (π ⁻¹ᵁ B).ι = U.ι ≫ e.hom := by
    have h1 : F.curve.total.homOfLE (inf_le_left : π ⁻¹ᵁ B ⊓ Um ≤ π ⁻¹ᵁ B) ≫
        (π ⁻¹ᵁ B).ι = (π ⁻¹ᵁ B ⊓ Um).ι := F.curve.total.homOfLE_ι _
    calc
      F.curve.total.homOfLE (inf_le_left : π ⁻¹ᵁ B ⊓ Um ≤ π ⁻¹ᵁ B) ≫
          σ.hom ≫ (π ⁻¹ᵁ B).ι =
          F.curve.total.homOfLE (inf_le_left : π ⁻¹ᵁ B ⊓ Um ≤ π ⁻¹ᵁ B) ≫
            (σ.hom ≫ (π ⁻¹ᵁ B).ι) := rfl
      _ = F.curve.total.homOfLE (inf_le_left : π ⁻¹ᵁ B ⊓ Um ≤ π ⁻¹ᵁ B) ≫
            ((π ⁻¹ᵁ B).ι ≫ e.hom) := by rw [hσrestrict]
      _ = (F.curve.total.homOfLE (inf_le_left : π ⁻¹ᵁ B ⊓ Um ≤ π ⁻¹ᵁ B) ≫
            (π ⁻¹ᵁ B).ι) ≫ e.hom := by rw [Category.assoc]
      _ = (π ⁻¹ᵁ B ⊓ Um).ι ≫ e.hom := by rw [h1]
      _ = U.ι ≫ e.hom := rfl
  have hlin : pb[e.hom, U, U, hUU] D.h =
      pb[π, B, U, inf_le_left] α * D.h + pb[π, B, U, inf_le_left] β := by
    apply (opens_appLE_top_bijective U).1
    have hbig : ⊤ ≤ (U.ι ≫ e.hom) ⁻¹ᵁ U := by
      intro x _
      change e.hom (U.ι x) ∈ U
      have hx : U.ι x ∈ e.hom ⁻¹ᵁ U := by
        rw [heU]
        exact x.2
      exact hx
    have hcompD : tp[U] (pb[e.hom, U, U, hUU] D.h) =
        pb[U.ι ≫ e.hom, U, ⊤, hbig] D.h := by
      rw [show tp[U] (pb[e.hom, U, U, hUU] D.h) =
          (Scheme.Hom.appLE (U.ι) U ⊤
            (le_of_eq (Scheme.Opens.ι_preimage_self U).symm))
            (pb[e.hom, U, U, hUU] D.h) from rfl]
      rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]
    have hcongr : pb[U.ι ≫ e.hom, U, ⊤, hbig] D.h = pb[
        F.curve.total.homOfLE (inf_le_left : π ⁻¹ᵁ B ⊓ Um ≤ π ⁻¹ᵁ B) ≫
          σ.hom ≫ (π ⁻¹ᵁ B).ι, U, ⊤, hUpull] D.h := by
      exact congrArg (fun φ => CommRingCat.Hom.hom φ D.h)
        (HodgeAtoms.appLE_congr hq.symm U ⊤ hbig hUpull)
    calc
      tp[U] (pb[e.hom, U, U, hUU] D.h)
          = pb[U.ι ≫ e.hom, U, ⊤, hbig] D.h := hcompD
      _ = pb[F.curve.total.homOfLE (inf_le_left : π ⁻¹ᵁ B ⊓ Um ≤ π ⁻¹ᵁ B) ≫
          σ.hom ≫ (π ⁻¹ᵁ B).ι, U, ⊤, hUpull] D.h := hcongr
      _ = tp[U] (pb[π, B, U, inf_le_left] α * D.h +
          pb[π, B, U, inf_le_left] β) := hpull
  -- Main vanishing step.
  let a : Γ(S, B) := α - 1
  let b : Γ(S, B) := β
  have hzero : a = 0 ∧ b = 0 := by
    refine eq_zero_of_forall_functional a b ?_
    intro K _ _ _ l
    let x : K := l ⟨a, Ideal.subset_span (by simp)⟩
    let y : K := l ⟨b, Ideal.subset_span (by simp)⟩
    change x = 0 ∧ y = 0
    -- affine base change point
    let ρ : Γ(S, B) ⟶ Γ(Spec (.of K), ⊤) :=
      CommRingCat.ofHom (algebraMap Γ(S, B) K) ≫ (Scheme.ΓSpecIso (.of K)).inv
    obtain ⟨t, htBtop, htapp⟩ := exists_hom_appLE_eq hB ρ
    have htB : t (IsLocalRing.closedPoint K) ∈ B := htBtop trivial
    have appLE_rew : ∀ {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g)
        (V : Y.Opens) (T : X.Opens) (e : T ≤ f ⁻¹ᵁ V),
        f.appLE V T e = g.appLE V T (by rw [← h]; exact e) := by
      intro X Y f g h V T e
      cases h
      rfl
    have pb_comp : ∀ {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
        (V : Z.Opens) (T : Y.Opens) (S' : X.Opens)
        (e1 : T ≤ g ⁻¹ᵁ V) (e2 : S' ≤ f ⁻¹ᵁ T) (a : Γ(Z, V)),
        pb[f, T, S', e2] (pb[g, V, T, e1] a) =
          pb[f ≫ g, V, S',
            e2.trans ((Opens.map f.base).map (homOfLE e1)).le] a := by
      intro X Y Z f g V T S' e1 e2 a
      have h := congrArg (fun φ => CommRingCat.Hom.hom φ a)
        (Scheme.Hom.appLE_comp_appLE f g V T S' e1 e2)
      simpa [CommRingCat.comp_apply] using h
    have ht_app : ∀ r : Γ(S, B),
        (Scheme.ΓSpecIso (.of K)).hom.hom (t.appLE B ⊤ htBtop r) =
          algebraMap Γ(S, B) K r := by
      intro r
      have h1 := congrArg (fun φ => φ.hom r) htapp
      rw [h1]
      change (Scheme.ΓSpecIso (.of K)).hom.hom
          ((Scheme.ΓSpecIso (.of K)).inv.hom (algebraMap Γ(S, B) K r)) =
        algebraMap Γ(S, B) K r
      exact CategoryTheory.Iso.inv_hom_id_apply (Scheme.ΓSpecIso (.of K)) _
    have hδcl : IsClosedImmersion (F.curve.marking 0 ≫ r) := by
      have hcomp : IsClosedImmersion ((F.curve.marking 0 ≫ r) ≫ G.curve.toBase) := by
        rw [Category.assoc, hr, F.curve.marking_comp_toBase 0]
        infer_instance
      exact IsClosedImmersion.of_comp (F.curve.marking 0 ≫ r) G.curve.toBase
    let Oden : G.curve.total.Opens :=
      ⟨(Set.range (F.curve.marking 0 ≫ r))ᶜ,
        hδcl.isClosedEmbedding.isClosed_range.isOpen_compl⟩
    let O : G.curve.total.Opens := G.curve.toBase ⁻¹ᵁ B ⊓ Oden
    have hO_mem : ∀ y : G.curve.total, y ∈ O ↔
        G.curve.toBase y ∈ B ∧ y ∉ Set.range (F.curve.marking 0 ≫ r) := by
      intro y
      change (G.curve.toBase y ∈ B ∧ y ∈ Oden) ↔ _
      rfl
    have hOleU : r ⁻¹ᵁ O ≤ U := by
      intro y hy
      change r y ∈ O at hy
      rw [hO_mem] at hy
      refine ⟨?_, ?_⟩
      · change F.curve.toBase y ∈ B
        have hbase : G.curve.toBase (r y) = F.curve.toBase y :=
          congrArg (fun φ : F.curve.total ⟶ S => φ y) hr
        rw [← hbase]
        exact hy.1
      · change y ∈ Um
        rw [hUm]
        intro hyr
        obtain ⟨s, hs⟩ := hyr
        apply hy.2
        refine ⟨s, ?_⟩
        show r (F.curve.marking 0 s) = r y
        rw [hs]
    let k : Γ(F.curve.total, U) :=
      pb[π, B, U, inf_le_left] a * D.h + pb[π, B, U, inf_le_left] b
    have hkO_zero : res[F.curve.total, hOleU] k = 0 := by
      have hrO : IsIso (r.app O) := hrW O
      obtain ⟨c, hc⟩ : ∃ c : Γ(G.curve.total, O),
          r.app O c = res[F.curve.total, hOleU] D.h := by
        refine ⟨(inv (r.app O)) (res[F.curve.total, hOleU] D.h), ?_⟩
        change (inv (r.app O) ≫ r.app O) (res[F.curve.total, hOleU] D.h) =
          res[F.curve.total, hOleU] D.h
        rw [IsIso.inv_hom_id]
        rfl
      have hc' : pb[r, O, r ⁻¹ᵁ O, le_rfl] c = res[F.curve.total, hOleU] D.h := by
        rw [show pb[r, O, r ⁻¹ᵁ O, le_rfl] c = (r.app O) c from by
          rw [Scheme.Hom.appLE_eq_app]]
        exact hc
      have heO : e.hom ⁻¹ᵁ (r ⁻¹ᵁ O) = r ⁻¹ᵁ O := by
        rw [← Scheme.Hom.comp_preimage, her]
      have hres_e : res[F.curve.total, hOleU]
          (pb[e.hom, U, U, hUU] D.h) = res[F.curve.total, hOleU] D.h := by
        have hstep1 := functionRestrict_appLE e.hom hUU hOleU D.h
        have hstep2 : pb[e.hom, U, r ⁻¹ᵁ O, hOleU.trans hUU] D.h =
            pb[e.hom, r ⁻¹ᵁ O, r ⁻¹ᵁ O, le_of_eq heO.symm]
              (res[F.curve.total, hOleU] D.h) :=
          (appLE_functionRestrict e.hom (le_of_eq heO.symm) hOleU D.h).symm
        have hstep3 : pb[e.hom, r ⁻¹ᵁ O, r ⁻¹ᵁ O, le_of_eq heO.symm]
            (pb[r, O, r ⁻¹ᵁ O, le_rfl] c) = pb[r, O, r ⁻¹ᵁ O, le_rfl] c := by
          rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]
          rw [appLE_rew her O (r ⁻¹ᵁ O)]
        rw [hstep1, hstep2, ← hc', hstep3]
      have hres_pb : ∀ d : Γ(S, B),
          res[F.curve.total, hOleU] (pb[π, B, U, inf_le_left] d) =
            pb[π, B, r ⁻¹ᵁ O, hOleU.trans inf_le_left] d := fun d =>
        functionRestrict_appLE π inf_le_left hOleU d
      have hkcalc : res[F.curve.total, hOleU] k =
          res[F.curve.total, hOleU] (pb[e.hom, U, U, hUU] D.h) -
            res[F.curve.total, hOleU] D.h := by
        rw [hlin]
        change res[F.curve.total, hOleU]
            (pb[π, B, U, inf_le_left] a * D.h + pb[π, B, U, inf_le_left] b) =
          res[F.curve.total, hOleU]
            (pb[π, B, U, inf_le_left] α * D.h + pb[π, B, U, inf_le_left] β) -
          res[F.curve.total, hOleU] D.h
        have hpa : res[F.curve.total, hOleU] (pb[π, B, U, inf_le_left] a) =
            pb[π, B, r ⁻¹ᵁ O, hOleU.trans inf_le_left] α - 1 := by
          dsimp [a]
          rw [hres_pb, map_sub, map_one]
        rw [map_add, map_mul, hpa, hres_pb β, map_add, map_mul, hres_pb α, hres_pb β]
        ring
      rw [hkcalc, hres_e, sub_self]
    have hD : ∀ z : F.curve.total, F.curve.toBase z ∈ B →
        (z ∈ U ↔ z ∉ Set.range (F.curve.marking 0)) := by
      intro z hz
      constructor
      · intro h
        exact (hUm z).mp h.2
      · intro h
        exact ⟨hz, (hUm z).mpr h⟩
    have hSP : ∀ z : F.curve.total, z ∈ Set.range (F.curve.marking 0) →
        F.curve.toBase z ∈ B →
        ∃ (N : F.curve.total.affineOpens) (hN : (N : F.curve.total.Opens) ≤ D.W),
          z ∈ (N : F.curve.total.Opens) ∧
          (F.curve.marking 0).ker.ideal N =
            Ideal.span {F.curve.total.presheaf.map (homOfLE hN).op D.u} := by
      intro z hzr hzB
      have hznotUm : z ∉ Um := fun h => (hUm z).mp h hzr
      have hzW : z ∈ D.W := by
        have hcov : z ∈ π ⁻¹ᵁ B := hzB
        rcases Opens.mem_sup.mp (D.cover hcov) with h | h
        · exact absurd h hznotUm
        · exact h
      refine ⟨⟨D.W, D.isAffine⟩, le_rfl, hzW, ?_⟩
      have hhom : (homOfLE (le_rfl : D.W ≤ D.W)).op = 𝟙 (Opposite.op D.W) :=
        Subsingleton.elim _ _
      have hres : F.curve.total.presheaf.map (homOfLE (le_rfl : D.W ≤ D.W)).op D.u =
          D.u := by
        rw [hhom, CategoryTheory.Functor.map_id]
        rfl
      rw [hres]
      exact D.ker
    have huf : F.curve.total.presheaf.map (homOfLE (inf_le_left : U ⊓ D.W ≤ U)).op D.h *
        F.curve.total.presheaf.map (homOfLE (inf_le_right : U ⊓ D.W ≤ D.W)).op D.u = 1 := by
      have heq : U ⊓ D.W = F.curve.total.basicOpen D.u := by
        rw [D.basic_u]
        ext z
        constructor
        · rintro ⟨⟨hzB, hzU⟩, hzW⟩
          exact ⟨hzW, hzU⟩
        · rintro ⟨hzW, hzU⟩
          exact ⟨⟨D.le hzW, hzU⟩, hzW⟩
      have hle1 : F.curve.total.basicOpen D.u ≤ U := by
        rw [← heq]
        exact inf_le_left
      have hle2 : F.curve.total.basicOpen D.u ≤ D.W := by
        rw [← heq]
        exact inf_le_right
      have hres1 : res[F.curve.total, inf_le_left] D.h =
          res[F.curve.total, heq.le] (res[F.curve.total, hle1] D.h) := by
        rw [functionRestrict_restrict]
      have hres2 : res[F.curve.total, inf_le_right] D.u =
          res[F.curve.total, heq.le] (res[F.curve.total, hle2] D.u) := by
        rw [functionRestrict_restrict]
      rw [hres1, hres2, ← map_mul]
      have hmul := congrArg (res[F.curve.total, heq.le]) D.mul
      rw [map_one] at hmul
      exact hmul
    let Ft := F.pullback t
    let g : Ft.curve.total ⟶ F.curve.total := pullback.fst F.curve.toBase t
    let Dt : Ft.curve.total.Opens := g ⁻¹ᵁ U
    have hTopDt : Dt ≤ Ft.curve.toBase ⁻¹ᵁ (⊤ : (Spec (.of K)).Opens) :=
      fun _ _ => trivial
    let ct : K →+* Γ(Ft.curve.total, Dt) :=
      (Ft.curve.toBase.appLE ⊤ Dt hTopDt).hom.comp
        (Scheme.ΓSpecIso (.of K)).inv.hom
    let κ : Γ(Ft.curve.total, Dt) := ct x * g.app U D.h + ct y
    have H1 : ∀ z : Ft.curve.total,
        r (g z) ∉ Set.range (F.curve.marking 0 ≫ r) →
        z ∉ Ft.curve.total.basicOpen κ := by
      intro z hzr hzκ
      have hzDt : z ∈ Dt := Ft.curve.total.basicOpen_le κ hzκ
      have hyU : g z ∈ U := hzDt
      have hyO : r (g z) ∈ O := by
        rw [hO_mem]
        refine ⟨?_, hzr⟩
        have hbase : G.curve.toBase (r (g z)) = F.curve.toBase (g z) :=
          congrArg (fun φ : F.curve.total ⟶ S => φ (g z)) hr
        rw [hbase]
        exact hyU.1
      have hyO' : g z ∈ r ⁻¹ᵁ O := hyO
      obtain ⟨N, hNaff, hgyN, hNsub⟩ :=
        exists_isAffineOpen_mem_and_subset (x := g z) (U := r ⁻¹ᵁ O) hyO'
      have hNO : N ≤ r ⁻¹ᵁ O := fun y hy => hNsub hy
      have hNU : N ≤ U := hNO.trans hOleU
      have hNB : N ≤ π ⁻¹ᵁ B := hNU.trans inf_le_left
      have hNk : res[F.curve.total, hNU] k = 0 := by
        have h1 := congrArg (res[F.curve.total, hNO]) hkO_zero
        rw [map_zero] at h1
        rw [functionRestrict_restrict hNO hOleU k] at h1
        exact h1
      let Na : Ft.curve.total.Opens := g ⁻¹ᵁ N
      have hNa : Na ≤ Dt := g.preimage_mono hNU
      have hTopNa : Na ≤ Ft.curve.toBase ⁻¹ᵁ (⊤ : (Spec (.of K)).Opens) :=
        fun _ _ => trivial
      let R : Type u := Γ(S, B)
      let A : Type u := Γ(F.curve.total, N)
      let A' : Type u := Γ(Ft.curve.total, Na)
      let rN : R →+* A := (π.appLE B N hNB).hom
      let ψ : A →+* A' := (g.app N).hom
      let jK : K →+* A' :=
        ((Ft.curve.toBase.appLE ⊤ Na hTopNa).hom.comp
          (Scheme.ΓSpecIso (.of K)).inv.hom)
      letI : Algebra R A := rN.toAlgebra
      haveI : PrestableFamily π := F.curve.prestableFamily
      haveI hFlatπ : AlgebraicGeometry.Flat π :=
        TauCeti.AlgebraicGeometry.SyntomicOfRelativeDimension.flat 1 π
      have hringflat : rN.Flat :=
        AlgebraicGeometry.Flat.flat_appLE π hB hNaff hNB
      have hflatA : Module.Flat R A := hringflat
      letI : Algebra R A' := (ψ.comp rN).toAlgebra
      let ψalg : A →ₐ[R] A' :=
        { toRingHom := ψ
          commutes' := fun r => rfl }
      have hjK : ∀ r : R, jK (algebraMap R K r) = algebraMap R A' r := by
        intro r
        have h_einv : (Scheme.ΓSpecIso (.of K)).inv.hom (algebraMap R K r) =
            t.appLE B ⊤ htBtop r := by
          have h := congrArg (fun u => (Scheme.ΓSpecIso (.of K)).inv.hom u)
            (ht_app r)
          have h2 : (Scheme.ΓSpecIso (.of K)).inv.hom
              ((Scheme.ΓSpecIso (.of K)).hom.hom (t.appLE B ⊤ htBtop r)) =
              t.appLE B ⊤ htBtop r :=
            CategoryTheory.Iso.hom_inv_id_apply (Scheme.ΓSpecIso (.of K)) _
          exact h.symm.trans h2
        change (Ft.curve.toBase.appLE ⊤ Na hTopNa).hom
            ((Scheme.ΓSpecIso (.of K)).inv.hom (algebraMap R K r)) = ψ (rN r)
        rw [h_einv]
        change (Ft.curve.toBase.appLE ⊤ Na hTopNa) (t.appLE B ⊤ htBtop r) =
          (g.app N) (π.appLE B N hNB r)
        have hcomp := Scheme.Hom.appLE_comp_appLE Ft.curve.toBase t B ⊤ Na
          htBtop hTopNa
        change (ConcreteCategory.hom (Scheme.Hom.appLE t B ⊤ htBtop ≫
          Scheme.Hom.appLE Ft.curve.toBase ⊤ Na hTopNa)) r =
            (ConcreteCategory.hom (Scheme.Hom.app g N))
              ((ConcreteCategory.hom (Scheme.Hom.appLE π B N hNB)) r)
        rw [hcomp]
        have hpc : Ft.curve.toBase ≫ t = g ≫ π :=
          (pullback.condition (f := F.curve.toBase) (g := t)).symm
        rw [appLE_rew hpc B Na]
        have hcomp2 := Scheme.Hom.appLE_comp_appLE g π B N Na hNB
          (le_rfl : Na ≤ g ⁻¹ᵁ N)
        rw [← hcomp2]
        rw [CommRingCat.comp_apply, Scheme.Hom.appLE_eq_app]
      let hNsec : A := res[F.curve.total, hNU] D.h
      have hrelA : rN a * hNsec + rN b = 0 := by
        change res[F.curve.total, hNU]
            (pb[π, B, U, inf_le_left] a * D.h +
              pb[π, B, U, inf_le_left] b) = 0 at hNk
        rw [map_add, map_mul, functionRestrict_appLE π inf_le_left hNU a,
          functionRestrict_appLE π inf_le_left hNU b] at hNk
        exact hNk
      let I : Ideal R := Ideal.span {a, b}
      let L : I →ₗ[R] A' :=
        { toFun := fun i => jK (l i)
          map_add' := by
            intro i j
            simp only [map_add]
          map_smul' := by
            intro r i
            rw [map_smul, Algebra.smul_def, map_mul, hjK r]
            rw [Algebra.smul_def]
            simp only [RingHom.id_apply] }
      have hflatrel := flat_linear_relation (R := R) (A := A) (A' := A')
        a b hNsec hrelA ψalg L
      have hres_ct : ∀ c : K, res[Ft.curve.total, hNa] (ct c) = jK c := by
        intro c
        change res[Ft.curve.total, hNa]
            (pb[Ft.curve.toBase, ⊤, Dt, hTopDt]
              ((Scheme.ΓSpecIso (.of K)).inv.hom c)) = _
        rw [functionRestrict_appLE Ft.curve.toBase hTopDt hNa]
        rfl
      have hres_g : res[Ft.curve.total, hNa] (g.app U D.h) = ψ hNsec := by
        have hgapp : g.app U D.h = g.appLE U Dt le_rfl D.h := by
          rw [Scheme.Hom.appLE_eq_app]
        rw [hgapp, functionRestrict_appLE g le_rfl hNa]
        have h1 := (appLE_functionRestrict g (le_rfl : Na ≤ g ⁻¹ᵁ N) hNU D.h).symm
        have h2 : pb[g, N, Na, le_rfl] (res[F.curve.total, hNU] D.h) =
            (g.app N) (res[F.curve.total, hNU] D.h) := by
          rw [Scheme.Hom.appLE_eq_app]
        change pb[g, U, Na, hNa.trans le_rfl] D.h = ψ hNsec
        rw [h1, h2]
      have hres_kappa : res[Ft.curve.total, hNa] κ =
          L ⟨a, Ideal.subset_span (by simp)⟩ * ψalg hNsec +
            L ⟨b, Ideal.subset_span (by simp)⟩ := by
        change res[Ft.curve.total, hNa]
            (ct x * g.app U D.h + ct y) = _
        rw [map_add, map_mul, hres_ct x, hres_g, hres_ct y]
        rfl
      have hres0 : res[Ft.curve.total, hNa] κ = 0 := by
        rw [hres_kappa, hflatrel]
      have hbasic : Ft.curve.total.basicOpen (res[Ft.curve.total, hNa] κ) = ⊥ := by
        rw [hres0, Scheme.basicOpen_zero]
      change Ft.curve.total.basicOpen
        (Ft.curve.total.presheaf.map (homOfLE hNa).op κ) = ⊥ at hbasic
      rw [Scheme.basicOpen_res] at hbasic
      have : z ∈ Na ⊓ Ft.curve.total.basicOpen κ := ⟨hgyN, hzκ⟩
      rw [hbasic] at this
      exact this
    have H2 : ∀ i : Fin n, Ft.curve.marking i.succ
        (IsLocalRing.closedPoint K) ∉ Ft.curve.total.basicOpen κ := by
      intro i
      let σi : S ⟶ F.curve.total := F.curve.marking i.succ
      have hmarkUm : ∀ s : S, σi s ∈ Um := fun s =>
        (hUm (σi s)).mpr (fun h =>
          Set.disjoint_left.mp (F.curve.pairwise_disjoint_range (Fin.succ_ne_zero i))
            (Set.mem_range_self s) h)
      have hσU : B ≤ σi ⁻¹ᵁ U := by
        intro s hs
        refine ⟨?_, hmarkUm s⟩
        change F.curve.toBase (σi s) ∈ B
        have hm := congrArg (fun φ : S ⟶ S => φ s)
          (F.curve.marking_comp_toBase i.succ)
        have hm' : F.curve.toBase (σi s) = s := by
          exact hm
        rw [hm']
        exact hs
      let ξ : Γ(S, B) := pb[σi, U, B, hσU] D.h
      have hσπ : ∀ c : Γ(S, B),
          pb[σi, U, B, hσU] (pb[π, B, U, inf_le_left] c) = c := by
        intro c
        have h1 := pb_comp σi π B U B inf_le_left hσU c
        rw [h1]
        have hcomp : σi ≫ π = 𝟙 S := F.curve.marking_comp_toBase i.succ
        rw [appLE_rew hcomp B B]
        rw [Stacks.AlgebraicGeometry.Scheme.Hom.appLE_id_eq B]
        rfl
      have hLHS : pb[σi, U, B, hσU] (pb[e.hom, U, U, hUU] D.h) = ξ := by
        have h1 := pb_comp σi e.hom U U B hUU hσU D.h
        rw [h1, appLE_rew (hem i.succ) U B]
      have hRHS : pb[σi, U, B, hσU]
          (pb[π, B, U, inf_le_left] α * D.h + pb[π, B, U, inf_le_left] β) =
          α * ξ + β := by
        rw [map_add, map_mul, hσπ α, hσπ β]
      have hlinσ : ξ = α * ξ + β := by
        have h := congrArg (fun z => pb[σi, U, B, hσU] z) hlin
        rw [hLHS, hRHS] at h
        exact h
      have hRrel : a * ξ + b = 0 := by
        dsimp [a, b]
        rw [sub_mul, one_mul]
        linear_combination -hlinσ
      have hKrel : x * algebraMap Γ(S, B) K ξ + y = 0 := by
        let I : Ideal Γ(S, B) := Ideal.span {a, b}
        let aI : I := ⟨a, Ideal.subset_span (by simp)⟩
        let bI : I := ⟨b, Ideal.subset_span (by simp)⟩
        have hzeroI : (ξ • aI + bI : I) = 0 := by
          ext
          change ξ * a + b = 0
          rw [mul_comm]
          exact hRrel
        have h := congrArg (fun z : I => l z) hzeroI
        change l (ξ • aI + bI) = l 0 at h
        rw [map_add, map_smul, map_zero, Algebra.smul_def] at h
        rw [show l aI = x from rfl, show l bI = y from rfl] at h
        rw [mul_comm x (algebraMap Γ(S, B) K ξ)]
        exact h
      let zi : Spec (.of K) ⟶ Ft.curve.total := Ft.curve.marking i.succ
      have hziBase : zi ≫ Ft.curve.toBase = 𝟙 (Spec (.of K)) :=
        Ft.curve.marking_comp_toBase i.succ
      have hzig : zi ≫ g = t ≫ σi := F.curve.pullback_marking_fst t i.succ
      have hztop : ⊤ ≤ zi ⁻¹ᵁ Dt := by
        intro x _
        have hx : x = IsLocalRing.closedPoint K := Subsingleton.elim _ _
        rw [hx]
        change g (zi (IsLocalRing.closedPoint K)) ∈ U
        have hzig_eval : g (zi (IsLocalRing.closedPoint K)) =
            σi (t (IsLocalRing.closedPoint K)) := by
          have h := congrArg (fun φ : Spec (.of K) ⟶ F.curve.total =>
            φ (IsLocalRing.closedPoint K)) hzig
          exact h
        rw [hzig_eval]
        refine ⟨?_, hmarkUm _⟩
        change F.curve.toBase (σi (t (IsLocalRing.closedPoint K))) ∈ B
        have hm := congrArg (fun φ : S ⟶ S => φ (t (IsLocalRing.closedPoint K)))
          (F.curve.marking_comp_toBase i.succ)
        have hm' : F.curve.toBase (σi (t (IsLocalRing.closedPoint K))) =
            t (IsLocalRing.closedPoint K) := by
          exact hm
        rw [hm']
        exact htB
      have hct_i : ∀ c : K, zi.appLE Dt ⊤ hztop (ct c) =
          (Scheme.ΓSpecIso (.of K)).inv.hom c := by
        intro c
        change zi.appLE Dt ⊤ hztop
            ((Ft.curve.toBase.appLE ⊤ Dt hTopDt).hom
              ((Scheme.ΓSpecIso (.of K)).inv.hom c)) = _
        rw [← CommRingCat.comp_apply,
          Stacks.AlgebraicGeometry.Scheme.Hom.appLE_comp_appLE_eq_id
            Ft.curve.toBase zi hziBase ⊤ Dt hTopDt hztop]
        rfl
      have hgi : zi.appLE Dt ⊤ hztop (g.app U D.h) =
          t.appLE B ⊤ htBtop ξ := by
        have hgapp : g.app U D.h = pb[g, U, Dt, le_rfl] D.h := by
          rw [Scheme.Hom.appLE_eq_app]
        rw [hgapp]
        have h1 := pb_comp zi g U Dt ⊤ le_rfl hztop D.h
        rw [h1]
        rw [appLE_rew hzig U ⊤]
        rw [← pb_comp t σi U B ⊤ hσU htBtop D.h]
      have hκzi : zi.appLE Dt ⊤ hztop κ =
          (Scheme.ΓSpecIso (.of K)).inv.hom x * t.appLE B ⊤ htBtop ξ +
            (Scheme.ΓSpecIso (.of K)).inv.hom y := by
        change zi.appLE Dt ⊤ hztop (ct x * g.app U D.h + ct y) = _
        rw [map_add, map_mul, hct_i x, hgi, hct_i y]
      let ι : Γ(Spec (.of K), ⊤) ≃+* K :=
        CategoryTheory.Iso.commRingCatIsoToRingEquiv (Scheme.ΓSpecIso (.of K))
      have hι : ∀ c : K,
          ι ((Scheme.ΓSpecIso (.of K)).inv.hom c) = c := by
        intro c
        change (Scheme.ΓSpecIso (.of K)).hom.hom
          ((Scheme.ΓSpecIso (.of K)).inv.hom c) = c
        exact CategoryTheory.Iso.inv_hom_id_apply (Scheme.ΓSpecIso (.of K)) c
      have hι_alg : ι (t.appLE B ⊤ htBtop ξ) = algebraMap Γ(S, B) K ξ := ht_app ξ
      have hκzi0 : zi.appLE Dt ⊤ hztop κ = 0 := by
        apply ι.injective
        rw [map_zero]
        calc
          ι (zi.appLE Dt ⊤ hztop κ)
              = ι ((Scheme.ΓSpecIso (.of K)).inv.hom x *
                    t.appLE B ⊤ htBtop ξ +
                  (Scheme.ΓSpecIso (.of K)).inv.hom y) := by rw [hκzi]
          _ = x * ι (t.appLE B ⊤ htBtop ξ) + y := by
                rw [map_add, map_mul, hι x, hι y]
          _ = x * algebraMap Γ(S, B) K ξ + y := by rw [hι_alg]
          _ = 0 := hKrel
      rw [← appLE_eq_zero_iff_notMem_basicOpen κ zi hztop]
      exact hκzi0
    obtain ⟨hx0, hy0⟩ := eq_zero_of_linear_vanishing hfib hF B U D.W D.u D.h hD hSP huf
      K t htB x y H1 H2
    exact ⟨hx0, hy0⟩
  obtain ⟨ha, hb⟩ := hzero
  have hα : α = 1 := sub_eq_zero.mp ha
  have hβ : β = 0 := hb
  change pb[e.hom, U, U, hU] D.h = D.h
  calc
    pb[e.hom, U, U, hU] D.h = pb[e.hom, U, U, hUU] D.h := rfl
    _ = pb[π, B, U, inf_le_left] α * D.h + pb[π, B, U, inf_le_left] β := hlin
    _ = D.h := by rw [hα, hβ, map_one, map_zero, one_mul, add_zero]

end HodgeAtoms

