module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_pole_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_part1_compat_uniqueness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_L1c_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_step1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_pole_from_marking
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_pole_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_relations
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_mark_case
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_mark_relation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_mark_unique
import StacksFrontier.Deformation.Examples.Geometric.SchemeMorphismSourceLift

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

universe u

set_option quotPrecheck false in
local notation "res[" X ", " h "]" =>
  CommRingCat.Hom.hom ((X).presheaf.map (Quiver.Hom.op (homOfLE h)))

local notation "pb[" f ", " V ", " T ", " e "]" =>
  CommRingCat.Hom.hom (Scheme.Hom.appLE f V T e)

/-- The pole function of a chart may be chosen to vanish along a second marking. -/
theorem exists_poleData_vanishing {S Y X : Scheme.{u}} {r : X ⟶ Y} {p : S ⟶ X}
    {Um : X.Opens} {V : Y.Opens} [IsClosedImmersion p] [IsClosedImmersion (p ≫ r)]
    [IsAffineHom (Um.ι ≫ r)] [IsProper r] (D : PoleData r p Um V) (hV : IsAffineOpen V)
    (hUm : ∀ x, x ∈ Um ↔ x ∉ Set.range p) (hr : ∀ W : Y.Opens, IsIso (r.app W))
    (x : S ⟶ X) [IsClosedImmersion (x ≫ r)] (hxUm : ∀ s, x s ∈ Um) :
    ∃ D' : PoleData r p Um V, ∀ e : (x ≫ r) ⁻¹ᵁ V ≤ x ⁻¹ᵁ (r ⁻¹ᵁ V ⊓ Um),
      x.appLE (r ⁻¹ᵁ V ⊓ Um) ((x ≫ r) ⁻¹ᵁ V) e D'.h = 0 := by
  have e0 : (x ≫ r) ⁻¹ᵁ V ≤ x ⁻¹ᵁ (r ⁻¹ᵁ V ⊓ Um) := fun s hs => ⟨hs, hxUm s⟩
  obtain ⟨c, hc⟩ := (x ≫ r).app_surjective V hV
    (x.appLE (r ⁻¹ᵁ V ⊓ Um) ((x ≫ r) ⁻¹ᵁ V) e0 D.h)
  obtain ⟨D', hD'⟩ := D.exists_change hV hUm hr 1 (-c) isUnit_one
  refine ⟨D', fun e => ?_⟩
  have key : pb[x, r ⁻¹ᵁ V ⊓ Um, (x ≫ r) ⁻¹ᵁ V, e]
      (pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] c) = (x ≫ r).app V c := by
    have h1 : r.appLE V (r ⁻¹ᵁ V ⊓ Um) inf_le_left ≫
        x.appLE (r ⁻¹ᵁ V ⊓ Um) ((x ≫ r) ⁻¹ᵁ V) e = (x ≫ r).app V := by
      rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
    exact congrArg (fun φ => φ.hom c) h1
  change pb[x, r ⁻¹ᵁ V ⊓ Um, (x ≫ r) ⁻¹ᵁ V, e] D'.h = 0
  rw [hD', map_one, one_mul, map_neg, map_add, map_neg, key, hc]
  exact add_neg_cancel _

/-- **Uniqueness of the expansion where a marking meets the image of the first marking.** Two
forgotten-first-mark contractions of genus-zero prestable maps to the same target, with the
same image of the first marking, are isomorphic over a neighbourhood of every point where that
image meets another marking, compatibly with the first marking and with that marking. -/
theorem exists_iso_over_of_marks_meet {V S : Scheme.{u}} {q : V ⟶ S} {n : ℕ}
    {F F' : PrestableMap q (n + 1)} {G : PrestableMap q n}
    {r : F.curve.total ⟶ G.curve.total} {r' : F'.curve.total ⟶ G.curve.total}
    {hr : r ≫ G.curve.toBase = F.curve.toBase}
    {hr' : r' ≫ G.curve.toBase = F'.curve.toBase}
    (hfib : IsForgottenMarkFiberContraction F G 0 r hr)
    (hfib' : IsForgottenMarkFiberContraction F' G 0 r' hr')
    (hmarks : ∀ i : Fin n, F.curve.marking i.succ ≫ r = G.curve.marking i)
    (hmarks' : ∀ i : Fin n, F'.curve.marking i.succ ≫ r' = G.curve.marking i)
    (h00 : F.curve.marking 0 ≫ r = F'.curve.marking 0 ≫ r')
    (hF : Stack.GenusZero F.curve.toBase)
    (hF' : Stack.GenusZero F'.curve.toBase)
    (hG : Stack.GenusZero G.curve.toBase)
    (i : Fin n) (s₀ s₁ : S)
    (hs : G.curve.marking i s₀ = r (F.curve.marking 0 s₁)) :
    ∃ W : G.curve.total.Opens, IsAffineOpen W ∧ G.curve.marking i s₀ ∈ W ∧
      ∃ e : (r ⁻¹ᵁ W).toScheme ≅ (r' ⁻¹ᵁ W).toScheme,
        e.hom ≫ (r' ∣_ W) = (r ∣_ W) ∧
        (∀ ⦃Z : Scheme.{u}⦄ (z : Z ⟶ S) (a : Z ⟶ (r ⁻¹ᵁ W).toScheme),
          a ≫ (r ⁻¹ᵁ W).ι = z ≫ F.curve.marking 0 →
            a ≫ e.hom ≫ (r' ⁻¹ᵁ W).ι = z ≫ F'.curve.marking 0) ∧
        ∀ ⦃Z : Scheme.{u}⦄ (z : Z ⟶ S) (a : Z ⟶ (r ⁻¹ᵁ W).toScheme),
          a ≫ (r ⁻¹ᵁ W).ι = z ≫ F.curve.marking i.succ →
            a ≫ e.hom ≫ (r' ⁻¹ᵁ W).ι = z ≫ F'.curve.marking i.succ := by
  have : IsProper F.curve.toBase := F.curve.prestableFamily.toIsProper
  have : IsProper F'.curve.toBase := F'.curve.prestableFamily.toIsProper
  have : IsProper G.curve.toBase := G.curve.prestableFamily.toIsProper
  have : IsProper (r ≫ G.curve.toBase) := by rw [hr]; infer_instance
  have : IsProper (r' ≫ G.curve.toBase) := by rw [hr']; infer_instance
  have : IsProper r := IsProper.of_comp r G.curve.toBase
  have : IsProper r' := IsProper.of_comp r' G.curve.toBase
  have hsec : ∀ {m : ℕ} (H : PrestableMap q m) [IsProper H.curve.toBase] (j : Fin m),
      IsClosedImmersion (H.curve.marking j) := by
    intro m H _ j
    have : IsClosedImmersion (H.curve.marking j ≫ H.curve.toBase) := by
      rw [H.curve.marking_comp_toBase j]
      infer_instance
    exact IsClosedImmersion.of_comp (H.curve.marking j) H.curve.toBase
  have : IsClosedImmersion (F.curve.marking 0) := hsec F 0
  have : IsClosedImmersion (F'.curve.marking 0) := hsec F' 0
  have : IsClosedImmersion (F.curve.marking i.succ) := hsec F i.succ
  have : IsClosedImmersion (F'.curve.marking i.succ) := hsec F' i.succ
  have : IsClosedImmersion (G.curve.marking i) := hsec G i
  have : IsClosedImmersion (F.curve.marking i.succ ≫ r) := by
    rw [hmarks i]
    infer_instance
  have : IsClosedImmersion (F.curve.marking 0 ≫ r) := by
    have : IsClosedImmersion ((F.curve.marking 0 ≫ r) ≫ G.curve.toBase) := by
      rw [Category.assoc, hr, F.curve.marking_comp_toBase 0]
      infer_instance
    exact IsClosedImmersion.of_comp (F.curve.marking 0 ≫ r) G.curve.toBase
  have : IsClosedImmersion (F'.curve.marking 0 ≫ r') := h00 ▸ inferInstance
  have hxx : F.curve.marking i.succ ≫ r = F'.curve.marking i.succ ≫ r' := by
    rw [hmarks i, hmarks' i]
  let Um : F.curve.total.Opens := ⟨(Set.range (F.curve.marking 0))ᶜ,
    (F.curve.marking 0).isClosedEmbedding.isClosed_range.isOpen_compl⟩
  let Um' : F'.curve.total.Opens := ⟨(Set.range (F'.curve.marking 0))ᶜ,
    (F'.curve.marking 0).isClosedEmbedding.isClosed_range.isOpen_compl⟩
  have hUm : ∀ x, x ∈ Um ↔ x ∉ Set.range (F.curve.marking 0) := fun _ => Iff.rfl
  have hUm' : ∀ x, x ∈ Um' ↔ x ∉ Set.range (F'.curve.marking 0) := fun _ => Iff.rfl
  have hxUm : ∀ s, F.curve.marking i.succ s ∈ Um := fun s h =>
    Set.disjoint_left.mp (F.curve.pairwise_disjoint_range (Fin.succ_ne_zero i))
      (Set.mem_range_self s) h
  have hxUm' : ∀ s, F'.curve.marking i.succ s ∈ Um' := fun s h =>
    Set.disjoint_left.mp (F'.curve.pairwise_disjoint_range (Fin.succ_ne_zero i))
      (Set.mem_range_self s) h
  have : IsAffineHom (Um.ι ≫ r) := isAffineHom_compl_marking_of_contraction hfib hF Um hUm
  have : IsAffineHom (Um'.ι ≫ r') :=
    isAffineHom_compl_marking_of_contraction hfib' hF' Um' hUm'
  have hrW : ∀ W : G.curve.total.Opens, IsIso (r.app W) :=
    Stacks.AlgebraicGeometry.Scheme.isIso_app_of_isIso_unitToPushforwardUnit r
      (isIso_unitToPushforwardUnit_of_isForgottenMarkFiberContraction hfib hF hG)
  have hrW' : ∀ W : G.curve.total.Opens, IsIso (r'.app W) :=
    Stacks.AlgebraicGeometry.Scheme.isIso_app_of_isIso_unitToPushforwardUnit r'
      (isIso_unitToPushforwardUnit_of_isForgottenMarkFiberContraction hfib' hF' hG)
  have hprin : ∀ z : F.curve.total, ∃ N : F.curve.total.affineOpens,
      z ∈ N.1 ∧ ∃ e, (F.curve.marking i.succ).ker.ideal N = Ideal.span {e} := by
    intro z
    obtain ⟨σ, hσ⟩ := exists_markingSection_localFrame F.curve i.succ
    obtain ⟨N, g, -, hz, -, hker, -⟩ := hσ z
    exact ⟨N, hz, g, hker⟩
  have hprin' : ∀ z : F'.curve.total, ∃ N : F'.curve.total.affineOpens,
      z ∈ N.1 ∧ ∃ e, (F'.curve.marking i.succ).ker.ideal N = Ideal.span {e} := by
    intro z
    obtain ⟨σ, hσ⟩ := exists_markingSection_localFrame F'.curve i.succ
    obtain ⟨N, g, -, hz, -, hker, -⟩ := hσ z
    exact ⟨N, hz, g, hker⟩
  -- a common affine neighbourhood carrying both charts and a generator of the marking ideal
  set y := G.curve.marking i s₀ with hy
  obtain ⟨σG, hσG⟩ := exists_markingSection_localFrame G.curve i
  obtain ⟨U, g, -, hyU, hgreg, hgker, -⟩ := hσG y
  obtain ⟨A, hA, hyA, ⟨D⟩⟩ :=
    exists_poleData_of_isForgottenMarkFiberContraction hfib hF Um hUm y
  obtain ⟨A', hA', hyA', ⟨D'⟩⟩ :=
    exists_poleData_of_isForgottenMarkFiberContraction hfib' hF' Um' hUm' y
  obtain ⟨f, f', hff, hyf⟩ := exists_basicOpen_le_affine_inter hA hA' y ⟨hyA, hyA'⟩
  have hV1 : IsAffineOpen (G.curve.total.basicOpen f) := hA.basicOpen f
  obtain ⟨a, b, hab, hya⟩ := exists_basicOpen_le_affine_inter hV1 U.2 y ⟨hyf, hyU⟩
  have hD : Nonempty (PoleData r (F.curve.marking 0) Um (G.curve.total.basicOpen b)) := by
    obtain ⟨D1, -⟩ := D.exists_restrict_basicOpen f
    obtain ⟨D2, -⟩ := D1.exists_restrict_basicOpen a
    rw [← hab]
    exact ⟨D2⟩
  have hD' : Nonempty (PoleData r' (F'.curve.marking 0) Um' (G.curve.total.basicOpen b)) := by
    have h1 : Nonempty (PoleData r' (F'.curve.marking 0) Um' (G.curve.total.basicOpen f)) := by
      obtain ⟨D1, -⟩ := D'.exists_restrict_basicOpen f'
      rw [hff]
      exact ⟨D1⟩
    obtain ⟨D1⟩ := h1
    obtain ⟨D2, -⟩ := D1.exists_restrict_basicOpen a
    rw [← hab]
    exact ⟨D2⟩
  obtain ⟨D2⟩ := hD
  obtain ⟨D2'⟩ := hD'
  have hV : IsAffineOpen (G.curve.total.basicOpen b) := U.2.basicOpen b
  have hyV : y ∈ G.curve.total.basicOpen b := hab ▸ hya
  have hle : G.curve.total.basicOpen b ≤ U.1 := G.curve.total.basicOpen_le b
  have hreg : res[G.curve.total, hle] g ∈
      nonZeroDivisors Γ(G.curve.total, G.curve.total.basicOpen b) := by
    have := U.2.isLocalization_basicOpen b
    have hg0 : g ∈ nonZeroDivisors Γ(G.curve.total, U) :=
      mem_nonZeroDivisors_iff_right.mpr fun z hz => hgreg (by
        change g * z = g * 0
        rw [mul_comm, hz, mul_zero])
    exact IsLocalization.map_nonZeroDivisors_le (Submonoid.powers b)
      Γ(G.curve.total, G.curve.total.basicOpen b) ⟨g, hg0, rfl⟩
  have hgen : (F.curve.marking i.succ ≫ r).ker.ideal ⟨_, hV⟩ =
      Ideal.span {res[G.curve.total, hle] g} := by
    rw [hmarks i, ← (G.curve.marking i).ker.map_ideal (U := ⟨_, hV⟩) (V := U) hle, hgker,
      Ideal.map_span, Set.image_singleton]
    rfl
  obtain ⟨E, hE⟩ := exists_poleData_vanishing D2 hV hUm hrW (F.curve.marking i.succ) hxUm
  have : IsClosedImmersion (F'.curve.marking i.succ ≫ r') := hxx ▸ inferInstance
  obtain ⟨E', hE'⟩ := exists_poleData_vanishing D2' hV hUm' hrW' (F'.curve.marking i.succ) hxUm'
  have hxs : r (F.curve.marking i.succ s₀) = y := by
    change (F.curve.marking i.succ ≫ r) s₀ = y
    rw [hmarks i]
  obtain ⟨W, -, hW, hyW, e, he, hep, hex⟩ := E.exists_iso_of_mark E' hV hUm hUm' hrW hrW' h00
    (F.curve.marking i.succ) (F'.curve.marking i.succ) hxx hxUm hxUm' hE hE' hprin hprin'
    (res[G.curve.total, hle] g) hgen hreg s₀ s₁ (hxs.trans hs) (hxs.symm ▸ hyV)
  exact ⟨W, hW, hxs ▸ hyW, e, he, hep, hex⟩

/-- **Rigidity where a marking meets the image of the first marking.** For a forgotten-first-mark
contraction of a genus-zero prestable map, every point where the image of the first marking
meets the image of another marking has arbitrarily small affine neighbourhoods `W` in the target
over which every automorphism of the preimage which fixes the first marking and that marking is
the identity. -/
theorem exists_rigid_of_marks_meet {V S : Scheme.{u}} {q : V ⟶ S} {n : ℕ}
    {F : PrestableMap q (n + 1)} {G : PrestableMap q n}
    {r : F.curve.total ⟶ G.curve.total}
    {hr : r ≫ G.curve.toBase = F.curve.toBase}
    (hfib : IsForgottenMarkFiberContraction F G 0 r hr)
    (hmarks : ∀ i : Fin n, F.curve.marking i.succ ≫ r = G.curve.marking i)
    (hF : Stack.GenusZero F.curve.toBase) (hG : Stack.GenusZero G.curve.toBase)
    (i : Fin n) (s₀ s₁ : S)
    (hs : G.curve.marking i s₀ = r (F.curve.marking 0 s₁))
    (W₀ : G.curve.total.Opens) (hW₀ : G.curve.marking i s₀ ∈ W₀) :
    ∃ W : G.curve.total.Opens, W ≤ W₀ ∧ IsAffineOpen W ∧ G.curve.marking i s₀ ∈ W ∧
      ∀ σ : (r ⁻¹ᵁ W).toScheme ≅ (r ⁻¹ᵁ W).toScheme, σ.hom ≫ (r ∣_ W) = (r ∣_ W) →
        (∀ ⦃Z : Scheme.{u}⦄ (z : Z ⟶ S) (a : Z ⟶ (r ⁻¹ᵁ W).toScheme),
          a ≫ (r ⁻¹ᵁ W).ι = z ≫ F.curve.marking 0 →
            a ≫ σ.hom ≫ (r ⁻¹ᵁ W).ι = z ≫ F.curve.marking 0) →
        (∀ ⦃Z : Scheme.{u}⦄ (z : Z ⟶ S) (a : Z ⟶ (r ⁻¹ᵁ W).toScheme),
          a ≫ (r ⁻¹ᵁ W).ι = z ≫ F.curve.marking i.succ →
            a ≫ σ.hom ≫ (r ⁻¹ᵁ W).ι = z ≫ F.curve.marking i.succ) →
        σ.hom = 𝟙 _ := by
  have : IsProper F.curve.toBase := F.curve.prestableFamily.toIsProper
  have : IsProper G.curve.toBase := G.curve.prestableFamily.toIsProper
  have : IsProper (r ≫ G.curve.toBase) := by rw [hr]; infer_instance
  have : IsProper r := IsProper.of_comp r G.curve.toBase
  have hsec : ∀ {m : ℕ} (H : PrestableMap q m) [IsProper H.curve.toBase] (j : Fin m),
      IsClosedImmersion (H.curve.marking j) := by
    intro m H _ j
    have : IsClosedImmersion (H.curve.marking j ≫ H.curve.toBase) := by
      rw [H.curve.marking_comp_toBase j]
      infer_instance
    exact IsClosedImmersion.of_comp (H.curve.marking j) H.curve.toBase
  have : IsClosedImmersion (F.curve.marking 0) := hsec F 0
  have : IsClosedImmersion (F.curve.marking i.succ) := hsec F i.succ
  have : IsClosedImmersion (G.curve.marking i) := hsec G i
  have : IsClosedImmersion (F.curve.marking i.succ ≫ r) := by
    rw [hmarks i]
    infer_instance
  have : IsClosedImmersion (F.curve.marking 0 ≫ r) := by
    have : IsClosedImmersion ((F.curve.marking 0 ≫ r) ≫ G.curve.toBase) := by
      rw [Category.assoc, hr, F.curve.marking_comp_toBase 0]
      infer_instance
    exact IsClosedImmersion.of_comp (F.curve.marking 0 ≫ r) G.curve.toBase
  let Um : F.curve.total.Opens := ⟨(Set.range (F.curve.marking 0))ᶜ,
    (F.curve.marking 0).isClosedEmbedding.isClosed_range.isOpen_compl⟩
  have hUm : ∀ x, x ∈ Um ↔ x ∉ Set.range (F.curve.marking 0) := fun _ => Iff.rfl
  have hxUm : ∀ s, F.curve.marking i.succ s ∈ Um := fun s h =>
    Set.disjoint_left.mp (F.curve.pairwise_disjoint_range (Fin.succ_ne_zero i))
      (Set.mem_range_self s) h
  have : IsAffineHom (Um.ι ≫ r) := isAffineHom_compl_marking_of_contraction hfib hF Um hUm
  have hrW : ∀ W : G.curve.total.Opens, IsIso (r.app W) :=
    Stacks.AlgebraicGeometry.Scheme.isIso_app_of_isIso_unitToPushforwardUnit r
      (isIso_unitToPushforwardUnit_of_isForgottenMarkFiberContraction hfib hF hG)
  have hprin : ∀ z : F.curve.total, ∃ N : F.curve.total.affineOpens,
      z ∈ N.1 ∧ ∃ e, (F.curve.marking i.succ).ker.ideal N = Ideal.span {e} := by
    intro z
    obtain ⟨σ, hσ⟩ := exists_markingSection_localFrame F.curve i.succ
    obtain ⟨N, g, -, hz, -, hker, -⟩ := hσ z
    exact ⟨N, hz, g, hker⟩
  set y := G.curve.marking i s₀ with hy
  obtain ⟨σG, hσG⟩ := exists_markingSection_localFrame G.curve i
  obtain ⟨U, g, -, hyU, hgreg, hgker, -⟩ := hσG y
  obtain ⟨A, hA, hyA, ⟨D⟩⟩ :=
    exists_poleData_of_isForgottenMarkFiberContraction hfib hF Um hUm y
  obtain ⟨f, b, hfb, hyf⟩ := exists_basicOpen_le_affine_inter hA U.2 y ⟨hyA, hyU⟩
  have hD : Nonempty (PoleData r (F.curve.marking 0) Um (G.curve.total.basicOpen b)) := by
    obtain ⟨D1, -⟩ := D.exists_restrict_basicOpen f
    rw [← hfb]
    exact ⟨D1⟩
  obtain ⟨D2⟩ := hD
  have hV : IsAffineOpen (G.curve.total.basicOpen b) := U.2.basicOpen b
  have hyV : y ∈ G.curve.total.basicOpen b := hfb ▸ hyf
  have hle : G.curve.total.basicOpen b ≤ U.1 := G.curve.total.basicOpen_le b
  have hreg : res[G.curve.total, hle] g ∈
      nonZeroDivisors Γ(G.curve.total, G.curve.total.basicOpen b) := by
    have := U.2.isLocalization_basicOpen b
    have hg0 : g ∈ nonZeroDivisors Γ(G.curve.total, U) :=
      mem_nonZeroDivisors_iff_right.mpr fun z hz => hgreg (by
        change g * z = g * 0
        rw [mul_comm, hz, mul_zero])
    exact IsLocalization.map_nonZeroDivisors_le (Submonoid.powers b)
      Γ(G.curve.total, G.curve.total.basicOpen b) ⟨g, hg0, rfl⟩
  have hgen : (F.curve.marking i.succ ≫ r).ker.ideal ⟨_, hV⟩ =
      Ideal.span {res[G.curve.total, hle] g} := by
    rw [hmarks i, ← (G.curve.marking i).ker.map_ideal (U := ⟨_, hV⟩) (V := U) hle, hgker,
      Ideal.map_span, Set.image_singleton]
    rfl
  obtain ⟨E, hE⟩ := exists_poleData_vanishing D2 hV hUm hrW (F.curve.marking i.succ) hxUm
  have hxs : r (F.curve.marking i.succ s₀) = y := by
    change (F.curve.marking i.succ ≫ r) s₀ = y
    rw [hmarks i]
  obtain ⟨f0, w, hf0, hrel0, hyw⟩ := E.exists_relation_isUnit_of_mark hV hUm hrW
    (F.curve.marking i.succ) hxUm hE hprin (res[G.curve.total, hle] g) hgen hreg s₀ s₁
    (hxs.trans hs) (hxs.symm ▸ hyV)
  obtain ⟨c, hcW₀, hyc⟩ := hV.exists_basicOpen_le (V := W₀) ⟨y, hW₀⟩ hyV
  have hWV : G.curve.total.basicOpen (w * c) ≤ G.curve.total.basicOpen b :=
    G.curve.total.basicOpen_le (w * c)
  have hW : IsAffineOpen (G.curve.total.basicOpen (w * c)) := hV.basicOpen (w * c)
  have hyW : y ∈ G.curve.total.basicOpen (w * c) := by
    rw [Scheme.basicOpen_mul]
    exact ⟨hxs ▸ hyw, hyc⟩
  refine ⟨G.curve.total.basicOpen (w * c), ?_, hW, hyW, ?_⟩
  · rw [Scheme.basicOpen_mul]
    exact inf_le_right.trans hcW₀
  intro σ hσ hσp hσx
  obtain ⟨E', hE'⟩ := E.exists_restrict_basicOpen (w * c)
  have hunit : IsUnit (res[G.curve.total, hWV] (w * c)) :=
    G.curve.total.toRingedSpace.isUnit_res_basicOpen (w * c)
  rw [map_mul] at hunit
  have hwU : IsUnit (res[G.curve.total, hWV] w) := isUnit_of_mul_isUnit_left hunit
  have hmX : r ⁻¹ᵁ G.curve.total.basicOpen (w * c) ⊓ Um ≤
      r ⁻¹ᵁ G.curve.total.basicOpen b ⊓ Um :=
    inf_le_inf_right Um (r.preimage_mono hWV)
  have hxE' : ∀ e : (F.curve.marking i.succ ≫ r) ⁻¹ᵁ G.curve.total.basicOpen (w * c) ≤
      F.curve.marking i.succ ⁻¹ᵁ (r ⁻¹ᵁ G.curve.total.basicOpen (w * c) ⊓ Um),
      (F.curve.marking i.succ).appLE (r ⁻¹ᵁ G.curve.total.basicOpen (w * c) ⊓ Um)
        ((F.curve.marking i.succ ≫ r) ⁻¹ᵁ G.curve.total.basicOpen (w * c)) e E'.h = 0 :=
    fun e => by
      rw [hE']
      exact vanish_restrict hxUm hWV hmX E.h hE e
  have hGreg : res[G.curve.total, hWV] (res[G.curve.total, hle] g) ∈
      nonZeroDivisors Γ(G.curve.total, G.curve.total.basicOpen (w * c)) := by
    have := hV.isLocalization_basicOpen (w * c)
    exact IsLocalization.map_nonZeroDivisors_le (Submonoid.powers (w * c))
      Γ(G.curve.total, G.curve.total.basicOpen (w * c)) ⟨res[G.curve.total, hle] g, hreg, rfl⟩
  have hgW : (F.curve.marking i.succ ≫ r).ker.ideal ⟨_, hW⟩ =
      Ideal.span {res[G.curve.total, hWV] (res[G.curve.total, hle] g)} := by
    rw [← (F.curve.marking i.succ ≫ r).ker.map_ideal (U := ⟨_, hW⟩) (V := ⟨_, hV⟩) hWV, hgen,
      Ideal.map_span, Set.image_singleton]
    rfl
  have hrel : pb[r, G.curve.total.basicOpen (w * c),
        r ⁻¹ᵁ G.curve.total.basicOpen (w * c) ⊓ Um, inf_le_left]
        (res[G.curve.total, hWV] f0) * E'.h =
      pb[r, G.curve.total.basicOpen (w * c),
        r ⁻¹ᵁ G.curve.total.basicOpen (w * c) ⊓ Um, inf_le_left]
        (res[G.curve.total, hWV] w * res[G.curve.total, hWV] (res[G.curve.total, hle] g)) := by
    rw [hE', ← map_mul (res[G.curve.total, hWV])]
    exact relation_restrict hWV hmX E.h f0 (w * res[G.curve.total, hle] g) hrel0
  exact E'.hom_eq_id_of_mark hW hUm hrW (F.curve.marking i.succ) hxUm hxE' _ hgW hGreg
    (res[G.curve.total, hWV] f0) (res[G.curve.total, hWV] w) hwU hrel σ hσ hσp hσx

end HodgeAtoms
