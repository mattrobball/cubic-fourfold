module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_L1c_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_L1c_generate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_L3_pole
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_pole_data
import StacksFrontier.AlgebraicGeometry.AmpleThickeningAscent.LocalGenerator
import StacksFrontier.AlgebraicGeometry.Divisors.FittingIdeals.Basic
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierWeilDivisor

public section

open CategoryTheory AlgebraicGeometry Limits Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- **Pole chart data from the first marking.** Given a genus-zero pointed prestable family,
its canonical marking section and a basis of the pushforward of the marking line bundle whose
first vector is that section, there is an open `W` where the second basis vector generates the
line bundle and a reciprocal function `u` on `W`: `W` covers everything except the complement
`Um` of the marking, `u` has zero locus the marking and reciprocal `f`, and `u` is a
non-zero-divisor. -/
theorem exists_pole_chart_data {S : Scheme.{u}} {n : ℕ}
    (Q : PointedPrestableFamily S n) (i : Fin n)
    (σ : Γ((markingSectionLineBundle Q i).obj, ⊤))
    (hσ : ∀ x : Q.total,
      ∃ (U : Q.total.affineOpens) (g : Γ(Q.total, U))
        (e : Γ((markingSectionLineBundle Q i).obj, U)),
        x ∈ (U : Q.total.Opens) ∧ IsSMulRegular Γ(Q.total, U) g ∧
        (Q.marking i).ker.ideal U = Ideal.span {g} ∧
        (markingSectionLineBundle Q i).obj.presheaf.map (homOfLE le_top).op σ = g • e ∧
        ∀ (W : Q.total.Opens) (h : W ≤ (U : Q.total.Opens))
          (s : Γ((markingSectionLineBundle Q i).obj, W)),
          ∃! a : Γ(Q.total, W),
            s = a • (markingSectionLineBundle Q i).obj.presheaf.map (homOfLE h).op e)
    (B : S.Opens) (hB : IsAffineOpen B)
    (b : Module.Basis (Fin 2) Γ(S, B)
      Γ((Scheme.Modules.pushforward Q.toBase).obj (markingSectionLineBundle Q i).obj, B))
    (hb0 : (show Γ((markingSectionLineBundle Q i).obj, Q.toBase ⁻¹ᵁ B) from b 0) =
      (markingSectionLineBundle Q i).obj.presheaf.map
        (homOfLE (le_top : Q.toBase ⁻¹ᵁ B ≤ ⊤)).op σ)
    (hgenus : Stack.GenusZero Q.toBase)
    (Um : Q.total.Opens) (hUm : ∀ x, x ∈ Um ↔ x ∉ Set.range (Q.marking i)) :
    ∃ (W : Q.total.Opens) (u : Γ(Q.total, W))
      (f : Γ(Q.total, Q.toBase ⁻¹ᵁ B ⊓ Um)),
      W ≤ Q.toBase ⁻¹ᵁ B ∧
      (Q.total.presheaf.map (homOfLE (inf_le_left : (Q.toBase ⁻¹ᵁ B ⊓ Um) ⊓ W ≤
          Q.toBase ⁻¹ᵁ B ⊓ Um)).op f *
        Q.total.presheaf.map
          (homOfLE (inf_le_right : (Q.toBase ⁻¹ᵁ B ⊓ Um) ⊓ W ≤ W)).op u = 1) ∧
      (∀ z : Q.total, z ∈ Set.range (Q.marking i) → z ∈ Q.toBase ⁻¹ᵁ B →
        ∃ (N : Q.total.affineOpens) (hN : (N : Q.total.Opens) ≤ W),
          z ∈ (N : Q.total.Opens) ∧
          (Q.marking i).ker.ideal N =
            Ideal.span {Q.total.presheaf.map (homOfLE hN).op u}) ∧
      Q.total.basicOpen u = W ⊓ Um ∧
      Q.total.basicOpen f = W ⊓ Um ∧
      (∀ (T : Q.total.Opens) (hT : T ≤ W) (a : Γ(Q.total, T)),
        a * Q.total.presheaf.map (homOfLE hT).op u = 0 → a = 0) := by
  let L : Q.total.Modules := (markingSectionLineBundle Q i).obj
  obtain ⟨⟨hfree, -⟩, -, hepi⟩ := pushforward_markingSectionLineBundle Q i hgenus
  have : Epi ((Scheme.Modules.pullbackPushforwardAdjunction Q.toBase).counit.app L) := hepi
  have : ((Scheme.Modules.pushforward Q.toBase).obj L).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_of_isFiniteLocallyFree _ hfree
  set P : Q.total.Opens := Q.toBase ⁻¹ᵁ B with hP
  let h : Γ(L, P) := b 1
  -- `h` generates the line bundle along the marking
  let Frame : Q.total.Opens → Prop := fun O => ∃ hO : O ≤ P,
    ∀ (O' : Q.total.Opens) (hO' : O' ≤ O) (s : Γ(L, O')),
      ∃! c : Γ(Q.total, O'), s = c • L.presheaf.map (homOfLE (hO'.trans hO)).op h
  have hmarkframe : ∀ z : Q.total, z ∈ Set.range (Q.marking i) → z ∈ P →
      ∃ O : Q.total.Opens, z ∈ O ∧ Frame O := by
    rintro z ⟨s0, hz⟩ hzP
    obtain ⟨k, O, hOP, hzO, hfr⟩ := exists_basis_section_generates Q.toBase L hB b z hzP
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    swap
    · exact ⟨O, hzO, hOP, hfr⟩
    exfalso
    obtain ⟨U, gU, e, hzU, -, hIg, hσg, hframe⟩ := hσ z
    obtain ⟨c, hc, hzN⟩ := U.2.exists_basicOpen_le (V := (U : Q.total.Opens) ⊓ O)
      ⟨z, hzU, hzO⟩ hzU
    set N := Q.total.basicOpen c with hN
    have hNU : N ≤ (U : Q.total.Opens) := hc.trans inf_le_left
    have hNO : N ≤ O := hc.trans inf_le_right
    have hNP : N ≤ P := hNO.trans hOP
    set gN : Γ(Q.total, N) := Q.total.presheaf.map (homOfLE hNU).op gU with hgN
    set eN : Γ(L, N) := L.presheaf.map (homOfLE hNU).op e with heN
    have hσN : L.presheaf.map (homOfLE (le_top : N ≤ ⊤)).op σ = gN • eN := by
      have h1 := congrArg (L.presheaf.map (homOfLE hNU).op) hσg
      rw [Scheme.Modules.map_smul, ← ConcreteCategory.comp_apply, ← Functor.map_comp] at h1
      exact h1
    have hb0N : L.presheaf.map (homOfLE hNP).op (show Γ(L, P) from b 0) =
        L.presheaf.map (homOfLE (le_top : N ≤ ⊤)).op σ := by
      have h1 := congrArg (L.presheaf.map (homOfLE hNP).op) hb0
      rw [← ConcreteCategory.comp_apply (L.presheaf.map (homOfLE (le_top : P ≤ ⊤)).op),
        ← Functor.map_comp] at h1
      exact h1
    obtain ⟨c1, hc1, -⟩ := hfr N hNO eN
    have hc1' : eN = (c1 * gN) • eN := by
      rw [mul_smul, ← hσN, ← hb0N]
      exact hc1
    have hunit : IsUnit gN := by
      obtain ⟨d, -, huniq⟩ := hframe N hNU eN
      have e1 : (1 : Γ(Q.total, N)) = d := huniq _ (by exact (one_smul _ _).symm)
      have e2 : c1 * gN = d := huniq _ hc1'
      exact IsUnit.of_mul_eq_one_right c1 (e2.trans e1.symm)
    have hgker : gN ∈ (Q.marking i).ker.ideal (Q.total.affineBasicOpen c) := by
      have h1 := (Q.marking i).ker.map_ideal_basicOpen U c
      rw [hIg, Ideal.map_span, Set.image_singleton] at h1
      rw [← h1]
      exact Ideal.mem_span_singleton_self _
    rw [Scheme.Hom.ker_apply] at hgker
    have h0 : (Q.marking i).app N gN = 0 := hgker
    have : Nonempty ((Q.marking i) ⁻¹ᵁ N) := ⟨⟨s0, by
      show Q.marking i s0 ∈ N
      rw [hz]; exact hzN⟩⟩
    exact (hunit.map ((Q.marking i).app N).hom).ne_zero h0
  -- the local generators, the ratio `u = σ / h` and the function `f = h / σ`
  let I := {O : Q.total.Opens // Frame O}
  let W : Q.total.Opens := ⨆ O : I, O.1
  have hWP : W ≤ P := iSup_le fun O => O.2.1
  have huO : ∀ O : I, ∃ c : Γ(Q.total, O.1),
      L.presheaf.map (homOfLE (le_top : O.1 ≤ ⊤)).op σ =
        c • L.presheaf.map (homOfLE O.2.1).op h := by
    intro O
    obtain ⟨hO, hfr⟩ := O.2
    obtain ⟨c, hc, -⟩ := hfr O.1 le_rfl (L.presheaf.map (homOfLE (le_top : O.1 ≤ ⊤)).op σ)
    exact ⟨c, hc⟩
  choose uO huO using huO
  have hresu : ∀ (O : I) (Z : Q.total.Opens) (hZ : Z ≤ O.1),
      L.presheaf.map (homOfLE (le_top : Z ≤ ⊤)).op σ =
        Q.total.presheaf.map (homOfLE hZ).op (uO O) •
          L.presheaf.map (homOfLE (hZ.trans O.2.1)).op h := by
    intro O Z hZ
    have h1 := congrArg (L.presheaf.map (homOfLE hZ).op) (huO O)
    rw [Scheme.Modules.map_smul, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
      ← ConcreteCategory.comp_apply, ← Functor.map_comp] at h1
    exact h1
  have huniqZ : ∀ (O : I) (Z : Q.total.Opens) (hZ : Z ≤ O.1) (c d : Γ(Q.total, Z)),
      c • L.presheaf.map (homOfLE (hZ.trans O.2.1)).op h =
        d • L.presheaf.map (homOfLE (hZ.trans O.2.1)).op h → c = d := by
    intro O Z hZ c d hcd
    obtain ⟨hO, hfr⟩ := O.2
    obtain ⟨m, -, hm⟩ := hfr Z hZ (c • L.presheaf.map (homOfLE (hZ.trans hO)).op h)
    exact (hm c rfl).trans (hm d hcd).symm
  have hcompat : TopCat.Presheaf.IsCompatible Q.total.presheaf (fun O : I => O.1) uO := by
    intro O O'
    refine huniqZ O (O.1 ⊓ O'.1) inf_le_left _ _ ?_
    exact (hresu O _ inf_le_left).symm.trans (hresu O' _ inf_le_right)
  obtain ⟨u0, hu0, -⟩ := TopCat.Sheaf.existsUnique_gluing' Q.total.sheaf (fun O : I => O.1)
    W (fun O => homOfLE (le_iSup (fun O : I => O.1) O)) le_rfl uO hcompat
  let uW : Γ(Q.total, W) := u0
  have huW : ∀ O : I, Q.total.presheaf.map
      (homOfLE (le_iSup (fun O : I => O.1) O)).op uW = uO O := hu0
  set D : Q.total.Opens := P ⊓ Um with hD
  have hDP : D ≤ P := inf_le_left
  have hiso : ∀ Z : Q.total.Opens, IsIso ((𝟙 Q.total : _ ⟶ _).app Z) := fun Z => by
    rw [Scheme.Hom.id_app]
    exact inferInstanceAs (IsIso (𝟙 (Q.total.presheaf.obj (op Z))))
  have hδD : (Q.marking i).app D (1 : Γ(Q.total, D)) = 0 := by
    have hbot : (Q.marking i) ⁻¹ᵁ D = ⊥ := by
      rw [eq_bot_iff]
      intro z hz
      exact absurd ⟨z, rfl⟩ ((hUm _).mp hz.2)
    have : Subsingleton Γ(S, (Q.marking i) ⁻¹ᵁ D) := by
      rw [hbot]
      exact CommRingCat.subsingleton_of_isTerminal (S.sheaf.isTerminalOfEmpty)
    exact Subsingleton.elim _ _
  obtain ⟨f0, hf0, -⟩ := existsUnique_smul_markingSection_of_comp_eq Q i (𝟙 _) hiso
    (Q.marking i) (Category.comp_id _) σ hσ D 1 hδD (L.presheaf.map (homOfLE hDP).op h)
  set f : Γ(Q.total, D) := f0 with hf
  have hfσ : L.presheaf.map (homOfLE hDP).op h =
      f • L.presheaf.map (homOfLE (le_top : D ≤ ⊤)).op σ := by
    have h1 : (𝟙 Q.total : _ ⟶ _).app D (1 : Γ(Q.total, D)) =
        (1 : Γ(Q.total, D)) := map_one _
    have h2 : (𝟙 Q.total : _ ⟶ _).app D f0 = f := by
      rw [Scheme.Hom.id_app]
      rfl
    rw [h1, h2] at hf0
    exact (one_smul Γ(Q.total, D) _).symm.trans hf0
  have huf : Q.total.presheaf.map (homOfLE (inf_le_left : D ⊓ W ≤ D)).op f *
      Q.total.presheaf.map (homOfLE (inf_le_right : D ⊓ W ≤ W)).op uW = 1 := by
    let Z : I → Q.total.Opens := fun O => (D ⊓ W) ⊓ O.1
    have hZ : ∀ O : I, Z O ≤ D ⊓ W := fun O => inf_le_left
    have hcov : D ⊓ W ≤ iSup Z := by
      intro z hz
      obtain ⟨O, hO⟩ := Opens.mem_iSup.mp hz.2
      exact Opens.mem_iSup.mpr ⟨O, hz, hO⟩
    refine TopCat.Sheaf.eq_of_locally_eq' Q.total.sheaf Z (D ⊓ W)
      (fun O => homOfLE (hZ O)) hcov _ _ fun O => ?_
    change Q.total.presheaf.map (homOfLE (hZ O)).op _ =
      Q.total.presheaf.map (homOfLE (hZ O)).op 1
    rw [map_mul, map_one]
    have hZD : Z O ≤ D := (hZ O).trans inf_le_left
    have hZW : Z O ≤ W := (hZ O).trans inf_le_right
    have hZO : Z O ≤ O.1 := inf_le_right
    have e1 : Q.total.presheaf.map (homOfLE (hZ O)).op
        (Q.total.presheaf.map (homOfLE (inf_le_right : D ⊓ W ≤ W)).op uW) =
        Q.total.presheaf.map (homOfLE hZO).op (uO O) := by
      rw [← huW O, ← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← Functor.map_comp,
        ← Functor.map_comp]
      rfl
    have e2 : Q.total.presheaf.map (homOfLE (hZ O)).op
        (Q.total.presheaf.map (homOfLE (inf_le_left : D ⊓ W ≤ D)).op f) =
        Q.total.presheaf.map (homOfLE hZD).op f := by
      rw [← CommRingCat.comp_apply, ← Functor.map_comp]
      rfl
    rw [e1, e2]
    refine huniqZ O (Z O) hZO _ _ ?_
    rw [one_smul, mul_smul, ← hresu O (Z O) hZO]
    have h1 := congrArg (L.presheaf.map (homOfLE hZD).op) hfσ
    rw [Scheme.Modules.map_smul, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
      ← ConcreteCategory.comp_apply, ← Functor.map_comp] at h1
    exact h1.symm
  have hSP : ∀ z : Q.total, z ∈ Set.range (Q.marking i) → z ∈ P →
      ∃ (N : Q.total.affineOpens) (hN : (N : Q.total.Opens) ≤ W),
        z ∈ (N : Q.total.Opens) ∧
        (Q.marking i).ker.ideal N =
          Ideal.span {Q.total.presheaf.map (homOfLE hN).op uW} := by
    intro z hzm hzP
    obtain ⟨O, hzO, hO⟩ := hmarkframe z hzm hzP
    obtain ⟨U, gU, e, hzU, -, hIg, hσg, hframe⟩ := hσ z
    obtain ⟨c, hc, hzN⟩ := U.2.exists_basicOpen_le (V := (U : Q.total.Opens) ⊓ O)
      ⟨z, hzU, hzO⟩ hzU
    set N := Q.total.basicOpen c with hN
    have hNU : N ≤ (U : Q.total.Opens) := hc.trans inf_le_left
    have hNO : N ≤ O := hc.trans inf_le_right
    have hNW : N ≤ W := hNO.trans (le_iSup (fun O : I => O.1) ⟨O, hO⟩)
    refine ⟨Q.total.affineBasicOpen c, hNW, hzN, ?_⟩
    set gN : Γ(Q.total, N) := Q.total.presheaf.map (homOfLE hNU).op gU with hgN
    set eN : Γ(L, N) := L.presheaf.map (homOfLE hNU).op e with heN
    have hσN : L.presheaf.map (homOfLE (le_top : N ≤ ⊤)).op σ = gN • eN := by
      have h1 := congrArg (L.presheaf.map (homOfLE hNU).op) hσg
      rw [Scheme.Modules.map_smul, ← ConcreteCategory.comp_apply, ← Functor.map_comp] at h1
      exact h1
    set uN : Γ(Q.total, N) := Q.total.presheaf.map (homOfLE hNW).op uW with huN
    have huN' : uN = Q.total.presheaf.map (homOfLE hNO).op (uO ⟨O, hO⟩) := by
      rw [huN, ← huW ⟨O, hO⟩, ← CommRingCat.comp_apply, ← Functor.map_comp]
      rfl
    have hσu : L.presheaf.map (homOfLE (le_top : N ≤ ⊤)).op σ =
        uN • L.presheaf.map (homOfLE (hNO.trans hO.1)).op h := by
      rw [huN']
      exact hresu ⟨O, hO⟩ N hNO
    obtain ⟨hOP, hfr⟩ := hO
    obtain ⟨c1, hc1, -⟩ := hfr N hNO eN
    obtain ⟨c2, hc2, -⟩ := hframe N hNU (L.presheaf.map (homOfLE (hNO.trans hOP)).op h)
    have hunit : IsUnit c1 := by
      obtain ⟨d, -, huniq⟩ := hframe N hNU eN
      have e1 : (1 : Γ(Q.total, N)) = d := huniq _ (by exact (one_smul _ _).symm)
      have e2 : c1 * c2 = d := huniq _ (by
        show eN = (c1 * c2) • eN
        rw [mul_smul, ← hc2]
        exact hc1)
      exact IsUnit.of_mul_eq_one c2 (e2.trans e1.symm)
    have hug : uN = gN * c1 := by
      obtain ⟨m, -, hm⟩ := hfr N hNO (L.presheaf.map (homOfLE (le_top : N ≤ ⊤)).op σ)
      refine (hm uN hσu).trans (hm (gN * c1) ?_).symm
      show L.presheaf.map (homOfLE (le_top : N ≤ ⊤)).op σ =
        (gN * c1) • L.presheaf.map (homOfLE (hNO.trans hOP)).op h
      rw [mul_smul, ← hc1]
      exact hσN
    have h1 := (Q.marking i).ker.map_ideal_basicOpen U c
    rw [hIg, Ideal.map_span, Set.image_singleton] at h1
    refine h1.symm.trans ?_
    change Ideal.span {gN} = Ideal.span {uN}
    rw [hug]
    exact (Ideal.span_singleton_mul_right_unit hunit gN).symm
  -- the relation `σ = u · h` on `W`
  have hσrel : L.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op σ =
      uW • L.presheaf.map (homOfLE hWP).op h := by
    refine Stacks.AmpleThickeningAscent.modules_eq_of_locally_eq L (fun O : I => O.1) W
      (fun O : I => homOfLE (le_iSup (fun O : I => O.1) O)) le_rfl _ _ ?_
    intro O
    have h1 : L.presheaf.map (homOfLE (le_iSup (fun O : I => O.1) O)).op
        (L.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op σ) =
        L.presheaf.map (homOfLE (le_top : O.1 ≤ ⊤)).op σ := by
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
      rfl
    have h2 : L.presheaf.map (homOfLE (le_iSup (fun O : I => O.1) O)).op
        (uW • L.presheaf.map (homOfLE hWP).op h) =
        Q.total.presheaf.map (homOfLE (le_iSup (fun O : I => O.1) O)).op uW •
          L.presheaf.map (homOfLE O.2.1).op h := by
      rw [Scheme.Modules.map_smul]
      congr 1
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
      rfl
    rw [h1, h2, huW O]
    exact huO O
  have hregular : ∀ (T : Q.total.Opens) (hT : T ≤ W) (a : Γ(Q.total, T)),
      a * Q.total.presheaf.map (homOfLE hT).op uW = 0 → a = 0 := by
    intro T hT a ha
    refine eq_zero_of_smul_markingSection_eq_zero Q i σ hσ T a ?_
    have h1 := congrArg (L.presheaf.map (homOfLE hT).op) hσrel
    have hl : L.presheaf.map (homOfLE hT).op
        (L.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op σ) =
        L.presheaf.map (homOfLE (le_top : T ≤ ⊤)).op σ := by
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
      rfl
    have hm : L.presheaf.map (homOfLE hT).op
        (uW • L.presheaf.map (homOfLE hWP).op h) =
        Q.total.presheaf.map (homOfLE hT).op uW •
          L.presheaf.map (homOfLE (hT.trans hWP)).op h := by
      rw [Scheme.Modules.map_smul]
      congr 1
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
      rfl
    rw [hl, hm] at h1
    have hmul : a • L.presheaf.map (homOfLE (le_top : T ≤ ⊤)).op σ =
        (a * Q.total.presheaf.map (homOfLE hT).op uW) •
          L.presheaf.map (homOfLE (hT.trans hWP)).op h := by
      rw [h1, ← mul_smul]
    rw [hmul, ha, zero_smul]
  have hmcl : IsClosedImmersion (Q.marking i) := by
    have : IsProper Q.toBase := Q.prestableFamily.toIsProper
    have : IsClosedImmersion (Q.marking i ≫ Q.toBase) := by
      rw [Q.marking_comp_toBase i]; infer_instance
    exact IsClosedImmersion.of_comp (Q.marking i) Q.toBase
  have hsupp : ∀ y : Q.total, y ∈ ((Q.marking i).ker).support ↔ y ∈ Set.range (Q.marking i) := by
    intro y
    change y ∈ (↑((Q.marking i).ker).support : Set Q.total) ↔ _
    rw [Scheme.Hom.support_ker, hmcl.isClosedEmbedding.isClosed_range.closure_eq]
  have hbasic_u : Q.total.basicOpen uW = W ⊓ Um := by
    apply le_antisymm
    · intro x hx
      have hxW : x ∈ W := Q.total.basicOpen_le uW hx
      refine ⟨hxW, ?_⟩
      by_contra hxUm
      have hxr : x ∈ Set.range (Q.marking i) := by
        by_contra h
        exact hxUm ((hUm x).mpr h)
      obtain ⟨N, hN, hxN, hker⟩ := hSP x hxr (hWP hxW)
      have hunit : IsUnit ((Q.total.presheaf.germ W x hxW).hom uW) :=
        (Q.total.mem_basicOpen uW x hxW).mp hx
      have hunitN : IsUnit ((Q.total.presheaf.germ N x hxN).hom
          (Q.total.presheaf.map (homOfLE hN).op uW)) := by
        rw [TopCat.Presheaf.germ_res_apply Q.total.presheaf (homOfLE hN) x hxN uW]
        exact hunit
      have htop : Stacks.AlgebraicGeometry.IdealSheafData.stalk (Q.marking i).ker x = ⊤ := by
        rw [Stacks.AlgebraicGeometry.IdealSheafData.stalk_eq_span_germ_of_ideal_eq_span hxN hker]
        rw [Ideal.eq_top_iff_one, Ideal.mem_span_singleton']
        obtain ⟨u, hu⟩ := hunitN
        refine ⟨↑u⁻¹, ?_⟩
        rw [← hu]
        simp
      have hnot : x ∉ ((Q.marking i).ker).support :=
        (Stacks.AlgebraicGeometry.IdealSheafData.stalk_eq_top_iff_notMem_support _ x).mp htop
      exact hnot ((hsupp x).mpr hxr)
    · intro x hx
      rcases hx with ⟨hxW, hxUm⟩
      have hxP : x ∈ P := hWP hxW
      have hxD : x ∈ P ⊓ Um := ⟨hxP, hxUm⟩
      have hxI : x ∈ (P ⊓ Um) ⊓ W := ⟨hxD, hxW⟩
      have hprod : (Q.total.presheaf.germ (P ⊓ Um) x hxD).hom f *
          (Q.total.presheaf.germ W x hxW).hom uW = 1 := by
        have h1 := congrArg (fun s => (Q.total.presheaf.germ ((P ⊓ Um) ⊓ W) x hxI).hom s) huf
        change (Q.total.presheaf.germ ((P ⊓ Um) ⊓ W) x hxI).hom
          (Q.total.presheaf.map (homOfLE (inf_le_left : (P ⊓ Um) ⊓ W ≤ P ⊓ Um)).op f *
            Q.total.presheaf.map (homOfLE (inf_le_right : (P ⊓ Um) ⊓ W ≤ W)).op uW) =
          (Q.total.presheaf.germ ((P ⊓ Um) ⊓ W) x hxI).hom 1 at h1
        rw [map_mul, map_one] at h1
        rw [TopCat.Presheaf.germ_res_apply Q.total.presheaf (homOfLE inf_le_left) x hxI f,
          TopCat.Presheaf.germ_res_apply Q.total.presheaf (homOfLE inf_le_right) x hxI uW] at h1
        exact h1
      have hunitW : IsUnit ((Q.total.presheaf.germ W x hxW).hom uW) :=
        IsUnit.of_mul_eq_one_right ((Q.total.presheaf.germ (P ⊓ Um) x hxD).hom f) hprod
      exact (Q.total.mem_basicOpen uW x hxW).mpr hunitW
  have hbasic_f : Q.total.basicOpen f = W ⊓ Um := by
    apply le_antisymm
    · intro x hx
      have hxD : x ∈ P ⊓ Um := Q.total.basicOpen_le f hx
      have hxUm : x ∈ Um := hxD.2
      have hunitf : IsUnit ((Q.total.presheaf.germ (P ⊓ Um) x hxD).hom f) :=
        (Q.total.mem_basicOpen f x hxD).mp hx
      refine ⟨?_, hxUm⟩
      by_contra hxW
      obtain ⟨U, g, e, hxU, hgreg, hIg, hσg, hframe⟩ := hσ x
      have hxBg : x ∈ Q.total.basicOpen g := by
        rw [Q.total.mem_basicOpen g x hxU]
        have hxr_not : x ∉ Set.range (Q.marking i) := (hUm x).mp hxUm
        have hxsup_not : x ∉ ((Q.marking i).ker).support :=
          fun h => hxr_not ((hsupp x).mp h)
        have htop : Stacks.AlgebraicGeometry.IdealSheafData.stalk (Q.marking i).ker x = ⊤ :=
          (Stacks.AlgebraicGeometry.IdealSheafData.stalk_eq_top_iff_notMem_support _ x).mpr
            hxsup_not
        have hspan : Ideal.span {(Q.total.presheaf.germ U x hxU).hom g} = ⊤ := by
          rw [← Stacks.AlgebraicGeometry.IdealSheafData.stalk_eq_span_germ_of_ideal_eq_span hxU hIg]
          exact htop
        obtain ⟨a, ha⟩ :=
          Ideal.mem_span_singleton'.mp (show (1 : _) ∈ Ideal.span {(Q.total.presheaf.germ U x hxU).hom g} by
            rw [hspan]; trivial)
        have hcomm : (Q.total.presheaf.germ U x hxU).hom g * a = 1 := by
          rw [mul_comm]; exact ha
        exact IsUnit.of_mul_eq_one a hcomm
      obtain ⟨N, hNaff, hxN, hNO⟩ :=
        (Opens.isBasis_iff_nbhd.mp Q.total.isBasis_affineOpens)
          (show x ∈ Q.total.basicOpen f ⊓ Q.total.basicOpen g from ⟨hx, hxBg⟩)
      have hNOle : N ≤ Q.total.basicOpen f ⊓ Q.total.basicOpen g := hNO
      have hNO1 : N ≤ Q.total.basicOpen f := hNOle.trans inf_le_left
      have hNO2 : N ≤ Q.total.basicOpen g := hNOle.trans inf_le_right
      have hNP : N ≤ P := (hNO1.trans (Q.total.basicOpen_le f)).trans (inf_le_left : P ⊓ Um ≤ P)
      have hNU : N ≤ (U : Q.total.Opens) := hNO2.trans (Q.total.basicOpen_le g)
      have hfNunit : IsUnit (Q.total.presheaf.map
          (homOfLE (hNO1.trans (Q.total.basicOpen_le f))).op f) :=
        Scheme.isUnit_res_of_le_basicOpen Q.total f hNO1
      have hgNunit : IsUnit (Q.total.presheaf.map
          (homOfLE (hNO2.trans (Q.total.basicOpen_le g))).op g) :=
        Scheme.isUnit_res_of_le_basicOpen Q.total g hNO2
      let fN : Γ(Q.total, N) := Q.total.presheaf.map
        (homOfLE (hNO1.trans (Q.total.basicOpen_le f))).op f
      let gN : Γ(Q.total, N) := Q.total.presheaf.map
        (homOfLE (hNO2.trans (Q.total.basicOpen_le g))).op g
      let eN : Γ(L, N) := L.presheaf.map (homOfLE hNU).op e
      have hσN : L.presheaf.map (homOfLE (le_top : N ≤ ⊤)).op σ = gN • eN := by
        have h1 := congrArg (L.presheaf.map (homOfLE hNU).op) hσg
        rw [Scheme.Modules.map_smul, ← ConcreteCategory.comp_apply, ← Functor.map_comp] at h1
        exact h1
      have hfσN : L.presheaf.map (homOfLE hNP).op h =
          fN • L.presheaf.map (homOfLE (le_top : N ≤ ⊤)).op σ := by
        have hND : N ≤ P ⊓ Um := hNO1.trans (Q.total.basicOpen_le f)
        have h1 := congrArg (L.presheaf.map (homOfLE hND).op) hfσ
        rw [Scheme.Modules.map_smul] at h1
        have hcompL : L.presheaf.map (homOfLE hND).op
            (L.presheaf.map (homOfLE hDP).op h) =
            L.presheaf.map (homOfLE hNP).op h := by
          rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
          congr 1
        have hcompσ : L.presheaf.map (homOfLE hND).op
            (L.presheaf.map (homOfLE (le_top : P ⊓ Um ≤ ⊤)).op σ) =
            L.presheaf.map (homOfLE (le_top : N ≤ ⊤)).op σ := by
          rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
          congr 1
        rw [hcompL, hcompσ] at h1
        exact h1
      have hN_h : L.presheaf.map (homOfLE hNP).op h =
          (fN * gN) • eN := by
        rw [hfσN, hσN]
        exact (mul_smul fN gN eN).symm
      have hNunit : IsUnit (fN * gN) := hfNunit.mul hgNunit
      have hNframe : Frame N := by
        refine ⟨hNP, fun O' hO' s => ?_⟩
        have hO'U : O' ≤ (U : Q.total.Opens) := hO'.trans hNU
        obtain ⟨c, hc, huniqc⟩ := hframe O' hO'U s
        let restU : Γ(Q.total, N) →+* Γ(Q.total, O') :=
          (Q.total.presheaf.map (homOfLE hO').op).hom
        have haO : IsUnit (fN * gN) := hNunit
        obtain ⟨aunit, haunit⟩ := haO.map restU
        have hhO : L.presheaf.map (homOfLE (hO'.trans hNP)).op h =
            (aunit : Γ(Q.total, O')) • L.presheaf.map (homOfLE hO'U).op e := by
          have h1 := congrArg (L.presheaf.map (homOfLE hO').op) hN_h
          have hleft : L.presheaf.map (homOfLE hO').op
              (L.presheaf.map (homOfLE hNP).op h) =
              L.presheaf.map (homOfLE (hO'.trans hNP)).op h := by
            rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
            congr 1
          have hright : L.presheaf.map (homOfLE hO').op ((fN * gN) • eN) =
              restU (fN * gN) • L.presheaf.map (homOfLE hO'U).op e := by
            rw [Scheme.Modules.map_smul]
            have hsec : L.presheaf.map (homOfLE hO').op
                (L.presheaf.map (homOfLE hNU).op e) =
                L.presheaf.map (homOfLE hO'U).op e := by
              rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
              congr 1
            change restU (fN * gN) • L.presheaf.map (homOfLE hO').op
                (L.presheaf.map (homOfLE hNU).op e) =
                restU (fN * gN) • L.presheaf.map (homOfLE hO'U).op e
            rw [hsec]
          have hh := hleft.symm.trans (h1.trans hright)
          rw [← haunit] at hh
          exact hh
        refine ⟨c * (↑aunit⁻¹ : Γ(Q.total, O')), ?_, ?_⟩
        · dsimp only
          rw [hhO, smul_smul, mul_assoc, Units.inv_mul, mul_one]
          exact hc
        · intro d hd
          dsimp only at hd
          rw [hhO, smul_smul] at hd
          have hdc : d * (aunit : Γ(Q.total, O')) = c := huniqc _ hd
          calc d = d * 1 := by rw [mul_one]
            _ = d * ((aunit : Γ(Q.total, O')) * (↑aunit⁻¹ : Γ(Q.total, O'))) := by
              rw [Units.mul_inv]
            _ = (d * (aunit : Γ(Q.total, O'))) * (↑aunit⁻¹ : Γ(Q.total, O')) := by
              rw [mul_assoc]
            _ = c * (↑aunit⁻¹ : Γ(Q.total, O')) := by rw [hdc]
      exact hxW ((le_iSup (fun O : I => O.1) ⟨N, hNframe⟩) hxN)
    · intro x hx
      rcases hx with ⟨hxW, hxUm⟩
      have hxP : x ∈ P := hWP hxW
      have hxD : x ∈ P ⊓ Um := ⟨hxP, hxUm⟩
      have hxI : x ∈ (P ⊓ Um) ⊓ W := ⟨hxD, hxW⟩
      have hprod : (Q.total.presheaf.germ (P ⊓ Um) x hxD).hom f *
          (Q.total.presheaf.germ W x hxW).hom uW = 1 := by
        have h1 := congrArg (fun s => (Q.total.presheaf.germ ((P ⊓ Um) ⊓ W) x hxI).hom s) huf
        change (Q.total.presheaf.germ ((P ⊓ Um) ⊓ W) x hxI).hom
          (Q.total.presheaf.map (homOfLE (inf_le_left : (P ⊓ Um) ⊓ W ≤ P ⊓ Um)).op f *
            Q.total.presheaf.map (homOfLE (inf_le_right : (P ⊓ Um) ⊓ W ≤ W)).op uW) =
          (Q.total.presheaf.germ ((P ⊓ Um) ⊓ W) x hxI).hom 1 at h1
        rw [map_mul, map_one] at h1
        rw [TopCat.Presheaf.germ_res_apply Q.total.presheaf (homOfLE inf_le_left) x hxI f,
          TopCat.Presheaf.germ_res_apply Q.total.presheaf (homOfLE inf_le_right) x hxI uW] at h1
        exact h1
      have hunitf : IsUnit ((Q.total.presheaf.germ (P ⊓ Um) x hxD).hom f) :=
        IsUnit.of_mul_eq_one ((Q.total.presheaf.germ W x hxW).hom uW) hprod
      exact (Q.total.mem_basicOpen f x hxD).mpr hunitf
  exact ⟨W, uW, f, hWP, huf, hSP, hbasic_u, hbasic_f, hregular⟩

end HodgeAtoms
