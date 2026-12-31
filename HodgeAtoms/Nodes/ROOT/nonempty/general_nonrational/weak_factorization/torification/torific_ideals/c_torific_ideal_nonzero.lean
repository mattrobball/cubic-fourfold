module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideal_exists_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.stalk_character_ideal.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.finite_bad_stabilizers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.laurent_chart_no_extension_range_isClosed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.orbit_factor_through_affine_closed_fiber
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.free_point_orbit
import TauCeti.AlgebraicGeometry.GroupAction.Orbit.Basic
import TauCeti.AlgebraicGeometry.GroupAction.LocallyClosed

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

section
variable {K : Type} [Field K] [_root_.IsAlgClosed K] [_root_.CharZero K]
local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))
local notation "𝐆ₘ" => Grp.X (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme K)
local notation "𝐀" => Scheme.asOver (Spec (CommRingCat.of (Polynomial K))) 𝐒

/-- For any finite set of nontrivial units, some closed point in both endpoint opens is
moved by every unit in the set, for the closed-point action of an effective birational
cobordism. -/
private theorem exists_closedPoint_mem_opens_smul_ne_of_finset
    {B : Scheme} (b : B ⟶ 𝐒)
    [AlgebraicGeometry.IsIntegral B] [IsSeparated b] [LocallyOfFiniteType b] [QuasiCompact b]
    (normal : ∀ x : B, IsIntegrallyClosed (B.presheaf.stalk x))
    [ModObj 𝐆 (Over.mk b)]
    {X₁ X₂ : Scheme} (x₁ : X₁ ⟶ 𝐒) (x₂ : X₂ ⟶ 𝐒)
    [AlgebraicGeometry.IsIntegral X₁] [IsSeparated x₁] [LocallyOfFiniteType x₁] [QuasiCompact x₁]
    [AlgebraicGeometry.IsIntegral X₂] [IsSeparated x₂] [LocallyOfFiniteType x₂] [QuasiCompact x₂]
    (φ : X₁.PartialIso X₂) (hφ : φ.IsOver x₁ x₂)
    (cob : BirationalCobordism b normal x₁ x₂ φ hφ)
    (T : Finset Kˣ) (hT : 1 ∉ T) :
    letI := ClosedPointAction.action b
    ∃ p : closedPoints B, p.val ∈ cob.sourceOpen ∧ p.val ∈ cob.targetOpen ∧
      ∀ u ∈ T, u • p ≠ p := by
  letI := ClosedPointAction.action b
  haveI : IrreducibleSpace B := AlgebraicGeometry.irreducibleSpace_of_isIntegral B
  haveI : IrreducibleSpace (Over.mk b).left := inferInstanceAs (IrreducibleSpace B)
  have hfaith : FaithfulSMul Kˣ (closedPoints B) :=
    (ClosedPointAction.faithful_iff b).mpr cob.effective
  have hclosed : ∀ u : Kˣ, IsClosed (Set.range
      (equalizer.ι (ClosedPointAction.translation b u).hom (𝟙 (Over.mk b))).left) := by
    intro u
    haveI : AlgebraicGeometry.IsSeparated (Over.mk b).hom :=
      inferInstanceAs (AlgebraicGeometry.IsSeparated b)
    haveI := AlgebraicGeometry.isClosedImmersion_equalizer_ι_left
      (ClosedPointAction.translation b u).hom (𝟙 (Over.mk b))
    exact (AlgebraicGeometry.IsClosedImmersion.isClosedEmbedding _).isClosed_range
  have hnotmem : ∀ (u : Kˣ) (q : closedPoints B), u • q ≠ q →
      q.val ∉ Set.range
        (equalizer.ι (ClosedPointAction.translation b u).hom (𝟙 (Over.mk b))).left := by
    intro u q hq hmem
    obtain ⟨y, hy⟩ := hmem
    apply hq
    apply Subtype.ext
    rw [ClosedPointAction.translation_apply, ← hy]
    have hcond := congrArg Over.Hom.left
      (equalizer.condition (ClosedPointAction.translation b u).hom (𝟙 (Over.mk b)))
    rw [Over.comp_left, Over.comp_left] at hcond
    show ((equalizer.ι (ClosedPointAction.translation b u).hom (𝟙 (Over.mk b))).left ≫
      (ClosedPointAction.translation b u).hom.left) y =
      (equalizer.ι (ClosedPointAction.translation b u).hom (𝟙 (Over.mk b))).left y
    rw [hcond]
    simp
  have hmem : ∀ (u : Kˣ) (p : closedPoints B), u • p = p →
      p.val ∈ Set.range
        (equalizer.ι (ClosedPointAction.translation b u).hom (𝟙 (Over.mk b))).left := by
    intro u p hp
    have hcomp : (ClosedPointAction.closedPointEquiv b).symm p ≫
          (ClosedPointAction.translation b u).hom =
        (ClosedPointAction.closedPointEquiv b).symm p ≫ 𝟙 (Over.mk b) := by
      rw [Category.comp_id]
      have h : (ClosedPointAction.closedPointEquiv b).symm p ≫
            (ClosedPointAction.translation b u).hom =
          ClosedPointAction.pointsEquiv.symm u •
            (ClosedPointAction.closedPointEquiv b).symm p := by
        rw [ClosedPointAction.translation_eq, TauCeti.comp_translation_hom, toUnit_unit,
          Category.id_comp]
      rw [h]
      apply (ClosedPointAction.closedPointEquiv b).injective
      rw [← ClosedPointAction.smul_eq b u p, Equiv.apply_symm_apply]
      exact hp
    refine ⟨(equalizer.lift ((ClosedPointAction.closedPointEquiv b).symm p) hcomp).left
      (IsLocalRing.closedPoint K), ?_⟩
    have hlift := congrArg Over.Hom.left
      (equalizer.lift_ι ((ClosedPointAction.closedPointEquiv b).symm p) hcomp)
    rw [Over.comp_left] at hlift
    have hval : ((ClosedPointAction.closedPointEquiv b).symm p).left
        (IsLocalRing.closedPoint K) = p.val := by
      rw [← ClosedPointAction.closedPointEquiv_val, Equiv.apply_symm_apply]
    rw [← hval]
    show ((equalizer.lift ((ClosedPointAction.closedPointEquiv b).symm p) hcomp).left ≫
      (equalizer.ι (ClosedPointAction.translation b u).hom (𝟙 (Over.mk b))).left)
        (IsLocalRing.closedPoint K) =
      ((ClosedPointAction.closedPointEquiv b).symm p).left (IsLocalRing.closedPoint K)
    rw [hlift]
  have hcompl_dense : ∀ u ∈ T, Dense (Set.range
      (equalizer.ι (ClosedPointAction.translation b u).hom (𝟙 (Over.mk b))).left)ᶜ := by
    intro u hu
    have hu1 : u ≠ 1 := by
      rintro rfl
      exact hT hu
    have hmoved : ∃ q : closedPoints B, u • q ≠ q := by
      by_contra hcon
      push Not at hcon
      exact hu1 ((faithfulSMul_iff.mp hfaith) u hcon)
    obtain ⟨q, hq⟩ := hmoved
    exact IsOpen.dense (hclosed u).isOpen_compl ⟨q.val, hnotmem u q hq⟩
  set s : Set (Set B) :=
    (fun u => (Set.range
      (equalizer.ι (ClosedPointAction.translation b u).hom (𝟙 (Over.mk b))).left)ᶜ) '' ↑T ∪
      {↑cob.sourceOpen, ↑cob.targetOpen} with hs
  have hsfin : s.Finite := by
    rw [hs]
    exact (T.finite_toSet.image _).union ((Set.finite_singleton _).insert _)
  have hopen : ∀ t ∈ s, IsOpen t := by
    intro t ht
    rw [hs] at ht
    rcases ht with ht | ht
    · obtain ⟨u, -, rfl⟩ := ht
      exact (hclosed u).isOpen_compl
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
      rcases ht with rfl | rfl
      · exact cob.sourceOpen.isOpen
      · exact cob.targetOpen.isOpen
  have hdense_each : ∀ t ∈ s, Dense t := by
    intro t ht
    rw [hs] at ht
    rcases ht with ht | ht
    · obtain ⟨u, hu, rfl⟩ := ht
      exact hcompl_dense u (Finset.mem_coe.mp hu)
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
      rcases ht with rfl | rfl
      · exact cob.sourceOpen.isOpen.dense cob.sourceOpen_nonempty
      · exact cob.targetOpen.isOpen.dense cob.targetOpen_nonempty
  have hdense : Dense (⋂₀ s) := hsfin.dense_sInter hopen hdense_each
  have hWopen : IsOpen (⋂₀ s) := hsfin.isOpen_sInter hopen
  haveI : JacobsonSpace B := LocallyOfFiniteType.jacobsonSpace b
  obtain ⟨x, hxW, hxclosed⟩ :=
    nonempty_inter_closedPoints hdense.nonempty hWopen.isLocallyClosed
  have hmem_s : ∀ t ∈ s, x ∈ t := fun t ht => Set.mem_sInter.mp hxW t ht
  refine ⟨⟨x, hxclosed⟩, ?_, ?_, ?_⟩
  · exact hmem_s _ (by rw [hs]; simp)
  · exact hmem_s _ (by rw [hs]; simp)
  · intro u hu hfix
    have hxZ : x ∈ Set.range
        (equalizer.ι (ClosedPointAction.translation b u).hom (𝟙 (Over.mk b))).left :=
      hmem u ⟨x, hxclosed⟩ hfix
    have hxcompl : x ∈ (Set.range
        (equalizer.ι (ClosedPointAction.translation b u).hom (𝟙 (Over.mk b))).left)ᶜ :=
      hmem_s _ (by
        rw [hs]
        exact Or.inl (Set.mem_image_of_mem _ (Finset.mem_coe.mpr hu)))
    exact hxcompl hxZ

/-- Given a closed point outside `F*` with trivial stabilizer, the chosen `c`-torific ideal
sheaf is nonzero: its stalk at that point is the unit ideal, while the zero ideal sheaf has
zero stalk. -/
private theorem chosen_torific_ideal_ne_bot_of_trivial_stabilizer_point
    {B : Scheme} (b : B ⟶ 𝐒)
    [AlgebraicGeometry.IsIntegral B] [IsSeparated b] [LocallyOfFiniteType b] [QuasiCompact b]
    (normal : ∀ x : B, IsIntegrallyClosed (B.presheaf.stalk x))
    [ModObj 𝐆 (Over.mk b)]
    {X₁ X₂ : Scheme} (x₁ : X₁ ⟶ 𝐒) (x₂ : X₂ ⟶ 𝐒)
    [AlgebraicGeometry.IsIntegral X₁] [IsSeparated x₁] [LocallyOfFiniteType x₁] [QuasiCompact x₁]
    [AlgebraicGeometry.IsIntegral X₂] [IsSeparated x₂] [LocallyOfFiniteType x₂] [QuasiCompact x₂]
    (φ : X₁.PartialIso X₂) (hφ : φ.IsOver x₁ x₂)
    (cob : BirationalCobordism b normal x₁ x₂ φ hφ)
    (hQE :
      let (_, _, _, _, _, _, _, _, _, _, precedes) :=
        (OrbitLimits.construction b normal).val
      letI := ClosedPointAction.action b
      ∀ F₁ F₂ : ConnectedComponents (MulAction.fixedPoints Kˣ (closedPoints B)),
        ¬ precedes F₁ F₂)
    (Q : Over 𝐒)
    [AlgebraicGeometry.IsIntegral Q.left] [IsSeparated Q.hom]
    [LocallyOfFiniteType Q.hom] [QuasiCompact Q.hom]
    (pi : Over.mk b ⟶ Q)
    (hpi :
      let gmToSplit : 𝐆ₘ ⟶ 𝐆 :=
        (TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := K) (sigma := Fin 1)
          (((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)).toAddEquiv.trans
            (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))).toMultiplicative.toMonoidHom)).hom.hom
      let actB : ModObj 𝐆ₘ (Over.mk b) := Mod.scalarRestriction gmToSplit (Over.mk b)
      actB.smul ≫ pi = snd 𝐆ₘ (Over.mk b) ≫ pi)
    (hpi_good :
      let gmToSplit : 𝐆ₘ ⟶ 𝐆 :=
        (TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := K) (sigma := Fin 1)
          (((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)).toAddEquiv.trans
            (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))).toMultiplicative.toMonoidHom)).hom.hom
      let actB : ModObj 𝐆ₘ (Over.mk b) := Mod.scalarRestriction gmToSplit (Over.mk b)
      affineGoodQuotient 𝐆ₘ (Over.mk b) Q actB pi hpi)
    (hloc :
      letI : AlgebraicGeometry.IsIntegral (Over.mk b).left := ‹_›
      letI : IsSeparated (Over.mk b).hom := ‹_›
      letI : LocallyOfFiniteType (Over.mk b).hom := ‹_›
      letI : QuasiCompact (Over.mk b).hom := ‹_›
      let gmToSplit : 𝐆ₘ ⟶ 𝐆 :=
        (TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := K) (sigma := Fin 1)
          (((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)).toAddEquiv.trans
            (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))).toMultiplicative.toMonoidHom)).hom.hom
      let actB : ModObj 𝐆ₘ (Over.mk b) := Mod.scalarRestriction gmToSplit (Over.mk b)
      locallyToricGmAction K (Over.mk b) actB Q pi hpi hpi_good)
    (c : ℤ)
    (p : closedPoints B)
    (hp : p.val ∉ ⋃ (q : closedPoints B)
        (_ : ¬ IsClosed (Set.range (ClosedPointAction.orbit b q).left)),
        Set.range (ClosedPointAction.orbit b q).left)
    (hfree : letI := ClosedPointAction.action b
             MulAction.stabilizer Kˣ p = ⊥) :
    Classical.choose
      (torific_ideal_exists_unique b normal x₁ x₂ φ hφ cob hQE Q pi hpi hpi_good hloc c).exists ≠
      ⊥ := by
  intro hbot
  have hspec := Classical.choose_spec
    (torific_ideal_exists_unique b normal x₁ x₂ φ hφ cob hQE Q pi hpi hpi_good hloc c).exists
  obtain ⟨-, -, hstalk⟩ := hspec
  have htop :
      (AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal (Classical.choose
        (torific_ideal_exists_unique b normal x₁ x₂ φ hφ cob hQE Q pi hpi hpi_good hloc c).exists)
          p.val) = ⊤ := by
    rw [hstalk p hp, ← torificStalkCharacterIdeal_eq_span]
    exact torificStalkCharacterIdeal_eq_top_of_trivial_stabilizer b p c hfree
  rw [hbot, Scheme.IdealSheafData.stalkIdeal_bot] at htop
  have h1 : (1 : B.presheaf.stalk p.val) ∈ (⊥ : Ideal (B.presheaf.stalk p.val)) := by
    rw [htop]
    exact Submodule.mem_top
  exact one_ne_zero (Ideal.mem_bot.mp h1)

/-- For every integer `c`, the unique `c`-torific ideal sheaf on a quasi-elementary birational
cobordism with a relatively affine, locally toric `G_m`-action is nonzero
(AKMW, Lemma `Lem:ideal-nonzero`, TeX lines 2097-2107). -/
@[blueprint "c_torific_ideal_nonzero"]
theorem c_torific_ideal_nonzero
    {B : Scheme} (b : B ⟶ 𝐒)
    [AlgebraicGeometry.IsIntegral B] [IsSeparated b] [LocallyOfFiniteType b] [QuasiCompact b]
    (normal : ∀ x : B, IsIntegrallyClosed (B.presheaf.stalk x))
    [ModObj 𝐆 (Over.mk b)]
    {X₁ X₂ : Scheme} (x₁ : X₁ ⟶ 𝐒) (x₂ : X₂ ⟶ 𝐒)
    [AlgebraicGeometry.IsIntegral X₁] [IsSeparated x₁] [LocallyOfFiniteType x₁] [QuasiCompact x₁]
    [AlgebraicGeometry.IsIntegral X₂] [IsSeparated x₂] [LocallyOfFiniteType x₂] [QuasiCompact x₂]
    (φ : X₁.PartialIso X₂) (hφ : φ.IsOver x₁ x₂)
    (cob : BirationalCobordism b normal x₁ x₂ φ hφ)
    (hQE :
      let (_, _, _, _, _, _, _, _, _, _, precedes) :=
        (OrbitLimits.construction b normal).val
      letI := ClosedPointAction.action b
      ∀ F₁ F₂ : ConnectedComponents (MulAction.fixedPoints Kˣ (closedPoints B)),
        ¬ precedes F₁ F₂)
    (Q : Over 𝐒)
    [AlgebraicGeometry.IsIntegral Q.left] [IsSeparated Q.hom]
    [LocallyOfFiniteType Q.hom] [QuasiCompact Q.hom]
    (pi : Over.mk b ⟶ Q)
    (hpi :
      let gmToSplit : 𝐆ₘ ⟶ 𝐆 :=
        (TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := K) (sigma := Fin 1)
          (((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)).toAddEquiv.trans
            (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))).toMultiplicative.toMonoidHom)).hom.hom
      let actB : ModObj 𝐆ₘ (Over.mk b) := Mod.scalarRestriction gmToSplit (Over.mk b)
      actB.smul ≫ pi = snd 𝐆ₘ (Over.mk b) ≫ pi)
    (hpi_good :
      let gmToSplit : 𝐆ₘ ⟶ 𝐆 :=
        (TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := K) (sigma := Fin 1)
          (((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)).toAddEquiv.trans
            (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))).toMultiplicative.toMonoidHom)).hom.hom
      let actB : ModObj 𝐆ₘ (Over.mk b) := Mod.scalarRestriction gmToSplit (Over.mk b)
      affineGoodQuotient 𝐆ₘ (Over.mk b) Q actB pi hpi)
    (hloc :
      letI : AlgebraicGeometry.IsIntegral (Over.mk b).left := ‹_›
      letI : IsSeparated (Over.mk b).hom := ‹_›
      letI : LocallyOfFiniteType (Over.mk b).hom := ‹_›
      letI : QuasiCompact (Over.mk b).hom := ‹_›
      let gmToSplit : 𝐆ₘ ⟶ 𝐆 :=
        (TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := K) (sigma := Fin 1)
          (((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)).toAddEquiv.trans
            (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))).toMultiplicative.toMonoidHom)).hom.hom
      let actB : ModObj 𝐆ₘ (Over.mk b) := Mod.scalarRestriction gmToSplit (Over.mk b)
      locallyToricGmAction K (Over.mk b) actB Q pi hpi hpi_good)
    (c : ℤ) :
    Classical.choose
      (torific_ideal_exists_unique b normal x₁ x₂ φ hφ cob hQE Q pi hpi hpi_good hloc c).exists ≠
      ⊥ := by
  classical
  letI := ClosedPointAction.action b
  have hfin := finite_bad_stabilizers b normal x₁ x₂ φ hφ cob
  set T : Finset Kˣ := insert (-1) hfin.toFinset with hTdef
  have h1not : (1 : Kˣ) ∉ T := by
    rw [hTdef, Finset.mem_insert]
    push_neg
    refine ⟨?_, ?_⟩
    · intro h
      have hval : (1 : K) = -1 := by
        have hh := congrArg Units.val h
        simpa using hh
      have h2 : ((2 : ℕ) : K) = 0 := by
        push_cast
        calc (2 : K) = 1 + 1 := by norm_num
          _ = 1 + -1 := congrArg (1 + ·) hval
          _ = 0 := add_neg_cancel 1
      exact (Nat.cast_ne_zero.mpr two_ne_zero) h2
    · intro hmem
      rw [Set.Finite.mem_toFinset] at hmem
      exact hmem.1 rfl
  obtain ⟨p, hp1, hp2, hpT⟩ :=
    exists_closedPoint_mem_opens_smul_ne_of_finset b normal x₁ x₂ φ hφ cob T h1not
  have hmovedneg : (-1 : Kˣ) • p ≠ p := hpT _ (Finset.mem_insert_self _ _)
  have hfree : MulAction.stabilizer Kˣ p = ⊥ := by
    rw [Subgroup.eq_bot_iff_forall]
    intro u hu
    by_contra hu1
    have hstab : u • p = p := MulAction.mem_stabilizer_iff.mp hu
    apply hpT u _ hstab
    rcases eq_or_ne u (-1) with rfl | huu
    · exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      rw [Set.Finite.mem_toFinset]
      refine ⟨hu1, p, hp1, hp2, ?_, hstab⟩
      intro hfixed
      exact hmovedneg (MulAction.mem_fixedPoints.mp hfixed (-1))
  have hclosedorbit := isClosed_orbit_of_mem_sourceOpen_targetOpen b normal x₁ x₂ φ hφ cob Q pi
    hpi hpi_good p hp1 hp2
  apply chosen_torific_ideal_ne_bot_of_trivial_stabilizer_point b normal x₁ x₂ φ hφ cob
    hQE Q pi hpi hpi_good hloc c p _ hfree
  intro hmem
  obtain ⟨q, hqnot, hqmem⟩ := Set.mem_iUnion₂.mp hmem
  apply hqnot
  have hrange : Set.range (ClosedPointAction.orbit b q).left =
      Set.range (ClosedPointAction.orbit b p).left := by
    haveI : LocallyOfFiniteType 𝐆.hom :=
      TauCeti.DiagonalizableGroup.locallyOfFiniteType_groupScheme K _
    set xq : 𝟙_ (Over 𝐒) ⟶ Over.mk b := (ClosedPointAction.closedPointEquiv b).symm q with hxq
    set xp : 𝟙_ (Over 𝐒) ⟶ Over.mk b := (ClosedPointAction.closedPointEquiv b).symm p with hxp
    have hxpval : xp.left (IsLocalRing.closedPoint K) = p.val := by
      rw [← ClosedPointAction.closedPointEquiv_val, hxp, Equiv.apply_symm_apply]
    have hmemorbit : xp.left (IsLocalRing.closedPoint K) ∈
        TauCeti.SchemeAction.orbit 𝐆 xq := by
      rw [hxpval, TauCeti.SchemeAction.orbit_def, hxq,
        ← ClosedPointAction.orbit_def]
      exact hqmem
    obtain ⟨g, hg⟩ := (TauCeti.SchemeAction.left_apply_mem_orbit_iff 𝐆 xq xp
      (IsLocalRing.closedPoint K)).mp hmemorbit
    rw [ClosedPointAction.orbit_def b q, ClosedPointAction.orbit_def b p, ← hxq, ← hxp,
      ← TauCeti.SchemeAction.orbit_def 𝐆 xq, ← TauCeti.SchemeAction.orbit_def 𝐆 xp,
      ← hg, TauCeti.SchemeAction.orbit_smul]
  rw [hrange]
  exact hclosedorbit

end

end HodgeAtoms
