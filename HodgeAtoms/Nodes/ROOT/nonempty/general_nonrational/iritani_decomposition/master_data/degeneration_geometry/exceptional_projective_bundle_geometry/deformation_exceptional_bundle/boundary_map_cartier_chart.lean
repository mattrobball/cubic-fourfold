module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.ProjectiveBundle.Affine.Map
public import Hironaka.Scheme.BlowUp.BlowUpAlong.Defs
public import Hironaka.Algebra.SymmetricAlgebra.Away
import Hironaka.Scheme.ProjectiveBundle.Affine.Properties
import StacksFrontier.AlgebraicGeometry.ProjQuotientChartIdeal.AwayKernel
import StacksFrontier.AlgebraicGeometry.QuasiProjectiveCompactification.Basic
import StacksFrontier.AlgebraicGeometry.Groupoids.IdealSheafComap
import TauCeti.LinearAlgebra.SymmetricAlgebra.Functoriality
import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison
import TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Basic
import StacksFrontier.RingTheory.GradedAlgebra.AssociatedPrimesHomogeneous
import StacksFrontier.RingTheory.HomogeneousLocalization.AwayDirectLimit
import StacksFrontier.AlgebraicGeometry.ProjGlobalSectionsAppTop.Basic
import StacksFrontier.RingTheory.GradedAlgebra.FinitelyGenerated

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HomogeneousLocalization

universe u

/-- Affine basis-chart Cartier criterion for the split hyperplane kernel. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.deformation_exceptional_bundle.boundary_map_cartier_chart"]
theorem HodgeAtoms.deformation_exceptional_bundle_boundary_map_cartier_chart
    {R : Type u} [CommRing R] {F : Type u} [AddCommGroup F] [Module R F]
    {ι : Type u} [Finite ι] (bF : Module.Basis ι R F) (j : ι ⊕ Unit)
    (hspan : Submodule.span R
      (Set.range (LinearMap.fst R F R)) = ⊤) :
    let bG := bF.prod (Module.Basis.singleton Unit R)
    let s : SymmetricAlgebra R (F × R) := SymmetricAlgebra.ι R (F × R) (bG j)
    let t : SymmetricAlgebra R (F × R) := SymmetricAlgebra.ι R (F × R) (0, 1)
    let sec := (Scheme.ΓSpecIso (CommRingCat.of
        (Away (_root_.SymmetricAlgebra.grading R (F × R)) s))).inv.hom
      (Away.mk (_root_.SymmetricAlgebra.grading R (F × R))
        (SymmetricAlgebra.ι_mem_grading_one (bG j)) 1 t
        (SymmetricAlgebra.ι_mem_grading_one (0, 1)))
    let I := ((affineProjectiveBundle.map (RingHom.id R) (LinearMap.fst R F R) hspan).ker.comap
      (Proj.awayι (_root_.SymmetricAlgebra.grading R (F × R)) s
        (SymmetricAlgebra.ι_mem_grading_one (bG j)) one_pos))
    I.IsEffectiveCartierIdeal ∧
      (∀ i : ι, j = Sum.inl i →
        I.ideal ⟨⊤, isAffineOpen_top _⟩ = Ideal.span {sec}) ∧
      (j = Sum.inr () → I.ideal ⟨⊤, isAffineOpen_top _⟩ = ⊤) := by
  dsimp only
  set 𝒜g := _root_.SymmetricAlgebra.grading R (F × R) with h𝒜gdef
  set ℬg := _root_.SymmetricAlgebra.grading R F with hℬgdef
  set φg : 𝒜g →+*ᵍ ℬg :=
    SymmetricAlgebra.hironakaGradedMap (RingHom.id R) (LinearMap.fst R F R) with hφgdef
  set bG := bF.prod (Module.Basis.singleton Unit R) with hbGdef
  set τs : SymmetricAlgebra R (F × R) := SymmetricAlgebra.ι R (F × R) (0, 1) with hτdef
  set ss : SymmetricAlgebra R (F × R) := SymmetricAlgebra.ι R (F × R) (bG j) with hssdef
  have hsι : ss ∈ 𝒜g 1 := SymmetricAlgebra.ι_mem_grading_one (bG j)
  have htι : τs ∈ 𝒜g 1 := SymmetricAlgebra.ι_mem_grading_one (0, 1)
  -- The regularities of the chart generator and of the extra generator.
  have hsreg : IsRegular ss := by
    rw [hssdef]; exact SymmetricAlgebra.isRegular_ι_basis bG j
  have hbGinr : bG (Sum.inr ()) = (0, 1) := by
    apply Prod.ext
    · simp [hbGdef]
    · simp [hbGdef]
  have htreg : IsRegular τs := by
    rw [hτdef, ← hbGinr]; exact SymmetricAlgebra.isRegular_ι_basis bG (Sum.inr ())
  -- The graded map is the symmetric-algebra map of the first projection.
  have hφring : φg.toRingHom =
      SymmetricAlgebra.map R (LinearMap.fst R F R) := by
    rw [hφgdef]
    apply SymmetricAlgebra.ringHom_ext_of_algebraMap
    · intro r
      exact (SymmetricAlgebra.gradedMap_algebraMap (RingHom.id R)
        (LinearMap.fst R F R) r).trans (AlgHom.commutes _ r).symm
    · intro x
      exact (SymmetricAlgebra.gradedMap_ι (RingHom.id R)
        (LinearMap.fst R F R) x).trans
        (SymmetricAlgebra.map_apply_ι R (LinearMap.fst R F R) x).symm
  have hφτ : φg τs = 0 := by
    rw [hτdef, hφgdef, SymmetricAlgebra.gradedMap_ι]
    simp
  have hkerφ : RingHom.ker φg.toRingHom = Ideal.span {τs} := by
    have hspanimg : Ideal.span
        (⇑(SymmetricAlgebra.ι R (F × R)) '' ↑(LinearMap.ker (LinearMap.fst R F R))) =
        Ideal.span {τs} := by
      apply le_antisymm
      · apply Ideal.span_le.mpr
        rintro _ ⟨m, hm, rfl⟩
        have hm1 : m.1 = 0 := by
          have h := LinearMap.mem_ker.mp hm
          simpa using h
        have hmeq : m = m.2 • ((0, 1) : F × R) := by
          ext <;> simp [hm1]
        rw [hmeq, map_smul, Algebra.smul_def, hτdef]
        exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
      · apply Ideal.span_le.mpr
        rw [Set.singleton_subset_iff, hτdef]
        apply Ideal.subset_span
        exact ⟨(0, 1), by simp, rfl⟩
    rw [hφring]
    exact (SymmetricAlgebra.ker_map_of_surjective (LinearMap.fst R F R)
      LinearMap.fst_surjective).trans hspanimg
  -- The chart computation in the degree-zero localization.
  have key : ∀ {s : SymmetricAlgebra R (F × R)} {hs : s ∈ 𝒜g 1}, IsRegular s →
      RingHom.ker (Away.map φg s) =
        Ideal.span {Away.mk 𝒜g hs 1 τs htι} ∧
      IsRegular (Away.mk 𝒜g hs 1 τs htι) := by
    intro s hs hsreg
    set u : Away 𝒜g s := Away.mk 𝒜g hs 1 τs htι with hudef
    have hureg : IsRegular u := by
      have hleft : IsLeftRegular u := by
        intro x y hxy
        have hz : u * (x - y) = 0 := by
          rw [mul_sub]; exact sub_eq_zero.mpr hxy
        obtain ⟨n, a, ha, hrep⟩ := Away.mk_surjective 𝒜g hs (x - y)
        have hpp : τs * a ∈ 𝒜g ((1 + n) • 1) := by
          simpa [smul_eq_mul, add_smul] using SetLike.mul_mem_graded htι ha
        have hprod : u * (x - y) = Away.mk 𝒜g hs (1 + n) (τs * a) hpp := by
          rw [← hrep]
          exact (Stacks.ProjGlobalSectionsAppTop.away_mk_mul 𝒜g hs 1 n htι ha hpp).symm
        rw [hprod] at hz
        obtain ⟨k, hk⟩ := (Stacks.HomogeneousLocalization.Away.mk_eq_zero_iff 𝒜g hs (1 + n) (τs * a) hpp).mp hz
        have ha0 : a = 0 := by
          have hreg : IsRegular (s ^ k * τs) := (hsreg.pow k).mul htreg
          apply hreg.left
          change (s ^ k * τs) * a = (s ^ k * τs) * 0
          rw [mul_assoc]
          simp [hk]
        have hxy0 : x - y = 0 := by
          rw [← hrep]
          simpa [ha0] using
            (Stacks.HomogeneousLocalization.Away.mk_eq_zero_iff 𝒜g hs n (0 : SymmetricAlgebra R (F × R))
              (zero_mem _)).mpr ⟨0, by simp⟩
        exact sub_eq_zero.mp hxy0
      exact ⟨hleft, hleft.right_of_commute (fun b => Commute.all _ _)⟩
    have hkerAway : RingHom.ker (Away.map φg s) = Ideal.span {u} := by
      apply le_antisymm
      · intro y hy
        obtain ⟨n, a, ha, hrep⟩ := Away.mk_surjective 𝒜g hs y
        rw [← hrep] at hy ⊢
        have hy0 : Away.map φg s (Away.mk 𝒜g hs n a ha) = 0 :=
          RingHom.mem_ker.mp hy
        rw [Away.map_mk] at hy0
        obtain ⟨k, hk⟩ :=
          (Stacks.HomogeneousLocalization.Away.mk_eq_zero_iff ℬg (φg.map_mem hs) n (φg a) (φg.map_mem ha)).mp hy0
        simp only [GradedRingHom.coe_toRingHom] at hk
        have hkK : φg (s ^ (k + 1) * a) = 0 := by
          have h0 : (φg s) ^ (k + 1) * φg a = 0 := by
            calc (φg s) ^ (k + 1) * φg a
                = φg s * ((φg s) ^ k * φg a) := by rw [pow_succ']; ring
              _ = 0 := by rw [hk, mul_zero]
          simpa [map_mul, map_pow] using h0
        have hmem : s ^ (k + 1) * a ∈ Ideal.span {τs} := by
          rw [← hkerφ]
          simpa using hkK
        obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp hmem
        set m : ℕ := k + n with hmdef
        set b' : SymmetricAlgebra R (F × R) := GradedRing.proj 𝒜g m b with hb'def
        have hb'mem : b' ∈ 𝒜g m := Stacks.proj_mem 𝒜g b m
        have hcmem : s ^ (k + 1) * a ∈ 𝒜g (1 + m) := by
          have h := SetLike.mul_mem_graded (SetLike.pow_mem_graded (k + 1) hs) ha
          have hidx : (k + 1) • (1 : ℕ) + n • 1 = 1 + m := by
            simp only [smul_eq_mul, mul_one, hmdef]
            omega
          rwa [hidx] at h
        have htb' : τs * b' = s ^ (k + 1) * a := by
          have hproj := Stacks.GradedRing.proj_mul_left_eq 𝒜g htι b m
          rw [← hb] at hproj
          rw [Stacks.proj_eq_self_of_mem 𝒜g hcmem] at hproj
          exact hproj.symm
        have hτmem : τs * b' ∈ 𝒜g ((1 + m) • 1) := by
          rw [htb']
          simpa [smul_eq_mul] using hcmem
        have hcmem2 : s ^ (k + 1) * a ∈ 𝒜g ((n + (k + 1)) • 1) := by
          have hidx2 : n + (k + 1) = 1 + m := by
            simp only [hmdef]
            omega
          simpa [smul_eq_mul, hidx2] using hcmem
        have hb'mem1 : b' ∈ 𝒜g (m • 1) := by
          simpa [smul_eq_mul] using hb'mem
        have hy_eq : Away.mk 𝒜g hs n a ha =
            u * Away.mk 𝒜g hs m b' hb'mem1 := by
          have hpow := Stacks.HomogeneousLocalization.Away.mk_pow_mul 𝒜g hs n (k + 1) a ha hcmem2
          have hcmem1 : s ^ (k + 1) * a ∈ 𝒜g ((1 + m) • 1) := by
            simpa [smul_eq_mul] using hcmem
          have hmk : Away.mk 𝒜g hs (1 + m) (τs * b') hτmem =
              Away.mk 𝒜g hs (1 + m) (s ^ (k + 1) * a) hcmem1 := by
            congr 1
          have hmk2 : Away.mk 𝒜g hs (1 + m) (s ^ (k + 1) * a) hcmem1 =
              Away.mk 𝒜g hs (n + (k + 1)) (s ^ (k + 1) * a) hcmem2 := by
            congr 1
            omega
          rw [hudef,
            ← Stacks.ProjGlobalSectionsAppTop.away_mk_mul 𝒜g hs 1 m htι hb'mem1 hτmem,
            hmk, hmk2]
          exact hpow.symm
        rw [hy_eq]
        exact Ideal.mem_span_singleton.mpr
          ⟨Away.mk 𝒜g hs m b' hb'mem1, rfl⟩
      · apply Ideal.span_le.mpr
        rw [Set.singleton_subset_iff]
        show Away.map φg s u = 0
        simp only [hudef, Away.map_mk, hφτ]
        exact (Stacks.HomogeneousLocalization.Away.mk_eq_zero_iff ℬg (φg.map_mem hs) 1 (0 : SymmetricAlgebra R F) (zero_mem _)).mpr
          ⟨0, by simp⟩
    exact ⟨hkerAway, hureg⟩
  obtain ⟨hkerAway, hureg⟩ := key (hs := hsι) hsreg
  -- Quasi-compactness of the affine projective bundle map.
  haveI : Module.Finite R F := Module.Finite.of_basis bF
  haveI hπF : IsProper (affineProjectiveBundle.π R F) :=
    affineProjectiveBundle.isProper_π
  haveI hπG : IsProper (affineProjectiveBundle.π R (F × R)) :=
    affineProjectiveBundle.isProper_π
  have hqcmap : QuasiCompact
      (affineProjectiveBundle.map (RingHom.id R) (LinearMap.fst R F R) hspan) := by
    apply Stacks.QuasiProjectiveCompactification.quasiCompact_of_comp_isSeparated _
      (affineProjectiveBundle.π R (F × R))
    · infer_instance
    · rw [affineProjectiveBundle.map_π]
      simpa using (inferInstance : QuasiCompact (affineProjectiveBundle.π R F))
  set hφg := SymmetricAlgebra.irrelevant_le_map_gradedMap (RingHom.id R)
    (LinearMap.fst R F R) hspan with hφgdef2
  haveI hqc : QuasiCompact (Proj.map φg hφg) := hqcmap
  have hStacks := Stacks.ProjAwayKernel.map_ΓSpecIso_ideal_comap_awayι φg hφg hsι one_pos
  rw [hkerAway] at hStacks
  set eΓ := Scheme.ΓSpecIso (CommRingCat.of (Away 𝒜g ss)) with heΓdef
  set asec : Γ(Spec (CommRingCat.of (Away 𝒜g ss)), ⊤) :=
    eΓ.inv.hom (Away.mk 𝒜g hsι 1 τs htι) with hasecdef
  have htop : ((Proj.map φg hφg).ker.comap
        (Proj.awayι 𝒜g ss hsι one_pos)).ideal ⟨⊤, isAffineOpen_top _⟩ =
      Ideal.span {asec} := by
    apply Stacks.IdealSheaf.ideal_map_hom_injective eΓ
    rw [hStacks, Ideal.map_span, Set.image_singleton]
    congr 1
    simp [hasecdef]
  show ((Proj.map φg hφg).ker.comap
    (Proj.awayι 𝒜g ss hsι one_pos)).IsEffectiveCartierIdeal ∧
    (∀ i : ι, j = Sum.inl i →
      ((Proj.map φg hφg).ker.comap
        (Proj.awayι 𝒜g ss hsι one_pos)).ideal ⟨⊤, isAffineOpen_top _⟩ =
        Ideal.span {asec}) ∧
    (j = Sum.inr () →
      ((Proj.map φg hφg).ker.comap
        (Proj.awayι 𝒜g ss hsι one_pos)).ideal ⟨⊤, isAffineOpen_top _⟩ = ⊤)
  refine ⟨fun x => ⟨⟨⊤, isAffineOpen_top _⟩, trivial, asec, ?_, htop⟩,
    fun i _ => htop, ?_⟩
  have hregasec : ∀ b : Γ(Spec (CommRingCat.of (Away 𝒜g ss)), ⊤),
      asec * b = 0 → b = 0 := by
    intro b hb
    have hb0 : eΓ.hom.hom b = 0 := by
      apply hureg.left
      have h := congrArg eΓ.hom.hom hb
      simpa [hasecdef, map_mul] using h
    have hbb : b = eΓ.inv.hom (eΓ.hom.hom b) := by
      simp
    rw [hbb, hb0, map_zero]
  rw [mem_nonZeroDivisors_iff]
  exact ⟨hregasec, fun b hb => hregasec b (by rw [mul_comm]; exact hb)⟩
  intro hjr
  have hsseq : ss = τs := by
    rw [hssdef, hjr, hbGinr, hτdef]
  have hmk : Away.mk 𝒜g hsι 1 τs htι = 1 := by
    have h := Away.mk_self hsι (show ss ∈ 𝒜g (1 • (1 : ℕ)) by simpa using hsι)
    simpa [hsseq] using h
  have hasec1 : asec = 1 := by
    rw [hasecdef, hmk, map_one]
  rw [htop, hasec1]
  simp
