module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.RelativeGitChamber_public.RelativeGitChamber
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing.quasi_coherent_graded_algebra.basic
public import HodgeAtoms.Nodes.Concepts.RelativeGitChamber_public.isInvertible_lineBundleTensorPow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.tensorPow_iterated
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.sectionMap_congr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.section_extension
import StacksFrontier.AlgebraicGeometry.Constructions.MorphismToProjAwayLift
import StacksFrontier.RingTheory.HomogeneousLocalization.AwayDirectLimit

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing
  (QuasiCoherentGradedAlgebra)
open scoped MonObj

namespace HodgeAtoms

/-- The nonvanishing locus of `sectionMap s` is contained in the nonvanishing locus
of `sectionMap (s ^ n)`: a positive power of a section vanishes exactly where the
section does, also for `n = 0` where the locus is the whole domain. -/
theorem chartOpen_le_nonvanishingLocus_sectionMap_pow
    {S X Y : Scheme.{0}} (x : X ⟶ S) (y : Y ⟶ S)
    [instX : ModObj (splitTorusOver S (Fin 1)).X (Over.mk x)]
    [instY : ModObj (splitTorusOver S (Fin 1)).X (Over.mk y)]
    (p : Over.mk x ⟶ Over.mk y)
    (lineBundle : TauCeti.AlgebraicGeometry.InvertibleSheaf X)
    (A : QuasiCoherentGradedAlgebra Y)
    (sectionMap : ∀ (W : Y.affineOpens) (d : ℕ),
      let pX : X ⟶ Y := p.left
      letI : Module Γ(Y, W.1) Γ(TauCeti.tensorPow lineBundle.obj d, pX ⁻¹ᵁ W.1) :=
        Module.compHom _ (pX.app W.1).hom
      A.obj.gradedSectionsGrading W.1 d →ₗ[Γ(Y, W.1)]
        Γ(TauCeti.tensorPow lineBundle.obj d, pX ⁻¹ᵁ W.1))
    (sectionMap_one : ∀ (W : Y.affineOpens),
      sectionMap W 0 ⟨1, SetLike.one_mem_graded _⟩ =
        (1 : Γ(X, (p.left : X ⟶ Y) ⁻¹ᵁ W.1)))
    (sectionMap_mul : ∀ (W : Y.affineOpens) (m n : ℕ)
      (s : A.obj.gradedSectionsGrading W.1 m)
      (t : A.obj.gradedSectionsGrading W.1 n),
      sectionMap W (n + m) ⟨t.1 * s.1, SetLike.mul_mem_graded t.2 s.2⟩ =
        (TauCeti.tensorPowAddIso lineBundle.obj m n).hom.app _
          (tmulRight (TauCeti.tensorPow lineBundle.obj m)
            (sectionMap W n t) (sectionMap W m s)))
    (W : Y.affineOpens) (d : ℕ) (s : A.obj.gradedSectionsGrading W.1 d) (n : ℕ) :
    (TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus (sectionMap W d s) ≤
      (TauCeti.tensorPow lineBundle.obj (n * d)).nonvanishingLocus
        (sectionMap W (n * d) ⟨s.1 ^ n, SetLike.pow_mem_graded n s.2⟩) := by
  classical
  haveI := isInvertible_lineBundleTensorPow lineBundle d
  haveI := isInvertible_lineBundleTensorPow lineBundle (n * d)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · haveI := isInvertible_lineBundleTensorPow lineBundle 0
    have h1 : (TauCeti.tensorPow lineBundle.obj (0 * d)).nonvanishingLocus
          (sectionMap W (0 * d) ⟨s.1 ^ 0, SetLike.pow_mem_graded 0 s.2⟩) =
        (TauCeti.tensorPow lineBundle.obj 0).nonvanishingLocus
          (sectionMap W 0 ⟨1, SetLike.one_mem_graded _⟩) := by
      rw [← nonvanishingLocus_hom_app
        (eqToIso (congrArg (TauCeti.tensorPow lineBundle.obj) (Nat.zero_mul d)))
        (sectionMap W (0 * d) ⟨s.1 ^ 0, SetLike.pow_mem_graded 0 s.2⟩)]
      congr 1
      exact sectionMap_congr x y p lineBundle A sectionMap W (Nat.zero_mul d) _ _ (pow_zero _)
    rw [h1, sectionMap_one]
    have h2 : (TauCeti.tensorPow lineBundle.obj 0).nonvanishingLocus
        (1 : Γ(X, p.left ⁻¹ᵁ W.1)) = p.left ⁻¹ᵁ W.1 := by
      have h := nonvanishingLocus_unit (X := X) (U := p.left ⁻¹ᵁ W.1)
        (1 : Γ(X, p.left ⁻¹ᵁ W.1))
      rw [Scheme.basicOpen_one] at h
      exact h
    rw [h2]
    exact nonvanishingLocus_le _
  · obtain ⟨e, he⟩ := exists_tensorPow_tensorPow_iso_sectionMap_pow x y p lineBundle A
      sectionMap sectionMap_one sectionMap_mul W d s n
    haveI := isInvertible_lineBundleTensorPow
      (⟨TauCeti.tensorPow lineBundle.obj d, isInvertible_lineBundleTensorPow lineBundle d⟩ :
        TauCeti.AlgebraicGeometry.InvertibleSheaf X) n
    have h1 : (TauCeti.tensorPow lineBundle.obj (n * d)).nonvanishingLocus
          (sectionMap W (n * d) ⟨s.1 ^ n, SetLike.pow_mem_graded n s.2⟩) =
        (TauCeti.tensorPow (TauCeti.tensorPow lineBundle.obj d) n).nonvanishingLocus
          (tensorPowSection (sectionMap W d s) n) := by
      rw [← he]
      exact nonvanishingLocus_hom_app e _
    rw [h1, nonvanishingLocus_tensorPowSection _ hn]

/-- Over the nonvanishing locus of `sectionMap s`, every section coming from `A` in
degree `n * d` is a unique regular multiple of the restriction of `sectionMap (s ^ n)`. -/
theorem existsUnique_smul_res_sectionMap_pow
    {S X Y : Scheme.{0}} (x : X ⟶ S) (y : Y ⟶ S)
    [instX : ModObj (splitTorusOver S (Fin 1)).X (Over.mk x)]
    [instY : ModObj (splitTorusOver S (Fin 1)).X (Over.mk y)]
    (p : Over.mk x ⟶ Over.mk y)
    (lineBundle : TauCeti.AlgebraicGeometry.InvertibleSheaf X)
    (A : QuasiCoherentGradedAlgebra Y)
    (sectionMap : ∀ (W : Y.affineOpens) (d : ℕ),
      let pX : X ⟶ Y := p.left
      letI : Module Γ(Y, W.1) Γ(TauCeti.tensorPow lineBundle.obj d, pX ⁻¹ᵁ W.1) :=
        Module.compHom _ (pX.app W.1).hom
      A.obj.gradedSectionsGrading W.1 d →ₗ[Γ(Y, W.1)]
        Γ(TauCeti.tensorPow lineBundle.obj d, pX ⁻¹ᵁ W.1))
    (sectionMap_one : ∀ (W : Y.affineOpens),
      sectionMap W 0 ⟨1, SetLike.one_mem_graded _⟩ =
        (1 : Γ(X, (p.left : X ⟶ Y) ⁻¹ᵁ W.1)))
    (sectionMap_mul : ∀ (W : Y.affineOpens) (m n : ℕ)
      (s : A.obj.gradedSectionsGrading W.1 m)
      (t : A.obj.gradedSectionsGrading W.1 n),
      sectionMap W (n + m) ⟨t.1 * s.1, SetLike.mul_mem_graded t.2 s.2⟩ =
        (TauCeti.tensorPowAddIso lineBundle.obj m n).hom.app _
          (tmulRight (TauCeti.tensorPow lineBundle.obj m)
            (sectionMap W n t) (sectionMap W m s)))
    (W : Y.affineOpens) (d : ℕ) (s : A.obj.gradedSectionsGrading W.1 d) (n : ℕ)
    (t : A.obj.gradedSectionsGrading W.1 (n * d)) :
    ∃! g : Γ(X, (TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus (sectionMap W d s)),
      (TauCeti.tensorPow lineBundle.obj (n * d)).presheaf.map
          (homOfLE ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus_le
            (sectionMap W d s))).op (sectionMap W (n * d) t) =
        g • (TauCeti.tensorPow lineBundle.obj (n * d)).presheaf.map
          (homOfLE ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus_le
            (sectionMap W d s))).op
          (sectionMap W (n * d) ⟨s.1 ^ n, SetLike.pow_mem_graded n s.2⟩) := by
  classical
  haveI := isInvertible_lineBundleTensorPow lineBundle (n * d)
  have hle := chartOpen_le_nonvanishingLocus_sectionMap_pow x y p lineBundle A
    sectionMap sectionMap_one sectionMap_mul W d s n
  have hleU : (TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus (sectionMap W d s) ≤
      (TauCeti.tensorPow lineBundle.obj (n * d)).nonvanishingLocus
        ((TauCeti.tensorPow lineBundle.obj (n * d)).presheaf.map
          (homOfLE ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus_le
            (sectionMap W d s))).op
          (sectionMap W (n * d) ⟨s.1 ^ n, SetLike.pow_mem_graded n s.2⟩)) := by
    rw [nonvanishingLocus_map]
    exact le_inf le_rfl hle
  have hbij : Function.Bijective
      (fun g : Γ(X, (TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus
          (sectionMap W d s)) =>
        g • (TauCeti.tensorPow lineBundle.obj (n * d)).presheaf.map
          (homOfLE ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus_le
            (sectionMap W d s))).op
          (sectionMap W (n * d) ⟨s.1 ^ n, SetLike.pow_mem_graded n s.2⟩)) :=
    ⟨injective_smul_of_le_nonvanishingLocus hleU, surjective_smul_of_le_nonvanishingLocus hleU⟩
  obtain ⟨g, hg⟩ := hbij.2 _
  exact ⟨g, hg.symm, fun g' hg' => hbij.1 (hg'.symm.trans hg.symm)⟩

/-- The chart ring homomorphism: for a homogeneous `s` of positive degree `d` over an
affine open `W`, there is an injective ring homomorphism from the degree-zero homogeneous
localization `A(W)_(s)` to the functions on the nonvanishing locus of `sectionMap s`,
sending the fraction `t / s ^ n` to the unique function `g` with
`sectionMap t = g • sectionMap (s ^ n)` on that locus. -/
theorem exists_chartRingHom
    {S X Y : Scheme.{0}} (x : X ⟶ S) (y : Y ⟶ S)
    [instX : ModObj (splitTorusOver S (Fin 1)).X (Over.mk x)]
    [instY : ModObj (splitTorusOver S (Fin 1)).X (Over.mk y)]
    (p : Over.mk x ⟶ Over.mk y)
    (isProper_p : AlgebraicGeometry.IsProper p.left)
    (lineBundle : TauCeti.AlgebraicGeometry.InvertibleSheaf X)
    (A : QuasiCoherentGradedAlgebra Y)
    (sectionMap : ∀ (W : Y.affineOpens) (d : ℕ),
      let pX : X ⟶ Y := p.left
      letI : Module Γ(Y, W.1) Γ(TauCeti.tensorPow lineBundle.obj d, pX ⁻¹ᵁ W.1) :=
        Module.compHom _ (pX.app W.1).hom
      A.obj.gradedSectionsGrading W.1 d →ₗ[Γ(Y, W.1)]
        Γ(TauCeti.tensorPow lineBundle.obj d, pX ⁻¹ᵁ W.1))
    (sectionMap_injective : ∀ (W : Y.affineOpens) (d : ℕ),
      Function.Injective (sectionMap W d))
    (sectionMap_one : ∀ (W : Y.affineOpens),
      sectionMap W 0 ⟨1, SetLike.one_mem_graded _⟩ =
        (1 : Γ(X, (p.left : X ⟶ Y) ⁻¹ᵁ W.1)))
    (sectionMap_mul : ∀ (W : Y.affineOpens) (m n : ℕ)
      (s : A.obj.gradedSectionsGrading W.1 m)
      (t : A.obj.gradedSectionsGrading W.1 n),
      sectionMap W (n + m) ⟨t.1 * s.1, SetLike.mul_mem_graded t.2 s.2⟩ =
        (TauCeti.tensorPowAddIso lineBundle.obj m n).hom.app _
          (tmulRight (TauCeti.tensorPow lineBundle.obj m)
            (sectionMap W n t) (sectionMap W m s)))
    (W : Y.affineOpens) (d : ℕ) (hd : 0 < d) (s : A.obj.gradedSectionsGrading W.1 d) :
    ∃ φ : HomogeneousLocalization.Away (A.obj.gradedSectionsGrading W.1) s.1 →+*
        Γ(X, (TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus (sectionMap W d s)),
      (∀ (n : ℕ) (t : A.obj.gradedSectionsGrading W.1 (n * d)),
        (TauCeti.tensorPow lineBundle.obj (n * d)).presheaf.map
            (homOfLE ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus_le
              (sectionMap W d s))).op (sectionMap W (n * d) t) =
          φ (HomogeneousLocalization.Away.mk (A.obj.gradedSectionsGrading W.1) s.2 n t.1 t.2) •
            (TauCeti.tensorPow lineBundle.obj (n * d)).presheaf.map
              (homOfLE ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus_le
                (sectionMap W d s))).op
              (sectionMap W (n * d) ⟨s.1 ^ n, SetLike.pow_mem_graded n s.2⟩)) ∧
      Function.Injective φ := by
  classical
  have hinj : ∀ n : ℕ, Function.Injective
      (fun g : Γ(X, (TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus
          (sectionMap W d s)) =>
        g • (TauCeti.tensorPow lineBundle.obj (n * d)).presheaf.map
          (homOfLE ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus_le
            (sectionMap W d s))).op
          (sectionMap W (n * d) ⟨s.1 ^ n, SetLike.pow_mem_graded n s.2⟩)) := by
    intro n
    haveI := isInvertible_lineBundleTensorPow lineBundle (n * d)
    have hle := chartOpen_le_nonvanishingLocus_sectionMap_pow x y p lineBundle A
      sectionMap sectionMap_one sectionMap_mul W d s n
    have hleU : (TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus (sectionMap W d s) ≤
        (TauCeti.tensorPow lineBundle.obj (n * d)).nonvanishingLocus
          ((TauCeti.tensorPow lineBundle.obj (n * d)).presheaf.map
            (homOfLE ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus_le
              (sectionMap W d s))).op
            (sectionMap W (n * d) ⟨s.1 ^ n, SetLike.pow_mem_graded n s.2⟩)) := by
      rw [nonvanishingLocus_map]
      exact le_inf le_rfl hle
    exact injective_smul_of_le_nonvanishingLocus hleU
  let div : ∀ (n : ℕ), A.obj.gradedSectionsGrading W.1 (n * d) →
      Γ(X, (TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus (sectionMap W d s)) :=
    fun n a => Classical.choose
      (existsUnique_smul_res_sectionMap_pow x y p lineBundle A sectionMap sectionMap_one
        sectionMap_mul W d s n a).exists
  have hdiv_spec : ∀ (n : ℕ) (a : A.obj.gradedSectionsGrading W.1 (n * d)),
      (TauCeti.tensorPow lineBundle.obj (n * d)).presheaf.map
          (homOfLE ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus_le
            (sectionMap W d s))).op (sectionMap W (n * d) a) =
        div n a • (TauCeti.tensorPow lineBundle.obj (n * d)).presheaf.map
          (homOfLE ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus_le
            (sectionMap W d s))).op
          (sectionMap W (n * d) ⟨s.1 ^ n, SetLike.pow_mem_graded n s.2⟩) :=
    fun n a => Classical.choose_spec
      (existsUnique_smul_res_sectionMap_pow x y p lineBundle A sectionMap sectionMap_one
        sectionMap_mul W d s n a).exists
  let R : Stacks.MorphismToProj.HomogeneousRatios (A.obj.gradedSectionsGrading W.1) s.2
      Γ(X, (TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus (sectionMap W d s)) :=
    { toFun := fun n =>
        { toFun := div n,
          map_zero' := by
            refine hinj n ?_
            dsimp only
            rw [← hdiv_spec n 0]
            simp,
          map_add' := by
            intro a b
            refine hinj n ?_
            dsimp only
            rw [add_smul, ← hdiv_spec n a, ← hdiv_spec n b, ← hdiv_spec n (a + b)]
            simp [map_add] },
      map_one := by
        intro a ha
        refine hinj 0 ?_
        dsimp only
        show div 0 a • _ = _
        rw [← hdiv_spec 0 a, one_smul]
        have haa : a = ⟨s.1 ^ 0, SetLike.pow_mem_graded 0 s.2⟩ :=
          Subtype.ext (ha.trans (pow_zero s.1).symm)
        rw [haa],
      map_mul := by
        intro n m a b ab hab
        refine hinj (n + m) ?_
        dsimp only
        show div (n + m) ab • _ = (div n a * div m b) • _
        rw [← hdiv_spec (n + m) ab]
        have hnat : ∀ {M N : X.Modules} (φ : M ⟶ N) (u : Γ(M, p.left ⁻¹ᵁ W.1)),
            N.presheaf.map
                (homOfLE ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus_le
                  (sectionMap W d s))).op (φ.app (p.left ⁻¹ᵁ W.1) u) =
              φ.app ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus
                  (sectionMap W d s))
                (M.presheaf.map
                  (homOfLE ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus_le
                    (sectionMap W d s))).op u) := by
          intro M N φ u
          have h := congrArg (fun θ => θ.hom u)
            (φ.mapPresheaf.naturality
              (homOfLE ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus_le
                (sectionMap W d s))).op)
          simpa [Hom.app_apply] using h.symm
        have hdeg : (n + m) * d = m * d + n * d := by ring
        have h1 := sectionMap_congr x y p lineBundle A sectionMap W hdeg ab
          ⟨b.1 * a.1, SetLike.mul_mem_graded b.2 a.2⟩ (hab.trans (mul_comm _ _))
        have h2 := sectionMap_mul W (n * d) (m * d) a b
        have key_ab : (TauCeti.tensorPow lineBundle.obj ((n + m) * d)).presheaf.map
              (homOfLE ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus_le
                (sectionMap W d s))).op (sectionMap W ((n + m) * d) ab) =
            (eqToIso (congrArg (TauCeti.tensorPow lineBundle.obj) hdeg)).inv.app
                ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus (sectionMap W d s))
              ((TauCeti.tensorPowAddIso lineBundle.obj (n * d) (m * d)).hom.app
                ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus (sectionMap W d s))
                (tmulRight (TauCeti.tensorPow lineBundle.obj (n * d))
                  ((TauCeti.tensorPow lineBundle.obj (m * d)).presheaf.map
                    (homOfLE ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus_le
                      (sectionMap W d s))).op (sectionMap W (m * d) b))
                  ((TauCeti.tensorPow lineBundle.obj (n * d)).presheaf.map
                    (homOfLE ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus_le
                      (sectionMap W d s))).op (sectionMap W (n * d) a)))) := by
          rw [← map_tmulRight, ← hnat, ← h2, ← h1, hnat]
          simp only [← ConcreteCategory.comp_apply, ← Hom.comp_app, Category.assoc,
            Iso.inv_hom_id, Iso.hom_inv_id, Hom.id_app, ConcreteCategory.id_apply,
            Category.comp_id, Category.id_comp]
        have h1σ := sectionMap_congr x y p lineBundle A sectionMap W hdeg
          ⟨s.1 ^ (n + m), SetLike.pow_mem_graded (n + m) s.2⟩
          ⟨s.1 ^ m * s.1 ^ n, SetLike.mul_mem_graded (SetLike.pow_mem_graded m s.2)
            (SetLike.pow_mem_graded n s.2)⟩
          ((pow_add s.1 n m).trans (mul_comm _ _))
        have h2σ := sectionMap_mul W (n * d) (m * d)
          ⟨s.1 ^ n, SetLike.pow_mem_graded n s.2⟩ ⟨s.1 ^ m, SetLike.pow_mem_graded m s.2⟩
        dsimp only at h2σ
        have key_σ : (TauCeti.tensorPow lineBundle.obj ((n + m) * d)).presheaf.map
              (homOfLE ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus_le
                (sectionMap W d s))).op
              (sectionMap W ((n + m) * d) ⟨s.1 ^ (n + m), SetLike.pow_mem_graded (n + m) s.2⟩) =
            (eqToIso (congrArg (TauCeti.tensorPow lineBundle.obj) hdeg)).inv.app
                ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus (sectionMap W d s))
              ((TauCeti.tensorPowAddIso lineBundle.obj (n * d) (m * d)).hom.app
                ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus (sectionMap W d s))
                (tmulRight (TauCeti.tensorPow lineBundle.obj (n * d))
                  ((TauCeti.tensorPow lineBundle.obj (m * d)).presheaf.map
                    (homOfLE ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus_le
                      (sectionMap W d s))).op
                    (sectionMap W (m * d) ⟨s.1 ^ m, SetLike.pow_mem_graded m s.2⟩))
                  ((TauCeti.tensorPow lineBundle.obj (n * d)).presheaf.map
                    (homOfLE ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus_le
                      (sectionMap W d s))).op
                    (sectionMap W (n * d) ⟨s.1 ^ n, SetLike.pow_mem_graded n s.2⟩)))) := by
          rw [← map_tmulRight, ← hnat, ← h2σ, ← h1σ, hnat]
          simp only [← ConcreteCategory.comp_apply, ← Hom.comp_app, Category.assoc,
            Iso.inv_hom_id, Iso.hom_inv_id, Hom.id_app, ConcreteCategory.id_apply,
            Category.comp_id, Category.id_comp]
        rw [key_ab, key_σ, hdiv_spec m b, hdiv_spec n a]
        simp only [tmulRight_smul, LinearMap.map_smul, AlgebraicGeometry.Scheme.Modules.Hom.app_smul, smul_smul, mul_comm (div m b) (div n a)],
      map_den := by
        intro a ha
        refine hinj 1 ?_
        dsimp only
        show div 1 a • _ = _
        rw [← hdiv_spec 1 a, one_smul]
        have haa : a = ⟨s.1 ^ 1, SetLike.pow_mem_graded 1 s.2⟩ :=
          Subtype.ext (ha.trans (pow_one s.1).symm)
        rw [haa] }
  refine ⟨R.lift hd, fun n t => ?_, ?_⟩
  · have hmk := R.lift_mk hd n t.1 t.2 t rfl
    rw [hmk]
    exact hdiv_spec n t
  · have hker : ∀ z : HomogeneousLocalization.Away (A.obj.gradedSectionsGrading W.1) s.1,
        R.lift hd z = 0 → z = 0 := by
      intro z hz
      obtain ⟨n, a, ha, rfl⟩ :=
        HomogeneousLocalization.Away.mk_surjective (A.obj.gradedSectionsGrading W.1) s.2 z
      have ha' : a ∈ A.obj.gradedSectionsGrading W.1 (n * d) := ha
      have hmk := R.lift_mk hd n a ha ⟨a, ha'⟩ rfl
      have h0 : div n ⟨a, ha'⟩ = 0 := hmk.symm.trans hz
      have hres : (TauCeti.tensorPow lineBundle.obj (n * d)).presheaf.map
            (homOfLE ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus_le
              (sectionMap W d s))).op (sectionMap W (n * d) ⟨a, ha'⟩) = 0 := by
        rw [hdiv_spec, h0, zero_smul]
      obtain ⟨k, hk⟩ := exists_mul_pow_eq_zero_of_res_eq_zero x y p isProper_p lineBundle A
        sectionMap sectionMap_injective sectionMap_one sectionMap_mul W d s n ⟨a, ha'⟩ hres
      rw [Stacks.HomogeneousLocalization.Away.mk_eq_zero_iff
        (A.obj.gradedSectionsGrading W.1) s.2 n a ha]
      exact ⟨k, by rw [mul_comm]; exact hk⟩
    intro a b hab
    have hsub : R.lift hd (a - b) = 0 := by rw [map_sub, hab, sub_self]
    exact sub_eq_zero.mp (hker _ hsub)

end HodgeAtoms
