module

public import HodgeAtoms.Nodes.Concepts.RelativeGitChamber_public.RelativeGitChamber
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing.quasi_coherent_graded_algebra.basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.chartOpen_invariant
import HodgeAtoms.Nodes.Concepts.RelativeGitChamber_public.isInvertible_lineBundleTensorPow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.chartRingHom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.function_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.sectionMap_congr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.section_extension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.tensorPow_iterated
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.twisted_extension
import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_scheme

/-!
# The functions on a chart of the chamber quotient

The degree-zero localization of the graded algebra at a homogeneous element is the ring of invariant
functions on the locus where the corresponding section does not vanish.
-/

public section

open AlgebraicGeometry CategoryTheory Opposite
open MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing
  (QuasiCoherentGradedAlgebra)
open scoped MonObj

namespace HodgeAtoms

/-- Morphisms of modules commute with restriction of sections. -/
private theorem map_hom_app {X : Scheme.{0}} {M N : X.Modules} (φ : M ⟶ N) {U V : X.Opens}
    (i : V ≤ U) (u : Γ(M, U)) :
    N.presheaf.map (homOfLE i).op (φ.app U u) =
      φ.app V (M.presheaf.map (homOfLE i).op u) := by
  have h := congrArg (fun θ => θ.hom u) (φ.mapPresheaf.naturality (homOfLE i).op)
  simpa [Hom.app_apply] using h.symm

/-- If a section `t` of a power of `L` is `g` times a section `σ` on an open `D`, then the product
of `t` with a section `s` of another power is `g` times the product of `σ` with `s` on `D`. -/
private theorem map_addIso_tmulRight_eq_smul {X : Scheme.{0}} (L : X.Modules) (m k : ℕ)
    {U D : X.Opens} (i : D ≤ U) (s : Γ(TauCeti.tensorPow L k, U))
    (t σ : Γ(TauCeti.tensorPow L m, U)) (g : Γ(X, D))
    (ht : (TauCeti.tensorPow L m).presheaf.map (homOfLE i).op t =
      g • (TauCeti.tensorPow L m).presheaf.map (homOfLE i).op σ) :
    (TauCeti.tensorPow L (k + m)).presheaf.map (homOfLE i).op
        ((TauCeti.tensorPowAddIso L m k).hom.app U (tmulRight (TauCeti.tensorPow L m) s t)) =
      g • (TauCeti.tensorPow L (k + m)).presheaf.map (homOfLE i).op
        ((TauCeti.tensorPowAddIso L m k).hom.app U (tmulRight (TauCeti.tensorPow L m) s σ)) := by
  rw [map_hom_app, map_hom_app, map_tmulRight, map_tmulRight, ht, LinearMap.map_smul,
    Scheme.Modules.Hom.app_smul]

/-- Restricting the image of the pullback of a section to a smaller open gives the image of the
pullback of its restriction. -/
private theorem map_app_pullbackSectionsLE {P X : Scheme.{0}} (a : P ⟶ X) {M : X.Modules}
    {N : P.Modules} (φ : (Scheme.Modules.pullback a).obj M ⟶ N) {U U' : X.Opens} {V V' : P.Opens}
    (i : U' ≤ U) (j : V' ≤ V) (hV : V ≤ a ⁻¹ᵁ U) (hV' : V' ≤ a ⁻¹ᵁ U') (t : Γ(M, U)) :
    N.presheaf.map (homOfLE j).op (φ.app V (a.pullbackSectionsLE M U V hV t)) =
      φ.app V' (a.pullbackSectionsLE M U' V' hV' (M.presheaf.map (homOfLE i).op t)) := by
  rw [map_hom_app, Scheme.Hom.presheaf_map_pullbackSectionsLE, Scheme.Hom.pullbackSectionsLE_map]

/-- Restricting the pullback of a section to a smaller open gives the pullback of its
restriction. -/
private theorem map_pullbackSectionsLE {P X : Scheme.{0}} (q : P ⟶ X) {M : X.Modules}
    {U U' : X.Opens} {V V' : P.Opens} (i : U' ≤ U) (j : V' ≤ V) (hV : V ≤ q ⁻¹ᵁ U)
    (hV' : V' ≤ q ⁻¹ᵁ U') (t : Γ(M, U)) :
    ((Scheme.Modules.pullback q).obj M).presheaf.map (homOfLE j).op
        (q.pullbackSectionsLE M U V hV t) =
      q.pullbackSectionsLE M U' V' hV' (M.presheaf.map (homOfLE i).op t) := by
  rw [Scheme.Hom.presheaf_map_pullbackSectionsLE, Scheme.Hom.pullbackSectionsLE_map]

/-- Let `a` and `q` be morphisms from `P` to `X`, let `τ` be a morphism from the pullback of a line
bundle `M` along `a` to that along `q`, and let `σ` be a section of `M` over `U` whose pullbacks to
`V` correspond. Let `t` be a section of `M` over `U` that is `g` times `σ` on an open `D` on which
`σ` does not vanish. Then the pullbacks of `t` correspond on an open `V'` lying over `D` if and only
if the pullbacks of `g` agree there. -/
private theorem map_twist_eq_iff {P X : Scheme.{0}} (a q : P ⟶ X) (M : X.Modules)
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M]
    (τ : (Scheme.Modules.pullback a).obj M ⟶ (Scheme.Modules.pullback q).obj M)
    {U D : X.Opens} {V V' : P.Opens} (i : D ≤ U) (j : V' ≤ V) (ha : V ≤ a ⁻¹ᵁ U)
    (hq : V ≤ q ⁻¹ᵁ U) (ha' : V' ≤ a ⁻¹ᵁ D) (hq' : V' ≤ q ⁻¹ᵁ D) (σ t : Γ(M, U))
    (hD : D ≤ M.nonvanishingLocus σ) (g : Γ(X, D))
    (ht : M.presheaf.map (homOfLE i).op t = g • M.presheaf.map (homOfLE i).op σ)
    (hσ : τ.app V (a.pullbackSectionsLE M U V ha σ) = q.pullbackSectionsLE M U V hq σ) :
    ((Scheme.Modules.pullback q).obj M).presheaf.map (homOfLE j).op
        (τ.app V (a.pullbackSectionsLE M U V ha t)) =
      ((Scheme.Modules.pullback q).obj M).presheaf.map (homOfLE j).op
        (q.pullbackSectionsLE M U V hq t) ↔
      a.appLE D V' ha' g = q.appLE D V' hq' g := by
  rw [map_app_pullbackSectionsLE a τ i j ha ha', map_pullbackSectionsLE q i j hq hq', ht]
  refine app_pullbackSectionsLE_smul_eq_iff a q M τ D V' ha' hq' _ ?_ ?_ g
  · rw [nonvanishingLocus_map]
    exact le_inf le_rfl hD
  · rw [← map_app_pullbackSectionsLE a τ i j ha ha', hσ, map_pullbackSectionsLE q i j hq hq']

/-- The functions on a scheme equal to the spectrum of a ring are the elements of the ring. -/
private theorem exists_ringHom_eq_cast {Z : Scheme.{0}} {C : CommRingCat.{0}} (h : Z = Spec C) :
    ∃ ρ : C →+* Γ(Z, ⊤), ∀ c, ρ c = (h.symm ▸ (Scheme.ΓSpecIso C).inv c : Γ(Z, ⊤)) := by
  subst h
  exact ⟨(Scheme.ΓSpecIso C).inv.hom, fun _ => rfl⟩

/-- The characters of weight `-i r` of the rank-one torus are multiplicative in `i`. -/
private theorem single_weight_add (r : ℤ) (i j : ℕ) :
    (MonoidAlgebra.single (Multiplicative.ofAdd
      (Finsupp.single (0 : Fin 1) (-(((j + i : ℕ) : ℤ) * r)))) 1 :
        MonoidAlgebra (ULift.{0} ℤ) (Multiplicative (Fin 1 →₀ ℤ))) =
      MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) (-((j : ℤ) * r)))) 1 *
        MonoidAlgebra.single
          (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) (-((i : ℤ) * r)))) 1 := by
  rw [MonoidAlgebra.single_mul_single, one_mul, ← ofAdd_add, ← Finsupp.single_add]
  congr 3
  push_cast
  ring

/-- Functions whose pullbacks along two morphisms agree on an open have pullbacks that agree on
every smaller open. -/
private theorem appLE_eq_of_le {P X : Scheme.{0}} {a q : P ⟶ X} {D : X.Opens} {V V' : P.Opens}
    (h : V' ≤ V) (ha : V ≤ a ⁻¹ᵁ D) (hq : V ≤ q ⁻¹ᵁ D) {g : Γ(X, D)}
    (e : a.appLE D V ha g = q.appLE D V hq g) :
    a.appLE D V' (h.trans ha) g = q.appLE D V' (h.trans hq) g := by
  have h1 : ∀ (f : P ⟶ X) (hf : V ≤ f ⁻¹ᵁ D), f.appLE D V' (h.trans hf) g =
      P.presheaf.map (homOfLE h).op (f.appLE D V hf g) := by
    intro f hf
    rw [← ConcreteCategory.comp_apply, Scheme.Hom.appLE_map]
  rw [h1 a ha, h1 q hq, e]

section ChartInvariant

variable {S X Y : Scheme.{0}} (x : X ⟶ S) (y : Y ⟶ S)
  [instX : ModObj (splitTorusOver S (Fin 1)).X (Over.mk x)]
  [instY : ModObj (splitTorusOver S (Fin 1)).X (Over.mk y)]
  (p : Over.mk x ⟶ Over.mk y) (r : ℤ)
  (isProper_p : AlgebraicGeometry.IsProper p.left)
  (p_invariant :
    ModObj.smul (M := (splitTorusOver S (Fin 1)).X) (X := Over.mk x) ≫ p =
      snd (splitTorusOver S (Fin 1)).X (Over.mk x) ≫ p)
  (lineBundle : TauCeti.AlgebraicGeometry.InvertibleSheaf X)
  (linearization :
    @CoherentLinearizationGeneral S (splitTorusOver S (Fin 1)).X inferInstance
      X x instX lineBundle.obj)
  (characterTwist : ∀ (d : ℕ),
    @CoherentLinearizationGeneral S (splitTorusOver S (Fin 1)).X inferInstance
      X x instX (TauCeti.tensorPow lineBundle.obj d))
  (characterTwist_spec :
    let G := (splitTorusOver S (Fin 1)).X
    let P : Scheme.{0} := (G ⊗ Over.mk x).left
    let a_X : P ⟶ X := (Over.forget S).map (ModObj.smul (M := G) (X := Over.mk x))
    let q_X : P ⟶ X := (Over.forget S).map (snd G (Over.mk x))
    let π : P ⟶ G.left := (Over.forget S).map (fst G (Over.mk x))
    let GZ := (TauCeti.SplitTorus.groupScheme (ULift.{0} ℤ) (Fin 1)).X
    let CZ := MonoidAlgebra (ULift.{0} ℤ) (Multiplicative (Fin 1 →₀ ℤ))
    let prZ : G.left ⟶ GZ.left :=
      ((Over.mapPullbackAdj (specULiftZIsTerminal.from S)).counit.app GZ).left
    let hG : GZ.left = Spec (CommRingCat.of CZ) :=
      TauCeti.DiagonalizableGroup.groupScheme_X_left (ULift.{0} ℤ)
        (TauCeti.SplitTorus.characterGroup (Fin 1))
    ∀ (d : ℕ) (U : P.Opens)
      (m : Γ((Scheme.Modules.pullback a_X).obj (TauCeti.tensorPow lineBundle.obj d), U)),
      (pullbackTensorPowComparison q_X lineBundle.obj d).app U
        ((characterTwist d).pullbackIso.hom.app U m) =
        (let χ : CZ := MonoidAlgebra.single
          (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) (-((d : ℤ) * r))))
          (1 : ULift.{0} ℤ)
         let v := (TauCeti.tensorPowMap linearization.pullbackIso.hom d).app U
           ((pullbackTensorPowComparison a_X lineBundle.obj d).app U m)
         (P.presheaf.map U.leTop.op
           ((π ≫ prZ).appTop (hG.symm ▸ (Scheme.ΓSpecIso (CommRingCat.of CZ)).inv χ))) • v))
  (A : QuasiCoherentGradedAlgebra Y)
  (sectionMap : ∀ (W : Y.affineOpens) (d : ℕ),
    let pX : X ⟶ Y := p.left
    letI : Module Γ(Y, W.1) Γ(TauCeti.tensorPow lineBundle.obj d, pX ⁻¹ᵁ W.1) :=
      Module.compHom _ (pX.app W.1).hom
    A.obj.gradedSectionsGrading W.1 d →ₗ[Γ(Y, W.1)]
      Γ(TauCeti.tensorPow lineBundle.obj d, pX ⁻¹ᵁ W.1))
  (sectionMap_injective : ∀ (W : Y.affineOpens) (d : ℕ),
    Function.Injective (sectionMap W d))
  (sectionMap_res : ∀ {W W' : Y.affineOpens} (h : W ≤ W') (d : ℕ)
    (s : A.obj.gradedSectionsGrading W'.1 d),
    let pX : X ⟶ Y := p.left
    sectionMap W d
      ⟨A.obj.restrictGradedSectionsGradedHom (homOfLE h) s.1,
        (A.obj.restrictGradedSectionsGradedHom (homOfLE h)).map_mem s.2⟩ =
      (TauCeti.tensorPow lineBundle.obj d).presheaf.map
        (homOfLE (Set.preimage_mono h : pX ⁻¹ᵁ W.1 ≤ pX ⁻¹ᵁ W'.1)).op
        (sectionMap W' d s))
  (sectionMap_range_iff_invariant : ∀ (W : Y.affineOpens) (d : ℕ)
    (s : Γ(TauCeti.tensorPow lineBundle.obj d, (p.left : X ⟶ Y) ⁻¹ᵁ W.1)),
    s ∈ Set.range (sectionMap W d) ↔
      (let G := (splitTorusOver S (Fin 1)).X
       let pX : X ⟶ Y := p.left
       let a_X : (G ⊗ Over.mk x).left ⟶ X :=
         (Over.forget S).map (ModObj.smul (M := G) (X := Over.mk x))
       let q_X : (G ⊗ Over.mk x).left ⟶ X :=
         (Over.forget S).map (snd G (Over.mk x))
       let hpre : q_X ⁻¹ᵁ (pX ⁻¹ᵁ W.1) ≤ a_X ⁻¹ᵁ (pX ⁻¹ᵁ W.1) :=
         (congrArg (fun f : (G ⊗ Over.mk x) ⟶ Over.mk y =>
           (f.left : (G ⊗ Over.mk x).left ⟶ Y) ⁻¹ᵁ W.1) p_invariant).symm.le
       (characterTwist d).pullbackIso.hom.app (q_X ⁻¹ᵁ (pX ⁻¹ᵁ W.1))
         (Scheme.Hom.pullbackSectionsLE a_X (TauCeti.tensorPow lineBundle.obj d) (pX ⁻¹ᵁ W.1)
           (q_X ⁻¹ᵁ (pX ⁻¹ᵁ W.1)) hpre s) =
         Scheme.Hom.pullbackSections q_X (TauCeti.tensorPow lineBundle.obj d) (pX ⁻¹ᵁ W.1) s))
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
  (W : Y.affineOpens) (d : ℕ) (hd : 0 < d) (s : A.obj.gradedSectionsGrading W.1 d)
  (φring : HomogeneousLocalization.Away (A.obj.gradedSectionsGrading W.1) s.1 →+*
    Γ(X, (TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus (sectionMap W d s)))
  (hφring : ∀ (n : ℕ) (a : A.obj.gradedSectionsGrading W.1 (n * d)),
    (TauCeti.tensorPow lineBundle.obj (n * d)).presheaf.map
        (homOfLE ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus_le
          (sectionMap W d s))).op (sectionMap W (n * d) a) =
      φring (HomogeneousLocalization.Away.mk (A.obj.gradedSectionsGrading W.1) s.2 n a.1
          a.2) •
        (TauCeti.tensorPow lineBundle.obj (n * d)).presheaf.map
          (homOfLE ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus_le
            (sectionMap W d s))).op
          (sectionMap W (n * d) ⟨s.1 ^ n, SetLike.pow_mem_graded n s.2⟩))

include isProper_p characterTwist_spec sectionMap_range_iff_invariant sectionMap_one
  sectionMap_mul hφring in
/-- For a homogeneous element `s` of the graded algebra over an affine open `W`, the image of the
degree-zero localization at `s` in the functions on the locus where the section of `s` does not
vanish consists of the functions whose pullbacks along the action and along the projection agree. -/
theorem mem_range_chartRingHom_iff
    (g : Γ(X, (TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus (sectionMap W d s))) :
    g ∈ Set.range φring ↔
      (ModObj.smul (M := (splitTorusOver S (Fin 1)).X) (X := Over.mk x)).left.appLE
          ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus (sectionMap W d s))
          ((snd (splitTorusOver S (Fin 1)).X (Over.mk x)).left ⁻¹ᵁ
            (TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus (sectionMap W d s))
          (chartOpen_invariant x y p p_invariant lineBundle characterTwist A sectionMap
            sectionMap_range_iff_invariant W d s) g =
        (snd (splitTorusOver S (Fin 1)).X (Over.mk x)).left.appLE
          ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus (sectionMap W d s))
          ((snd (splitTorusOver S (Fin 1)).X (Over.mk x)).left ⁻¹ᵁ
            (TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus (sectionMap W d s))
          le_rfl g := by
  let a : ((splitTorusOver S (Fin 1)).X ⊗ Over.mk x).left ⟶ X :=
    (ModObj.smul (M := (splitTorusOver S (Fin 1)).X) (X := Over.mk x)).left
  let q : ((splitTorusOver S (Fin 1)).X ⊗ Over.mk x).left ⟶ X :=
    (snd (splitTorusOver S (Fin 1)).X (Over.mk x)).left
  let U : X.Opens := (p.left : X ⟶ Y) ⁻¹ᵁ W.1
  let σ := sectionMap W d s
  let D : X.Opens := (TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus σ
  have hDU : D ≤ U := (TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus_le σ
  have haU : q ⁻¹ᵁ U ≤ a ⁻¹ᵁ U :=
    (congrArg (fun f : ((splitTorusOver S (Fin 1)).X ⊗ Over.mk x) ⟶ Over.mk y =>
      (f.left : ((splitTorusOver S (Fin 1)).X ⊗ Over.mk x).left ⟶ Y) ⁻¹ᵁ W.1)
        p_invariant).symm.le
  have haD : q ⁻¹ᵁ D ≤ a ⁻¹ᵁ D := chartOpen_invariant x y p p_invariant lineBundle characterTwist A
    sectionMap sectionMap_range_iff_invariant W d s
  have hinv : ∀ i : ℕ, TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X
      (TauCeti.tensorPow lineBundle.obj i) := isInvertible_lineBundleTensorPow lineBundle
  let τ : ∀ i : ℕ, (Scheme.Modules.pullback a).obj (TauCeti.tensorPow lineBundle.obj i) ⟶
      (Scheme.Modules.pullback q).obj (TauCeti.tensorPow lineBundle.obj i) :=
    fun i => (characterTwist i).pullbackIso.hom
  -- the sections coming from the graded algebra are the invariant ones
  have hrange : ∀ (i : ℕ) (u : Γ(TauCeti.tensorPow lineBundle.obj i, U)),
      u ∈ Set.range (sectionMap W i) ↔
        (τ i).app (q ⁻¹ᵁ U) (a.pullbackSectionsLE (TauCeti.tensorPow lineBundle.obj i) U
          (q ⁻¹ᵁ U) haU u) =
        q.pullbackSectionsLE (TauCeti.tensorPow lineBundle.obj i) U (q ⁻¹ᵁ U) le_rfl u := by
    intro i u
    rw [Scheme.Hom.pullbackSectionsLE_self]
    exact sectionMap_range_iff_invariant W i u
  let σk : ∀ k : ℕ, Γ(TauCeti.tensorPow lineBundle.obj (k * d), U) := fun k =>
    sectionMap W (k * d) ⟨s.1 ^ k, SetLike.pow_mem_graded k s.2⟩
  have hDk : ∀ k : ℕ, D ≤ (TauCeti.tensorPow lineBundle.obj (k * d)).nonvanishingLocus (σk k) :=
    fun k => chartOpen_le_nonvanishingLocus_sectionMap_pow x y p lineBundle A sectionMap
      sectionMap_one sectionMap_mul W d s k
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨n, b, hb, rfl⟩ :=
      HomogeneousLocalization.Away.mk_surjective (A.obj.gradedSectionsGrading W.1) s.2 z
    refine (map_twist_eq_iff a q (TauCeti.tensorPow lineBundle.obj (n * d)) (τ (n * d)) hDU
      (Set.preimage_mono hDU : q ⁻¹ᵁ D ≤ q ⁻¹ᵁ U) haU le_rfl haD le_rfl (σk n)
      (sectionMap W (n * d) ⟨b, hb⟩) (hDk n) _ (hφring n ⟨b, hb⟩)
      ((hrange _ _).mp ⟨_, rfl⟩)).mp ?_
    exact congrArg _ ((hrange _ _).mp ⟨_, rfl⟩)
  · intro hg
    obtain ⟨n, t, ht⟩ := (eventually_exists_sectionMap_eq_smul_pow x y p isProper_p lineBundle A
      sectionMap sectionMap_one sectionMap_mul W d s g).exists
    choose e he using exists_tensorPow_tensorPow_iso_sectionMap_pow x y p lineBundle A sectionMap
      sectionMap_one sectionMap_mul W d s
    have hq : QuasiCompact q := by
      change QuasiCompact (Limits.pullback.snd (splitTorusOver S (Fin 1)).X.hom x)
      infer_instance
    have hproj : IsProper p.left := isProper_p
    have hV : IsCompact (X := ((splitTorusOver S (Fin 1)).X ⊗ Over.mk x).left) (q ⁻¹ᵁ U) :=
      q.isCompact_preimage (p.left.isCompact_preimage W.2.isCompact)
    -- the characters
    let GZ := (TauCeti.SplitTorus.groupScheme (ULift.{0} ℤ) (Fin 1)).X
    obtain ⟨ρ, hρ⟩ := exists_ringHom_eq_cast (TauCeti.DiagonalizableGroup.groupScheme_X_left
      (ULift.{0} ℤ) (TauCeti.SplitTorus.characterGroup (Fin 1)))
    let F : MonoidAlgebra (ULift.{0} ℤ) (Multiplicative (Fin 1 →₀ ℤ)) →+*
        Γ(((splitTorusOver S (Fin 1)).X ⊗ Over.mk x).left, ⊤) :=
      ((fst (splitTorusOver S (Fin 1)).X (Over.mk x)).left ≫
        ((Over.mapPullbackAdj (specULiftZIsTerminal.from S)).counit.app GZ).left).appTop.hom.comp ρ
    let χ : ℕ → Γ(((splitTorusOver S (Fin 1)).X ⊗ Over.mk x).left, ⊤) := fun i =>
      F (MonoidAlgebra.single (Multiplicative.ofAdd
        (Finsupp.single (0 : Fin 1) (-((i : ℤ) * r)))) (1 : ULift.{0} ℤ))
    have hχ : ∀ i j, χ (j + i) = χ j * χ i := fun i j =>
      (congrArg F (single_weight_add r i j)).trans (map_mul F _ _)
    have hτ : ∀ (i : ℕ) (V : ((splitTorusOver S (Fin 1)).X ⊗ Over.mk x).left.Opens)
        (u : Γ((Scheme.Modules.pullback a).obj (TauCeti.tensorPow lineBundle.obj i), V)),
        (pullbackTensorPowComparison q lineBundle.obj i).app V ((τ i).app V u) =
          ((splitTorusOver S (Fin 1)).X ⊗ Over.mk x).left.presheaf.map V.leTop.op (χ i) •
            (TauCeti.tensorPowMap linearization.pullbackIso.hom i).app V
              ((pullbackTensorPowComparison a lineBundle.obj i).app V u) := by
      intro i V u
      have h := congrArg (fun c => ((fst (splitTorusOver S (Fin 1)).X (Over.mk x)).left ≫
        ((Over.mapPullbackAdj (specULiftZIsTerminal.from S)).counit.app GZ).left).appTop c)
        (hρ (MonoidAlgebra.single (Multiplicative.ofAdd
          (Finsupp.single (0 : Fin 1) (-((i : ℤ) * r)))) (1 : ULift.{0} ℤ)))
      exact (characterTwist_spec i V u).trans (congrArg
        (fun c => ((splitTorusOver S (Fin 1)).X ⊗ Over.mk x).left.presheaf.map V.leTop.op c •
          (TauCeti.tensorPowMap linearization.pullbackIso.hom i).app V
            ((pullbackTensorPowComparison a lineBundle.obj i).app V u)) h.symm)
    obtain ⟨k, hk⟩ := exists_twist_app_mul_pow_eq a q lineBundle.obj
      linearization.pullbackIso.hom τ χ hχ hτ haU le_rfl hV t σ (fun k => (e k).hom)
      (fun k => by rw [he k]; exact (hrange _ _).mp ⟨_, rfl⟩) (by
        have h1 : ((Scheme.Modules.pullback q).obj
            (TauCeti.tensorPow lineBundle.obj d)).nonvanishingLocus
            (q.pullbackSectionsLE (TauCeti.tensorPow lineBundle.obj d) U (q ⁻¹ᵁ U) le_rfl σ) ≤
            q ⁻¹ᵁ D := by
          rw [Scheme.Hom.nonvanishingLocus_pullbackSectionsLE]
          exact inf_le_right
        refine (map_twist_eq_iff a q (TauCeti.tensorPow lineBundle.obj (n * d)) (τ (n * d)) hDU
          (nonvanishingLocus_le _) haU le_rfl (h1.trans haD) h1 (σk n) t (hDk n) g ht
          ((hrange _ _).mp ⟨_, rfl⟩)).mpr ?_
        exact appLE_eq_of_le h1 haD le_rfl hg)
    rw [he k] at hk
    obtain ⟨b, hb⟩ := (hrange _ _).mpr hk
    have hdeg : k * d + n * d = (k + n) * d := (add_mul k n d).symm
    have hbmem : b.1 ∈ A.obj.gradedSectionsGrading W.1 ((k + n) * d) := hdeg ▸ b.2
    refine ⟨HomogeneousLocalization.Away.mk (A.obj.gradedSectionsGrading W.1) s.2 (k + n) b.1
      hbmem, ?_⟩
    refine Scheme.Modules.injective_smul_of_le_nonvanishingLocus
      (s := (TauCeti.tensorPow lineBundle.obj ((k + n) * d)).presheaf.map (homOfLE hDU).op
        (σk (k + n))) ?_ ?_
    · rw [nonvanishingLocus_map]
      exact le_inf le_rfl (hDk (k + n))
    refine (hφring (k + n) ⟨b.1, hbmem⟩).symm.trans ?_
    apply (ConcreteCategory.bijective_of_isIso ((eqToIso (congrArg
      (TauCeti.tensorPow lineBundle.obj) hdeg.symm)).hom.app D)).injective
    have hσ : (eqToIso (congrArg (TauCeti.tensorPow lineBundle.obj) hdeg.symm)).hom.app U
        (σk (k + n)) = (TauCeti.tensorPowAddIso lineBundle.obj (n * d) (k * d)).hom.app U
          (tmulRight (TauCeti.tensorPow lineBundle.obj (n * d)) (σk k) (σk n)) :=
      (sectionMap_congr x y p lineBundle A sectionMap W hdeg.symm _
        ⟨s.1 ^ k * s.1 ^ n, SetLike.mul_mem_graded (SetLike.pow_mem_graded k s.2)
          (SetLike.pow_mem_graded n s.2)⟩ (pow_add s.1 k n)).trans
        (sectionMap_mul W (n * d) (k * d) ⟨s.1 ^ n, SetLike.pow_mem_graded n s.2⟩
          ⟨s.1 ^ k, SetLike.pow_mem_graded k s.2⟩)
    have hb' := (sectionMap_congr x y p lineBundle A sectionMap W hdeg.symm ⟨b.1, hbmem⟩ b
      rfl).trans hb
    refine (map_hom_app _ hDU _).symm.trans ?_
    refine (congrArg _ hb').trans ?_
    refine (map_addIso_tmulRight_eq_smul lineBundle.obj (n * d) (k * d) hDU (σk k) t (σk n) g
      ht).trans ?_
    rw [Scheme.Modules.Hom.app_smul, ← map_hom_app _ hDU, hσ]

end ChartInvariant

end HodgeAtoms
