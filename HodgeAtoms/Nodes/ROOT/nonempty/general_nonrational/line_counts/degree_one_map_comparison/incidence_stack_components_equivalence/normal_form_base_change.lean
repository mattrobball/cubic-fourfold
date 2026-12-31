module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.p1_charts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.projective_coordinate_point
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fin.VecNotation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.projective_coordinate_point.api

public section

open AlgebraicGeometry CategoryTheory Limits MvPolynomial

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

local notation:max "P1" A:max => ProjectiveSpace (Fin 2) (Spec (CommRingCat.of A))

/-- Forward map for base change of the projective line along `Spec K → Spec A`. -/
noncomputable def plbcHom
    {A K : Type} [CommRing A] [CommRing K] [Algebra A K] :
    pullback (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A)))
        (Spec.map (CommRingCat.ofHom (algebraMap A K)))
      ⟶ P1 K := by
  classical
  let S := Spec (CommRingCat.of A)
  let SK := Spec (CommRingCat.of K)
  let Pz := Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0, 0} ℤ))
  let a : S ⟶ ⊤_ Scheme.{0} := terminal.from S
  let aK : SK ⟶ ⊤_ Scheme.{0} := terminal.from SK
  let b : Pz ⟶ ⊤_ Scheme.{0} := terminal.from Pz
  let t : SK ⟶ S := Spec.map (CommRingCat.ofHom (algebraMap A K))
  dsimp only [ProjectiveSpace, ProjectiveSpace.toBase]
  exact pullback.lift (pullback.snd (pullback.fst a b) t)
    (pullback.fst (pullback.fst a b) t ≫ pullback.snd a b)
    (Subsingleton.elim _ _)

/-- Backward map for base change of the projective line along `Spec K → Spec A`. -/
noncomputable def plbcInv
    {A K : Type} [CommRing A] [CommRing K] [Algebra A K] :
    P1 K ⟶ pullback (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A)))
        (Spec.map (CommRingCat.ofHom (algebraMap A K))) := by
  classical
  let S := Spec (CommRingCat.of A)
  let SK := Spec (CommRingCat.of K)
  let Pz := Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0, 0} ℤ))
  let a : S ⟶ ⊤_ Scheme.{0} := terminal.from S
  let aK : SK ⟶ ⊤_ Scheme.{0} := terminal.from SK
  let b : Pz ⟶ ⊤_ Scheme.{0} := terminal.from Pz
  let t : SK ⟶ S := Spec.map (CommRingCat.ofHom (algebraMap A K))
  dsimp only [ProjectiveSpace, ProjectiveSpace.toBase]
  let inner : pullback aK b ⟶ pullback a b :=
    pullback.lift (pullback.fst aK b ≫ t) (pullback.snd aK b)
      (Subsingleton.elim _ _)
  exact pullback.lift inner (pullback.fst aK b) (pullback.lift_fst _ _ _)

/-- Projection identities for `plbcHom`. -/
theorem plbcHom_toBase
    {A K : Type} [CommRing A] [CommRing K] [Algebra A K] :
    plbcHom (A := A) (K := K) ≫
        ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of K)) =
      pullback.snd (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A)))
        (Spec.map (CommRingCat.ofHom (algebraMap A K))) := by
  classical
  let S := Spec (CommRingCat.of A)
  let SK := Spec (CommRingCat.of K)
  let Pz := Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0, 0} ℤ))
  let a : S ⟶ ⊤_ Scheme.{0} := terminal.from S
  let aK : SK ⟶ ⊤_ Scheme.{0} := terminal.from SK
  let b : Pz ⟶ ⊤_ Scheme.{0} := terminal.from Pz
  let t : SK ⟶ S := Spec.map (CommRingCat.ofHom (algebraMap A K))
  dsimp only [plbcHom, ProjectiveSpace, ProjectiveSpace.toBase]
  exact pullback.lift_fst _ _ _

/-- Projection to absolute projective space for `plbcHom`. -/
theorem plbcHom_snd
    {A K : Type} [CommRing A] [CommRing K] [Algebra A K] :
    plbcHom (A := A) (K := K) ≫
        pullback.snd (terminal.from (Spec (CommRingCat.of K)))
          (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 2)
            (ULift.{0, 0} ℤ)))) =
      pullback.fst (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A)))
          (Spec.map (CommRingCat.ofHom (algebraMap A K))) ≫
        pullback.snd (terminal.from (Spec (CommRingCat.of A)))
          (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 2)
            (ULift.{0, 0} ℤ)))) := by
  classical
  let S := Spec (CommRingCat.of A)
  let SK := Spec (CommRingCat.of K)
  let Pz := Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0, 0} ℤ))
  let a : S ⟶ ⊤_ Scheme.{0} := terminal.from S
  let aK : SK ⟶ ⊤_ Scheme.{0} := terminal.from SK
  let b : Pz ⟶ ⊤_ Scheme.{0} := terminal.from Pz
  let t : SK ⟶ S := Spec.map (CommRingCat.ofHom (algebraMap A K))
  dsimp only [plbcHom, ProjectiveSpace, ProjectiveSpace.toBase]
  exact pullback.lift_snd _ _ _

/-- Projection identities for `plbcInv`. -/
theorem plbcInv_fst
    {A K : Type} [CommRing A] [CommRing K] [Algebra A K] :
    plbcInv (A := A) (K := K) ≫
        pullback.fst (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A)))
          (Spec.map (CommRingCat.ofHom (algebraMap A K))) =
      pullback.lift (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of K)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap A K)))
        (pullback.snd (terminal.from (Spec (CommRingCat.of K)))
          (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 2)
            (ULift.{0, 0} ℤ)))))
        (Subsingleton.elim _ _) := by
  classical
  let S := Spec (CommRingCat.of A)
  let SK := Spec (CommRingCat.of K)
  let Pz := Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0, 0} ℤ))
  let a : S ⟶ ⊤_ Scheme.{0} := terminal.from S
  let aK : SK ⟶ ⊤_ Scheme.{0} := terminal.from SK
  let b : Pz ⟶ ⊤_ Scheme.{0} := terminal.from Pz
  let t : SK ⟶ S := Spec.map (CommRingCat.ofHom (algebraMap A K))
  dsimp only [plbcInv, ProjectiveSpace, ProjectiveSpace.toBase]
  exact pullback.lift_fst _ _ _

/-- Projection to `Spec K` for `plbcInv`. -/
theorem plbcInv_snd
    {A K : Type} [CommRing A] [CommRing K] [Algebra A K] :
    plbcInv (A := A) (K := K) ≫
        pullback.snd (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A)))
          (Spec.map (CommRingCat.ofHom (algebraMap A K))) =
      ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of K)) := by
  classical
  let S := Spec (CommRingCat.of A)
  let SK := Spec (CommRingCat.of K)
  let Pz := Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0, 0} ℤ))
  let a : S ⟶ ⊤_ Scheme.{0} := terminal.from S
  let aK : SK ⟶ ⊤_ Scheme.{0} := terminal.from SK
  let b : Pz ⟶ ⊤_ Scheme.{0} := terminal.from Pz
  let t : SK ⟶ S := Spec.map (CommRingCat.ofHom (algebraMap A K))
  dsimp only [plbcInv, ProjectiveSpace, ProjectiveSpace.toBase]
  exact pullback.lift_snd _ _ _

/-- The base-change isomorphism of the projective line along an affine base change ℙ¹_A ×_A Spec K ≅ ℙ¹_K. -/
noncomputable def projectiveLineBaseChangeIso
    {A K : Type} [CommRing A] [CommRing K] [Algebra A K] :
    pullback (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A)))
        (Spec.map (CommRingCat.ofHom (algebraMap A K)))
      ≅ P1 K := by
  classical
  let S := Spec (CommRingCat.of A)
  let SK := Spec (CommRingCat.of K)
  let Pz := Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0, 0} ℤ))
  let a : S ⟶ ⊤_ Scheme.{0} := terminal.from S
  let aK : SK ⟶ ⊤_ Scheme.{0} := terminal.from SK
  let b : Pz ⟶ ⊤_ Scheme.{0} := terminal.from Pz
  let t : SK ⟶ S := Spec.map (CommRingCat.ofHom (algebraMap A K))
  dsimp only [ProjectiveSpace, ProjectiveSpace.toBase]
  refine ⟨plbcHom, plbcInv, ?_, ?_⟩
  · -- hom ≫ inv = id on the pullback
    dsimp only [plbcHom, plbcInv]
    let inner : pullback aK b ⟶ pullback a b :=
      pullback.lift (pullback.fst aK b ≫ t) (pullback.snd aK b)
        (Subsingleton.elim _ _)
    have hinner_q : inner ≫ pullback.fst a b = pullback.fst aK b ≫ t :=
      pullback.lift_fst _ _ _
    have hinner_snd : inner ≫ pullback.snd a b = pullback.snd aK b :=
      pullback.lift_snd _ _ _
    let φ : pullback (pullback.fst a b) t ⟶ pullback aK b :=
      pullback.lift (pullback.snd (pullback.fst a b) t)
        (pullback.fst (pullback.fst a b) t ≫ pullback.snd a b)
        (Subsingleton.elim _ _)
    have hφ_fst : φ ≫ pullback.fst aK b = pullback.snd (pullback.fst a b) t :=
      pullback.lift_fst _ _ _
    have hφ_snd : φ ≫ pullback.snd aK b =
        pullback.fst (pullback.fst a b) t ≫ pullback.snd a b :=
      pullback.lift_snd _ _ _
    let ψ : pullback aK b ⟶ pullback (pullback.fst a b) t :=
      pullback.lift inner (pullback.fst aK b) (by rw [hinner_q])
    have hψ_fst : ψ ≫ pullback.fst (pullback.fst a b) t = inner :=
      pullback.lift_fst _ _ _
    have hψ_snd : ψ ≫ pullback.snd (pullback.fst a b) t = pullback.fst aK b :=
      pullback.lift_snd _ _ _
    change φ ≫ ψ = 𝟙 _
    refine pullback.hom_ext ?_ ?_
    · change (φ ≫ ψ) ≫ pullback.fst (pullback.fst a b) t = _
      rw [Category.assoc, hψ_fst]
      have hinner_comp : φ ≫ inner = pullback.fst (pullback.fst a b) t := by
        refine pullback.hom_ext ?_ ?_
        · change (φ ≫ inner) ≫ pullback.fst a b = _
          rw [Category.assoc, hinner_q, ← Category.assoc, hφ_fst, pullback.condition]
        · change (φ ≫ inner) ≫ pullback.snd a b = _
          rw [Category.assoc, hinner_snd, hφ_snd]
      rw [hinner_comp, Category.id_comp]
    · change (φ ≫ ψ) ≫ pullback.snd (pullback.fst a b) t = _
      rw [Category.assoc, hψ_snd, hφ_fst, Category.id_comp]
  · -- inv ≫ hom = id on projective line
    dsimp only [plbcHom, plbcInv]
    let inner : pullback aK b ⟶ pullback a b :=
      pullback.lift (pullback.fst aK b ≫ t) (pullback.snd aK b)
        (Subsingleton.elim _ _)
    have hinner_q : inner ≫ pullback.fst a b = pullback.fst aK b ≫ t :=
      pullback.lift_fst _ _ _
    have hinner_snd : inner ≫ pullback.snd a b = pullback.snd aK b :=
      pullback.lift_snd _ _ _
    let φ : pullback (pullback.fst a b) t ⟶ pullback aK b :=
      pullback.lift (pullback.snd (pullback.fst a b) t)
        (pullback.fst (pullback.fst a b) t ≫ pullback.snd a b)
        (Subsingleton.elim _ _)
    have hφ_fst : φ ≫ pullback.fst aK b = pullback.snd (pullback.fst a b) t :=
      pullback.lift_fst _ _ _
    have hφ_snd : φ ≫ pullback.snd aK b =
        pullback.fst (pullback.fst a b) t ≫ pullback.snd a b :=
      pullback.lift_snd _ _ _
    let ψ : pullback aK b ⟶ pullback (pullback.fst a b) t :=
      pullback.lift inner (pullback.fst aK b) (by rw [hinner_q])
    have hψ_fst : ψ ≫ pullback.fst (pullback.fst a b) t = inner :=
      pullback.lift_fst _ _ _
    have hψ_snd : ψ ≫ pullback.snd (pullback.fst a b) t = pullback.fst aK b :=
      pullback.lift_snd _ _ _
    change ψ ≫ φ = 𝟙 _
    refine pullback.hom_ext ?_ ?_
    · change (ψ ≫ φ) ≫ pullback.fst aK b = _
      rw [Category.assoc, hφ_fst, hψ_snd, Category.id_comp]
    · change (ψ ≫ φ) ≫ pullback.snd aK b = _
      rw [Category.assoc, hφ_snd, ← Category.assoc, hψ_fst, hinner_snd, Category.id_comp]

/-- The base-change isomorphism of the projective line is compatible with the structure maps. -/
theorem projectiveLineBaseChangeIso_hom_toBase
    {A K : Type} [CommRing A] [CommRing K] [Algebra A K] :
    (projectiveLineBaseChangeIso (A := A) (K := K)).hom ≫
        pullback.fst (terminal.from (Spec (CommRingCat.of K)))
          (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 2)
            (ULift.{0, 0} ℤ)))) =
      pullback.snd (pullback.fst (terminal.from (Spec (CommRingCat.of A)))
          (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 2)
            (ULift.{0, 0} ℤ)))))
        (Spec.map (CommRingCat.ofHom (algebraMap A K))) := by
  change plbcHom (A := A) (K := K) ≫
      pullback.fst (terminal.from (Spec (CommRingCat.of K)))
        (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 2)
          (ULift.{0, 0} ℤ)))) =
    pullback.snd (pullback.fst (terminal.from (Spec (CommRingCat.of A)))
        (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 2)
          (ULift.{0, 0} ℤ)))))
      (Spec.map (CommRingCat.ofHom (algebraMap A K)))
  exact plbcHom_toBase

/-- The base-change isomorphism of the projective line is compatible with the projection to
absolute projective space. -/
theorem projectiveLineBaseChangeIso_hom_snd
    {A K : Type} [CommRing A] [CommRing K] [Algebra A K] :
    (projectiveLineBaseChangeIso (A := A) (K := K)).hom ≫
        pullback.snd (terminal.from (Spec (CommRingCat.of K)))
          (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 2)
            (ULift.{0, 0} ℤ)))) =
      pullback.fst (pullback.fst (terminal.from (Spec (CommRingCat.of A)))
          (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 2)
            (ULift.{0, 0} ℤ)))))
          (Spec.map (CommRingCat.ofHom (algebraMap A K))) ≫
        pullback.snd (terminal.from (Spec (CommRingCat.of A)))
          (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 2)
            (ULift.{0, 0} ℤ)))) := by
  change plbcHom (A := A) (K := K) ≫
      pullback.snd (terminal.from (Spec (CommRingCat.of K)))
        (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 2)
          (ULift.{0, 0} ℤ)))) =
    pullback.fst (pullback.fst (terminal.from (Spec (CommRingCat.of A)))
        (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 2)
          (ULift.{0, 0} ℤ)))))
        (Spec.map (CommRingCat.ofHom (algebraMap A K))) ≫
      pullback.snd (terminal.from (Spec (CommRingCat.of A)))
        (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 2)
          (ULift.{0, 0} ℤ)))) 
  exact plbcHom_snd

/-- A lift to the pullback of the projective line along `Spec K → Spec A` of a coordinate point
over `A` is the corresponding coordinate point over `K`. -/
theorem projectiveCoordinatePoint_baseChange_lift
    {A K B : Type} [CommRing A] [CommRing K] [CommRing B]
    [Algebra A K] [Algebra K B] [Algebra A B] [IsScalarTower A K B]
    (v : Fin 2 → B) (hv : Ideal.span (Set.range v) = ⊤)
    (b : Spec (CommRingCat.of B) ⟶
      pullback (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A)))
        (Spec.map (CommRingCat.ofHom (algebraMap A K))))
    (hb_fst : b ≫ pullback.fst (ProjectiveSpace.toBase (Fin 2)
        (Spec (CommRingCat.of A))) (Spec.map (CommRingCat.ofHom (algebraMap A K))) =
      projectiveCoordinatePoint (R := A) v hv)
    (hb_snd : b ≫ pullback.snd (ProjectiveSpace.toBase (Fin 2)
        (Spec (CommRingCat.of A))) (Spec.map (CommRingCat.ofHom (algebraMap A K))) =
      Spec.map (CommRingCat.ofHom (algebraMap K B))) :
    b ≫ (projectiveLineBaseChangeIso (A := A) (K := K)).hom =
      projectiveCoordinatePoint (R := K) v hv := by
  classical
  let S := Spec (CommRingCat.of A)
  let SK := Spec (CommRingCat.of K)
  let Pz := Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0, 0} ℤ))
  let a : S ⟶ ⊤_ Scheme.{0} := terminal.from S
  let aK : SK ⟶ ⊤_ Scheme.{0} := terminal.from SK
  let bz : Pz ⟶ ⊤_ Scheme.{0} := terminal.from Pz
  let t : SK ⟶ S := Spec.map (CommRingCat.ofHom (algebraMap A K))
  dsimp only [ProjectiveSpace, ProjectiveSpace.toBase] at b hb_fst hb_snd ⊢
  apply pullback.hom_ext
  · erw [Category.assoc, projectiveLineBaseChangeIso_hom_toBase (A := A) (K := K)]
    have hpt : projectiveCoordinatePoint (R := K) (A := B) v hv ≫
        pullback.fst (terminal.from (Spec (CommRingCat.of K)))
          (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 2)
            (ULift.{0, 0} ℤ)))) = Spec.map (CommRingCat.ofHom (algebraMap K B)) := by
      simpa only [ProjectiveSpace, ProjectiveSpace.toBase] using
        projectiveCoordinatePoint_toBase (R := K) (A := B) v hv
    erw [hpt]
    exact hb_snd
  · erw [Category.assoc, projectiveLineBaseChangeIso_hom_snd (A := A) (K := K),
      ← Category.assoc, hb_fst]
    obtain ⟨hfA, hA⟩ := projectiveCoordinatePoint_snd (R := A) (A := B) v hv
    obtain ⟨hfK, hK⟩ := projectiveCoordinatePoint_snd (R := K) (A := B) v hv
    erw [hA, hK]

end HodgeAtoms
