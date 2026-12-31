module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data.coordinate_inclusion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data.restricted_section.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.section_homs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.image_subalgebra
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.character_independence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.character_twist
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.tensorPow_comparison
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated
import StacksFrontier.AlgebraicGeometry.Modules.SectionsLeftExact

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite
open Scheme.Modules
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing
  (QuasiCoherentGradedAlgebra)
open scoped MonObj DirectSum

namespace HodgeAtoms

/-- The coordinate subalgebra of a chamber. Suppose the restriction of homogeneous coordinates to
the embedded scheme is multiplicative and sends a coordinate of weight `χ` to a section of weight
`χ` for the linearization, and that every coordinate is a sum of coordinates of pure weights. Then
the invariant sections which are restrictions of coordinates form a graded quasi-coherent
subalgebra satisfying `IsTwistedCoordinateInclusion`. It agrees with the invariant algebra in every
degree in which all sections of the line bundle are restrictions of coordinates. -/
theorem exists_twistedCoordinateInclusion {K : Type} [Field K] [Infinite K] {X Y : Scheme.{0}}
    {x : X ⟶ Spec (.of K)} {y : Y ⟶ Spec (.of K)}
    [ModObj (splitTorusOver (Spec (.of K)) (Fin 1)).X (Over.mk x)]
    [ModObj (splitTorusOver (Spec (.of K)) (Fin 1)).X (Over.mk y)] {p : Over.mk x ⟶ Over.mk y}
    (chamber : RelativeGitChamber x y p)
    [QuasiCompact (p.left : X ⟶ Y)] [QuasiSeparated (p.left : X ⟶ Y)]
    (A : CommMon (GradedObject ℕ Y.Modules)) [∀ d, (A.X d).IsQuasicoherent]
    (i : X ⟶ A.relativeProj) (hi : i ≫ A.relativeProjToBase = p.left)
    (Q : RelativeProjCoordinateQuotient A i p.left hi)
    (weight : (W : Y.Opens) → (d : ℕ) → ℤ → Set Γ(A.X d, W))
    (tw : ∀ d : ℕ, (Scheme.Modules.pullback i).obj
      (A.relativeProjTwistingSheaf (d : ℤ)) ≅ chamber.gradedSheaf d)
    (r : ℤ) (hr : r ∈ chamber.twists)
    (hone : ∀ W : Y.affineOpens,
      (tw 0).hom.app ((p.left : X ⟶ Y) ⁻¹ᵁ W.1) (restrictedProjCoordinateSection A i p.left hi
          W.1 0 (GradedMonoid.GOne.one (A := fun n => Γ(A.X n, W.1)))) =
        (1 : Γ(X, (p.left : X ⟶ Y) ⁻¹ᵁ W.1)))
    (hmul : ∀ (W : Y.affineOpens) (m n : ℕ) (a : Γ(A.X m, W.1)) (b : Γ(A.X n, W.1)),
      (tw (m + n)).hom.app ((p.left : X ⟶ Y) ⁻¹ᵁ W.1) (restrictedProjCoordinateSection A i p.left
          hi W.1 (m + n) (GradedMonoid.GMul.mul (A := fun n => Γ(A.X n, W.1)) a b)) =
        (TauCeti.tensorPowAddIso chamber.lineBundle.obj n m).hom.app
          ((p.left : X ⟶ Y) ⁻¹ᵁ W.1)
          (tmulRight (TauCeti.tensorPow chamber.lineBundle.obj n)
            (L := TauCeti.tensorPow chamber.lineBundle.obj m)
            (U := (p.left : X ⟶ Y) ⁻¹ᵁ W.1)
            ((tw m).hom.app ((p.left : X ⟶ Y) ⁻¹ᵁ W.1)
              (restrictedProjCoordinateSection A i p.left hi W.1 m a))
            ((tw n).hom.app ((p.left : X ⟶ Y) ⁻¹ᵁ W.1)
              (restrictedProjCoordinateSection A i p.left hi W.1 n b))))
    (hweight : ∀ (W : Y.affineOpens) (d : ℕ) (χ : ℤ) (a : Γ(A.X d, W.1)), a ∈ weight W.1 d χ →
      let G := (splitTorusOver (Spec (.of K)) (Fin 1)).X
      let pX : X ⟶ Y := p.left
      let P : Scheme.{0} := (G ⊗ Over.mk x).left
      let a_X : P ⟶ X := (Over.forget _).map (ModObj.smul (M := G) (X := Over.mk x))
      let q_X : P ⟶ X := (Over.forget _).map (snd G (Over.mk x))
      let π : P ⟶ G.left := (Over.forget _).map (fst G (Over.mk x))
      let prZ := ((Over.mapPullbackAdj (specULiftZIsTerminal.from (Spec (.of K)))).counit.app
        (TauCeti.SplitTorus.groupScheme (ULift.{0} ℤ) (Fin 1)).X).left
      ∀ hpre : q_X ⁻¹ᵁ (pX ⁻¹ᵁ W.1) ≤ a_X ⁻¹ᵁ (pX ⁻¹ᵁ W.1),
        let u : Γ(TauCeti.tensorPow chamber.lineBundle.obj d, pX ⁻¹ᵁ W.1) :=
          (tw d).hom.app (pX ⁻¹ᵁ W.1) (restrictedProjCoordinateSection A i pX hi W.1 d a)
        (chamber.characterTwist 0 d).pullbackIso.hom.app (q_X ⁻¹ᵁ (pX ⁻¹ᵁ W.1))
            (Scheme.Hom.pullbackSectionsLE a_X (TauCeti.tensorPow chamber.lineBundle.obj d)
              (pX ⁻¹ᵁ W.1) (q_X ⁻¹ᵁ (pX ⁻¹ᵁ W.1)) hpre u) =
          rankOneTorusCharacterOnOpen (π ≫ prZ) (q_X ⁻¹ᵁ (pX ⁻¹ᵁ W.1)) χ •
            Scheme.Hom.pullbackSections q_X (TauCeti.tensorPow chamber.lineBundle.obj d)
              (pX ⁻¹ᵁ W.1) u)
    (hzero : ∀ (W : Y.affineOpens) (d : ℕ) (χ : ℤ), (0 : Γ(A.X d, W.1)) ∈ weight W.1 d χ)
    (hdecomp : ∀ (W : Y.affineOpens) (d : ℕ) (a : Γ(A.X d, W.1)),
      ∃ (t : Finset ℤ) (f : ℤ → Γ(A.X d, W.1)),
        (∀ χ ∈ t, f χ ∈ weight W.1 d χ) ∧ a = ∑ χ ∈ t, f χ) :
    ∃ (D : QuasiCoherentGradedAlgebra Y)
      (φ : D.obj ⟶ (chamber.invariantGradedAlgebra r hr).obj),
      IsTwistedCoordinateInclusion chamber A i hi Q weight tw r hr φ ∧
      ∀ d : ℕ, (∀ (W : Y.affineOpens) (s : Γ(chamber.gradedSheaf d, (p.left : X ⟶ Y) ⁻¹ᵁ W.1)),
          ∃ a : Γ(A.X d, W.1), (tw d).hom.app ((p.left : X ⟶ Y) ⁻¹ᵁ W.1)
            (restrictedProjCoordinateSection A i p.left hi W.1 d a) = s) →
        IsIso (φ.hom.hom d) := by
  classical
  let p' : X ⟶ Y := p.left
  let B := chamber.invariantGradedAlgebra r hr
  let T (d : ℕ) : X.Modules := TauCeti.tensorPow chamber.lineBundle.obj d
  have hqc : ∀ d, (T d).IsQuasicoherent := fun d => by
    have : chamber.lineBundle.obj.IsQuasicoherent := inferInstance
    exact inferInstanceAs (TauCeti.tensorPow chamber.lineBundle.obj d).IsQuasicoherent
  let N (d : ℕ) : Y.Modules := (Scheme.Modules.pushforward p').obj (T d)
  have hN : ∀ d, (N d).IsQuasicoherent := fun d =>
    inferInstanceAs ((Scheme.Modules.pushforward p').obj (T d)).IsQuasicoherent
  choose e he using fun d => exists_invariantSections_hom chamber r hr d
  choose res hres using fun d => exists_restrictedProjCoordinateSection_hom A i p' hi d
    (chamber.gradedSheaf d) (tw d)
  -- Sections of the pushforward, seen as sections of the tensor power.
  let ρ (W : Y.affineOpens) (d : ℕ) (a : Γ(A.X d, W.1)) : Γ(T d, p' ⁻¹ᵁ W.1) :=
    (tw d).hom.app (p' ⁻¹ᵁ W.1) (restrictedProjCoordinateSection A i p' hi W.1 d a)
  let ε (W : Y.affineOpens) (d : ℕ) (t : Γ(B.obj.X d, W.1)) : Γ(T d, p' ⁻¹ᵁ W.1) :=
    (e d).app W.1 t
  have hρ (W : Y.affineOpens) (d : ℕ) (a : Γ(A.X d, W.1)) :
      (res d).app W.1 a = ρ W d a := hres d W.1 a
  have hε (W : Y.affineOpens) (d : ℕ) (t : Γ(B.obj.X d, W.1)) :
      ε W d t = chamber.sectionMap r hr W d
        ⟨DirectSum.of _ d t, B.obj.of_mem_gradedSectionsGrading d t⟩ := he d W t
  have hsec_eq (W : Y.affineOpens) (d : ℕ) (z : B.obj.gradedSectionsGrading W.1 d)
      (t : Γ(B.obj.X d, W.1)) (h : z.1 = DirectSum.of _ d t) :
      chamber.sectionMap r hr W d z = ε W d t := by
    rw [hε]
    exact congrArg _ (Subtype.ext h)
  -- The unit and the products of invariant sections.
  have hBone (W : Y.affineOpens) :
      ε W 0 (GradedMonoid.GOne.one (A := fun n => Γ(B.obj.X n, W.1))) =
        (1 : Γ(X, p' ⁻¹ᵁ W.1)) := by
    rw [← hsec_eq W 0 ⟨1, SetLike.one_mem_graded _⟩ _ (DirectSum.one_def _)]
    exact chamber.sectionMap_one r hr W
  have hBmul (W : Y.affineOpens) (m n : ℕ) (s : Γ(B.obj.X m, W.1)) (t : Γ(B.obj.X n, W.1)) :
      ε W (m + n) (GradedMonoid.GMul.mul (A := fun n => Γ(B.obj.X n, W.1)) s t) =
        (TauCeti.tensorPowAddIso chamber.lineBundle.obj n m).hom.app (p' ⁻¹ᵁ W.1)
          (tmulRight (T n) (L := T m) (U := p' ⁻¹ᵁ W.1) (ε W m s) (ε W n t)) := by
    rw [hε W m s, hε W n t]
    refine Eq.trans ?_ (chamber.sectionMap_mul r hr W n m
      ⟨DirectSum.of _ n t, B.obj.of_mem_gradedSectionsGrading n t⟩
      ⟨DirectSum.of _ m s, B.obj.of_mem_gradedSectionsGrading m s⟩)
    exact (hsec_eq W (m + n) _ _ (DirectSum.of_mul_of _ _)).symm
  have hAmul (W : Y.affineOpens) (m n : ℕ) (a : Γ(A.X m, W.1)) (b : Γ(A.X n, W.1)) :
      ρ W (m + n) (GradedMonoid.GMul.mul (A := fun n => Γ(A.X n, W.1)) a b) =
        (TauCeti.tensorPowAddIso chamber.lineBundle.obj n m).hom.app (p' ⁻¹ᵁ W.1)
          (tmulRight (T n) (L := T m) (U := p' ⁻¹ᵁ W.1) (ρ W m a) (ρ W n b)) :=
    hmul W m n a b
  -- The subalgebra.
  obtain ⟨D, φ, hmono, hrange⟩ := exists_gradedSubalgebra_of_mem_image B (fun d => A.X d) N res e
    (fun W => by
      refine ⟨GradedMonoid.GOne.one (A := fun n => Γ(A.X n, W.1)), ?_⟩
      refine (hρ W 0 _).trans ((hone W).trans ((hBone W).symm.trans ?_))
      refine congrArg ((e 0).app W.1) ?_
      refine (CommMon.sections_gOne_def B.obj W.1).trans ?_
      rw [Scheme.Modules.sectionsFunctor_ε]
      rfl)
    (fun W m n s t ha hb => by
      obtain ⟨a, ha⟩ := ha
      obtain ⟨b, hb⟩ := hb
      refine ⟨GradedMonoid.GMul.mul (A := fun n => Γ(A.X n, W.1)) a b, ?_⟩
      have ha' : ρ W m a = ε W m s := (hρ W m a).symm.trans ha
      have hb' : ρ W n b = ε W n t := (hρ W n b).symm.trans hb
      have key := hAmul W m n a b
      rw [ha', hb'] at key
      refine (hρ W (m + n) _).trans (key.trans ((hBmul W m n s t).symm.trans ?_))
      refine congrArg ((e (m + n)).app W.1) ?_
      exact (CommMon.sections_gMul_def B.obj W.1 s t).trans
        (congrArg _ (tmulRight_apply (B.obj.toMon.X m) t s).symm))
  refine ⟨D, φ.hom, ?_, fun d hsurj => ?_⟩
  swap
  · -- all sections of degree `d` are restrictions of coordinates
    have hbij : ∀ W : Y.affineOpens, IsIso ((φ.hom.hom.hom d).app W.1) := by
      intro W
      rw [ConcreteCategory.isIso_iff_bijective]
      have := hmono d
      refine ⟨Stacks.AlgebraicGeometry.Modules.injective_app_of_mono _ _, fun t => ?_⟩
      obtain ⟨a, ha⟩ := hsurj W (ε W d t)
      exact (hrange W d t).2 ⟨a, (hρ W d a).trans ha⟩
    exact Scheme.Modules.Hom.isIso_of_isBasis (φ.hom.hom.hom d)
      (B := fun W : Y.affineOpens => W.1) (by simpa using Y.isBasis_affineOpens) hbij
  rw [isTwistedCoordinateInclusion_iff]
  intro W
  -- Restriction of coordinates and classes in the coordinate quotient.
  let mk (d : ℕ) (a : Γ(A.X d, W.1)) : (⨁ n, Γ(A.X n, W.1)) ⧸ (Q.ideal W).toIdeal :=
    Ideal.Quotient.mk (Q.ideal W).toIdeal (DirectSum.of _ d a)
  have hmk_mem (d : ℕ) (a : Γ(A.X d, W.1)) : mk d a ∈ (Q.ideal W).quotientGrading d :=
    TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ (A.of_mem_gradedSectionsGrading d a)
  have hQ (d : ℕ) (a : Γ(A.X d, W.1)) :
      (tw d).hom.app (p' ⁻¹ᵁ W.1) (Q.restrict W d ⟨mk d a, hmk_mem d a⟩) = ρ W d a :=
    congrArg ((tw d).hom.app (p' ⁻¹ᵁ W.1)) (Q.restrict_mk W d a)
  have hF (d : ℕ) (a b : Γ(A.X d, W.1)) (h : ρ W d a = ρ W d b) : mk d a = mk d b := by
    have hinj : Function.Injective ((tw d).hom.app (p' ⁻¹ᵁ W.1)) :=
      Stacks.AlgebraicGeometry.Modules.injective_app_of_mono _ _
    exact congrArg Subtype.val
      ((Q.restrict W d).injective (hinj ((hQ d a).trans (h.trans (hQ d b).symm))))
  have hG (d : ℕ) (a b : Γ(A.X d, W.1)) (h : mk d a = mk d b) : ρ W d a = ρ W d b := by
    have h' : (⟨mk d a, hmk_mem d a⟩ : (Q.ideal W).quotientGrading d) = ⟨mk d b, hmk_mem d b⟩ :=
      Subtype.ext h
    rw [← hQ d a, ← hQ d b, h']
  -- The class attached to a section of the subalgebra.
  let β (d : ℕ) (s : Γ(D.obj.X d, W.1)) : Γ(T d, p' ⁻¹ᵁ W.1) :=
    ε W d ((φ.hom.hom.hom d).app W.1 s)
  have hgood (d : ℕ) (s : Γ(D.obj.X d, W.1)) : ∃ a, ρ W d a = β d s := by
    obtain ⟨a, ha⟩ := (hrange W d _).1 ⟨s, rfl⟩
    exact ⟨a, (hρ W d a).symm.trans ha⟩
  choose lift hlift using hgood
  have hβ_add (d : ℕ) (s t : Γ(D.obj.X d, W.1)) : β d (s + t) = β d s + β d t := by
    exact (congrArg ((e d).app W.1) (map_add ((φ.hom.hom.hom d).app W.1).hom s t)).trans
      (map_add ((e d).app W.1).hom _ _)
  have hρ_add (d : ℕ) (a b : Γ(A.X d, W.1)) : ρ W d (a + b) = ρ W d a + ρ W d b := by
    change (tw d).hom.app _ (restrictedProjCoordinateSection A i p' hi W.1 d (a + b)) = _
    rw [restrictedProjCoordinateSection_add, map_add]
    rfl
  have hsmul (d : ℕ) (c : Γ(Y, W.1)) (s : Γ(D.obj.X d, W.1)) :
      ρ W d (c • lift d s) = ρ W d (lift d (c • s)) := by
    rw [← hρ]
    refine ((res d).app_smul c (lift d s)).trans ?_
    rw [hρ, hlift]
    refine Eq.trans ?_ (hlift d (c • s)).symm
    exact ((congrArg ((e d).app W.1) (Scheme.Modules.Hom.app_smul (φ.hom.hom.hom d) c s)).trans
      (Scheme.Modules.Hom.app_smul (e d) c _)).symm
  let J (d : ℕ) : Γ(D.obj.X d, W.1) →ₗ[Γ(Y, W.1)]
      ((⨁ n, Γ(A.X n, W.1)) ⧸ (Q.ideal W).toIdeal) :=
    { toFun := fun s => mk d (lift d s)
      map_add' := fun s t => by
        have h : mk d (lift d (s + t)) = mk d (lift d s + lift d t) :=
          hF d _ _ (by rw [hρ_add, hlift, hlift, hlift, hβ_add])
        refine h.trans ?_
        simp only [mk, map_add]
      map_smul' := fun c s => by
        have h : mk d (lift d (c • s)) = mk d (c • lift d s) := hF d _ _ (hsmul d c s).symm
        refine h.trans ?_
        change Ideal.Quotient.mkₐ Γ(Y, W.1) (Q.ideal W).toIdeal
            (DirectSum.lof Γ(Y, W.1) ℕ (fun n => Γ(A.X n, W.1)) d (c • lift d s)) =
          c • Ideal.Quotient.mkₐ Γ(Y, W.1) (Q.ideal W).toIdeal
            (DirectSum.lof Γ(Y, W.1) ℕ (fun n => Γ(A.X n, W.1)) d (lift d s))
        rw [_root_.map_smul, _root_.map_smul] }
  -- The morphism of graded rings of sections induced by `φ`.
  have hΦ (d : ℕ) (s : Γ(D.obj.X d, W.1)) :
      CommMon.gradedSectionsGradedHom φ.hom W.1 (DirectSum.of _ d s) =
        DirectSum.of _ d ((φ.hom.hom.hom d).app W.1 s) := by
    rw [CommMon.gradedSectionsGradedHom_apply]
    exact CommMon.gradedSectionsMap_of φ.hom W.1 d s
  have hβ_one : β 0 (GradedMonoid.GOne.one (A := fun n => Γ(D.obj.X n, W.1))) =
      (1 : Γ(X, p' ⁻¹ᵁ W.1)) := by
    have h : DirectSum.of (fun n => Γ(B.obj.X n, W.1)) 0 ((φ.hom.hom.hom 0).app W.1
          (GradedMonoid.GOne.one (A := fun n => Γ(D.obj.X n, W.1)))) =
        DirectSum.of (fun n => Γ(B.obj.X n, W.1)) 0
          (GradedMonoid.GOne.one (A := fun n => Γ(B.obj.X n, W.1))) := by
      rw [← hΦ, ← DirectSum.one_def, ← DirectSum.one_def, map_one]
    change ε W 0 _ = _
    rw [DirectSum.of_injective 0 h]
    exact hBone W
  have hβ_mul (m n : ℕ) (s : Γ(D.obj.X m, W.1)) (t : Γ(D.obj.X n, W.1)) :
      β (m + n) (GradedMonoid.GMul.mul (A := fun n => Γ(D.obj.X n, W.1)) s t) =
        (TauCeti.tensorPowAddIso chamber.lineBundle.obj n m).hom.app (p' ⁻¹ᵁ W.1)
          (tmulRight (T n) (L := T m) (U := p' ⁻¹ᵁ W.1) (β m s) (β n t)) := by
    have h : DirectSum.of (fun n => Γ(B.obj.X n, W.1)) (m + n) ((φ.hom.hom.hom (m + n)).app W.1
          (GradedMonoid.GMul.mul (A := fun n => Γ(D.obj.X n, W.1)) s t)) =
        DirectSum.of (fun n => Γ(B.obj.X n, W.1)) (m + n)
          (GradedMonoid.GMul.mul (A := fun n => Γ(B.obj.X n, W.1))
            ((φ.hom.hom.hom m).app W.1 s) ((φ.hom.hom.hom n).app W.1 t)) := by
      refine (hΦ (m + n) _).symm.trans ?_
      refine (congrArg (CommMon.gradedSectionsGradedHom φ.hom W.1)
        (DirectSum.of_mul_of (A := fun n => Γ(D.obj.X n, W.1)) s t).symm).trans ?_
      refine (map_mul _ _ _).trans ?_
      refine (congrArg₂ (· * ·) (hΦ m s) (hΦ n t)).trans ?_
      exact DirectSum.of_mul_of (A := fun n => Γ(B.obj.X n, W.1)) _ _
    change ε W (m + n) _ = _
    rw [DirectSum.of_injective (m + n) h]
    exact hBmul W m n _ _
  let j₀ := DirectSum.toAlgebra Γ(Y, W.1) (fun n => Γ(D.obj.X n, W.1)) J
    (by
      have h : mk 0 (lift 0 (GradedMonoid.GOne.one (A := fun n => Γ(D.obj.X n, W.1)))) =
          mk 0 (GradedMonoid.GOne.one (A := fun n => Γ(A.X n, W.1))) :=
        hF 0 _ _ ((hlift _ _).trans (hβ_one.trans (hone W).symm))
      refine h.trans ?_
      change Ideal.Quotient.mk (Q.ideal W).toIdeal (DirectSum.of (fun n => Γ(A.X n, W.1)) 0
        (GradedMonoid.GOne.one (A := fun n => Γ(A.X n, W.1)))) = 1
      rw [← DirectSum.one_def, map_one])
    (fun {m n} s t => by
      have h : mk (m + n) (lift (m + n)
            (GradedMonoid.GMul.mul (A := fun n => Γ(D.obj.X n, W.1)) s t)) =
          mk (m + n) (GradedMonoid.GMul.mul (A := fun n => Γ(A.X n, W.1)) (lift m s) (lift n t)) :=
        hF (m + n) _ _ (by
          have key := hAmul W m n (lift m s) (lift n t)
          rw [hlift m s, hlift n t] at key
          exact (hlift _ _).trans ((hβ_mul m n s t).trans key.symm))
      refine h.trans ?_
      change Ideal.Quotient.mk (Q.ideal W).toIdeal (DirectSum.of (fun n => Γ(A.X n, W.1)) (m + n)
          (GradedMonoid.GMul.mul (A := fun n => Γ(A.X n, W.1)) (lift m s) (lift n t))) =
        mk m (lift m s) * mk n (lift n t)
      rw [← DirectSum.of_mul_of, map_mul])
  have hj_of (d : ℕ) (s : Γ(D.obj.X d, W.1)) : j₀ (DirectSum.of _ d s) = mk d (lift d s) :=
    (DirectSum.toAlgebra_apply _ _ _ _ _ _).trans (DirectSum.toSemiring_of _ _ _ _ _)
  have hof (d : ℕ) (z : D.obj.gradedSectionsGrading W.1 d) :
      ∃ s : Γ(D.obj.X d, W.1), z.1 = DirectSum.of _ d s := by
    obtain ⟨s, hs⟩ := DirectSum.mem_summand.mp z.2
    exact ⟨s, hs.symm⟩
  let j : D.obj.gradedSectionsGrading W.1 →ₐᵍ[Γ(Y, W.1)] (Q.ideal W).quotientGrading :=
    { __ := j₀
      map_mem := fun {d z} hz => by
        obtain ⟨s, hs⟩ := hof d ⟨z, hz⟩
        change j₀ z ∈ _
        rw [show z = DirectSum.of _ d s from hs, hj_of]
        exact hmk_mem d _ }
  have hj (z) : j z = j₀ z := rfl
  have hinj : Function.Injective j := by
    refine (injective_iff_map_eq_zero j).2 fun z hz => ?_
    have hsum : j₀ z = ∑ d ∈ z.support, mk d (lift d (z d)) := by
      conv_lhs => rw [← DirectSum.sum_support_of z, map_sum]
      exact Finset.sum_congr rfl fun d _ => hj_of d (z d)
    refine DFinsupp.ext fun d => ?_
    by_cases hd : d ∈ z.support
    swap
    · exact DFinsupp.notMem_support_iff.mp hd
    have h0 : mk d (lift d (z d)) = 0 := by
      have h1 : (DirectSum.decompose (Q.ideal W).quotientGrading (j₀ z) d :
          (⨁ n, Γ(A.X n, W.1)) ⧸ (Q.ideal W).toIdeal) = mk d (lift d (z d)) := by
        rw [hsum, DirectSum.decompose_sum, DFinsupp.finsetSum_apply,
          AddSubmonoidClass.coe_finsetSum, Finset.sum_eq_single d]
        · exact DirectSum.decompose_of_mem_same _ (hmk_mem d _)
        · intro c _ hc
          exact DirectSum.decompose_of_mem_ne _ (hmk_mem c _) hc
        · exact fun h => (h hd).elim
      rw [← h1, ← hj, hz, DirectSum.decompose_zero]
      rfl
    have h2 : mk d (lift d (z d)) = mk d 0 := h0.trans (by simp only [mk, map_zero])
    have h3 : β d (z d) = 0 := by
      rw [← hlift, hG d _ _ h2]
      change (tw d).hom.app _ (restrictedProjCoordinateSection A i p' hi W.1 d 0) = 0
      rw [restrictedProjCoordinateSection_zero, map_zero]
    have h4 : (φ.hom.hom.hom d).app W.1 (z d) = 0 := by
      have h5 : chamber.sectionMap r hr W d ⟨DirectSum.of _ d ((φ.hom.hom.hom d).app W.1 (z d)),
          B.obj.of_mem_gradedSectionsGrading d _⟩ = 0 := (hε W d _).symm.trans h3
      have h6 := chamber.sectionMap_injective r hr W d (h5.trans (map_zero _).symm)
      refine DirectSum.of_injective (β := fun n => Γ(B.obj.X n, W.1)) d ?_
      exact (congrArg Subtype.val h6).trans (map_zero _).symm
    have := hmono d
    exact Stacks.AlgebraicGeometry.Modules.injective_app_of_mono (φ.hom.hom.hom d) W.1
      (h4.trans (map_zero _).symm)
  refine ⟨j, hinj, fun d => ?_⟩
  -- Invariance of restrictions of coordinates of weight `d * r`.
  let G := (splitTorusOver (Spec (.of K)) (Fin 1)).X
  let P : Scheme.{0} := (G ⊗ Over.mk x).left
  let a_X : P ⟶ X := (Over.forget _).map (ModObj.smul (M := G) (X := Over.mk x))
  let q_X : P ⟶ X := (Over.forget _).map (snd G (Over.mk x))
  let π : P ⟶ G.left := (Over.forget _).map (fst G (Over.mk x))
  let prZ := ((Over.mapPullbackAdj (specULiftZIsTerminal.from (Spec (.of K)))).counit.app
    (TauCeti.SplitTorus.groupScheme (ULift.{0} ℤ) (Fin 1)).X).left
  let U : X.Opens := p' ⁻¹ᵁ W.1
  let V : P.Opens := q_X ⁻¹ᵁ U
  have hpre : V ≤ a_X ⁻¹ᵁ U :=
    (congrArg (fun f : (G ⊗ Over.mk x) ⟶ Over.mk y =>
      (f.left : (G ⊗ Over.mk x).left ⟶ Y) ⁻¹ᵁ W.1) chamber.p_invariant).symm.le
  let c (b : ℤ) : Γ(P, V) := rankOneTorusCharacterOnOpen (π ≫ prZ) V b
  let A' := Scheme.Hom.pullbackSectionsLE a_X (T d) U V hpre
  let Q' := Scheme.Hom.pullbackSections q_X (T d) U
  let lin (m : Γ((Scheme.Modules.pullback a_X).obj (T d), V)) :
      Γ((Scheme.Modules.pullback q_X).obj (T d), V) :=
    (chamber.characterTwist r d).pullbackIso.hom.app V m
  have hlin (m : Γ((Scheme.Modules.pullback a_X).obj (T d), V)) :
      lin m = c (-((d : ℤ) * r)) •
        (chamber.characterTwist 0 d).pullbackIso.hom.app V m := by
    have hcomp : Function.Injective
        ((pullbackTensorPowComparison q_X chamber.lineBundle.obj d).app V) :=
      Stacks.AlgebraicGeometry.Modules.injective_app_of_mono _ _
    refine hcomp ?_
    refine Eq.trans ?_ (Scheme.Modules.Hom.app_smul _ _ _).symm
    have h1 := chamber.characterTwist_spec r d V m
    have h0 := chamber.characterTwist_spec 0 d V m
    rw [mul_zero, neg_zero] at h0
    refine h1.trans ?_
    refine congrArg (c (-((d : ℤ) * r)) • ·) ?_
    refine Eq.symm (h0.trans ?_)
    change rankOneTorusCharacterOnOpen (π ≫ prZ) V 0 • _ = _
    rw [rankOneTorusCharacterOnOpen_zero, one_smul]
  have hwt (χ : ℤ) (b : Γ(A.X d, W.1)) (hb : b ∈ weight W.1 d χ) :
      lin (A' (ρ W d b)) = c (χ - (d : ℤ) * r) • Q' (ρ W d b) := by
    have h : (chamber.characterTwist 0 d).pullbackIso.hom.app V (A' (ρ W d b)) =
        c χ • Q' (ρ W d b) := hweight W d χ b hb hpre
    rw [hlin, h, smul_smul]
    refine congrArg (· • Q' (ρ W d b)) ?_
    change rankOneTorusCharacterOnOpen (π ≫ prZ) V _ * rankOneTorusCharacterOnOpen (π ≫ prZ) V _ =
      rankOneTorusCharacterOnOpen (π ≫ prZ) V _
    rw [← rankOneTorusCharacterOnOpen_add, neg_add_eq_sub]
  have hinv_iff (u : Γ(T d, U)) :
      u ∈ Set.range (chamber.sectionMap r hr W d) ↔ lin (A' u) = Q' u :=
    chamber.sectionMap_range_iff_invariant r hr W d u
  have hinv_of (b : Γ(A.X d, W.1)) (hb : b ∈ weight W.1 d ((d : ℤ) * r)) :
      ρ W d b ∈ Set.range (chamber.sectionMap r hr W d) := by
    rw [hinv_iff, hwt _ b hb, sub_self]
    change rankOneTorusCharacterOnOpen (π ≫ prZ) V 0 • _ = _
    rw [rankOneTorusCharacterOnOpen_zero, one_smul]
  have hweight_of (a : Γ(A.X d, W.1))
      (ha : ρ W d a ∈ Set.range (chamber.sectionMap r hr W d)) :
      ∃ b ∈ weight W.1 d ((d : ℤ) * r), ρ W d b = ρ W d a := by
    obtain ⟨t, f, hf, hsum⟩ := hdecomp W d a
    let R : Γ(A.X d, W.1) →+ Γ(T d, U) := AddMonoidHom.mk' (ρ W d) (hρ_add d)
    have hR (b : Γ(A.X d, W.1)) : R b = ρ W d b := rfl
    have hu : ρ W d a = ∑ χ ∈ t, ρ W d (f χ) := by
      rw [← hR, hsum, map_sum]
      rfl
    let n : ℤ := (d : ℤ) * r
    let S : Finset ℤ := insert 0 (t.image fun χ => χ - n)
    let σ₁ (w : ℤ) : Γ(T d, U) := if w + n ∈ t then ρ W d (f (w + n)) else 0
    let σ₂ (w : ℤ) : Γ(T d, U) := if w = 0 then ρ W d a else 0
    have hlinA : lin (A' (ρ W d a)) = ∑ χ ∈ t, c (χ - n) • Q' (ρ W d (f χ)) := by
      have hlinadd (z : Finset ℤ) (g : ℤ → Γ(T d, U)) :
          lin (A' (∑ χ ∈ z, g χ)) = ∑ χ ∈ z, lin (A' (g χ)) := by
        change (chamber.characterTwist r d).pullbackIso.hom.app V (A' (∑ χ ∈ z, g χ)) = _
        rw [map_sum, map_sum]
      rw [hu, hlinadd]
      exact Finset.sum_congr rfl fun χ hχ => hwt χ (f χ) (hf χ hχ)
    have h1 : ∑ w ∈ S, c w • Q' (σ₁ w) = ∑ χ ∈ t, c (χ - n) • Q' (ρ W d (f χ)) := by
      have hsub : t.image (fun χ => χ - n) ⊆ S := Finset.subset_insert _ _
      rw [← Finset.sum_subset hsub, Finset.sum_image]
      · refine Finset.sum_congr rfl fun χ hχ => ?_
        simp only [σ₁, sub_add_cancel, ite_eq_left hχ]
      · intro a₁ _ a₂ _ h
        exact sub_left_injective h
      · intro w _ hw
        have hnot : w + n ∉ t := fun h =>
          hw (Finset.mem_image.2 ⟨w + n, h, add_sub_cancel_right _ _⟩)
        simp only [σ₁, ite_eq_right hnot, map_zero, smul_zero]
    have h2 : ∑ w ∈ S, c w • Q' (σ₂ w) = Q' (ρ W d a) := by
      rw [Finset.sum_eq_single (0 : ℤ)]
      · change rankOneTorusCharacterOnOpen (π ≫ prZ) V 0 • _ = _
        rw [rankOneTorusCharacterOnOpen_zero, one_smul]
        simp only [σ₂, ite_true]
      · intro w _ hw
        simp only [σ₂, ite_eq_right hw, map_zero, smul_zero]
      · exact fun h => (h (Finset.mem_insert_self _ _)).elim
    have hzero' : ∑ w ∈ S, c w • Q' (σ₁ w - σ₂ w) = 0 := by
      simp only [map_sub, smul_sub, Finset.sum_sub_distrib]
      rw [h1, h2, ← hlinA, (hinv_iff _).1 ha, sub_self]
    have hind := eq_zero_of_sum_torusCharacter_smul_pullbackSections_eq_zero x (T d) U S
      (fun w => σ₁ w - σ₂ w) hzero' 0 (Finset.mem_insert_self _ _)
    have h3 : σ₁ 0 = ρ W d a := by
      have := sub_eq_zero.1 hind
      simpa only [σ₂, ite_true] using this
    simp only [σ₁, zero_add] at h3
    by_cases hn : n ∈ t
    · rw [ite_eq_left hn] at h3
      exact ⟨f n, hf n hn, h3⟩
    · rw [ite_eq_right hn] at h3
      refine ⟨0, hzero W d _, ?_⟩
      rw [← h3, ← hR, map_zero]
  refine ⟨?_, fun s => ?_⟩
  · apply Set.Subset.antisymm
    · rintro _ ⟨z, rfl⟩
      obtain ⟨s, hs⟩ := hof d z
      have hmem : ρ W d (lift d s) ∈ Set.range (chamber.sectionMap r hr W d) := by
        rw [hlift]
        exact ⟨_, (hε W d _).symm⟩
      obtain ⟨b, hb, hb'⟩ := hweight_of _ hmem
      refine ⟨⟨b, hb⟩, Subtype.ext ?_⟩
      change mk d b = j₀ z.1
      rw [hs, hj_of]
      exact hF d _ _ hb'
    · rintro _ ⟨⟨b, hb⟩, rfl⟩
      obtain ⟨z, hz⟩ := hinv_of b hb
      obtain ⟨t, ht⟩ := DirectSum.mem_summand.mp z.2
      have hzt : ε W d t = ρ W d b := (hsec_eq W d z t ht.symm).symm.trans hz
      obtain ⟨s, hs⟩ := (hrange W d t).2 ⟨b, (hρ W d b).trans hzt.symm⟩
      refine ⟨⟨DirectSum.of _ d s, D.obj.of_mem_gradedSectionsGrading d s⟩, Subtype.ext ?_⟩
      change j₀ (DirectSum.of _ d s) = mk d b
      refine (hj_of d s).trans (hF d _ _ ((hlift d s).trans ?_))
      change ε W d ((φ.hom.hom.hom d).app W.1 s) = _
      rw [← hzt]
      exact congrArg (ε W d) hs
  · obtain ⟨t, ht⟩ := hof d s
    have h1 : chamber.sectionMap r hr W d
        ⟨CommMon.gradedSectionsGradedHom φ.hom W.1 s.1,
          (CommMon.gradedSectionsGradedHom φ.hom W.1).map_mem s.2⟩ = β d t :=
      hsec_eq W d _ _ (by
        change CommMon.gradedSectionsGradedHom φ.hom W.1 s.1 = _
        rw [ht, hΦ])
    refine h1.trans ((hlift d t).symm.trans ((hQ d _).symm.trans ?_))
    refine congrArg (fun z => (tw d).hom.app (p' ⁻¹ᵁ W.1) (Q.restrict W d z)) (Subtype.ext ?_)
    change mk d (lift d t) = j₀ s.1
    rw [ht, hj_of]

end HodgeAtoms
