module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.RelativeGitChamber_public.RelativeGitChamber
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.relProjDegreeOneQuotient
public import TauCeti.CategoryTheory.Monoidal.TensorPow.Basic
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data.restricted_section.api
import HodgeAtoms.Nodes.Concepts.RelativeGitChamber.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.character_twist
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.pullback_tensorPow_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.weight_product
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.weight_generation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.degree_one_weight
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.degree_one_chamber
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.degree_one_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.weight_spaces

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open Scheme.Modules
open TauCeti.AlgebraicGeometry
open scoped MonObj Pointwise

namespace HodgeAtoms

/-- In a graded algebra generated in degree one, every element of degree `d + 1` is a sum of
products of elements of degree `d` and of degree one. -/
private theorem mem_closure_mul_of_adjoin_degreeOne_eq_top {R A : Type} [CommRing R]
    [CommRing A] [Algebra R A] (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]
    (h : Algebra.adjoin (𝒜 0) (𝒜 1 : Set A) = ⊤) (d : ℕ) (x : A) (hx : x ∈ 𝒜 (d + 1)) :
    x ∈ AddSubgroup.closure ((𝒜 d : Set A) * (𝒜 1 : Set A)) := by
  set T : AddSubgroup A :=
    (𝒜 0).toAddSubgroup ⊔ ⨆ e, AddSubgroup.closure ((𝒜 e : Set A) * (𝒜 1 : Set A)) with hT
  have h0 : ∀ a ∈ 𝒜 0, a ∈ T := fun a ha => AddSubgroup.mem_sup_left ha
  have h1 : ∀ e, ∀ a ∈ 𝒜 e, ∀ b ∈ 𝒜 1, a * b ∈ T := fun e a ha b hb =>
    AddSubgroup.mem_sup_right (AddSubgroup.mem_iSup_of_mem e
      (AddSubgroup.subset_closure (Set.mul_mem_mul ha hb)))
  have hstep : ∀ z : A, (∀ a ∈ 𝒜 0, z * a ∈ T) → (∀ e, ∀ a ∈ 𝒜 e, ∀ b ∈ 𝒜 1, z * (a * b) ∈ T) →
      ∀ t ∈ T, z * t ∈ T := by
    intro z ha hab t ht
    have : T ≤ T.comap (AddMonoidHom.mulLeft z) := by
      conv_lhs => rw [hT]
      refine sup_le (fun a haa => ha a haa) (iSup_le fun e => ?_)
      rw [AddSubgroup.closure_le]
      rintro _ ⟨a, haa, b, hbb, rfl⟩
      exact hab e a haa b hbb
    exact this ht
  have hall : ∀ z ∈ Algebra.adjoin (𝒜 0) (𝒜 1 : Set A), ∀ t ∈ T, z * t ∈ T := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      refine hstep z (fun a ha => ?_) (fun e a ha b hb => ?_)
      · rw [mul_comm]
        exact h1 0 a ha z hz
      · rw [mul_comm]
        exact h1 (e + 1) (a * b) (SetLike.mul_mem_graded ha hb) z hz
    | algebraMap r =>
      refine hstep _ (fun a ha => ?_) (fun e a ha b hb => ?_)
      · have := SetLike.mul_mem_graded r.2 ha
        rw [zero_add] at this
        exact h0 _ this
      · have := SetLike.mul_mem_graded r.2 ha
        rw [zero_add] at this
        change (r : A) * (a * b) ∈ T
        rw [← mul_assoc]
        exact h1 e _ this b hb
    | add z w _ _ hz hw =>
      intro t ht
      rw [add_mul]
      exact add_mem (hz t ht) (hw t ht)
    | mul z w _ _ hz hw =>
      intro t ht
      rw [mul_assoc]
      exact hz _ (hw t ht)
  have hxT : x ∈ T := by
    have := hall x (h ▸ trivial) 1 (h0 1 (SetLike.one_mem_graded 𝒜))
    rwa [mul_one] at this
  let φ : A →+ A :=
    ((𝒜 (d + 1)).subtype.toAddMonoidHom.comp
      (DFinsupp.evalAddMonoidHom (d + 1))).comp (DirectSum.decomposeAddEquiv 𝒜).toAddMonoidHom
  have hφ : ∀ m, ∀ y ∈ 𝒜 m, φ y = if m = d + 1 then y else 0 := by
    intro m y hy
    change ((DirectSum.decompose 𝒜 y (d + 1) : 𝒜 (d + 1)) : A) = _
    split_ifs with hm
    · subst hm
      exact DirectSum.decompose_of_mem_same 𝒜 hy
    · exact DirectSum.decompose_of_mem_ne 𝒜 hy hm
  have hle : T ≤ (AddSubgroup.closure ((𝒜 d : Set A) * (𝒜 1 : Set A))).comap φ := by
    rw [hT]
    refine sup_le (fun a ha => ?_) (iSup_le fun e => ?_)
    · rw [AddSubgroup.mem_comap, hφ 0 a ha, if_neg (by omega)]
      exact zero_mem _
    · rw [AddSubgroup.closure_le]
      rintro _ ⟨a, ha, b, hb, rfl⟩
      rw [SetLike.mem_coe, AddSubgroup.mem_comap, hφ (e + 1) _ (SetLike.mul_mem_graded ha hb)]
      split_ifs with he
      · obtain rfl : e = d := by omega
        exact AddSubgroup.subset_closure (Set.mul_mem_mul ha hb)
      · exact zero_mem _
  have := hle hxT
  rwa [AddSubgroup.mem_comap, hφ (d + 1) x hx, if_pos rfl] at this

/-- The weights of the coordinates of the symmetric algebra of the source sheaf are the weights of
their restrictions, as sections of the powers of the line bundle of the chamber. -/
@[blueprint "HodgeAtoms.chamber_coordinate_weight"]
theorem chamber_coordinate_weight {K : Type} [Field K] [Infinite K] {X Y : Scheme.{0}}
    {x : X ⟶ Spec (.of K)} {y : Y ⟶ Spec (.of K)}
    [ModObj (Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))) (Over.mk x)]
    [ModObj (Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))) (Over.mk y)]
    [ModObj (splitTorusOver (Spec (.of K)) (Fin 1)).X (Over.mk x)]
    [ModObj (splitTorusOver (Spec (.of K)) (Fin 1)).X (Over.mk y)]
    {p : Over.mk x ⟶ Over.mk y} (chamber : RelativeGitChamber x y p)
    (D : QuasicoherentSheaf Y)
    (L₂ : CoherentLinearizationGeneral
      (G := Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))) y D.obj)
    (lin : (pullback ((Over.forget (Spec (.of K))).map
        (ModObj.smul (M := Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1)))
          (X := Over.mk x)))).obj chamber.lineBundle.obj ⟶
      (pullback ((Over.forget (Spec (.of K))).map
        (snd (Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))) (Over.mk x)))).obj
          chamber.lineBundle.obj)
    (s : (pullback p.left).obj D.obj ⟶ chamber.lineBundle.obj)
    (i : X ⟶ ((gradedSymmetricAlgebra Y).obj D).obj.relativeProj)
    (hi : i ≫ ((gradedSymmetricAlgebra Y).obj D).obj.relativeProjToBase = p.left)
    (e : chamber.lineBundle.obj ≅ (pullback i).obj
      (((gradedSymmetricAlgebra Y).obj D).obj.relativeProjTwistingSheaf 1))
    (tw : ∀ d : ℕ, (pullback i).obj
      (((gradedSymmetricAlgebra Y).obj D).obj.relativeProjTwistingSheaf (d : ℤ)) ≅
        TauCeti.tensorPow chamber.lineBundle.obj d) :
    let G := Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))
    let H := (splitTorusOver (Spec (.of K)) (Fin 1)).X
    let F := Over.forget (Spec (.of K))
    let A := ((gradedSymmetricAlgebra Y).obj D).obj
    let a := F.map (ModObj.smul (M := G) (X := Over.mk x))
    let q := F.map (snd G (Over.mk x))
    let a₂ := F.map (ModObj.smul (M := G) (X := Over.mk y))
    let q₂ := F.map (snd G (Over.mk y))
    let aH := F.map (ModObj.smul (M := H) (X := Over.mk x))
    let qH := F.map (snd H (Over.mk x))
    let Gπ := F.map (G ◁ p)
    ∀ (_haq : a₂ = q₂) (_haH : aH ≫ p.left = qH ≫ p.left)
      (hjA : a ≫ p.left = Gπ ≫ a₂) (hjQ : Gπ ≫ q₂ = q ≫ p.left)
      (_hs : (pullback a).map s ≫ lin =
        ((pullbackComp a p.left).hom.app D.obj ≫ (pullbackCongr hjA).hom.app D.obj ≫
          (pullbackComp Gπ a₂).inv.app D.obj ≫ (pullback Gπ).map L₂.pullbackIso.hom ≫
          (pullbackComp Gπ q₂).hom.app D.obj ≫ (pullbackCongr hjQ).hom.app D.obj ≫
          (pullbackComp q p.left).inv.app D.obj) ≫ (pullback q).map s)
      (k : (H ⊗ Over.mk x).left ⟶ (G ⊗ Over.mk x).left)
      (_hkfst : k ≫ F.map (fst G (Over.mk x)) =
        F.map (fst H (Over.mk x)) ≫ (splitTorusOverSpecIso K (Fin 1)).hom.hom.hom.left)
      (_hkq : k ≫ q = qH)
      (_hlin : ∀ (U : X.Opens) (c : Γ((G ⊗ Over.mk x).left, q ⁻¹ᵁ U))
        (z : Γ(chamber.lineBundle.obj, U)) (hk : qH ⁻¹ᵁ U ≤ k ⁻¹ᵁ (q ⁻¹ᵁ U)),
        sectionCharacterEquation a q _ _ lin (𝟙 _) U c z →
          sectionCharacterEquation aH qH _ _ chamber.linearization.pullbackIso.hom (𝟙 _) U
            (k.appLE (q ⁻¹ᵁ U) _ hk c) z)
      (_hse : s ≫ e.hom = (pullbackCongr hi).inv.app D.obj ≫
        (pullbackComp i _).inv.app D.obj ≫ (pullback i).map (Stack.relProjDegreeOneQuotient D))
      (_hone : ∀ W : Y.affineOpens,
        (tw 0).hom.app (p.left ⁻¹ᵁ W.1) (restrictedProjCoordinateSection A i p.left hi
            W.1 0 (GradedMonoid.GOne.one (A := fun n => Γ(A.X n, W.1)))) =
          (1 : Γ(X, p.left ⁻¹ᵁ W.1)))
      (_hmul : ∀ (W : Y.affineOpens) (m n : ℕ) (b : Γ(A.X m, W.1)) (c : Γ(A.X n, W.1)),
        (tw (m + n)).hom.app (p.left ⁻¹ᵁ W.1) (restrictedProjCoordinateSection A i p.left
            hi W.1 (m + n) (GradedMonoid.GMul.mul (A := fun n => Γ(A.X n, W.1)) b c)) =
          (TauCeti.tensorPowAddIso chamber.lineBundle.obj n m).hom.app (p.left ⁻¹ᵁ W.1)
            (tmulRight (TauCeti.tensorPow chamber.lineBundle.obj n)
              (L := TauCeti.tensorPow chamber.lineBundle.obj m) (U := p.left ⁻¹ᵁ W.1)
              ((tw m).hom.app (p.left ⁻¹ᵁ W.1)
                (restrictedProjCoordinateSection A i p.left hi W.1 m b))
              ((tw n).hom.app (p.left ⁻¹ᵁ W.1)
                (restrictedProjCoordinateSection A i p.left hi W.1 n c))))
      (_htw1 : ∀ (W : Y.affineOpens) (b : Γ(A.X 1, W.1))
        (hV : p.left ⁻¹ᵁ W.1 ≤ i ⁻¹ᵁ (A.relativeProjToBase ⁻¹ᵁ W.1)),
        (tw 1).hom.app (p.left ⁻¹ᵁ W.1) (restrictedProjCoordinateSection A i p.left hi W.1 1 b) =
          tmulRight chamber.lineBundle.obj (L := TauCeti.tensorPow chamber.lineBundle.obj 0)
            (U := p.left ⁻¹ᵁ W.1) (1 : Γ(X, p.left ⁻¹ᵁ W.1))
            (e.inv.app (p.left ⁻¹ᵁ W.1) (i.pullbackSectionsLE (A.relativeProjTwistingSheaf 1)
              (A.relativeProjToBase ⁻¹ᵁ W.1) (p.left ⁻¹ᵁ W.1) hV
              ((A.relativeProjToTwistingSheaf (j := 1) (n := (1 : ℤ)) rfl).app W.1 b))))
      (W : Y.affineOpens) (d : ℕ) (w : ℤ) (b : Γ(A.X d, W.1))
      (_hb : b ∈ symmetricCoordinateWeight y D L₂ W.1 d
        (rankOneTorusCharacterOnOpen (𝟙 G.left) ⊤ w)),
      let prZ := ((Over.mapPullbackAdj (specULiftZIsTerminal.from (Spec (.of K)))).counit.app
        (TauCeti.SplitTorus.groupScheme (ULift.{0} ℤ) (Fin 1)).X).left
      sectionCharacterEquation aH qH _ _ (chamber.characterTwist 0 d).pullbackIso.hom (𝟙 _)
        (p.left ⁻¹ᵁ W.1)
        (rankOneTorusCharacterOnOpen (F.map (fst H (Over.mk x)) ≫ prZ)
          (qH ⁻¹ᵁ (p.left ⁻¹ᵁ W.1)) w)
        ((tw d).hom.app (p.left ⁻¹ᵁ W.1)
          (restrictedProjCoordinateSection A i p.left hi W.1 d b)) := by
  intro G H F A a q a₂ q₂ aH qH Gπ haq haH hjA hjQ hs k hkfst hkq hlin hse hone hmul htw1
    W d w b hb prZ
  have hpre : ∀ W₀ : Y.Opens, qH ⁻¹ᵁ (p.left ⁻¹ᵁ W₀) ≤ aH ⁻¹ᵁ (p.left ⁻¹ᵁ W₀) := by
    intro W₀
    change _ ≤ aH ⁻¹ᵁ ((p.left : X ⟶ Y) ⁻¹ᵁ W₀)
    rw [← Scheme.Hom.comp_preimage aH, haH, Scheme.Hom.comp_preimage]
  let U : X.Opens := p.left ⁻¹ᵁ W.1
  let V := qH ⁻¹ᵁ U
  have hle : V ≤ aH ⁻¹ᵁ U := hpre W.1
  let prj := F.map (fst H (Over.mk x)) ≫ prZ
  let T (d : ℕ) : Γ(A.X d, W.1) →+ Γ(TauCeti.tensorPow chamber.lineBundle.obj d, U) :=
    AddMonoidHom.mk' (fun b => (tw d).hom.app U
      (restrictedProjCoordinateSection A i p.left hi W.1 d b)) (fun s t => by
        rw [restrictedProjCoordinateSection_add, map_add])
  let E (d : ℕ) (w : ℤ) (b : Γ(A.X d, W.1)) : Prop :=
    (chamber.characterTwist 0 d).pullbackIso.hom.app V
        (aH.pullbackSectionsLE (TauCeti.tensorPow chamber.lineBundle.obj d) U V hle (T d b)) =
      rankOneTorusCharacterOnOpen prj V w •
        qH.pullbackSections (TauCeti.tensorPow chamber.lineBundle.obj d) U (T d b)
  have hE : ∀ d w b, sectionCharacterEquation aH qH _ _
      (chamber.characterTwist 0 d).pullbackIso.hom (𝟙 _) U
      (rankOneTorusCharacterOnOpen prj V w) (T d b) ↔ E d w b := by
    intro d w b
    rw [sectionCharacterEquation_iff]
    constructor
    · rintro ⟨_, h⟩
      rwa [Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply] at h
    · intro h
      refine ⟨hle, ?_⟩
      rw [Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]
      exact h
  let Hd (d : ℕ) (w : ℤ) : AddSubgroup Γ(A.X d, W.1) :=
    { carrier := {b | E d w b}
      zero_mem' := by
        change E d w 0
        simp only [E, map_zero, smul_zero]
      add_mem' := fun {s t} hs ht => by
        change E d w (s + t)
        simp only [E, map_add, smul_add]
        exact congrArg₂ (· + ·) hs ht
      neg_mem' := fun {s} hs => by
        change E d w (-s)
        simp only [E, map_neg, smul_neg]
        exact congrArg Neg.neg hs }
  have hNd : ∀ (d : ℕ) (w : ℤ), ∃ N : AddSubgroup Γ(A.X d, W.1),
      ∀ b, b ∈ N ↔ b ∈ symmetricCoordinateWeight y D L₂ W.1 d
        (rankOneTorusCharacterOnOpen (𝟙 G.left) ⊤ w) :=
    fun d w => exists_addSubgroup_symmetricCoordinateWeight y D L₂ haq W.1 d _
  choose Nd hNdmem using hNd
  let of (d : ℕ) := DirectSum.of (fun n => Γ(A.X n, W.1)) d
  let N (d : ℕ) (w : ℤ) := (Nd d w).map (of d)
  let H' (d : ℕ) (w : ℤ) := (Hd d w).map (of d)
  let 𝒜 := A.gradedSectionsGrading W.1
  have hsurj : ∀ d, ∀ z ∈ 𝒜 d, ∃ b : Γ(A.X d, W.1), of d b = z := by
    intro d z hz
    change z ∈ DirectSum.summand Γ(Y, W.1) (fun n => Γ(A.X n, W.1)) d at hz
    rw [DirectSum.summand_def] at hz
    obtain ⟨b, hb⟩ := hz
    exact ⟨b, hb⟩
  have hinj : ∀ d, Function.Injective (of d) := fun d => DirectSum.of_injective d
  have hmemH : ∀ d w b, E d w b → of d b ∈ H' d w := fun d w b h => ⟨b, h, rfl⟩
  have hmemN : ∀ d w b, b ∈ symmetricCoordinateWeight y D L₂ W.1 d
      (rankOneTorusCharacterOnOpen (𝟙 G.left) ⊤ w) → of d b ∈ N d w :=
    fun d w b h => ⟨b, (hNdmem d w b).2 h, rfl⟩
  have hNmul : ∀ {m n : ℕ} {v v' : ℤ} {s t : DirectSum ℕ fun n => Γ(A.X n, W.1)},
      s ∈ N m v → t ∈ N n v' → s * t ∈ N (m + n) (v + v') := by
    rintro m n v v' _ _ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩
    rw [DirectSum.of_mul_of]
    exact hmemN _ _ _ (symmetricCoordinateWeight_mul_mem_rankOne y D L₂ W.1 W.2
      ((hNdmem _ _ _).1 hs) ((hNdmem _ _ _).1 ht))
  have hHmul : ∀ {m n : ℕ} {v v' : ℤ} {s t : DirectSum ℕ fun n => Γ(A.X n, W.1)},
      s ∈ H' m v → t ∈ H' n v' → s * t ∈ H' (m + n) (v + v') := by
    rintro m n v v' _ _ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩
    rw [DirectSum.of_mul_of]
    refine hmemH _ _ _ ?_
    have h := chamber.weight_tensorPow_mul U m n v v' (T m s) (T n t) hle hs ht
    have hT : T (m + n) (GradedMonoid.GMul.mul (A := fun n => Γ(A.X n, W.1)) s t) =
        (TauCeti.tensorPowAddIso chamber.lineBundle.obj n m).hom.app U
          (tmulRight (TauCeti.tensorPow chamber.lineBundle.obj n)
            (L := TauCeti.tensorPow chamber.lineBundle.obj m) (U := U) (T m s) (T n t)) :=
      hmul W m n s t
    change _ = _
    rw [hT]
    exact h
  -- degree zero
  have h0 : (𝒜 0).toAddSubgroup ≤ ⨆ w, N 0 w ⊓ H' 0 w := by
    intro z hz
    obtain ⟨b, rfl⟩ := hsurj 0 z hz
    let one : Γ(A.X 0, W.1) := GradedMonoid.GOne.one (A := fun n => Γ(A.X n, W.1))
    have h1 := (gradedSymmetricAlgebraSectionsEquiv_mem_grade_iff D W.2 0
      ((gradedSymmetricAlgebraSectionsEquiv D W.2).symm (of 0 b))).1
      (by rw [AlgEquiv.apply_symm_apply]; exact A.of_mem_gradedSectionsGrading 0 b)
    rw [TauCeti.SymmetricAlgebra.homogeneousSubmodule, pow_zero, Submodule.mem_one] at h1
    obtain ⟨r, hr⟩ := h1
    have hb : b = r • one := by
      apply hinj 0
      have h2 : of 0 (r • one) = r • of 0 one :=
        (DirectSum.lof Γ(Y, W.1) ℕ (fun n => Γ(A.X n, W.1)) 0).map_smul r one
      rw [h2]
      have h3 : of 0 one = 1 := rfl
      rw [h3, ← Algebra.algebraMap_eq_smul_one]
      have h4 := congrArg (gradedSymmetricAlgebraSectionsEquiv D W.2) hr
      rw [AlgEquiv.commutes, AlgEquiv.apply_symm_apply] at h4
      exact h4.symm
    have hNone : one ∈ symmetricCoordinateWeight y D L₂ W.1 0
        (rankOneTorusCharacterOnOpen (𝟙 G.left) ⊤ 0) := by
      refine symmetricCoordinateWeight_one_mem_rankOne y D L₂ W.1 ?_
      change _ ≤ a₂ ⁻¹ᵁ W.1
      rw [haq]
    have hTone : T 0 one = (1 : Γ(X, U)) := hone W
    have hHone : E 0 0 one := by
      have hspec := chamber.characterTwist_spec 0 0 V
        (aH.pullbackSectionsLE (TauCeti.tensorPow chamber.lineBundle.obj 0) U V hle (T 0 one))
      rw [pullbackTensorPowComparison_zero, pullbackTensorPowComparison_zero,
        TauCeti.tensorPowMap_zero] at hspec
      change _ = _
      rw [rankOneTorusCharacterOnOpen_zero, one_smul]
      have ha1 := pullback_η_app_pullbackSectionsLE_one aH U V hle
      have hq1 := pullback_η_app_pullbackSectionsLE_one qH U V le_rfl
      have hcancel : ∀ {M M' : ((H ⊗ Over.mk x).left).Modules} (φ : M ⟶ M') [IsIso φ]
          (z z' : Γ(M, V)), φ.app V z = φ.app V z' → z = z' := by
        intro M M' φ _ z z' h
        have h' := congrArg ((inv φ).app V) h
        rwa [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
          ← Scheme.Modules.Hom.comp_app, IsIso.hom_inv_id, Scheme.Modules.Hom.id_app,
          ConcreteCategory.id_apply, ConcreteCategory.id_apply] at h'
      refine hcancel (Functor.OplaxMonoidal.η (pullback qH)) _ _ ?_
      have hq2 : (Functor.OplaxMonoidal.η (pullback qH)).app V
          (qH.pullbackSections (TauCeti.tensorPow chamber.lineBundle.obj 0) U (T 0 one)) =
          (1 : Γ((H ⊗ Over.mk x).left, V)) := by
        rw [hTone]
        exact (congrArg _ (Scheme.Hom.pullbackSectionsLE_self qH _ U _).symm).trans hq1
      refine (hspec.trans ?_).trans hq2.symm
      have h0' : ∀ R : Type, ∀ [CommRing R], (MonoidAlgebra.single
          (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) (-(((0 : ℕ) : ℤ) * 0))))
          (1 : R) : MonoidAlgebra R (Multiplicative (Fin 1 →₀ ℤ))) = 1 := by
        intro R _
        simp [MonoidAlgebra.one_def]
      have htr : ∀ {Z W : Scheme.{0}} (h : Z = W), (h.symm ▸ (1 : Γ(W, ⊤)) : Γ(Z, ⊤)) = 1 := by
        intro Z W h
        subst h
        rfl
      dsimp only
      rw [h0', map_one, htr, map_one, map_one, one_smul, hTone]
      exact ha1
      exact TauCeti.DiagonalizableGroup.groupScheme_X_left (ULift.{0} ℤ)
        (TauCeti.SplitTorus.characterGroup (Fin 1))
    have hHb : E 0 0 b := by
      let u : Γ(X, U) := p.left.app W.1 r
      have hres : restrictedProjCoordinateSection A i p.left hi W.1 0 (r • one) =
          u • restrictedProjCoordinateSection A i p.left hi W.1 0 one := by
        rw [restrictedProjCoordinateSection_def, restrictedProjCoordinateSection_def,
          Scheme.Modules.Hom.app_smul]
        have hu : ∀ (f : X ⟶ Y) (hf : i ≫ A.relativeProjToBase = f)
            (h : f ⁻¹ᵁ W.1 ≤ i ⁻¹ᵁ (A.relativeProjToBase ⁻¹ᵁ W.1)),
            i.appLE (A.relativeProjToBase ⁻¹ᵁ W.1) (f ⁻¹ᵁ W.1) h
              (A.relativeProjToBase.app W.1 r) = f.app W.1 r := by
          intro f hf h
          subst hf
          change i.appLE (A.relativeProjToBase ⁻¹ᵁ W.1) (i ⁻¹ᵁ (A.relativeProjToBase ⁻¹ᵁ W.1))
            le_rfl (A.relativeProjToBase.app W.1 r) = _
          rw [← Scheme.Hom.app_eq_appLE]
          rfl
        refine (map_smulₛₗ _ (A.relativeProjToBase.app W.1 r) _).trans ?_
        exact congrArg₂ (· • ·) (hu p.left hi _) rfl
      have hTsmul : T 0 b = u • T 0 one := by
        change (tw 0).hom.app U (restrictedProjCoordinateSection A i p.left hi W.1 0 b) =
          u • (tw 0).hom.app U (restrictedProjCoordinateSection A i p.left hi W.1 0 one)
        rw [hb, hres]
        exact Scheme.Modules.Hom.app_smul _ _ _
      have happ : aH.appLE U V hle u = qH.appLE U V le_rfl u := by
        have key : ∀ (f g : (H ⊗ Over.mk x).left ⟶ Y) (hfg : f = g) (hf : V ≤ f ⁻¹ᵁ W.1)
            (hg : V ≤ g ⁻¹ᵁ W.1), f.appLE W.1 V hf r = g.appLE W.1 V hg r := by
          intro f g hfg hf hg
          subst hfg
          rfl
        have := key (aH ≫ p.left) (qH ≫ p.left) haH hle le_rfl
        exact (congrArg (fun φ => φ r) (Scheme.Hom.comp_appLE aH p.left W.1 V hle)).symm.trans
          (this.trans (congrArg (fun φ => φ r) (Scheme.Hom.comp_appLE qH p.left W.1 V le_rfl)))
      have h1' : aH.pullbackSectionsLE (TauCeti.tensorPow chamber.lineBundle.obj 0) U V hle
            (u • T 0 one) =
          aH.appLE U V hle u • aH.pullbackSectionsLE
            (TauCeti.tensorPow chamber.lineBundle.obj 0) U V hle (T 0 one) := map_smulₛₗ _ _ _
      have h2' : qH.pullbackSections (TauCeti.tensorPow chamber.lineBundle.obj 0) U
            (u • T 0 one) =
          qH.appLE U V le_rfl u • qH.pullbackSections
            (TauCeti.tensorPow chamber.lineBundle.obj 0) U (T 0 one) := by
        rw [← Scheme.Hom.pullbackSectionsLE_self, ← Scheme.Hom.pullbackSectionsLE_self]
        exact map_smulₛₗ _ _ _
      change _ = _
      rw [hTsmul, h1', h2']
      refine (Scheme.Modules.Hom.app_smul _ _ _).trans ?_
      rw [hHone, happ]
      exact smul_comm _ _ _
    have hNb : b ∈ symmetricCoordinateWeight y D L₂ W.1 0
        (rankOneTorusCharacterOnOpen (𝟙 G.left) ⊤ 0) := by
      rw [hb]
      exact smul_mem_symmetricCoordinateWeight y D L₂ haq W.1 0 _ r one hNone
    exact AddSubgroup.mem_iSup_of_mem 0 ⟨hmemN _ _ _ hNb, hmemH _ _ _ hHb⟩
  -- degree one
  have h1 : (𝒜 1).toAddSubgroup ≤ ⨆ w, N 1 w ⊓ H' 1 w := by
    intro z hz
    obtain ⟨b, rfl⟩ := hsurj 1 z hz
    let X1 := gradedSymmetricAlgebraXOneIso D
    obtain ⟨t, v, hsum, hv⟩ := exists_finset_sum_degreeOne_weight y D.obj L₂ haq W
      (X1.hom.app W.1 b)
    have hb : b = ∑ w ∈ t, X1.inv.app W.1 (v w) := by
      rw [← map_sum, ← hsum]
      exact (congrArg (fun φ => (Scheme.Modules.Hom.app φ W.1) b) X1.hom_inv_id).symm
    rw [hb, map_sum]
    refine sum_mem fun w hw => AddSubgroup.mem_iSup_of_mem w
      ⟨hmemN _ _ _ (hv w hw).2, hmemH _ _ _ ?_⟩
    have hc : ((G ⊗ Over.mk y).left).presheaf.map (q₂ ⁻¹ᵁ W.1).leTop.op
        ((F.map (fst G (Over.mk y))).appTop (rankOneTorusCharacterOnOpen (𝟙 G.left) ⊤ w)) =
        rankOneTorusCharacterOnOpen (F.map (fst G (Over.mk y))) (q₂ ⁻¹ᵁ W.1) w := by
      refine (rankOneTorusCharacterOnOpen_comp (F.map (fst G (Over.mk y))) (𝟙 G.left)
        (q₂ ⁻¹ᵁ W.1) w).symm.trans ?_
      erw [Category.comp_id]
    have hv1 := (hv w hw).1
    erw [hc] at hv1
    have h := chamber_weight_degreeOne chamber p D.obj L₂.pullbackIso.hom lin s hjA hjQ hs k hkfst
      hkq hlin W.1 w (v w) hv1
    have hV : U ≤ i ⁻¹ᵁ (A.relativeProjToBase ⁻¹ᵁ W.1) := by
      rw [← Scheme.Hom.comp_preimage, hi]
    have hT : T 1 (X1.inv.app W.1 (v w)) =
        tmulRight chamber.lineBundle.obj (L := TauCeti.tensorPow chamber.lineBundle.obj 0)
          (U := U) (1 : Γ(X, U)) (s.app U (p.left.pullbackSections D.obj W.1 (v w))) := by
      refine (htw1 W _ hV).trans ?_
      exact congrArg _ (relProj_degreeOne_section D i p.left hi chamber.lineBundle.obj e s hse W.1
        (v w) hV)
    rw [← hT] at h
    exact (hE _ _ _).1 h
  have hgen : ∀ d, (𝒜 (d + 1)).toAddSubgroup ≤ AddSubgroup.closure
      (((𝒜 d).toAddSubgroup : Set (DirectSum ℕ fun n => Γ(A.X n, W.1))) *
        ((𝒜 1).toAddSubgroup : Set (DirectSum ℕ fun n => Γ(A.X n, W.1)))) :=
    fun d z hz => mem_closure_mul_of_adjoin_degreeOne_eq_top 𝒜
      (CommMon.isGeneratedInDegreeOne_iff.1 (isGeneratedInDegreeOne_gradedSymmetricAlgebra D)
        W.1 W.2) d z hz
  have hind : ∀ d, iSupIndep (N d) := by
    intro d
    refine (iSupIndep_map_orderIso_iff AddSubgroup.toIntSubmodule).1 ?_
    refine (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).2 fun t v hv hsum w hw => ?_
    have h' : ∀ w, ∃ b : Γ(A.X d, W.1), w ∈ t → b ∈ Nd d w ∧ of d b = v w := by
      intro w
      by_cases h : w ∈ t
      · obtain ⟨b, hb, hbv⟩ := hv w h
        exact ⟨b, fun _ => ⟨hb, hbv⟩⟩
      · exact ⟨0, fun h' => absurd h' h⟩
    choose σ hσ using h'
    have hsum' : ∑ w ∈ t, σ w = 0 := by
      apply hinj d
      rw [map_sum, map_zero, ← hsum]
      exact Finset.sum_congr rfl fun w hw => (hσ w hw).2
    have := eq_zero_of_sum_mem_symmetricCoordinateWeight y D L₂ W.1 d t σ
      (fun w hw => (hNdmem _ _ _).1 (hσ w hw).1) hsum' w hw
    rw [← (hσ w hw).2, this, map_zero]
  have hN : ∀ d w, N d w ≤ (𝒜 d).toAddSubgroup := by
    rintro d w _ ⟨b, -, rfl⟩
    exact A.of_mem_gradedSectionsGrading d b
  have main := weight_le_of_generated_degree_one (fun d => (𝒜 d).toAddSubgroup) N H' hNmul
    hHmul h0 h1 hgen hind hN d w (hmemN d w b hb)
  obtain ⟨b', hb', hbb⟩ := main
  obtain rfl := hinj d hbb
  exact (hE _ _ _).2 hb'

end HodgeAtoms
