module

public meta import HodgeAtoms.Blueprint.Attr

public import Mathlib.Algebra.Homology.LeftResolution.Basic
public import TauCeti.Topology.Sheaves.Flasque.Basic

/-!
The Godement resolution of abelian sheaves on a topological space, stated as the existence of a
functorial flasque resolution `F → C⁰(F) → C¹(F) → ⋯`.
-/

public section

open CategoryTheory TopCat
open CategoryTheory.Limits CategoryTheory.MorphismProperty Opposite
open ZeroObject

universe u

/--
For every topological space `X` there are a functor `C` from abelian sheaves on `X` to cochain
complexes of abelian sheaves in degrees `≥ 0`, and a natural transformation `e : F ⟶ C⁰(F)` with
`e ≫ d = 0`, such that for every abelian sheaf `F` the augmented sequence
`0 → F → C⁰(F) → C¹(F) → ⋯` is exact (`e` is a monomorphism, the short complex
`F → C⁰(F) → C¹(F)` is exact, and `C(F)` is exact in every degree `n + 1`), and every `Cⁿ(F)` is
flasque.
-/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.noetherian_dim_one_cohomology_vanishes.noetherian_cohomology_filtered_colimit.godement_resolution"]
theorem godement_resolution (X : TopCat.{u}) :
    ∃ (C : Sheaf AddCommGrpCat.{u} X ⥤ CochainComplex (Sheaf AddCommGrpCat.{u} X) ℕ)
      (e : 𝟭 (Sheaf AddCommGrpCat.{u} X) ⟶ C ⋙ HomologicalComplex.eval _ _ 0)
      (hd : ∀ F, e.app F ≫ (C.obj F).d 0 1 = 0),
      (∀ F, Mono (e.app F)) ∧
      (∀ F, (ShortComplex.mk (e.app F) ((C.obj F).d 0 1) (hd F)).Exact) ∧
      (∀ F (n : ℕ), (C.obj F).ExactAt (n + 1)) ∧
      (∀ F (n : ℕ), ((C.obj F).X n).IsFlasque) := by
  classical
  let A := Sheaf AddCommGrpCat.{u} X
  let fac := functorialFactorizationData (monomorphisms A) (monomorphisms A).rlp
  let Z : A ⥤ Arrow A :=
    { obj := fun F => Arrow.mk (0 : F ⟶ 0)
      map := fun f => Arrow.homMk f (𝟙 _)
      map_id := fun F => by ext <;> simp
      map_comp := fun f g => by ext <;> simp }
  let I : A ⥤ A := Z ⋙ fac.Z
  let η : 𝟭 A ⟶ I :=
    { app := fun F => fac.i.app (Z.obj F)
      naturality := fun F G f => fac.i.naturality (Z.map f) }
  have hmono (F : A) : Mono (η.app F) := fac.hi (Z.obj F)
  have hinj (F : A) : Injective (I.obj F) := by
    change Injective (IsGrothendieckAbelian.monoMapFactorizationDataRlp (0 : F ⟶ 0)).Z
    infer_instance
  let L : Abelian.LeftResolution (𝟭 Aᵒᵖ) :=
    { F := I.op
      π := NatTrans.op η
      epi_π_app := fun F => by
        have := hmono F.unop
        change Epi (η.app F.unop).op
        infer_instance }
  let C : A ⥤ CochainComplex A ℕ :=
    L.chainComplexFunctor.rightOp ⋙ HomologicalComplex.unopFunctor A (ComplexShape.down ℕ)
  let e : 𝟭 A ⟶ C ⋙ HomologicalComplex.eval _ _ 0 :=
    { app := fun F => (L.π.app (op F)).unop ≫
        (L.chainComplexXZeroIso (op F)).hom.unop
      naturality := fun F G f => by
        apply Quiver.Hom.op_inj
        change ((L.chainComplexXZeroIso (op G)).hom ≫ L.π.app (op G)) ≫ f.op =
          (L.chainComplexMap f.op).f 0 ≫
            (L.chainComplexXZeroIso (op F)).hom ≫ L.π.app (op F)
        rw [L.chainComplexMap_f_0]
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
        have hπ := L.π.naturality f.op
        change L.F.map f.op ≫ L.π.app (op F) = L.π.app (op G) ≫ f.op at hπ
        exact congrArg (fun t => (L.chainComplexXZeroIso (op G)).hom ≫ t) hπ.symm }
  have hdop (F : A) : (L.chainComplex (op F)).d 1 0 ≫
      ((L.chainComplexXZeroIso (op F)).hom ≫ L.π.app (op F)) = 0 := by
    have h := L.map_chainComplex_d_1_0 (op F)
    change (L.chainComplex (op F)).d 1 0 = _ at h
    rw [h]
    simp [Category.assoc]
  have hd (F : A) : e.app F ≫ (C.obj F).d 0 1 = 0 := by
    change ((L.π.app (op F)).unop ≫ (L.chainComplexXZeroIso (op F)).hom.unop) ≫
      ((L.chainComplex (op F)).d 1 0).unop = 0
    simpa only [unop_comp, unop_zero, Category.assoc] using
      congrArg Quiver.Hom.unop (hdop F)
  refine ⟨C, e, hd, ?_, ?_, ?_, ?_⟩
  · intro F
    change Mono ((L.π.app (op F)).unop ≫ (L.chainComplexXZeroIso (op F)).hom.unop)
    let : Epi (L.π.app (op F)) := L.epi_π_app _
    let : Mono (L.π.app (op F)).unop := unop_mono_of_epi _
    let : IsIso (L.chainComplexXZeroIso (op F)).hom.unop :=
      (Iso.unop (L.chainComplexXZeroIso (op F))).isIso_hom
    exact mono_comp _ _
  · intro F
    let S : ShortComplex Aᵒᵖ := ShortComplex.mk
      ((L.chainComplex (op F)).d 1 0)
      ((L.chainComplexXZeroIso (op F)).hom ≫ L.π.app (op F)) (hdop F)
    let φ : S ⟶ ShortComplex.kernelSequence (L.π.app (op F)) :=
      { τ₁ := (L.chainComplexXOneIso (op F)).hom ≫
          L.π.app (kernel (L.π.app (op F)))
        τ₂ := (L.chainComplexXZeroIso (op F)).hom
        τ₃ := 𝟙 _
        comm₁₂ := by
          have h := L.map_chainComplex_d_1_0 (op F)
          change (L.chainComplex (op F)).d 1 0 = _ at h
          dsimp [S]
          rw [h]
          have hc {B : Type (u + 1)} [Category.{u} B] {P Q R U V : B}
              (a : P ⟶ Q) (b : Q ⟶ R) (c : R ⟶ U) (j : V ≅ U) :
              (a ≫ b) ≫ c = (a ≫ b ≫ c ≫ j.inv) ≫ j.hom := by
            simp [Category.assoc]
          exact hc _ _ _ (L.chainComplexXZeroIso (op F))
        comm₂₃ := by
          exact (Category.comp_id _).symm }
    have hEpi : Epi (L.chainComplexXOneIso (op F)).hom :=
      @IsIso.epi_of_iso _ _ _ _ _ (L.chainComplexXOneIso (op F)).isIso_hom
    have : Epi φ.τ₁ := epi_comp' hEpi (L.epi_π_app _)
    have : IsIso φ.τ₂ := (L.chainComplexXZeroIso (op F)).isIso_hom
    have : Mono φ.τ₃ := by
      change Mono (𝟙 (op F))
      infer_instance
    have hS : S.Exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mpr
      (ShortComplex.kernelSequence_exact _)
    exact hS.unop
  · intro F n
    have h := L.exactAt_map_chainComplex_succ (op F) n
    change (L.chainComplex (op F)).ExactAt (n + 1) at h
    exact h.unop
  · intro F n
    have hI (G : Aᵒᵖ) : Injective (unop (L.F.obj G)) := hinj G.unop
    have hinjTerm : Injective ((C.obj F).X n) := by
      obtain _ | n := n
      · exact Injective.of_iso (L.chainComplexXZeroIso (op F)).unop (hI _)
      obtain _ | n := n
      · exact Injective.of_iso (L.chainComplexXOneIso (op F)).unop (hI _)
      · exact Injective.of_iso (L.chainComplexXIso (op F) n).unop (hI _)
    exact @TauCeti.Topology.isFlasque_of_injective X _ hinjTerm
