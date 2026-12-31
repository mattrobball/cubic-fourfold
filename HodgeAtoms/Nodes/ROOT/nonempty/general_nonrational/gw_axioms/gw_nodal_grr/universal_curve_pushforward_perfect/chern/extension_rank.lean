module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank.api
import StacksFrontier.CategoryTheory.Sites.Modules.FiniteLocallyFreeOfRankExtension

public section

open CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry

universe u v w

namespace HodgeAtoms.Stack

section Frames

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}
  [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [∀ V : C, HasSheafify (J.over V) AddCommGrpCat.{w}]
  [∀ V : C, (J.over V).WEqualsLocallyBijective AddCommGrpCat.{w}]

omit [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}] in
/-- Local frames of rank `r` of a sheaf of modules give, over every object, a covering family on
whose members the sheaf is a coproduct of `r` copies of the structure sheaf. -/
theorem exists_cover_isColimitCofan_unit_of_frames (M : SheafOfModules.{w} R)
    (q : M.LocalGeneratorsData.{w}) (hq : q.IsLocallyFreeData) {r : ℕ}
    (hr : ∀ i, Nonempty ((q.generators i).I ≃ Fin r)) (U : C) :
    ∃ (I : Type (max u v)) (V : I → C) (f : ∀ i, V i ⟶ U),
      Sieve.ofArrows V f ∈ J U ∧ ∀ i, ∃ ι : Fin r →
        (SheafOfModules.unit (R.over (V i)) ⟶ M.over (V i)),
        Nonempty (IsColimit (Cofan.mk _ ι)) := by
  have hbase (i : q.I) : ∃ ι : Fin r → (SheafOfModules.unit (R.over (q.X i)) ⟶ M.over (q.X i)),
      Nonempty (IsColimit (Cofan.mk _ ι)) := by
    obtain ⟨e⟩ := hr i
    let π : (∐ fun _ : (q.generators i).I => SheafOfModules.unit (R.over (q.X i))) ⟶
        M.over (q.X i) := (q.generators i).π
    have : IsIso π := hq.isIso i
    let φ : (∐ fun _ : Fin r => SheafOfModules.unit (R.over (q.X i))) ≅ M.over (q.X i) :=
      Sigma.whiskerEquiv (g := fun _ : (q.generators i).I => SheafOfModules.unit (R.over (q.X i)))
        e.symm (fun _ => Iso.refl _) ≪≫ asIso π
    exact ⟨fun k => Sigma.ι (fun _ : Fin r => SheafOfModules.unit (R.over (q.X i))) k ≫ φ.hom,
      ⟨IsColimit.ofIsoColimit (coproductIsCoproduct _) (Cocone.ext φ (fun _ => rfl))⟩⟩
  refine ⟨Σ Z : C, { g : Z ⟶ U // Sieve.ofObjects q.X U g }, fun x => x.1, fun x => x.2.1,
    J.superset_covering (fun Z g hg => Sieve.ofArrows_mk
      (fun x : Σ Z : C, { g : Z ⟶ U // Sieve.ofObjects q.X U g } => x.1) (fun x => x.2.1)
      ⟨Z, g, hg⟩) (q.coversTop U), fun x => ?_⟩
  obtain ⟨i, ⟨a⟩⟩ := x.2.2
  obtain ⟨ι, ⟨hι⟩⟩ := hbase i
  exact ⟨_, ⟨Stacks.SheafOfModules.isColimitCofanOver M a ι hι⟩⟩

omit [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}] in
/-- A sheaf of modules which is, over a covering family of every object, a coproduct of `n` copies
of the structure sheaf has local frames of rank `n`. -/
theorem exists_frames_of_cover_isColimitCofan_unit (M : SheafOfModules.{w} R) {n : ℕ}
    (h : ∀ U : C, ∃ (I : Type (max u v)) (V : I → C) (f : ∀ i, V i ⟶ U),
      Sieve.ofArrows V f ∈ J U ∧ ∀ i, ∃ ι : Fin n →
        (SheafOfModules.unit (R.over (V i)) ⟶ M.over (V i)),
        Nonempty (IsColimit (Cofan.mk _ ι))) :
    ∃ q : M.LocalGeneratorsData.{max u v}, q.IsLocallyFreeData ∧
      ∀ i, Nonempty ((q.generators i).I ≃ Fin n) := by
  choose I V f hf hι using h
  choose ι hc using hι
  let e (p : Σ U : C, I U) :
      SheafOfModules.free (R := R.over (V p.1 p.2)) (ULift.{w} (Fin n)) ≅ M.over (V p.1 p.2) :=
    Sigma.whiskerEquiv (g := fun _ : Fin n => SheafOfModules.unit (R.over (V p.1 p.2)))
      Equiv.ulift (fun _ => Iso.refl _) ≪≫
      colimit.isoColimitCocone ⟨_, (hc p.1 p.2).some⟩
  refine ⟨
    { I := Σ U : C, I U
      X := fun p => V p.1 p.2
      coversTop := fun U => J.superset_covering (by
        rintro Z g ⟨_, a, _, ⟨i⟩, rfl⟩
        exact ⟨⟨U, i⟩, ⟨a⟩⟩) (hf U)
      generators := fun p =>
        { I := ULift.{w} (Fin n)
          s := (M.over (V p.1 p.2)).freeHomEquiv (e p).hom
          epi := by simp only [Equiv.symm_apply_apply]; infer_instance } },
    ⟨fun p => ?_⟩, fun _ => ⟨Equiv.ulift⟩⟩
  show IsIso ((M.over (V p.1 p.2)).freeHomEquiv.symm
    ((M.over (V p.1 p.2)).freeHomEquiv (e p).hom))
  rw [Equiv.symm_apply_apply]
  infer_instance

end Frames

/-- The rank of étale modules is additive in short exact sequences: the middle term of an
extension of modules of ranks `r₁` and `r₃` has rank `r₁ + r₃`. -/
theorem etaleModuleHasRank_of_shortExact {Y : SchPseudofunctor.{u}}
    (S : ShortComplex (SheafOfModules.{u + 1} (structureSheaf Y))) (hS : S.ShortExact)
    {r₁ r₃ : ℕ} (h₁ : EtaleModuleHasRank S.X₁ r₁) (h₃ : EtaleModuleHasRank S.X₃ r₃) :
    EtaleModuleHasRank S.X₂ (r₁ + r₃) := by
  obtain ⟨q₁, hq₁, hr₁⟩ := h₁.exists_frames
  obtain ⟨q₃, hq₃, hr₃⟩ := h₃.exists_frames
  obtain ⟨q, hq, hr⟩ := exists_frames_of_cover_isColimitCofan_unit S.X₂ (n := r₁ + r₃)
    (Stacks.SheafOfModules.exists_cover_isColimitCofan_of_shortExact hS
      (exists_cover_isColimitCofan_unit_of_frames S.X₁ q₁ hq₁ hr₁)
      (exists_cover_isColimitCofan_unit_of_frames S.X₃ q₃ hq₃ hr₃))
  exact EtaleModuleHasRank.intro q hq hr

end HodgeAtoms.Stack
