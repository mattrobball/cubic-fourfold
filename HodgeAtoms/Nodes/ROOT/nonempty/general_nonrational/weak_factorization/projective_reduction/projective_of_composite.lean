module

public import Hironaka.Scheme.ProjectiveBundle.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.projective_bundle_base_change

@[expose] public section

universe u

open CategoryTheory
open AlgebraicGeometry

/-- The explicit projective-bundle witness obtained by pulling back the given
projective factorization along a separated morphism. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.projective_reduction.projective_of_composite.pullback_witness"]
theorem projective_of_composite_pullback_witness
    {X Y S : Scheme.{u}} (f : X ⟶ Y) (h : Y ⟶ S) [IsSeparated h]
    (E : S.Modules) [E.IsQuasicoherent]
    (hEft : SheafOfModules.IsFiniteType.{u} E)
    (i : X ⟶ E.projectiveBundle) (hi : IsClosedImmersion i)
    (hcomp : i ≫ E.projectiveBundleπ = f ≫ h) :
    let F := (Scheme.Modules.pullback h).obj E
    ∃ (hF : F.IsQuasicoherent) (hFft : SheafOfModules.IsFiniteType.{u} F),
      letI : F.IsQuasicoherent := hF
      ∃ (e : Limits.pullback E.projectiveBundleπ h ≅ F.projectiveBundle),
        IsClosedImmersion (Limits.pullback.lift i f hcomp ≫ e.hom) ∧
        Limits.pullback.lift i f hcomp ≫ Limits.pullback.fst E.projectiveBundleπ h = i ∧
        Limits.pullback.lift i f hcomp ≫ Limits.pullback.snd E.projectiveBundleπ h = f ∧
        e.hom ≫ F.projectiveBundleπ = Limits.pullback.snd E.projectiveBundleπ h := by
  let F := (Scheme.Modules.pullback h).obj E
  obtain ⟨hF', e', he'⟩ :=
    HodgeAtoms.projective_bundle_base_change h E F (Iso.refl F)
  have : E.IsFiniteType := hEft
  have hFft : SheafOfModules.IsFiniteType.{u} F := inferInstance
  let e := e'.symm
  have hfst : Limits.pullback.lift i f hcomp ≫
        Limits.pullback.fst E.projectiveBundleπ h = i :=
    Limits.pullback.lift_fst i f hcomp
  have hsnd : Limits.pullback.lift i f hcomp ≫
        Limits.pullback.snd E.projectiveBundleπ h = f :=
    Limits.pullback.lift_snd i f hcomp
  have hL : IsClosedImmersion (Limits.pullback.lift i f hcomp) := by
    let R := Limits.pullback (f ≫ h) h
    let γ : X ⟶ R :=
      Limits.pullback.lift (𝟙 X) f (Category.id_comp (f ≫ h))
    have hγ : IsClosedImmersion γ := inferInstance
    let δ : R ⟶ Limits.pullback E.projectiveBundleπ h :=
      Limits.pullback.lift (Limits.pullback.fst (f ≫ h) h ≫ i)
        (Limits.pullback.snd (f ≫ h) h) (by
          rw [Category.assoc, hcomp]
          exact Limits.pullback.condition)
    have hδfst : δ ≫ Limits.pullback.fst E.projectiveBundleπ h =
        Limits.pullback.fst (f ≫ h) h ≫ i := Limits.pullback.lift_fst _ _ _
    have hδsnd : δ ≫ Limits.pullback.snd E.projectiveBundleπ h =
        Limits.pullback.snd (f ≫ h) h := Limits.pullback.lift_snd _ _ _
    have hpb : IsPullback (Limits.pullback.fst (f ≫ h) h) δ i
        (Limits.pullback.fst E.projectiveBundleπ h) :=
      IsPullback.of_isLimit
        (Limits.PullbackCone.IsLimit.mk
          hδfst.symm
          (fun s => Limits.pullback.lift s.fst (s.snd ≫
              Limits.pullback.snd E.projectiveBundleπ h) (by
            rw [← hcomp, ← Category.assoc, s.condition, Category.assoc,
              Limits.pullback.condition, Category.assoc]))
          (fun s => Limits.pullback.lift_fst _ _ _)
          (fun s => by
            apply Limits.pullback.hom_ext
            · rw [Category.assoc, hδfst, ← Category.assoc, Limits.pullback.lift_fst,
                s.condition]
            · rw [Category.assoc, hδsnd, Limits.pullback.lift_snd])
          (fun s m hm₁ hm₂ => by
            apply Limits.pullback.hom_ext
            · rw [hm₁, Limits.pullback.lift_fst]
            · have hm3 : m ≫ Limits.pullback.snd (f ≫ h) h =
                  s.snd ≫ Limits.pullback.snd E.projectiveBundleπ h := by
                rw [← hδsnd, ← Category.assoc, hm₂]
              rw [hm3, Limits.pullback.lift_snd]))
    have hδ : IsClosedImmersion δ :=
      IsClosedImmersion.isStableUnderBaseChange.of_isPullback hpb hi
    have hL_eq : Limits.pullback.lift i f hcomp = γ ≫ δ := by
      apply Limits.pullback.hom_ext
      · simp [γ, δ, hfst]
      · simp [γ, δ, hsnd]
    rw [hL_eq]
    have : IsClosedImmersion (γ ≫ δ) := inferInstance
    exact this
  have he : e.hom ≫ F.projectiveBundleπ =
      Limits.pullback.snd E.projectiveBundleπ h := by
    dsimp [e]
    rw [← he']
    simp
  exact ⟨hF', hFft, e, by
    dsimp [e]
    have : IsClosedImmersion (Limits.pullback.lift i f hcomp) := hL
    infer_instance, hfst, hsnd, he⟩

/-- If `f ≫ h` is projective and `h` is separated, then `f` is projective.  More precisely,
for every witness `(E, i)` of projectivity of `f ≫ h` (a quasi-coherent finite-type
`E : S.Modules` and a closed immersion `i : X ⟶ Proj_S(Sym E)` over `S`), the morphism
`(i, f) : X ⟶ Proj_S(Sym E) ×_S Y` composed with an identification of its target over `Y`
with `Proj_Y(Sym h^*E)` is a closed immersion over `Y`, and `h^*E` is quasi-coherent and of
finite type. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.projective_reduction.projective_of_composite"]
theorem projective_of_composite
    {X Y S : Scheme.{u}} (f : X ⟶ Y) (h : Y ⟶ S) [IsSeparated h]
    [hf : IsGrothendieckProjective (f ≫ h)] :
    IsGrothendieckProjective f ∧
      ∀ (E : S.Modules) [E.IsQuasicoherent]
        (_hEft : SheafOfModules.IsFiniteType.{u} E)
        (i : X ⟶ E.projectiveBundle) (_hi : IsClosedImmersion i)
        (hcomp : i ≫ E.projectiveBundleπ = f ≫ h),
        let F := (Scheme.Modules.pullback h).obj E
        ∃ (hF : F.IsQuasicoherent) (_hFft : SheafOfModules.IsFiniteType.{u} F),
          letI : F.IsQuasicoherent := hF
          ∃ (e : Limits.pullback E.projectiveBundleπ h ≅ F.projectiveBundle),
            IsClosedImmersion (Limits.pullback.lift i f hcomp ≫ e.hom) ∧
            Limits.pullback.lift i f hcomp ≫ Limits.pullback.fst E.projectiveBundleπ h = i ∧
            Limits.pullback.lift i f hcomp ≫ Limits.pullback.snd E.projectiveBundleπ h = f ∧
            e.hom ≫ F.projectiveBundleπ = Limits.pullback.snd E.projectiveBundleπ h := by
  refine ⟨?_, fun E _ hEft i hi hcomp ↦
    projective_of_composite_pullback_witness f h E hEft i hi hcomp⟩
  obtain ⟨E, hE, hEft, i, hi, hcomp⟩ := hf.exists_isClosedImmersion
  let F := (Scheme.Modules.pullback h).obj E
  obtain ⟨hF, hFft, e, hj, hpair₁, hpair₂, hcomm⟩ :=
    projective_of_composite_pullback_witness f h E hEft i hi hcomp
  let : F.IsQuasicoherent := hF
  let j := Limits.pullback.lift i f hcomp ≫ e.hom
  exact ⟨⟨F, hF, hFft, j, hj, by
    dsimp [j]
    rw [Category.assoc, hcomm, hpair₂]⟩⟩

end
