module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.master_fixed_normal_z.short_exact_weight_split.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.master_fixed_normal_z.conormal_exact_equivariance
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_weight_decomposition
import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor_shift_comparison.infinityAction
import TauCeti.CategoryTheory.Monoidal.Rigid.Closed
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic
public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite
open TauCeti.AlgebraicGeometry Scheme.Modules
open scoped MonObj TensorProduct

namespace HodgeAtoms

set_option quotPrecheck false

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "χ" b => Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) b)
local notation "χℂ[" b "]" =>
  (eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
    (TauCeti.SplitTorus.characterGroup (Fin 1)))).appTop.hom
    ((Scheme.ΓSpecIso (CommRingCat.of
      (MonoidAlgebra ℂ (Multiplicative (Fin 1 →₀ ℤ))))).inv.hom
      (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) b)) 1))

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "pb" => Scheme.Modules.pullback

set_option backward.isDefEq.respectTransparency false in
/-- Extract the two normal weights of a fixed flag from its conormal line and quotient. -/
theorem normalWeightDecomposition_of_flag
    (Y F : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over]
    (E : Over S) [ModObj (T).X E]
    (s : F.over ⟶ E) (j : E ⟶ Y.over) (i : F.over ⟶ Y.over)
    [IsClosedImmersion s.left] [IsClosedImmersion j.left] [IsClosedImmersion i.left]
    (hi : s ≫ j = i)
    (hs : Stacks.AlgebraicGeometry.RegularIdealSheaf.IsH1RegularImmersion s.left)
    (C : FiniteLocallyFreeSheaf F.over.left)
    (hC : Scheme.Modules.isFiniteLocallyFree F.over.left i.left.conormal.obj) :
    letI : ModObj (T).X F.over := ModObj.trivialAction _ _
    letI : Flat (T).X.hom := by
      rw [TauCeti.SplitTorus.groupScheme, TauCeti.DiagonalizableGroup.groupScheme_def]
      exact (TauCeti.moduleFlat_iff_flat_hopfSpec _ _).mp inferInstance
    let q := (snd (T).X F.over).left
    let u := (fst (T).X F.over).left.appTop χℂ[-1]
    let α := HodgeAtoms.Stack.conormalSquareMap (i := j.left) (i' := i.left)
      (h := s.left) (q := 𝟙 Y.over.left)
      (by rw [Category.comp_id]; exact congrArg CommaMorphism.left hi.symm)
    ∀ [IsModHom (T).X s] [IsModHom (T).X j] [IsModHom (T).X i]
      (l : 𝟙_ F.over.left.Modules ≅ (pb s.left).obj j.left.conormal.obj)
      (e : C.obj ≅ s.left.conormal.obj),
      (pb q).map (l.hom ≫ α) ≫ (equivariantConormalPullbackIso (G := (T).X) i).inv =
        globalSectionsSmul _ u ≫ (pb q).map (l.hom ≫ α) →
      (pb q).map e.hom ≫ (equivariantConormalPullbackIso (G := (T).X) s).hom =
        globalSectionsSmul _ u ≫ (pb q).map e.hom →
      IsNormalWeightDecomposition Y F i {-1,1}
        (fun a => if a.1 = -1 then C.dual else FiniteLocallyFreeSheaf.free F.over.left PUnit) := by
  subst i
  let : ModObj (T).X F.over := ModObj.trivialAction _ _
  let : Flat (T).X.hom := by
    rw [TauCeti.SplitTorus.groupScheme, TauCeti.DiagonalizableGroup.groupScheme_def]
    exact (TauCeti.moduleFlat_iff_flat_hopfSpec _ _).mp inferInstance
  intro q u α hms hmj hmi l e hl he
  let β := (Scheme.Modules.pullbackId F.over.left).inv.app (s ≫ j).left.conormal.obj ≫
    HodgeAtoms.Stack.conormalSquareMap (i := (s ≫ j).left) (i' := s.left)
      (h := 𝟙 F.over.left) (q := j.left) (Category.id_comp (s ≫ j).left).symm
  obtain ⟨w, hex, hsplit⟩ := conormalSequence_shortExact_locallySplit s.left j.left hs
  have wz : α ≫ β = (0 : (pb s.left).obj j.left.conormal.obj ⟶ s.left.conormal.obj) := w
  have wz' : (l.hom ≫ α) ≫ β ≫ e.inv = 0 := by
    rw [Category.assoc, ← Category.assoc α, wz, zero_comp, comp_zero]
  let iso : ShortComplex.mk (l.hom ≫ α) (β ≫ e.inv) wz' ≅ ShortComplex.mk α β wz :=
    ShortComplex.isoMk l (Iso.refl _) e (by simp only [Iso.refl_hom, Category.comp_id]) (by simp only [Iso.refl_hom, Category.id_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id])
  have hex' := ShortComplex.shortExact_of_iso iso.symm hex
  let free := FiniteLocallyFreeSheaf.free F.over.left PUnit
  let ef : free.obj ≅ 𝟙_ F.over.left.Modules :=
    eqToIso (FiniteLocallyFreeSheaf.free_obj F.over.left PUnit) ≪≫
      TauCeti.SheafOfModules.freePUnitIsoUnit F.over.left.ringCatSheaf
  let O : FiniteLocallyFreeSheaf F.over.left :=
    ⟨𝟙_ F.over.left.Modules, (Scheme.Modules.isFiniteLocallyFree F.over.left).prop_of_iso ef free.property⟩
  have hn : IsNormalWeightDecomposition Y F (s ≫ j) {-1,1}
      (fun a => if a.1 = -1 then C.dual else O.dual) := by
    refine normalWeightDecomposition_of_conormalShortExact Y F (s ≫ j) O C hC
      (l.hom ≫ α) (β ≫ e.inv) wz' hex' ?_ hl ?_
    · intro x
      obtain ⟨U, hx, r, hr⟩ := hsplit x
      let R := SheafOfModules.overFunctor F.over.left.ringCatSheaf U
      have hr' : R.map α ≫ r = 𝟙 _ := hr
      refine ⟨U, hx, r ≫ R.map l.inv, ?_⟩
      change R.map (l.hom ≫ α) ≫ r ≫ R.map l.inv = 𝟙 (R.obj (𝟙_ F.over.left.Modules))
      rw [R.map_comp, Category.assoc, ← Category.assoc _ r, hr', Category.id_comp,
        ← R.map_comp, Iso.hom_inv_id, R.map_id]
    · let v := (fst (T).X F.over).left.appTop χℂ[1]
      have huv : v * u = 1 := by
        dsimp only [v, u]
        rw [← map_mul, infinityCharacters_mul, map_one]
      let a := equivariantConormalPullbackIso (G := (T).X) s
      have h : a.inv ≫ (pb q).map e.inv = (pb q).map e.inv ≫ globalSectionsSmul _ v := by
        let d := (pb q).mapIso e
        have hd : d.hom ≫ a.hom = globalSectionsSmul _ u ≫ d.hom := he
        change a.inv ≫ d.inv = d.inv ≫ globalSectionsSmul _ v
        apply (cancel_epi a.hom).mp
        have ha : a.hom ≫ d.inv = d.inv ≫ globalSectionsSmul _ u := by
          apply (cancel_epi d.hom).mp
          rw [← Category.assoc, hd, Category.assoc, Iso.hom_inv_id, Category.comp_id,
            Iso.hom_inv_id_assoc]
        rw [Iso.hom_inv_id_assoc, ← Category.assoc, ha, Category.assoc,
          ← globalSectionsSmul_mul, huv, globalSectionsSmul_one, Category.comp_id]
      have hb : (equivariantConormalPullbackIso (G := (T).X) (s ≫ j)).inv ≫ (pb q).map β =
          (pb q).map β ≫ a.inv := equivariantConormalPullbackIso_comp_rightMap (G := (T).X) s j
      change (equivariantConormalPullbackIso (G := (T).X) (s ≫ j)).inv ≫
          (pb q).map (β ≫ e.inv) = (pb q).map (β ≫ e.inv) ≫ globalSectionsSmul _ v
      rw [Functor.map_comp, ← Category.assoc, hb, Category.assoc, h, Category.assoc]
  let ed : free.obj ≅ O.dual.obj :=
    ef ≪≫ (TauCeti.ihomUnitIso (𝟙_ F.over.left.Modules) (𝟙_ F.over.left.Modules)).symm
  unfold IsNormalWeightDecomposition at hn ⊢
  obtain ⟨hc, hm, hfl, hz, hv⟩ := hn
  refine ⟨hc, hm, hfl, hz, fun b => ?_⟩
  obtain ⟨k⟩ := hv b
  by_cases h : b.1 = -1
  · simp only [h, ↓reduceIte] at k ⊢
    exact ⟨k⟩
  · simp only [h, ↓reduceIte] at k ⊢
    exact ⟨ed ≪≫ k⟩

end HodgeAtoms
