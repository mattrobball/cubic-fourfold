module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Cech
public import Other.AlgebraicTopology.Sheaf.MapOfLocalStalks
import TauCeti.Algebra.Category.Grp.Preadditive
import TauCeti.Algebra.Homology.AddCommGrpCat.Basic
import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Basic

public section

open CategoryTheory Limits TopologicalSpace Opposite

namespace HodgeAtoms

/-- Step 1 of the integral descent for `cech_de_rham_total`: for a Čech
2-cycle `z` for the constant integer sheaf, its stalk values on triple
intersections are locally constant, and on every quadruple intersection
they satisfy the alternating Čech relation. -/
theorem cechDeRham_integralDescent {Y : Type} [TopologicalSpace Y]
    {κ : Type} (U : κ → Opens Y) :
    let X := TopCat.of Y
    let F := TopCat.Sheaf.const X (AddCommGrpCat.of ℤ)
    ∀ z : ((cechComplexFunctor U).obj F.obj).cycles 2,
      (∀ s : Fin 3 → κ, ∀ y0 : Y, ∀ hy0 : y0 ∈ ∏ᶜ (U ∘ s),
        ∃ V : Opens Y, ∃ hV : V ≤ ∏ᶜ (U ∘ s), y0 ∈ V ∧
          ∀ y : Y, ∀ hyV : y ∈ V,
            (TopCat.Sheaf.constantSheafStalkIso (X := X) (AddCommGrpCat.of ℤ) y).inv
                (TopCat.Presheaf.germ F.obj (∏ᶜ (U ∘ s)) y (hV hyV)
                  (Limits.Pi.π (fun a : Fin 3 → κ ↦ F.obj.obj (op (∏ᶜ (U ∘ a)))) s
                    (((cechComplexFunctor U).obj F.obj).iCycles 2 z))) =
              (TopCat.Sheaf.constantSheafStalkIso (X := X) (AddCommGrpCat.of ℤ) y0).inv
                (TopCat.Presheaf.germ F.obj (∏ᶜ (U ∘ s)) y0 hy0
                  (Limits.Pi.π (fun a : Fin 3 → κ ↦ F.obj.obj (op (∏ᶜ (U ∘ a)))) s
                    (((cechComplexFunctor U).obj F.obj).iCycles 2 z)))) ∧
      (∀ t : Fin 4 → κ, ∀ y : Y, ∀ hy : y ∈ ∏ᶜ (U ∘ t),
        ∑ m : Fin 4, (-1 : ℤ) ^ (m : ℕ) •
            ((TopCat.Sheaf.constantSheafStalkIso (X := X) (AddCommGrpCat.of ℤ) y).inv
              (TopCat.Presheaf.germ F.obj (∏ᶜ (U ∘ (t ∘ m.succAbove))) y
                (leOfHom (Limits.Pi.lift (fun x : Fin 3 =>
                  Limits.Pi.π (fun j => U (t j)) (m.succAbove x))) hy)
                (Limits.Pi.π (fun a : Fin 3 → κ ↦ F.obj.obj (op (∏ᶜ (U ∘ a))))
                    (t ∘ m.succAbove)
                    (((cechComplexFunctor U).obj F.obj).iCycles 2 z)))) = 0) := by
  intro X F z
  refine ⟨?_, ?_⟩
  · intro s y0 hy0
    have hiso : ∀ (y : Y) (a : ℤ),
        (TopCat.Sheaf.constantSheafStalkIso (X := X) (AddCommGrpCat.of ℤ) y).hom a =
          (TopCat.Presheaf.stalkFunctor AddCommGrpCat y).map
            (CategoryTheory.toSheafify (Opens.grothendieckTopology X)
              (TopCat.Presheaf.const X (AddCommGrpCat.of ℤ)))
            ((TopCat.Presheaf.const X (AddCommGrpCat.of ℤ)).Γgerm y a) := by
      intro y a
      exact AddCommGrpCat.comp_apply _ _ _
    set ξ := Limits.Pi.π (fun a : Fin 3 → κ ↦ F.obj.obj (op (∏ᶜ (U ∘ a)))) s
      ((((cechComplexFunctor U).obj F.obj).iCycles 2) z) with hξ
    set m0 := (TopCat.Sheaf.constantSheafStalkIso (X := X) (AddCommGrpCat.of ℤ) y0).inv
      (TopCat.Presheaf.germ F.obj (∏ᶜ (U ∘ s)) y0 hy0 ξ) with hm0
    set η := (CategoryTheory.toSheafify (Opens.grothendieckTopology X)
        (TopCat.Presheaf.const X (AddCommGrpCat.of ℤ))).app (op ⊤) m0 with hη
    have hgerm0 : TopCat.Presheaf.germ F.obj (∏ᶜ (U ∘ s)) y0 hy0 ξ =
        TopCat.Presheaf.germ F.obj ⊤ y0 (by trivial) η := by
      have e1 : (TopCat.Sheaf.constantSheafStalkIso (X := X) (AddCommGrpCat.of ℤ) y0).hom m0 =
          TopCat.Presheaf.germ F.obj (∏ᶜ (U ∘ s)) y0 hy0 ξ := by
        rw [hm0]
        exact CategoryTheory.Iso.inv_hom_id_apply _ _
      rw [← e1, hiso y0 m0]
      exact TopCat.Presheaf.stalkFunctor_map_germ_apply ⊤ y0 (by trivial)
        (CategoryTheory.toSheafify (Opens.grothendieckTopology X)
          (TopCat.Presheaf.const X (AddCommGrpCat.of ℤ))) m0
    obtain ⟨V, hy0V, iW, iT, heq⟩ := TopCat.Presheaf.germ_eq F.obj y0 hy0 (by trivial) ξ η hgerm0
    refine ⟨V, iW.le, hy0V, ?_⟩
    intro y hyV
    have hy_eq : TopCat.Presheaf.germ F.obj (∏ᶜ (U ∘ s)) y (iW.le hyV) ξ =
        TopCat.Presheaf.germ F.obj ⊤ y (by trivial) η := by
      calc TopCat.Presheaf.germ F.obj (∏ᶜ (U ∘ s)) y (iW.le hyV) ξ =
            TopCat.Presheaf.germ F.obj V y hyV (F.obj.map iW.op ξ) :=
          (TopCat.Presheaf.germ_res_apply F.obj iW y hyV ξ).symm
        _ = TopCat.Presheaf.germ F.obj V y hyV (F.obj.map iT.op η) :=
          congrArg _ heq
        _ = TopCat.Presheaf.germ F.obj ⊤ y (by trivial) η :=
          TopCat.Presheaf.germ_res_apply F.obj iT y hyV η
    have e2 : (TopCat.Sheaf.constantSheafStalkIso (X := X) (AddCommGrpCat.of ℤ) y).hom m0 =
        TopCat.Presheaf.germ F.obj ⊤ y (by trivial) η := by
      rw [hiso y m0]
      exact TopCat.Presheaf.stalkFunctor_map_germ_apply ⊤ y (by trivial)
        (CategoryTheory.toSheafify (Opens.grothendieckTopology X)
          (TopCat.Presheaf.const X (AddCommGrpCat.of ℤ))) m0
    have e3 : (TopCat.Sheaf.constantSheafStalkIso (X := X) (AddCommGrpCat.of ℤ) y).hom
          ((TopCat.Sheaf.constantSheafStalkIso (X := X) (AddCommGrpCat.of ℤ) y).inv
            (TopCat.Presheaf.germ F.obj (∏ᶜ (U ∘ s)) y (iW.le hyV) ξ)) =
        (TopCat.Sheaf.constantSheafStalkIso (X := X) (AddCommGrpCat.of ℤ) y).hom m0 := by
      have e1 : (TopCat.Sheaf.constantSheafStalkIso (X := X) (AddCommGrpCat.of ℤ) y).hom
            ((TopCat.Sheaf.constantSheafStalkIso (X := X) (AddCommGrpCat.of ℤ) y).inv
              (TopCat.Presheaf.germ F.obj (∏ᶜ (U ∘ s)) y (iW.le hyV) ξ)) =
          TopCat.Presheaf.germ F.obj (∏ᶜ (U ∘ s)) y (iW.le hyV) ξ :=
        CategoryTheory.Iso.inv_hom_id_apply _ _
      exact e1.trans (hy_eq.trans e2.symm)
    calc (TopCat.Sheaf.constantSheafStalkIso (X := X) (AddCommGrpCat.of ℤ) y).inv
            (TopCat.Presheaf.germ F.obj (∏ᶜ (U ∘ s)) y (iW.le hyV) ξ) =
          (TopCat.Sheaf.constantSheafStalkIso (X := X) (AddCommGrpCat.of ℤ) y).inv
            ((TopCat.Sheaf.constantSheafStalkIso (X := X) (AddCommGrpCat.of ℤ) y).hom
              ((TopCat.Sheaf.constantSheafStalkIso (X := X) (AddCommGrpCat.of ℤ) y).inv
                (TopCat.Presheaf.germ F.obj (∏ᶜ (U ∘ s)) y (iW.le hyV) ξ))) :=
          (CategoryTheory.Iso.hom_inv_id_apply _ _).symm
      _ = (TopCat.Sheaf.constantSheafStalkIso (X := X) (AddCommGrpCat.of ℤ) y).inv
            ((TopCat.Sheaf.constantSheafStalkIso (X := X) (AddCommGrpCat.of ℤ) y).hom m0) :=
          congrArg _ e3
      _ = m0 := CategoryTheory.Iso.hom_inv_id_apply _ _
  · intro t y hy
    have hcycle : ((cechComplexFunctor U).obj F.obj).d 2 3
        ((((cechComplexFunctor U).obj F.obj).iCycles 2) z) = 0 :=
      HomologicalComplex.addCommGrpCat_d_iCycles_apply _ _ _ z
    have hdπ : ((cechComplexFunctor U).obj F.obj).d 2 3 ≫ Limits.Pi.π
          (fun τ : Fin 4 → κ ↦ F.obj.obj (op (∏ᶜ (U ∘ τ)))) t =
        ∑ m : Fin 4, (-1 : ℤ) ^ (m : ℕ) • (Limits.Pi.π
            (fun σ : Fin 3 → κ ↦ F.obj.obj (op (∏ᶜ (U ∘ σ)))) (t ∘ m.succAbove) ≫
          F.obj.map (Limits.Pi.lift (fun x : Fin 3 =>
            Limits.Pi.π (fun j => U (t j)) (m.succAbove x))).op) :=
      TauCeti.CategoryTheory.cechComplexFunctor_obj_d_comp_π U F.obj 2 t
    have hgerm : ∀ m : Fin 4,
        TopCat.Presheaf.germ F.obj (∏ᶜ (U ∘ t)) y hy
            (F.obj.map (Limits.Pi.lift (fun x : Fin 3 =>
              Limits.Pi.π (fun j => U (t j)) (m.succAbove x))).op
              (Limits.Pi.π (fun σ : Fin 3 → κ ↦ F.obj.obj (op (∏ᶜ (U ∘ σ))))
                (t ∘ m.succAbove)
                ((((cechComplexFunctor U).obj F.obj).iCycles 2) z))) =
          TopCat.Presheaf.germ F.obj (∏ᶜ (U ∘ (t ∘ m.succAbove))) y
            (leOfHom (Limits.Pi.lift (fun x : Fin 3 =>
              Limits.Pi.π (fun j => U (t j)) (m.succAbove x))) hy)
            (Limits.Pi.π (fun σ : Fin 3 → κ ↦ F.obj.obj (op (∏ᶜ (U ∘ σ))))
              (t ∘ m.succAbove)
              ((((cechComplexFunctor U).obj F.obj).iCycles 2) z)) := by
      intro m
      exact TopCat.Presheaf.germ_res_apply F.obj _ y hy _
    have hzero : (TopCat.Sheaf.constantSheafStalkIso (X := X) (AddCommGrpCat.of ℤ) y).inv
          (TopCat.Presheaf.germ F.obj (∏ᶜ (U ∘ t)) y hy
            (Limits.Pi.π (fun τ : Fin 4 → κ ↦ F.obj.obj (op (∏ᶜ (U ∘ τ)))) t
              (((cechComplexFunctor U).obj F.obj).d 2 3
                ((((cechComplexFunctor U).obj F.obj).iCycles 2) z)))) = 0 := by
      have hπ0 : Limits.Pi.π (fun τ : Fin 4 → κ ↦ F.obj.obj (op (∏ᶜ (U ∘ τ)))) t
            (((cechComplexFunctor U).obj F.obj).d 2 3
              ((((cechComplexFunctor U).obj F.obj).iCycles 2) z)) = 0 := by
        rw [hcycle]
        exact map_zero _
      rw [hπ0, map_zero]
      exact map_zero _
    rw [← hzero]
    have hcomp : Limits.Pi.π (fun τ : Fin 4 → κ ↦ F.obj.obj (op (∏ᶜ (U ∘ τ)))) t
          (((cechComplexFunctor U).obj F.obj).d 2 3
            ((((cechComplexFunctor U).obj F.obj).iCycles 2) z)) =
        ∑ m : Fin 4, (-1 : ℤ) ^ (m : ℕ) •
          (F.obj.map (Limits.Pi.lift (fun x : Fin 3 =>
              Limits.Pi.π (fun j => U (t j)) (m.succAbove x))).op
            (Limits.Pi.π (fun σ : Fin 3 → κ ↦ F.obj.obj (op (∏ᶜ (U ∘ σ))))
              (t ∘ m.succAbove)
              ((((cechComplexFunctor U).obj F.obj).iCycles 2) z))) := by
      refine Eq.trans (AddCommGrpCat.comp_apply _ _ _).symm ?_
      refine Eq.trans (congrArg (fun φ => φ ((((cechComplexFunctor U).obj F.obj).iCycles 2) z)) hdπ) ?_
      refine Eq.trans (AddCommGrpCat.sum_apply _ _ _) ?_
      refine Finset.sum_congr rfl fun m _ => ?_
      exact congrArg (fun a : ↥(F.obj.obj (op (∏ᶜ (U ∘ t)))) => ((-1 : ℤ) ^ (m : ℕ)) • a)
        (AddCommGrpCat.comp_apply _ _ _)
    rw [hcomp]
    refine Eq.symm ?_
    calc (TopCat.Sheaf.constantSheafStalkIso (X := X) (AddCommGrpCat.of ℤ) y).inv
            (TopCat.Presheaf.germ F.obj (∏ᶜ (U ∘ t)) y hy
              (∑ m : Fin 4, (-1 : ℤ) ^ (m : ℕ) •
                (F.obj.map (Limits.Pi.lift (fun x : Fin 3 =>
                    Limits.Pi.π (fun j => U (t j)) (m.succAbove x))).op
                  (Limits.Pi.π (fun σ : Fin 3 → κ ↦ F.obj.obj (op (∏ᶜ (U ∘ σ))))
                    (t ∘ m.succAbove)
                    ((((cechComplexFunctor U).obj F.obj).iCycles 2) z))))) =
          ∑ m : Fin 4, (TopCat.Sheaf.constantSheafStalkIso (X := X) (AddCommGrpCat.of ℤ) y).inv
            (TopCat.Presheaf.germ F.obj (∏ᶜ (U ∘ t)) y hy
              ((-1 : ℤ) ^ (m : ℕ) •
                (F.obj.map (Limits.Pi.lift (fun x : Fin 3 =>
                    Limits.Pi.π (fun j => U (t j)) (m.succAbove x))).op
                  (Limits.Pi.π (fun σ : Fin 3 → κ ↦ F.obj.obj (op (∏ᶜ (U ∘ σ))))
                    (t ∘ m.succAbove)
                    ((((cechComplexFunctor U).obj F.obj).iCycles 2) z))))) := by
          exact (congrArg _ (map_sum _ _ _)).trans (map_sum _ _ _)
      _ = ∑ m : Fin 4, (-1 : ℤ) ^ (m : ℕ) •
            ((TopCat.Sheaf.constantSheafStalkIso (X := X) (AddCommGrpCat.of ℤ) y).inv
              (TopCat.Presheaf.germ F.obj (∏ᶜ (U ∘ (t ∘ m.succAbove))) y
                (leOfHom (Limits.Pi.lift (fun x : Fin 3 =>
                  Limits.Pi.π (fun j => U (t j)) (m.succAbove x))) hy)
                (Limits.Pi.π (fun σ : Fin 3 → κ ↦ F.obj.obj (op (∏ᶜ (U ∘ σ))))
                  (t ∘ m.succAbove)
                  ((((cechComplexFunctor U).obj F.obj).iCycles 2) z)))) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          exact (congrArg _ (map_zsmul _ _ _)).trans
            ((map_zsmul _ _ _).trans
              (congrArg (fun a => ((-1 : ℤ) ^ (m : ℕ)) •
                (TopCat.Sheaf.constantSheafStalkIso (X := X) (AddCommGrpCat.of ℤ) y).inv a)
                (hgerm m)))

end HodgeAtoms
