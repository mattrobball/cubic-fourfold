module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Hom
public section

namespace HodgeAtoms

open CategoryTheory Opposite TopologicalSpace

/-- Compatible isomorphisms of module sheaves on an open cover glue to a global isomorphism. -/
@[blueprint "chart_comparison_gluing.local_data_glue"]
theorem chartComparisonLocalDataGlue
    {X : TopCat} {R : TopCat.Sheaf RingCat X} {ι : Type _} (M N : SheafOfModules R)
    (U : ι → Opens X) (hU : iSup U = ⊤)
    (φ : ∀ i, M.over (U i) ≅ N.over (U i))
    (hφ : ∀ i j (V : Opens X) (hi : V ≤ U i) (hj : V ≤ U j)
      (m : M.val.obj (op V)),
      (ConcreteCategory.hom ((φ i).hom.val.app (op (Over.mk (homOfLE hi))))) m =
        (ConcreteCategory.hom ((φ j).hom.val.app (op (Over.mk (homOfLE hj))))) m) :
    ∃ θ : M ≅ N, ∀ i, θ.hom.over (U i) = (φ i).hom := by
  have hcp : ∀ i (V : Opens X) (hi : V ≤ U i) (m : M.val.obj (op V)),
      ((φ i).inv.val.app (op (Over.mk (homOfLE hi))))
          (((φ i).hom.val.app (op (Over.mk (homOfLE hi)))) m) = m := by
    intro i V hi m
    have h := congrArg (fun ψ : M.over (U i) ⟶ M.over (U i) =>
      ψ.val.app (op (Over.mk (homOfLE hi)))) (Iso.hom_inv_id (φ i))
    simp only [SheafOfModules.comp_val, SheafOfModules.id_val, PresheafOfModules.comp_app,
      PresheafOfModules.id_app] at h
    exact ConcreteCategory.congr_hom h m
  have hgc : ∀ i (V : Opens X) (hi : V ≤ U i) (n : N.val.obj (op V)),
      ((φ i).hom.val.app (op (Over.mk (homOfLE hi))))
          (((φ i).inv.val.app (op (Over.mk (homOfLE hi)))) n) = n := by
    intro i V hi n
    have h := congrArg (fun ψ : N.over (U i) ⟶ N.over (U i) =>
      ψ.val.app (op (Over.mk (homOfLE hi)))) (Iso.inv_hom_id (φ i))
    simp only [SheafOfModules.comp_val, SheafOfModules.id_val, PresheafOfModules.comp_app,
      PresheafOfModules.id_app] at h
    exact ConcreteCategory.congr_hom h n
  have hinv : ∀ i j (V : Opens X) (hi : V ≤ U i) (hj : V ≤ U j) (n : N.val.obj (op V)),
      ((φ i).inv.val.app (op (Over.mk (homOfLE hi)))) n =
        ((φ j).inv.val.app (op (Over.mk (homOfLE hj)))) n := by
    intro i j V hi hj n
    have e1 : ((φ i).inv.val.app (op (Over.mk (homOfLE hi)))) n
        = ((φ i).inv.val.app (op (Over.mk (homOfLE hi))))
            (((φ j).hom.val.app (op (Over.mk (homOfLE hj))))
              (((φ j).inv.val.app (op (Over.mk (homOfLE hj)))) n)) := by
      rw [hgc j V hj n]
    have e2 : ((φ i).inv.val.app (op (Over.mk (homOfLE hi))))
            (((φ j).hom.val.app (op (Over.mk (homOfLE hj))))
              (((φ j).inv.val.app (op (Over.mk (homOfLE hj)))) n))
        = ((φ i).inv.val.app (op (Over.mk (homOfLE hi))))
            (((φ i).hom.val.app (op (Over.mk (homOfLE hi))))
              (((φ j).inv.val.app (op (Over.mk (homOfLE hj)))) n)) :=
      congrArg _ (hφ i j V hi hj (((φ j).inv.val.app (op (Over.mk (homOfLE hj)))) n)).symm
    exact e1.trans (e2.trans (hcp i V hi (((φ j).inv.val.app (op (Over.mk (homOfLE hj)))) n)))
  let f : M ⟶ N := SheafOfModules.glueOfOpenCover M N U hU (fun i => (φ i).hom)
    (fun i j V hi hj m => hφ i j V hi hj m)
  let g : N ⟶ M := SheafOfModules.glueOfOpenCover N M U hU (fun i => (φ i).inv) hinv
  have hf : ∀ i (V : Opens X) (hi : V ≤ U i) (m : M.val.obj (op V)),
      f.val.app (op V) m = ((φ i).hom.val.app (op (Over.mk (homOfLE hi)))) m := by
    intro i V hi m
    exact SheafOfModules.glueOfOpenCover_app M N U hU (fun i => (φ i).hom)
      (fun i j V hi hj m => hφ i j V hi hj m) i V hi m
  have hg : ∀ i (V : Opens X) (hi : V ≤ U i) (n : N.val.obj (op V)),
      g.val.app (op V) n = ((φ i).inv.val.app (op (Over.mk (homOfLE hi)))) n := by
    intro i V hi n
    exact SheafOfModules.glueOfOpenCover_app N M U hU (fun i => (φ i).inv) hinv i V hi n
  have eid : (𝟙 M) = SheafOfModules.glueOfOpenCover M M U hU (fun i => 𝟙 (M.over (U i)))
      (fun i j V hi hj m => rfl) := by
    apply SheafOfModules.glueOfOpenCover_unique
    intro i V hi m
    rfl
  have idn : (𝟙 N) = SheafOfModules.glueOfOpenCover N N U hU (fun i => 𝟙 (N.over (U i)))
      (fun i j V hi hj m => rfl) := by
    apply SheafOfModules.glueOfOpenCover_unique
    intro i V hi m
    rfl
  have hfg : f ≫ g = 𝟙 M := by
    have h' : ∀ i (V : Opens X) (hi : V ≤ U i) (m : M.val.obj (op V)),
        ((f ≫ g).val.app (op V)) m =
          ((𝟙 (M.over (U i)) : M.over (U i) ⟶ M.over (U i)).val.app
            (op (Over.mk (homOfLE hi)))) m := by
      intro i V hi m
      have e1 : ((f ≫ g).val.app (op V)) m
          = g.val.app (op V) (f.val.app (op V) m) := by simp
      have e2 : g.val.app (op V) (f.val.app (op V) m)
          = ((φ i).inv.val.app (op (Over.mk (homOfLE hi))))
              (((φ i).hom.val.app (op (Over.mk (homOfLE hi)))) m) := by
        rw [hf i V hi m]
        exact hg i V hi (((φ i).hom.val.app (op (Over.mk (homOfLE hi)))) m)
      have e4 : m = ((𝟙 (M.over (U i)) : M.over (U i) ⟶ M.over (U i)).val.app
            (op (Over.mk (homOfLE hi)))) m := rfl
      exact e1.trans (e2.trans ((hcp i V hi m).trans e4))
    exact (SheafOfModules.glueOfOpenCover_unique M M U hU (fun i => 𝟙 (M.over (U i)))
      (fun i j V hi hj m => rfl) (f ≫ g) h').trans eid.symm
  have hgf : g ≫ f = 𝟙 N := by
    have h' : ∀ i (V : Opens X) (hi : V ≤ U i) (n : N.val.obj (op V)),
        ((g ≫ f).val.app (op V)) n =
          ((𝟙 (N.over (U i)) : N.over (U i) ⟶ N.over (U i)).val.app
            (op (Over.mk (homOfLE hi)))) n := by
      intro i V hi n
      have e1 : ((g ≫ f).val.app (op V)) n
          = f.val.app (op V) (g.val.app (op V) n) := by simp
      have e2 : f.val.app (op V) (g.val.app (op V) n)
          = ((φ i).hom.val.app (op (Over.mk (homOfLE hi))))
              (((φ i).inv.val.app (op (Over.mk (homOfLE hi)))) n) := by
        rw [hg i V hi n]
        exact hf i V hi (((φ i).inv.val.app (op (Over.mk (homOfLE hi)))) n)
      have e4 : n = ((𝟙 (N.over (U i)) : N.over (U i) ⟶ N.over (U i)).val.app
            (op (Over.mk (homOfLE hi)))) n := rfl
      exact e1.trans (e2.trans ((hgc i V hi n).trans e4))
    exact (SheafOfModules.glueOfOpenCover_unique N N U hU (fun i => 𝟙 (N.over (U i)))
      (fun i j V hi hj m => rfl) (g ≫ f) h').trans idn.symm
  have hres : ∀ i, f.over (U i) = (φ i).hom := by
    intro i
    ext V m
    rcases V with ⟨V, ⟨⟨⟩⟩, hV⟩
    exact hf i V hV.le m
  exact ⟨⟨f, g, hfg, hgf⟩, hres⟩
