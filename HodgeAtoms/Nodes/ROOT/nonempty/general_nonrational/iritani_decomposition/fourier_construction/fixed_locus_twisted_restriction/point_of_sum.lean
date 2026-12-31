module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordinary_of_point.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_of_evaluation.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.cochain_transfer.api
import StacksFrontier.Algebra.Homology.InternalHomComplex

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack MonoidalCategory
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin 1))
local notation "SpecC" => Spec (CommRingCat.of ℂ)
local notation "sc" M:max p:max b:max => Scheme.Modules.globalSectionsSmul M
  ((p).appTop ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ((2 : ℂ) ^ ((b) 0))))

/-- The point data for a family of bundles follow from the action on a chart whose moving part is the
dual of their direct sum, acted on by the given characters. -/
theorem bigJFixed_point_of_sum
    (F : FppfSliceStack SpecC) (hF : IsSeparatedDMFiniteType (OnBase F))
    (X : StackOver SpecC) (hX : IsDeligneMumford X.X)
    (act : DmStackGroupAction (G := (Torus).X) X.X X.toBase)
    (hTX : IsDeligneMumford (groupSchemeActionProduct (Torus).X X).X)
    (inc : StackOver.Hom (OnBase F) X)
    (D : SmoothProjectiveComplexVariety)
    {Wt : Finset ℤ} (V : Wt → FiniteLocallyFreeSheaf D.scheme)
    (w : StackOver.Hom ⟨schemeStack D.scheme, schemeStackMap D.structureMap⟩ (OnBase F))
    (a : Wt → Fin 1 →₀ ℤ)
    (h : bigJFixedChartAction F hF X hX act hTX inc D w
      (Limits.biproduct (fun j => V j)).dual.obj
      ((MonoidalClosed.pre (Limits.biproduct.map (fun j => (ObjectProperty.homMk
        (sc (V j).obj D.structureMap (a j)) : V j ⟶ V j))).hom).app (𝟙_ D.scheme.Modules))) :
    bigJFixedPointData F hF X hX act hTX inc D V w a := by
  let SF : FiniteLocallyFreeSheaf D.scheme := Limits.biproduct (fun j => V j)
  let Smod : D.scheme.Modules := SF.obj
  let C : FiniteLocallyFreeSheaf D.scheme := SF.dual
  let scf : ∀ j, (V j).obj ⟶
      (V j).obj := fun j =>
    Scheme.Modules.globalSectionsSmul _ (D.structureMap.appTop
      ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ((2 : ℂ) ^ ((a j) 0))))
  let scFLS : ∀ j, V j ⟶ V j :=
    fun j => ObjectProperty.homMk (scf j)
  let τ : C.obj ⟶ C.obj :=
    (MonoidalClosed.pre (Limits.biproduct.map scFLS).hom).app (𝟙_ D.scheme.Modules)
  let v : ∀ j, (V j).obj ⟶ C.dual.obj := fun j =>
    (Limits.biproduct.ι (fun j => V j) j).hom ≫
      (FiniteLocallyFreeSheaf.evalIso SF).hom.hom
  let p : ∀ j, C.dual.obj ⟶ (V j).obj := fun j =>
    (FiniteLocallyFreeSheaf.evalIso SF).inv.hom ≫
      (Limits.biproduct.π (fun j => V j) j).hom
  have heval : (FiniteLocallyFreeSheaf.evalIso SF).hom.hom ≫
      (FiniteLocallyFreeSheaf.evalIso SF).inv.hom = 𝟙 Smod :=
    congrArg (fun f => f.hom) (FiniteLocallyFreeSheaf.evalIso SF).hom_inv_id
  have hevali : (FiniteLocallyFreeSheaf.evalIso SF).inv.hom ≫
      (FiniteLocallyFreeSheaf.evalIso SF).hom.hom = 𝟙 C.dual.obj :=
    congrArg (fun f => f.hom) (FiniteLocallyFreeSheaf.evalIso SF).inv_hom_id
  have hιπ : ∀ j, (Limits.biproduct.ι (fun j => V j) j).hom ≫
      (Limits.biproduct.π (fun j => V j) j).hom = 𝟙 _ :=
    fun j => congrArg (fun f => f.hom)
      (Limits.biproduct.ι_π_self (fun j => V j) j)
  have hιπne : ∀ {u v : Wt}, u ≠ v →
      (Limits.biproduct.ι (fun j => V j) u).hom ≫
        (Limits.biproduct.π (fun j => V j) v).hom = 0 :=
    fun {u v} huv => congrArg (fun f => f.hom)
      (Limits.biproduct.ι_π_ne (fun j => V j) huv)
  have hιmap : ∀ j, (Limits.biproduct.ι (fun j => V j) j).hom ≫
      (Limits.biproduct.map scFLS).hom =
      scf j ≫ (Limits.biproduct.ι (fun j => V j) j).hom :=
    fun j => congrArg (fun f => f.hom) (Limits.biproduct.ι_map scFLS j)
  have hs : ∀ j, v j ≫ p j = 𝟙 _ := by
    intro j
    show ((Limits.biproduct.ι (fun j => V j) j).hom ≫
        (FiniteLocallyFreeSheaf.evalIso SF).hom.hom) ≫
      ((FiniteLocallyFreeSheaf.evalIso SF).inv.hom ≫
        (Limits.biproduct.π (fun j => V j) j).hom) = 𝟙 _
    rw [Category.assoc,
      ← Category.assoc (FiniteLocallyFreeSheaf.evalIso SF).hom.hom
        (FiniteLocallyFreeSheaf.evalIso SF).inv.hom
        (Limits.biproduct.π (fun j => V j) j).hom,
      heval, Category.id_comp, hιπ j]
  have ho : ∀ j k, j ≠ k → v j ≫ p k = 0 := by
    intro u w huv
    show ((Limits.biproduct.ι (fun j => V j) u).hom ≫
        (FiniteLocallyFreeSheaf.evalIso SF).hom.hom) ≫
      ((FiniteLocallyFreeSheaf.evalIso SF).inv.hom ≫
        (Limits.biproduct.π (fun j => V j) w).hom) = 0
    rw [Category.assoc,
      ← Category.assoc (FiniteLocallyFreeSheaf.evalIso SF).hom.hom
        (FiniteLocallyFreeSheaf.evalIso SF).inv.hom
        (Limits.biproduct.π (fun j => V j) w).hom,
      heval, Category.id_comp, hιπne huv]
  have hFLS : ∑ j, Limits.biproduct.π (fun j => V j) j ≫
      Limits.biproduct.ι (fun j => V j) j = 𝟙 SF := by
    apply Limits.biproduct.hom_ext'
    intro i
    rw [Preadditive.comp_sum, Category.comp_id,
      Finset.sum_eq_single_of_mem i (Finset.mem_univ i) (fun j _ hjk => by
        rw [← Category.assoc, Limits.biproduct.ι_π_ne _ hjk.symm, Limits.zero_comp])]
    rw [← Category.assoc, Limits.biproduct.ι_π_self, Category.id_comp]
  have hsum : ∑ j, (Limits.biproduct.π (fun j => V j) j).hom ≫
      (Limits.biproduct.ι (fun j => V j) j).hom = 𝟙 Smod := by
    have hmap : (∑ j, Limits.biproduct.π (fun j => V j) j ≫
          Limits.biproduct.ι (fun j => V j) j).hom =
        ∑ j, (Limits.biproduct.π (fun j => V j) j).hom ≫
          (Limits.biproduct.ι (fun j => V j) j).hom := by
      rw [← CategoryTheory.ObjectProperty.ι_map, CategoryTheory.Functor.map_sum]
      exact Finset.sum_congr rfl fun j _ => by
        simp [CategoryTheory.ObjectProperty.ι_map,
          CategoryTheory.ObjectProperty.FullSubcategory.comp_hom]
    rw [← hmap, hFLS]
    rfl
  have ht : ∑ j, p j ≫ v j = 𝟙 _ := by
    have hterm : ∀ j, p j ≫ v j = (FiniteLocallyFreeSheaf.evalIso SF).inv.hom ≫
        ((Limits.biproduct.π (fun j => V j) j).hom ≫
          (Limits.biproduct.ι (fun j => V j) j).hom) ≫
          (FiniteLocallyFreeSheaf.evalIso SF).hom.hom := by
      intro j
      simp only [v, p, Category.assoc]
    have heq : ∑ j, p j ≫ v j = ((FiniteLocallyFreeSheaf.evalIso SF).inv.hom ≫
        (∑ j, (Limits.biproduct.π (fun j => V j) j).hom ≫
          (Limits.biproduct.ι (fun j => V j) j).hom)) ≫
        (FiniteLocallyFreeSheaf.evalIso SF).hom.hom := by
      rw [Preadditive.comp_sum, Preadditive.sum_comp]
      exact Finset.sum_congr rfl fun j _ => hterm j
    rw [heq, hsum, Category.comp_id, hevali]
  have htri : (FiniteLocallyFreeSheaf.evalIso C).hom.hom ≫
      (MonoidalClosed.pre (FiniteLocallyFreeSheaf.evalIso SF).hom.hom).app
        (𝟙_ D.scheme.Modules) = 𝟙 C.obj := by
    have h := congrArg (fun f => f.hom)
      (FiniteLocallyFreeSheaf.evalIso_hom_dual_comp_dualFunctor_map (X := D.scheme) SF)
    simpa [C] using h
  have hrj : ∀ j, (FiniteLocallyFreeSheaf.evalIso C).hom.hom ≫
      (MonoidalClosed.pre (v j)).app (𝟙_ D.scheme.Modules)
      = (MonoidalClosed.pre (Limits.biproduct.ι
          (fun j => V j) j).hom).app (𝟙_ _) := by
    intro j
    have hvj : (MonoidalClosed.pre (v j)).app (𝟙_ D.scheme.Modules)
        = (MonoidalClosed.pre (FiniteLocallyFreeSheaf.evalIso SF).hom.hom).app (𝟙_ _) ≫
          (MonoidalClosed.pre (Limits.biproduct.ι
            (fun j => V j) j).hom).app (𝟙_ _) :=
      (Stacks.CategoryTheory.MonoidalClosed.pre_app_comp _ _ _).symm
    rw [hvj, ← Category.assoc, htri, Category.id_comp]
  have hr : ∀ j, τ ≫ ((FiniteLocallyFreeSheaf.evalIso C).hom.hom ≫
      (MonoidalClosed.pre (v j)).app (𝟙_ D.scheme.Modules)) =
      ((FiniteLocallyFreeSheaf.evalIso C).hom.hom ≫
        (MonoidalClosed.pre (v j)).app (𝟙_ D.scheme.Modules)) ≫
        Scheme.Modules.globalSectionsSmul (V j).dual.obj
          (D.structureMap.appTop ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ((2 : ℂ) ^ ((a j) 0)))) := by
    intro j
    rw [hrj j]
    show (MonoidalClosed.pre (Limits.biproduct.map scFLS).hom).app (𝟙_ D.scheme.Modules) ≫
        (MonoidalClosed.pre (Limits.biproduct.ι
          (fun j => V j) j).hom).app (𝟙_ D.scheme.Modules) =
      (MonoidalClosed.pre (Limits.biproduct.ι
          (fun j => V j) j).hom).app (𝟙_ D.scheme.Modules) ≫
        Scheme.Modules.globalSectionsSmul (V j).dual.obj
          (D.structureMap.appTop ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ((2 : ℂ) ^ ((a j) 0))))
    have hscfj : scf j = Scheme.Modules.globalSectionsSmul _
        (D.structureMap.appTop ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ((2 : ℂ) ^ ((a j) 0)))) := rfl
    rw [Stacks.CategoryTheory.MonoidalClosed.pre_app_comp, hιmap j, ← Stacks.CategoryTheory.MonoidalClosed.pre_app_comp, hscfj,
      Scheme.Modules.pre_globalSectionsSmul, Scheme.Modules.ihom_map_globalSectionsSmul]
  exact bigJFixed_point_of_evaluation F hF X hX act hTX inc D V w a C τ v p
    hs ho ht hr h

end HodgeAtoms
